"""Shared provenance envelope, deterministic seeding, and JSON writer for Isograph experiments.

Every script in ``experiments/`` writes its canonical output to
``experiments/results/<name>.json`` wrapped in a standard provenance envelope:

    {
      "meta": {
        "experiment": "<name>",
        "preset_version": "0.8",
        "git_sha": "<40-char sha>",
        "git_dirty": false,
        "timestamp_utc": "2026-12-08T...",
        "host": {"os": "...", "cpu": "...", "cores": 12},
        "toolchain": {"python": "...", "cryptographic_estimators": ..., "rustc": ..., "lean": ...},
        "command": "...",
        "seeds": [...]
      },
      "data": { ... }
    }

``git_dirty`` inspects code/input paths only (``rust/``, ``python/``, ``formal/``,
``kat/``, ``experiments/`` excluding ``experiments/results/``) so sequential runs
inside ``experiments/run_all.py`` do not mark later results dirty.
"""

from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import types
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
PYTHON_DIR = REPO_ROOT / "python"

CODE_DIRTY_PATHSPECS: tuple[str, ...] = (
    "rust/",
    "python/",
    "formal/",
    "kat/",
    "experiments/",
    ":(exclude)experiments/results",
    ":(exclude)experiments/results/**",
)


def ensure_isograph_importable(*, stub_reedsolo: bool = True) -> None:
    """Ensure ``isograph`` is importable from ``python/`` (even outside editable install)."""
    py_str = str(PYTHON_DIR)
    if py_str not in sys.path:
        sys.path.insert(0, py_str)

    if stub_reedsolo and "reedsolo" not in sys.modules:
        try:
            import reedsolo  # noqa: F401
        except ModuleNotFoundError:
            rs_stub = types.ModuleType("reedsolo")

            class _ReedSolomonError(Exception):
                pass

            rs_stub.ReedSolomonError = _ReedSolomonError
            rs_stub.RSCodec = None
            sys.modules["reedsolo"] = rs_stub


def _run_text(cmd: list[str], *, cwd: Path = REPO_ROOT) -> str | None:
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    return proc.stdout.strip()


def git_provenance() -> dict[str, Any]:
    """Return HEAD commit SHA and whether code/input paths have uncommitted changes."""
    sha = _run_text(["git", "rev-parse", "HEAD"]) or "unknown"
    status = _run_text(["git", "status", "--porcelain", "--", *CODE_DIRTY_PATHSPECS])
    dirty = bool(status) if status is not None else True
    return {"git_sha": sha, "git_dirty": dirty}


def host_metadata() -> dict[str, Any]:
    """Return basic OS, CPU, and logical core count metadata."""
    return {
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "cpu": platform.processor() or platform.machine() or "unknown",
        "cores": os.cpu_count() or 1,
    }


def toolchain_metadata() -> dict[str, str | None]:
    """Capture versions of Python, CryptographicEstimators, rustc, and lean when present."""
    try:
        ce_ver: str | None = importlib.metadata.version("cryptographic_estimators")
    except importlib.metadata.PackageNotFoundError:
        ce_ver = None

    rustc = _run_text(["rustc", "--version"])
    lean = _run_text(["lean", "--version"])
    return {
        "python": platform.python_version(),
        "cryptographic_estimators": ce_ver,
        "rustc": rustc.split()[1] if rustc and len(rustc.split()) >= 2 else rustc,
        "lean": lean.splitlines()[0] if lean else None,
    }


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of ``path``."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def build_envelope(
    experiment: str,
    data: dict[str, Any],
    *,
    preset_version: str = "0.8",
    seeds: list[int] | None = None,
    command: str | None = None,
    require_clean: bool = False,
) -> dict[str, Any]:
    """Construct a standard provenance-wrapped result dictionary."""
    git_info = git_provenance()
    if require_clean and git_info["git_dirty"]:
        raise RuntimeError(
            f"Refusing to mark '{experiment}' publication-ready: code/input paths have uncommitted changes."
        )
    cmd_str = command or ("python " + " ".join(sys.argv))
    return {
        "meta": {
            "experiment": experiment,
            "preset_version": preset_version,
            "git_sha": git_info["git_sha"],
            "git_dirty": git_info["git_dirty"],
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
            "host": host_metadata(),
            "toolchain": toolchain_metadata(),
            "command": cmd_str,
            "seeds": list(seeds) if seeds is not None else [],
        },
        "data": data,
    }


def write_result(
    experiment: str,
    data: dict[str, Any],
    *,
    preset_version: str = "0.8",
    seeds: list[int] | None = None,
    command: str | None = None,
    out_path: Path | None = None,
    require_clean: bool = False,
) -> Path:
    """Write ``data`` with standard provenance envelope to ``experiments/results/<experiment>.json``."""
    target = out_path if out_path is not None else (RESULTS_DIR / f"{experiment}.json")
    target.parent.mkdir(parents=True, exist_ok=True)
    payload = build_envelope(
        experiment,
        data,
        preset_version=preset_version,
        seeds=seeds,
        command=command,
        require_clean=require_clean,
    )
    target.write_text(json.dumps(payload, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    return target


def update_manifest(results_dir: Path = RESULTS_DIR) -> Path:
    """Write ``experiments/results/manifest.json`` with digests of result JSON and external campaign files."""
    results_dir.mkdir(parents=True, exist_ok=True)
    git_info = git_provenance()
    entries: dict[str, dict[str, Any]] = {}
    for path in sorted(results_dir.glob("*.json")):
        if path.name == "manifest.json":
            continue
        doc = json.loads(path.read_text(encoding="utf-8"))
        meta = doc.get("meta", {}) if isinstance(doc, dict) else {}
        entries[path.name] = {
            "sha256": sha256_file(path),
            "bytes": path.stat().st_size,
            "experiment": meta.get("experiment", path.stem),
            "preset_version": meta.get("preset_version"),
            "git_sha": meta.get("git_sha"),
            "git_dirty": meta.get("git_dirty"),
            "timestamp_utc": meta.get("timestamp_utc"),
        }

    external_files = {}
    for root in ("gcp_aarch64", "gcp_miri", "archive_pre_wave1"):
        for path in sorted((results_dir / root).rglob("*")):
            if path.is_file() and not path.is_symlink():
                external_files[path.relative_to(results_dir).as_posix()] = {
                    "sha256": sha256_file(path),
                    "bytes": path.stat().st_size,
                }

    # Keep git_dirty scoped to inputs like the result envelopes. Also record
    # the complete worktree state, including pending results and campaign logs.
    status = _run_text(["git", "status", "--porcelain"])
    if git_info["git_sha"] == "unknown" or status is None:
        raise RuntimeError("Cannot establish Git provenance for the experiment manifest")
    manifest = {
        "schema_version": 1,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "git_sha": git_info["git_sha"],
        "git_dirty": git_info["git_dirty"],
        "dirty": bool(status),
        "toolchain": toolchain_metadata(),
        "results": entries,
        "external_files": external_files,
    }
    manifest_path = results_dir / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest_path
