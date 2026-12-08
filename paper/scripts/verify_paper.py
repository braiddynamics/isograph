"""Verify that experiments/results/manifest.json and generated paper artifacts have not drifted.

Usage:
    python paper/scripts/verify_paper.py
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
MANIFEST_PATH = RESULTS_DIR / "manifest.json"


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_manifest() -> list[str]:
    errors: list[str] = []
    if not MANIFEST_PATH.is_file():
        return [f"Missing manifest: {MANIFEST_PATH}"]

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    recorded = manifest.get("results", {})
    on_disk = {p.name: p for p in sorted(RESULTS_DIR.glob("*.json")) if p.name != "manifest.json"}

    for name, path in on_disk.items():
        if name not in recorded:
            errors.append(f"Result file not listed in manifest.json: {name}")
            continue
        actual_sha = _sha256(path)
        expected_sha = recorded[name].get("sha256")
        if actual_sha != expected_sha:
            errors.append(f"SHA-256 drift for {name}: manifest={expected_sha} actual={actual_sha}")

    for name in recorded:
        if name not in on_disk:
            errors.append(f"Manifest entry missing on disk: {name}")

    return errors


def main() -> None:
    errors = verify_manifest()
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        raise SystemExit(1)
    print(f"OK: {MANIFEST_PATH.relative_to(REPO_ROOT)} matches experiments/results/*.json")


if __name__ == "__main__":
    main()
