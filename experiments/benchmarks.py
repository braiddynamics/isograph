"""Composable Rust benchmark, DudeCT, and Valgrind Timecop runner -> experiments/results/benchmarks.json.

Supports running individual sections (``--bench``, ``--dudect``, ``--valgrind``)
and merging host-tagged outputs into ``experiments/results/benchmarks.json`` so
Windows workstation timings/DudeCT and Linux Valgrind Timecop runs can be
captured cleanly in one canonical file.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any

from experiments.common import (
    REPO_ROOT,
    RESULTS_DIR,
    host_metadata,
    toolchain_metadata,
    update_manifest,
    write_result,
)

CARGO_MANIFEST = REPO_ROOT / "rust" / "Cargo.toml"


def _run_cmd(cmd: list[str]) -> dict[str, Any]:
    proc = subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    return {
        "command": " ".join(cmd),
        "returncode": proc.returncode,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "host": host_metadata(),
        "toolchain": toolchain_metadata(),
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
    }


def _parse_duration_ms(text: str) -> float | None:
    s = text.strip()
    if s in ("", "—", "-"):
        return None
    parts = s.split()
    if len(parts) != 2:
        return None
    val = float(parts[0])
    unit = parts[1]
    if unit == "s":
        return round(val * 1000.0, 6)
    if unit == "ms":
        return round(val, 6)
    if unit in ("µs", "us"):
        return round(val / 1000.0, 6)
    return None


def _parse_bench_stdout(stdout: str) -> dict[str, Any]:
    """Parse ``cargo run --release --example bench`` Markdown tables into structured metrics."""
    import re

    presets: dict[str, Any] = {}
    current: dict[str, Any] | None = None
    header_re = re.compile(
        r"^##\s+(\w+)\s+preset\s+n=(\d+)\s+m=(\d+)\s+k=(\d+)\s+L=(\d+)\s+pk=(\d+)\s+ct=(\d+)"
    )
    row_re = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*(\d+)\s*\|\s*([^|]+)\|\s*([^|]+)\|")
    for line in stdout.splitlines():
        m_hdr = header_re.match(line.strip())
        if m_hdr:
            name = m_hdr.group(1)
            n = int(m_hdr.group(2))
            m = int(m_hdr.group(3))
            k = int(m_hdr.group(4))
            l_val = int(m_hdr.group(5))
            pk_bytes = int(m_hdr.group(6))
            ct_bytes = int(m_hdr.group(7))
            payload_bytes = 32 if name == "static256" else 16
            sender_cache_bytes = m * payload_bytes
            current = {
                "preset": name,
                "n": n,
                "m": m,
                "k": k,
                "l": l_val,
                "pk_bytes": pk_bytes,
                "ct_bytes": ct_bytes,
                "payload_bytes": payload_bytes,
                "sender_cache_bytes": sender_cache_bytes,
                "sender_cache_mib": round(sender_cache_bytes / (1024.0 * 1024.0), 3),
                "seed": 101,
                "operations": {},
            }
            presets[name] = current
            continue
        if current is not None:
            m_row = row_re.match(line.strip())
            if m_row:
                op_name = m_row.group(1)
                trials = int(m_row.group(2))
                median_str = m_row.group(3).strip()
                min_str = m_row.group(4).strip()
                current["operations"][op_name] = {
                    "trials": trials,
                    "median_str": median_str,
                    "median_ms": _parse_duration_ms(median_str),
                    "min_str": None if min_str in ("—", "-") else min_str,
                    "min_ms": _parse_duration_ms(min_str),
                }
    return presets


def run_bench() -> dict[str, Any]:
    cmd = [
        "cargo", "run", "--release",
        "--manifest-path", str(CARGO_MANIFEST),
        "--features", "hazmat",
        "--example", "bench",
    ]
    res = _run_cmd(cmd)
    if res["returncode"] != 0:
        sys.stderr.write(res["stderr"])
        raise SystemExit(res["returncode"])
    res["parsed_presets"] = _parse_bench_stdout(res["stdout"])
    return res


def run_dudect(ephemeral_samples: int, static_samples: int, static256_samples: int) -> dict[str, Any]:
    runs: dict[str, Any] = {}
    for preset, samples in (
        ("ephemeral", ephemeral_samples),
        ("static", static_samples),
        ("static256", static256_samples),
    ):
        cmd = [
            "cargo", "run", "--release",
            "--manifest-path", str(CARGO_MANIFEST),
            "--features", "hazmat",
            "--example", "ct_dudect",
            "--", "--preset", preset, "--samples", str(samples),
        ]
        res = _run_cmd(cmd)
        if res["returncode"] != 0:
            sys.stderr.write(res["stderr"])
            raise SystemExit(res["returncode"])
        runs[preset] = res
    return runs


def run_valgrind() -> dict[str, Any]:
    if shutil.which("valgrind") is None:
        raise RuntimeError(
            "valgrind is not installed on this host. Run `--valgrind` on Linux/WSL or CI."
        )
    build_cmd = [
        "cargo", "build", "--release",
        "--manifest-path", str(CARGO_MANIFEST),
        "--features", "hazmat",
        "--example", "ct_valgrind",
    ]
    env_res = subprocess.run(
        build_cmd,
        cwd=REPO_ROOT,
        env={**dict(__import__("os").environ), "CARGO_PROFILE_RELEASE_DEBUG": "2"},
        capture_output=True,
        text=True,
        check=False,
    )
    if env_res.returncode != 0:
        sys.stderr.write(env_res.stderr)
        raise SystemExit(env_res.returncode)

    binary = REPO_ROOT / "rust" / "target" / "release" / "examples" / "ct_valgrind"
    val_cmd = [
        "valgrind", "--tool=memcheck", "--error-exitcode=1", "--track-origins=yes",
        str(binary),
    ]
    res = _run_cmd(val_cmd)
    if res["returncode"] != 0:
        sys.stderr.write(res["stderr"])
        raise SystemExit(res["returncode"])
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Capture Rust bench, DudeCT, and Valgrind summaries")
    parser.add_argument("--bench", action="store_true", help="Run Rust release benchmark example")
    parser.add_argument("--dudect", action="store_true", help="Run DudeCT constant-time checks")
    parser.add_argument("--valgrind", action="store_true", help="Run Linux Valgrind Timecop check")
    parser.add_argument("--ephemeral-samples", type=int, default=4000)
    parser.add_argument("--static-samples", type=int, default=4000)
    parser.add_argument("--static256-samples", type=int, default=2000)
    parser.add_argument("--out", type=str, default=str(RESULTS_DIR / "benchmarks.json"))
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    run_any = args.bench or args.dudect or args.valgrind
    if not run_any:
        args.bench = True

    out_path = Path(args.out)
    existing: dict[str, Any] = {}
    if out_path.is_file():
        doc = json.loads(out_path.read_text(encoding="utf-8"))
        if isinstance(doc, dict) and isinstance(doc.get("data"), dict):
            existing = dict(doc["data"])

    if args.bench:
        print("Running Rust bench...", flush=True)
        existing["bench"] = run_bench()
    if args.dudect:
        print("Running DudeCT...", flush=True)
        existing["dudect"] = run_dudect(
            args.ephemeral_samples, args.static_samples, args.static256_samples
        )
    if args.valgrind:
        print("Running Valgrind Timecop...", flush=True)
        existing["valgrind"] = run_valgrind()

    written = write_result(
        "benchmarks",
        existing,
        out_path=out_path,
        require_clean=args.require_clean,
    )
    update_manifest(out_path.parent)
    print(f"Benchmarks written to {written}", flush=True)


if __name__ == "__main__":
    main()
