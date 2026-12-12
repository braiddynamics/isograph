"""Cross-platform orchestrator for Isograph audit experiments and manifest generation.

Usage:
    python -m experiments.run_all --only sizing baselines
    python -m experiments.run_all --manifest-only
"""

from __future__ import annotations

import argparse
import subprocess
import sys

from experiments.common import REPO_ROOT, RESULTS_DIR, update_manifest

EXPERIMENTS: tuple[str, ...] = (
    "sizing",
    "baselines",
    "structural_audit",
    "kikuchi_audit",
    "xorsat_ablation",
    "benchmarks",
    "formal_audit",
    "assurance",
)


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Isograph experiments and update manifest.json")
    parser.add_argument(
        "--only",
        nargs="+",
        choices=EXPERIMENTS,
        help="Run only the specified experiments in order",
    )
    parser.add_argument(
        "--skip",
        nargs="+",
        choices=EXPERIMENTS,
        default=[],
        help="Skip the specified experiments",
    )
    parser.add_argument("--manifest-only", action="store_true", help="Only rebuild experiments/results/manifest.json")
    parser.add_argument("--require-clean", action="store_true", help="Fail if code/input paths are dirty")
    args = parser.parse_args()

    if not args.manifest_only:
        selected = list(args.only) if args.only else list(EXPERIMENTS)
        selected = [name for name in selected if name not in args.skip]
        for name in selected:
            cmd = [sys.executable, "-m", f"experiments.{name}"]
            if args.require_clean:
                cmd.append("--require-clean")
            print(f"\n>>> Running {' '.join(cmd)}", flush=True)
            proc = subprocess.run(cmd, cwd=REPO_ROOT, check=False)
            if proc.returncode != 0:
                raise SystemExit(proc.returncode)

    manifest_path = update_manifest(RESULTS_DIR)
    print(f"\nManifest updated: {manifest_path}", flush=True)


if __name__ == "__main__":
    main()
