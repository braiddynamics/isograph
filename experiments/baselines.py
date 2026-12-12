"""Dual-LPN and scheme comparison baselines -> experiments/results/baselines.json.

Policy:
  - Retire the historical Golay (BER = 0.09028) baseline.
  - For each Isograph preset (read from ``experiments/results/sizing.json`` or
    explicitly configured), compute two matched-BER square 2-overlap Dual-LPN
    baselines:
      1. ``security_matched``: smallest Dual-LPN weight w whose SD(2n, n, w)
         Stern bit=0 hardness matches Isograph's CT ISD bit=0 hardness.
      2. ``fixed_weight_proxy``: secondary reference column using
         w = ceil(lambda / 0.85), explicitly labeled as harder than Isograph.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

from experiments.common import (
    RESULTS_DIR,
    ensure_isograph_importable,
    update_manifest,
    write_result,
)

ensure_isograph_importable(stub_reedsolo=True)

from isograph.sizing.dual_lpn import _minimum_n, _projected_ber  # noqa: E402

REFERENCE_SCHEMES: list[dict[str, Any]] = [
    {"scheme": "ML-KEM-512", "category": 1, "family": "Module-LWE", "pk_bytes": 800, "ct_bytes": 768},
    {"scheme": "HQC-128", "category": 1, "family": "Quasi-cyclic code", "pk_bytes": 2249, "ct_bytes": 4433},
    {"scheme": "FrodoKEM-640", "category": 1, "family": "Unstructured LWE", "pk_bytes": 9616, "ct_bytes": 9720},
    {"scheme": "Classic McEliece 348864", "category": 1, "family": "Binary Goppa code", "pk_bytes": 261120, "ct_bytes": 96},
    {"scheme": "ML-KEM-1024", "category": 5, "family": "Module-LWE", "pk_bytes": 1568, "ct_bytes": 1568},
    {"scheme": "FrodoKEM-1344", "category": 5, "family": "Unstructured LWE", "pk_bytes": 21520, "ct_bytes": 21632},
    {"scheme": "Classic McEliece 6960119", "category": 5, "family": "Binary Goppa code", "pk_bytes": 1047319, "ct_bytes": 194},
]


def dual_lpn_square_sizes(ber: float, encoded_bits: int, weight: int) -> dict[str, Any]:
    """Return square 2-overlap Dual-LPN dimensions and byte footprints for a given BER and weight."""
    n = _minimum_n(ber, weight, two_overlaps=True)
    side = math.isqrt(encoded_bits - 1) + 1
    pk_bytes = 32 + (2 * n * side + 7) // 8
    ct_bytes = (n * side + side * side + 7) // 8
    return {
        "n": n,
        "m_samples": 2 * n,
        "weight": weight,
        "a": side,
        "b": side,
        "encoded_bits": encoded_bits,
        "target_ber": ber,
        "actual_ber": _projected_ber(n, weight, two_overlaps=True),
        "pk_bytes": pk_bytes,
        "ct_bytes": ct_bytes,
        "pk_kib": round(pk_bytes / 1024.0, 2),
        "ct_kib": round(ct_bytes / 1024.0, 2),
    }


def _find_candidate(candidates: list[dict[str, Any]], label: str) -> dict[str, Any]:
    for cand in candidates:
        if cand.get("label") == label:
            return cand
    raise KeyError(f"Candidate '{label}' not found in sizing.json")


def build_baselines(sizing_path: Path, *, workers: int = 8, sd_timeout: int = 180) -> dict[str, Any]:
    """Assemble Dual-LPN baselines and reference schemes for the locked v0.8 presets."""
    sizing_doc: dict[str, Any] | None = None
    if sizing_path.is_file():
        sizing_doc = json.loads(sizing_path.read_text(encoding="utf-8"))

    sizing_data = sizing_doc.get("data", {}) if isinstance(sizing_doc, dict) else {}
    eph_locked = _find_candidate(
        sizing_data.get("ephemeral_top_candidates", []),
        "Ephemeral-T48-RS44-k112",
    )
    stat_locked = _find_candidate(
        sizing_data.get("static_top_candidates", []),
        "Static-T128-RS56-k112",
    )
    stat256_locked = sizing_data.get("static256_audit")
    if not isinstance(stat256_locked, dict):
        raise FileNotFoundError(f"{sizing_path} lacks data.static256_audit")

    import importlib.util

    sizing_spec = importlib.util.spec_from_file_location(
        "_isograph_sizing_helper",
        Path(__file__).resolve().with_name("sizing.py"),
    )
    assert sizing_spec is not None and sizing_spec.loader is not None
    sizing_mod = importlib.util.module_from_spec(sizing_spec)
    sizing_spec.loader.exec_module(sizing_mod)

    from concurrent.futures import ProcessPoolExecutor

    with ProcessPoolExecutor(max_workers=workers) as pool:
        dual_lpn = sizing_mod.run_dual_lpn_derivation(
            eph_locked, stat_locked, stat256_locked, pool, timeout_s=sd_timeout
        )

    return {
        "source_sizing_file": str(sizing_path.name),
        "locked_presets": {
            "ephemeral": eph_locked["label"],
            "static": stat_locked["label"],
            "static256": stat256_locked["label"],
        },
        "policy": {
            "retired_golay_baseline": True,
            "primary_baseline": "security_matched_sdestimator_bit0",
            "secondary_baseline": "fixed_weight_proxy_ceil_lambda_over_0.85",
        },
        "dual_lpn": dual_lpn,
        "reference_schemes": REFERENCE_SCHEMES,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Emit Dual-LPN and scheme comparison baselines")
    parser.add_argument(
        "--sizing",
        type=str,
        default=str(RESULTS_DIR / "sizing.json"),
        help="Input sizing.json path",
    )
    parser.add_argument(
        "--out",
        type=str,
        default=str(RESULTS_DIR / "baselines.json"),
        help="Output JSON path",
    )
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    data = build_baselines(Path(args.sizing))
    out_path = write_result(
        "baselines",
        data,
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    update_manifest(Path(args.out).parent)
    print(f"Baselines written to {out_path}", flush=True)


if __name__ == "__main__":
    main()
