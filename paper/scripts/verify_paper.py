"""Verify that experiments/results/manifest.json, paper/isograph.md, paper/supplement.md,
and README.md match the locked v0.8 experiments/results/*.json artifacts.

Usage:
    python paper/scripts/verify_paper.py
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
MANIFEST_PATH = RESULTS_DIR / "manifest.json"
PAPER_PATH = REPO_ROOT / "paper" / "isograph.md"
SUPP_PATH = REPO_ROOT / "paper" / "supplement.md"
README_PATH = REPO_ROOT / "README.md"


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _load_json(name: str) -> dict:
    return json.loads((RESULTS_DIR / name).read_text(encoding="utf-8"))["data"]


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


def _require_tokens(text: str, label: str, tokens: list[str], errors: list[str]) -> None:
    for tok in tokens:
        if tok not in text:
            errors.append(f"[{label}] Missing expected token: {tok!r}")


def _forbid_patterns(text: str, label: str, patterns: list[tuple[str, str]], errors: list[str]) -> None:
    for desc, pat in patterns:
        if re.search(pat, text):
            errors.append(f"[{label}] Forbidden pattern ({desc}) matched: {pat}")


def verify_documents() -> list[str]:
    errors: list[str] = []

    sizing = _load_json("sizing.json")
    baselines = _load_json("baselines.json")
    benchmarks = _load_json("benchmarks.json")
    formal_audit = _load_json("formal_audit.json")
    assurance = _load_json("assurance.json")
    xorsat = _load_json("xorsat_ablation.json")
    struct = _load_json("structural_audit.json")

    eph = next(c for c in sizing["ephemeral_top_candidates"] if c["label"] == "Ephemeral-T48-RS44-k112")
    sta = next(c for c in sizing["static_top_candidates"] if c["label"] == "Static-T128-RS56-k112")
    s256 = sizing["static256_audit"]

    sec_b = baselines["dual_lpn"]["security_matched_baselines"]
    b_eph = next(b for b in sec_b if "Ephemeral-T48-RS44-k112" in b["name"])
    b_sta = next(b for b in sec_b if "Static-T128-RS56-k112" in b["name"])
    b_256 = next(b for b in sec_b if "Static256-RS60x2-k196" in b["name"])

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    supp_text = SUPP_PATH.read_text(encoding="utf-8")
    readme_text = README_PATH.read_text(encoding="utf-8")

    # Sanity-check assurance gate
    if not (assurance.get("all_9_layers_present") and assurance.get("all_present_passed")):
        errors.append("assurance.json does not report all_9_layers_present && all_present_passed")
    dudect = assurance["layers"]["dudect"]
    max_t = f"{dudect['max_abs_t']:.2f}"
    fuzz_execs = f"{assurance['layers']['cargo_fuzz']['total_executions']:,}"
    rust_passed = str(assurance["layers"]["rust_tests_and_kats"]["all_features"]["total_passed"])
    py_passed = str(assurance["layers"]["python_tests_interop"]["unit_tests"]["passed"])
    py_interop = str(assurance["layers"]["python_tests_interop"]["interop_tests"]["passed"])
    miri_passed = str(assurance["layers"]["miri"]["passed_tests"])
    kani_passed = str(assurance["layers"]["kani"]["verified_count"])

    f_total = str(formal_audit["formal_axiom_audit"]["total_user_theorems"])
    f_pub = str(formal_audit["formal_axiom_audit"]["public_user_theorems"])
    f_priv = str(formal_audit["formal_axiom_audit"]["private_user_theorems"])
    f_kern = str(formal_audit["formal_axiom_audit"]["total_audited_kernel_declarations"])
    c_total = str(formal_audit["core_axiom_audit"]["total_user_theorems"])
    c_pub = str(formal_audit["core_axiom_audit"]["public_user_theorems"])
    c_priv = str(formal_audit["core_axiom_audit"]["private_user_theorems"])
    c_kern = str(formal_audit["core_axiom_audit"]["total_audited_kernel_declarations"])

    bench_eph = benchmarks["bench"]["parsed_presets"]["ephemeral"]["operations"]
    bench_sta = benchmarks["bench"]["parsed_presets"]["static"]["operations"]
    bench_256 = benchmarks["bench"]["parsed_presets"]["static256"]["operations"]

    # Check paper/isograph.md
    paper_tokens = [
        "https://github.com/braiddynamics/isograph",
        f"{eph['wires']['pk_kib']:.2f}",
        f"{eph['wires']['ct_kib']:.2f}",
        f"{sta['wires']['pk_kib']:.2f}",
        f"{sta['wires']['ct_kib']:.2f}",
        f"{s256['wires']['pk_kib']:,.2f}",
        f"{s256['wires']['ct_kib']:.2f}",
        f"{b_eph['reduction_ratios_vs_isograph']['square_pk_ratio']:.2f}x",
        f"{b_eph['reduction_ratios_vs_isograph']['square_ct_ratio']:.2f}x",
        f"{b_sta['reduction_ratios_vs_isograph']['square_pk_ratio']:.2f}x",
        f"{b_sta['reduction_ratios_vs_isograph']['square_ct_ratio']:.2f}x",
        f"{b_256['reduction_ratios_vs_isograph']['square_pk_ratio']:.2f}x",
        f"{b_256['reduction_ratios_vs_isograph']['square_ct_ratio']:.2f}x",
        f"{eph['classical']['ct_bit1']:.2f}",
        f"{eph['classical']['ct_bit0']:.2f}",
        f"{sta['classical']['ct_bit1']:.2f}",
        f"{sta['classical']['ct_bit0']:.2f}",
        f"{s256['classical']['ct_bit1']:.2f}",
        f"{s256['classical']['ct_bit0']:.2f}",
        f"{eph['peeling']['mode_A_multi_target']['sdest_bit1_best']['bit1_total']:.2f}",
        f"{eph['peeling']['mode_B_single_target']['sdest_bit1_best']['bit1_total']:.2f}",
        f"{bench_eph['kem::decaps cached']['median_ms']:.2f} ms",
        f"{bench_sta['kem::decaps cached']['median_ms']:.2f} ms",
        f"{bench_256['kem::decaps cached']['median_ms']:.2f} ms",
        max_t,
        fuzz_execs,
        f"{rust_passed}/{rust_passed}",
        f"{py_passed}/{py_passed}",
        f"{py_interop}/{py_interop}",
        f"{miri_passed}/{miri_passed}",
        f"{kani_passed}/{kani_passed}",
        f_total,
        f_pub,
        f_priv,
        f_kern,
        c_total,
        c_pub,
        c_priv,
        c_kern,
        "Isograph Host Block v2",
        f"{xorsat['benchmark_3_subgv_paired_HT']['rows'][-1]['E_Nk_cond']:.2e}".replace("e-0", r" \times 10^{-") + "}",
        f"{struct['rust_v08_50key_audit']['ephemeral']['vr1_matrix_check']['mean_density'] * 100:.2f}\\%",
        f"{struct['rust_v08_50key_audit']['static']['vr1_matrix_check']['mean_density'] * 100:.2f}\\%",
    ]
    _require_tokens(paper_text, "paper/isograph.md", paper_tokens, errors)
    _forbid_patterns(
        paper_text,
        "paper/isograph.md",
        [
            ("local Windows path", r"[A-Z]:\\"),
            ("sign-reversed DFR bound", r"<\s*2\^\{-(?:48\.35|128\.34|128\.14)\}|<\s*-(?:48\.35|128\.34|128\.14)"),
        ],
        errors,
    )

    # Check paper/supplement.md
    supp_tokens = [
        "https://github.com/braiddynamics/isograph",
        "taskset -c 0",
        "RMWalsh.lean",
        f"Public user-written theorems/lemmas: {f_pub}",
        f"Private user-written helper theorems/lemmas: {f_priv}",
        f"Total audited kernel declarations (including compiler-generated proofs): {f_kern}",
        f"Public user-written theorems/lemmas: {c_pub}",
        f"Private user-written helper theorems/lemmas: {c_priv}",
        f"Total audited kernel declarations (including compiler-generated proofs): {c_kern}",
    ]
    _require_tokens(supp_text, "paper/supplement.md", supp_tokens, errors)
    _forbid_patterns(
        supp_text,
        "paper/supplement.md",
        [("local Windows path", r"[A-Z]:\\")],
        errors,
    )

    # Check README.md
    readme_tokens = [
        "## Highlights",
        f"{eph['wires']['pk_kib']:.2f}",
        f"{eph['wires']['ct_kib']:.2f}",
        f"{sta['wires']['pk_kib']:.2f}",
        f"{sta['wires']['ct_kib']:.2f}",
        f"{s256['wires']['pk_kib']:,.2f}",
        f"{s256['wires']['ct_kib']:.2f}",
        f"{bench_eph['kem::decaps cached']['median_ms']:.2f} ms",
        f"{bench_sta['kem::decaps cached']['median_ms']:.2f} ms",
        f"{bench_256['kem::decaps cached']['median_ms']:.2f} ms",
        max_t,
        fuzz_execs,
        f"{rust_passed}/{rust_passed}",
        f"{py_passed}/{py_passed}",
        f"{miri_passed}/{miri_passed}",
        f"{kani_passed}/{kani_passed}",
        f_total,
        c_total,
    ]
    _require_tokens(readme_text, "README.md", readme_tokens, errors)

    return errors


def main() -> None:
    errors = verify_manifest()
    errors.extend(verify_documents())
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        raise SystemExit(1)
    print(
        "OK: experiments/results/manifest.json, paper/isograph.md, "
        "paper/supplement.md, and README.md are synchronized with v0.8 results."
    )


if __name__ == "__main__":
    main()
