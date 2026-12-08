"""Lean 4 + Aeneas/hax formal verification axiom, source cross-check, & per-function coverage audit.

Reads the verbatim axiom reports ``formal/AxiomReport.txt`` and
``formal/IsographCoreAxiomReport.txt``, cross-checks their public/private
user-written theorem counts against direct source parsing of
``formal/Formal/*.lean`` and ``formal/IsographCore/Verification/*.lean``,
verifies every on-disk verification module is imported by the axiom checkers,
and produces a strict per-function verification matrix for every extracted
Rust function in ``formal/IsographCore/Extraction/Funs.lean``.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

from experiments.common import REPO_ROOT, RESULTS_DIR, write_result

FORMAL_DIR = REPO_ROOT / "formal"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
PUBLIC_COUNT_RE = re.compile(r"^Public user-written theorems/lemmas:\s*(\d+)\s*$")
PRIVATE_COUNT_RE = re.compile(r"^Private user-written helper theorems/lemmas:\s*(\d+)\s*$")
TOTAL_DECL_RE = re.compile(
    r"^Total audited kernel declarations \(including compiler-generated proofs\):\s*(\d+)\s+across\s+(\d+)\s+modules\.\s*$"
)
IMPORT_RE = re.compile(r"^\s*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.MULTILINE)
SOURCE_THM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)",
    re.MULTILINE,
)
FUNS_ENTRY_RE = re.compile(
    r"/-- \[([^\]]+)\]([^\n]*)\n\s*Source: '([^']+)', lines ([^\s-]+)-([^\s]+).*?def\s+([A-Za-z0-9_.]+)",
    re.DOTALL,
)

# Constants extracted as Lean defs in Funs.lean (not Rust functions).
EXTRACTED_CONSTANTS = {
    "isograph::codec::RM_BITS",
    "isograph::codec::RM_MASKS",
    "isograph::wire::MAX_COLUMNS",
}

# Strict per-function classification for every extracted Rust function in
# formal/IsographCore/Extraction/Funs.lean.
# Categories:
#   - full_functional_equivalence: bit-exact equality to the mathematical specification
#   - partial_loop_spec: partial loop/subroutine specification proved; remaining loop not yet proved
#   - panic_freedom_only: proved panic-free ({{ _ => True }}); functional value checked via Kani/tests
FUNCTION_VERIFICATION_SPECS: dict[str, dict[str, Any]] = {
    "isograph::codec::rm_masks": {
        "classification": "panic_freedom_only",
        "verification_module": "IsographCore.Verification.RMMasks",
        "theorems": ["IsographVerification.rm_masks_safe", "IsographVerification.rm_masks_loop_safe"],
        "notes": (
            "Proved panic-free (RM_MASKS ⦃ _ => True ⦄); functional value verified via Kani, "
            "unit tests, and Formal.RMCodec.rmMask_rust_bit."
        ),
    },
    "isograph::codec::fwht32": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.RMWalsh",
        "theorems": ["IsographVerification.fwht32_equiv", "IsographVerification.fwht32_bipolar_equiv"],
        "notes": (
            "End-to-end functional equivalence across all three nested loops "
            "(offset, block, round) against Isograph.fwht32 on bounded/bipolar RMScoreArray inputs."
        ),
    },
    "isograph::codec::ct_mask_u8": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": ["IsographVerification.ct_mask_u8_equiv"],
        "notes": "Bit-exact equivalence to Isograph.ctMaskU8.",
    },
    "isograph::codec::gf_mul_ct": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": ["IsographVerification.gf_mul_ct_equiv", "IsographVerification.gf_mul_ct_range"],
        "notes": "Bit-exact equivalence to Isograph.gfMulCt (and GF(64) multiplication via Formal.FieldCT).",
    },
    "isograph::codec::gf_inv_ct": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": [
            "IsographVerification.gf_inv_ct_equiv",
            "IsographVerification.gf_inv_ct_inverse",
            "IsographVerification.gf_inv_ct_zero",
            "IsographVerification.gf_inv_ct_range",
        ],
        "notes": "Bit-exact equivalence to Isograph.gfInvCt with multiplicative inverse proof on GF(64).",
    },
    "isograph::codec::ct_is_zero_u8": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": ["IsographVerification.ct_is_zero_u8_equiv"],
        "notes": "Bit-exact equivalence to Isograph.ctIsZeroU8.",
    },
    "isograph::codec::select_u8": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": ["IsographVerification.select_u8_equiv"],
        "notes": "Bit-exact equivalence to Isograph.selectU8.",
    },
    "isograph::codec::ct_lt_bit": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": [
            "IsographVerification.ct_lt_bit_bits",
            "IsographVerification.ct_lt_bit_bounded",
            "IsographVerification.ct_lt_bit_berlekamp",
        ],
        "notes": "Bit-exact equivalence for unsigned comparison on the lower half of usize and Berlekamp guard.",
    },
    "isograph::codec::select_usize": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": ["IsographVerification.select_usize_equiv"],
        "notes": "Bit-exact masked selection over usize.",
    },
    "isograph::codec::rm_decode": {
        "classification": "partial_loop_spec",
        "verification_module": "IsographCore.Verification.RMInput",
        "theorems": [
            "IsographVerification.rm_decode_input_pass",
            "IsographVerification.rm_decode_input_scores",
        ],
        "notes": (
            "Input scoring loop rm_decode_loop0 verified bit-exact and fwht32 verified end-to-end "
            "in RMWalsh; post-FWHT argmax/tie-break scan rm_decode_loop1 is not yet proved in Lean."
        ),
    },
    "isograph::kem::ct_equal_ct": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.SliceEquality",
        "theorems": ["IsographVerification.ct_equal_ct_equiv"],
        "notes": "Bit-exact equivalence to byte-slice equality (returns 0xFF if equal, 0x00 otherwise).",
    },
    "isograph::pke::ct_eq_u32_mask": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": [
            "IsographVerification.ct_eq_u32_mask_bits",
            "IsographVerification.ct_eq_u32_mask_equiv",
        ],
        "notes": "Bit-exact 64-bit equality mask for u32 inputs.",
    },
    "isograph::pke::ct_eq_u32_mask_u32": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": [
            "IsographVerification.ct_eq_u32_mask_u32_bits",
            "IsographVerification.ct_eq_u32_mask_u32_equiv",
        ],
        "notes": "Bit-exact 32-bit equality mask for u32 inputs.",
    },
    "isograph::pke::select_u32": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Scalars",
        "theorems": ["IsographVerification.select_u32_equiv"],
        "notes": "Bit-exact masked selection over u32.",
    },
    "isograph::pke::mul_shift_192": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Sampling",
        "theorems": [
            "IsographVerification.mul_shift_192_equiv",
            "IsographVerification.mul_shift_192_lt",
        ],
        "notes": "Bit-exact equivalence to Isograph.mulShift192 and strict upper bound proof.",
    },
    "isograph::pke::ct_bit_u64": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Sampling",
        "theorems": [
            "IsographVerification.ct_bit_u64_equiv",
            "IsographVerification.ct_bit_u64_spec",
        ],
        "notes": "Bit-exact equivalence to Isograph.ctBitU64 (constant-time barrel shifter).",
    },
    "isograph::wire::binom3": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Wire",
        "theorems": ["IsographVerification.binom3_equiv"],
        "notes": "Exact equivalence to Nat.choose x 3 for x <= 2_000_000.",
    },
    "isograph::wire::binom2": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Wire",
        "theorems": ["IsographVerification.binom2_equiv"],
        "notes": "Exact equivalence to Nat.choose x 2 for x <= 2_000_000.",
    },
    "isograph::wire::lex_rank": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Wire",
        "theorems": [
            "IsographVerification.lex_rank_equiv",
            "IsographVerification.lex_rank_unrank",
            "IsographVerification.lex_unrank_rank",
        ],
        "notes": "Exact equivalence to Isograph.lexRank and round-trip bijection with lex_unrank.",
    },
    "isograph::wire::search_binomial": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Wire",
        "theorems": ["IsographVerification.search_binomial_equiv"],
        "notes": "Exact equivalence to chooseSearch (binom3 / binom2 dispatch).",
    },
    "isograph::wire::largest_at_most": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Wire",
        "theorems": ["IsographVerification.largest_at_most_spec"],
        "notes": "Exact equivalence to Isograph.largestAtMost binary search specification.",
    },
    "isograph::wire::lex_unrank": {
        "classification": "full_functional_equivalence",
        "verification_module": "IsographCore.Verification.Wire",
        "theorems": [
            "IsographVerification.lex_unrank_equiv",
            "IsographVerification.lex_rank_unrank",
            "IsographVerification.lex_unrank_rank",
        ],
        "notes": "Exact equivalence to Isograph.lexUnrank and round-trip bijection with lex_rank.",
    },
}


def discover_modules(base_dir: Path, prefix: str) -> list[str]:
    """Discover all ``.lean`` modules under ``base_dir`` and return Lean module names."""
    modules: list[str] = []
    for path in sorted(base_dir.rglob("*.lean")):
        rel = path.relative_to(base_dir).with_suffix("")
        mod = ".".join((prefix, *rel.parts))
        modules.append(mod)
    return modules


def parse_imports(lean_file: Path) -> set[str]:
    text = lean_file.read_text(encoding="utf-8")
    return set(IMPORT_RE.findall(text))


def count_source_theorems(base_dir: Path) -> dict[str, Any]:
    """Count public and private human-authored theorem/lemma declarations in ``.lean`` files."""
    public_names: list[str] = []
    private_names: list[str] = []
    by_file: dict[str, dict[str, int]] = {}
    for path in sorted(base_dir.glob("*.lean")):
        pub = 0
        priv = 0
        for m in SOURCE_THM_RE.finditer(path.read_text(encoding="utf-8")):
            vis, _kind, name = m.group(1), m.group(2), m.group(3)
            if vis == "private":
                priv += 1
                private_names.append(f"{path.stem}.{name}")
            else:
                pub += 1
                public_names.append(f"{path.stem}.{name}")
        if pub or priv:
            by_file[path.name] = {"public": pub, "private": priv, "total": pub + priv}
    return {
        "public": len(public_names),
        "private": len(private_names),
        "total": len(public_names) + len(private_names),
        "by_file": by_file,
    }


def parse_axiom_report_text(text: str, source_label: str) -> dict[str, Any]:
    """Parse output of CheckAxioms.lean / CheckIsographCoreAxioms.lean."""
    printed_decls: list[str] = []
    axioms_seen: set[str] = set()
    public_count: int | None = None
    private_count: int | None = None
    total_kernel_decls: int | None = None
    module_count: int | None = None

    for raw_line in text.splitlines():
        line = raw_line.strip()
        m = AXIOM_LINE_RE.match(line)
        if m:
            decl, ax_raw = m.group(1), m.group(2)
            printed_decls.append(decl)
            for ax in (a.strip() for a in ax_raw.split(",") if a.strip()):
                axioms_seen.add(ax)
            continue
        m_no = NO_AXIOM_LINE_RE.match(line)
        if m_no:
            printed_decls.append(m_no.group(1))
            continue
        m_pub = PUBLIC_COUNT_RE.match(line)
        if m_pub:
            public_count = int(m_pub.group(1))
            continue
        m_priv = PRIVATE_COUNT_RE.match(line)
        if m_priv:
            private_count = int(m_priv.group(1))
            continue
        m_tot = TOTAL_DECL_RE.match(line)
        if m_tot:
            total_kernel_decls = int(m_tot.group(1))
            module_count = int(m_tot.group(2))
            continue

    unexpected = sorted(axioms_seen - ALLOWED_AXIOMS)
    if unexpected:
        raise RuntimeError(f"{source_label} contains unexpected axioms: {unexpected}")
    if public_count is None or private_count is None or total_kernel_decls is None or module_count is None:
        raise RuntimeError(f"{source_label} is missing expected summary count lines")

    return {
        "report": source_label,
        "public_user_theorems": public_count,
        "private_user_theorems": private_count,
        "total_user_theorems": public_count + private_count,
        "total_audited_kernel_declarations": total_kernel_decls,
        "module_count": module_count,
        "printed_declarations_count": len(printed_decls),
        "printed_declarations": printed_decls,
        "axioms_used": sorted(axioms_seen),
        "standard_axioms_only": not unexpected,
    }


def run_axiom_checker_live(checker_file: str) -> dict[str, Any]:
    proc = subprocess.run(
        ["lake", "--offline", "env", "lean", checker_file],
        cwd=FORMAL_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(proc.returncode)
    return parse_axiom_report_text(proc.stdout, checker_file)


def extract_rust_functions(funs_lean: Path) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    """Parse formal/IsographCore/Extraction/Funs.lean for all extracted Rust functions & constants."""
    text = funs_lean.read_text(encoding="utf-8")
    functions: list[dict[str, str]] = []
    constants: list[dict[str, str]] = []
    for m in FUNS_ENTRY_RE.finditer(text):
        rust_path, suffix, src_file, lstart, lend, lean_def = m.groups()
        if "loop" in suffix:
            continue
        item = {
            "rust_path": rust_path,
            "source_file": src_file,
            "source_lines": f"{lstart}-{lend}",
            "lean_def": f"isograph.{lean_def}",
        }
        if rust_path in EXTRACTED_CONSTANTS:
            constants.append(item)
        else:
            functions.append(item)
    return functions, constants


def build_function_matrix(
    funs_lean: Path,
    audited_core_decls: set[str],
) -> dict[str, Any]:
    functions, constants = extract_rust_functions(funs_lean)
    discovered_paths = [f["rust_path"] for f in functions]
    missing_specs = [p for p in discovered_paths if p not in FUNCTION_VERIFICATION_SPECS]
    extra_specs = [p for p in FUNCTION_VERIFICATION_SPECS if p not in discovered_paths]
    if missing_specs or extra_specs:
        raise RuntimeError(
            f"Per-function classification mismatch: missing={missing_specs}, extra={extra_specs}"
        )

    matrix: list[dict[str, Any]] = []
    counts = {
        "full_functional_equivalence": 0,
        "partial_loop_spec": 0,
        "panic_freedom_only": 0,
    }
    missing_theorems: list[str] = []
    for fn in functions:
        spec = FUNCTION_VERIFICATION_SPECS[fn["rust_path"]]
        cls = spec["classification"]
        counts[cls] += 1
        for thm in spec["theorems"]:
            if thm not in audited_core_decls:
                missing_theorems.append(f"{fn['rust_path']}: {thm}")
        matrix.append(
            {
                **fn,
                "classification": cls,
                "verification_module": spec["verification_module"],
                "theorems": spec["theorems"],
                "notes": spec["notes"],
            }
        )

    if missing_theorems:
        raise RuntimeError(
            f"Cited theorems missing from IsographCoreAxiomReport.txt: {missing_theorems}"
        )

    return {
        "extracted_function_count": len(functions),
        "extracted_constant_count": len(constants),
        "extracted_constants": constants,
        "classification_counts": counts,
        "functions": matrix,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Lean/Aeneas module coverage, axioms, and per-function matrix")
    parser.add_argument(
        "--check-imports-only",
        action="store_true",
        help="Only verify on-disk module coverage in CheckAxioms/CheckIsographCoreAxioms",
    )
    parser.add_argument(
        "--run-lake",
        action="store_true",
        help="Invoke `lake --offline env lean` live instead of parsing AxiomReport.txt / IsographCoreAxiomReport.txt",
    )
    parser.add_argument("--out", type=str, default=str(RESULTS_DIR / "formal_audit.json"))
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    formal_modules = discover_modules(FORMAL_DIR / "Formal", "Formal")
    core_verif_modules = [
        m for m in discover_modules(FORMAL_DIR / "IsographCore" / "Verification", "IsographCore.Verification")
        if not m.endswith(".ProofObligations")
    ]

    formal_imports = parse_imports(FORMAL_DIR / "CheckAxioms.lean")
    core_imports = parse_imports(FORMAL_DIR / "CheckIsographCoreAxioms.lean")

    missing_formal = [m for m in formal_modules if m not in formal_imports]
    missing_core = [m for m in core_verif_modules if m not in core_imports]

    formal_source = count_source_theorems(FORMAL_DIR / "Formal")
    core_source = count_source_theorems(FORMAL_DIR / "IsographCore" / "Verification")

    data: dict[str, Any] = {
        "formal_modules_on_disk": formal_modules,
        "core_verification_modules_on_disk": core_verif_modules,
        "missing_from_check_axioms": missing_formal,
        "missing_from_check_isograph_core_axioms": missing_core,
        "coverage_complete": (not missing_formal and not missing_core),
        "source_theorem_counts": {
            "formal": formal_source,
            "isograph_core_verification": core_source,
        },
    }

    if not args.check_imports_only:
        if args.run_lake:
            formal_report = run_axiom_checker_live("CheckAxioms.lean")
            core_report = run_axiom_checker_live("CheckIsographCoreAxioms.lean")
        else:
            formal_report = parse_axiom_report_text(
                (FORMAL_DIR / "AxiomReport.txt").read_text(encoding="utf-8"),
                "formal/AxiomReport.txt",
            )
            core_report = parse_axiom_report_text(
                (FORMAL_DIR / "IsographCoreAxiomReport.txt").read_text(encoding="utf-8"),
                "formal/IsographCoreAxiomReport.txt",
            )

        formal_match = (
            formal_report["public_user_theorems"] == formal_source["public"]
            and formal_report["private_user_theorems"] == formal_source["private"]
        )
        core_match = (
            core_report["public_user_theorems"] == core_source["public"]
            and core_report["private_user_theorems"] == core_source["private"]
        )

        audited_core_decls = set(core_report["printed_declarations"])
        function_matrix = build_function_matrix(
            FORMAL_DIR / "IsographCore" / "Extraction" / "Funs.lean",
            audited_core_decls,
        )

        # Store compact report summaries (omit raw declaration lists to keep JSON clean).
        data["formal_axiom_audit"] = {
            k: v for k, v in formal_report.items() if k != "printed_declarations"
        }
        data["core_axiom_audit"] = {
            k: v for k, v in core_report.items() if k != "printed_declarations"
        }
        data["source_cross_check"] = {
            "formal_matches_source": formal_match,
            "core_matches_source": core_match,
            "all_match": formal_match and core_match,
        }
        data["per_function_verification_matrix"] = function_matrix

        if not (formal_match and core_match):
            print(
                f"ERROR: Source theorem count mismatch! "
                f"Formal report=({formal_report['public_user_theorems']},{formal_report['private_user_theorems']}) "
                f"vs src=({formal_source['public']},{formal_source['private']}); "
                f"Core report=({core_report['public_user_theorems']},{core_report['private_user_theorems']}) "
                f"vs src=({core_source['public']},{core_source['private']})",
                file=sys.stderr,
            )
            raise SystemExit(1)

    out_path = write_result(
        "formal_audit",
        data,
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    print(f"Formal audit written to {out_path}", flush=True)
    if missing_formal or missing_core:
        print(
            f"ERROR: Missing modules from axiom checkers: "
            f"Formal={missing_formal}, IsographCore={missing_core}",
            file=sys.stderr,
        )
        raise SystemExit(1)


if __name__ == "__main__":
    main()
