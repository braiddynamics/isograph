"""Lean 4 + hax formal verification axiom & module coverage audit -> experiments/results/formal_audit.json.

Auto-discovers every ``.lean`` module under ``formal/Formal/`` and
``formal/IsographCore/Verification/``, runs ``lake env lean CheckAxioms.lean``
and ``lake env lean CheckIsographCoreAxioms.lean``, separates user-authored
theorems/lemmas from compiler-generated auxiliary constants, and fails if any
on-disk verification module is missing from the axiom checker imports.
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
AUX_PATTERNS = (
    "._proof_",
    "._simp_",
    ".eq_",
    ".match_",
    ".mvcgen_spec",
    ".mk.",
)
AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]")
IMPORT_RE = re.compile(r"^\s*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.MULTILINE)


def discover_modules(base_dir: Path, prefix: str) -> list[str]:
    """Discover all ``.lean`` modules under ``base_dir`` and return Lean module names."""
    modules: list[str] = []
    for path in sorted(base_dir.rglob("*.lean")):
        rel = path.relative_to(base_dir).with_suffix("")
        mod = ".".join((prefix, *rel.parts))
        modules.append(mod)
    return modules


def is_auxiliary_constant(name: str) -> bool:
    return any(tok in name for tok in AUX_PATTERNS)


def parse_imports(lean_file: Path) -> set[str]:
    text = lean_file.read_text(encoding="utf-8")
    return set(IMPORT_RE.findall(text))


def run_axiom_checker(checker_file: str) -> dict[str, Any]:
    proc = subprocess.run(
        ["lake", "env", "lean", checker_file],
        cwd=FORMAL_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(proc.returncode)

    user_theorems: list[str] = []
    aux_constants: list[str] = []
    axioms_seen: set[str] = set()
    for line in proc.stdout.splitlines():
        m = AXIOM_LINE_RE.match(line.strip())
        if not m:
            continue
        decl, ax_raw = m.group(1), m.group(2)
        for ax in (a.strip() for a in ax_raw.split(",") if a.strip()):
            axioms_seen.add(ax)
        if is_auxiliary_constant(decl):
            aux_constants.append(decl)
        else:
            user_theorems.append(decl)

    return {
        "checker": checker_file,
        "total_printed": len(user_theorems) + len(aux_constants),
        "user_authored_count": len(user_theorems),
        "compiler_aux_count": len(aux_constants),
        "axioms_used": sorted(axioms_seen),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Lean/hax module coverage and axioms")
    parser.add_argument(
        "--check-imports-only",
        action="store_true",
        help="Only verify on-disk module coverage in CheckAxioms/CheckIsographCoreAxioms without invoking lake",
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

    data: dict[str, Any] = {
        "formal_modules_on_disk": formal_modules,
        "core_verification_modules_on_disk": core_verif_modules,
        "missing_from_check_axioms": missing_formal,
        "missing_from_check_isograph_core_axioms": missing_core,
        "coverage_complete": (not missing_formal and not missing_core),
    }

    if not args.check_imports_only:
        data["formal_axiom_run"] = run_axiom_checker("CheckAxioms.lean")
        data["core_axiom_run"] = run_axiom_checker("CheckIsographCoreAxioms.lean")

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
