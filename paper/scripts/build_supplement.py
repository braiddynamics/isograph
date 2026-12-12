"""Generate the computational supplement from the unified v0.8 Lean + hax project."""

from pathlib import Path
import re

PAPER = Path(__file__).resolve().parents[1]
FORMAL = PAPER.parent / "formal"

FRONTMATTER = r'''---
title: 'Computational Supplement to "Isograph: Binary Public-Key Encryption from High-Girth Planted Covers over GF(2)": Complete Lean 4 + Mathlib & hax Formalization'
author: 'R. Fisher \orcidlink{0009-0006-2441-3282}^[Braid Dynamics Applied Research Group]'
date: December 8, 2026
numbersections: false
header-includes:
  - |
    \usepackage{titlesec}
    \newcommand{\isographheading}{\raggedright\hyphenpenalty=10000\relax}
    \titleformat{\section}{\large\bfseries\isographheading}{}{0em}{}
    \titleformat{\subsection}{\normalsize\bfseries\isographheading}{}{0em}{}
    \titleformat{\subsubsection}{\normalsize\bfseries\itshape\isographheading}{}{0em}{}
    \titlespacing*{\section}{0pt}{1.6em plus 0.4em minus 0.2em}{0.65em}
    \titlespacing*{\subsection}{0pt}{1.25em plus 0.3em minus 0.2em}{0.45em}
    \titlespacing*{\subsubsection}{0pt}{1.0em plus 0.2em minus 0.15em}{0.35em}
  - '\usepackage{fvextra}'
  - '\setmonofont{DejaVuSansMono.ttf}[Path=fonts/]'
  - '\usepackage{newunicodechar}'
  - '\newunicodechar{⦃}{\ensuremath{\{\!\{}}'
  - '\newunicodechar{⦄}{\ensuremath{\}\!\}}}'
  - '\DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\footnotesize}'
  - '\frenchspacing'
  - '\AddToHook{begindocument/end}{\renewcommand{\formalrunningtitle}{Isograph Computational Supplement}}'
---

'''

TESTBED = r'''## Testbed and Reproduction Commands

All source code, experiments, known-answer vectors, and formal proofs are
publicly available at <https://github.com/braiddynamics/isograph>.

The local desktop workstation has an AMD Ryzen 5 5500 with 12 logical
processors and runs Microsoft Windows 11 (AMD64).
The installed compiler reports `rustc 1.100.1 (20ddd0171 2026-11-25)`.
The reported Timecop, DudeCT, Kani, Miri, and libFuzzer audits used Linux
(WSL2 `Linux 5.15.167.4-microsoft-standard-WSL2 x86_64`), `rustc 1.100.1`,
Valgrind 3.22.0, `kani-verifier 0.68.0`, `cargo-fuzz 0.13.2`,
and `cargo-audit v0.23.0`.

Run the v0.8 Rust tests, benchmarks, Python reference suite, and single-core
pinned (`taskset -c 0`) DudeCT timing checks from the project root.

```sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
cargo run --release --manifest-path rust/Cargo.toml --features hazmat --example bench
python -m pytest -v python/tests
python -m pytest -v -m interop python/tests
cargo build --release --manifest-path rust/Cargo.toml --features hazmat --example ct_dudect
taskset -c 0 rust/target/release/examples/ct_dudect --preset ephemeral --samples 4000
taskset -c 0 rust/target/release/examples/ct_dudect --preset static --samples 4000
taskset -c 0 rust/target/release/examples/ct_dudect --preset static256 --samples 2000
```

Run the v0.8 assurance suite (supply-chain audit, Miri UB checks, Kani CBMC
17-harness MIR proofs, 5-target libFuzzer, and 48-check Valgrind Timecop audit)
from the project root.

```sh
cargo audit -f rust/Cargo.lock
cargo +nightly miri test --manifest-path rust/Cargo.toml --lib -- \
  --skip constant_time_decoder_covers_the_radius_at_random \
  --skip noisy_words_at_projected_ber_decode \
  --skip full_size_sparse_system --skip expand_r1_variable_parity \
  --skip static256_isog_v2 --skip hardened_public_key_wire \
  --skip hardened_planted_graph --skip static_planted_graph \
  --skip small_planted_graph --skip cubic_sampler \
  --skip oblivious_projection --skip seeded_key_bytes \
  --skip hardened_key_round_trips --skip static256_pke \
  --skip fixed_weight_sampler --skip fo_kem_round_trips \
  --skip inject_matched_triangles --skip encode_and_generator_match_python \
  --skip static_rs48_matches_python --skip static256_dual_rs60_codec \
  --skip isgs_and_isgk_round_trip --skip decode_hits_the_error_and_erasure_boundary
cargo kani --manifest-path rust/Cargo.toml --features hazmat
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind --self-test
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind
```

The default CLI feature supports `keygen`, `encaps`, `decaps`, `inspect`,
and `bench`. Install the v0.8 CLI from the checkout and run a Static256 exchange.

```sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
```

Run the unified Lean 4.36.0 + Mathlib + `hax` verification from `formal/`.
The cache command fetches prebuilt Mathlib artifacts. The final two commands
reproduce both programmatic axiom audits in Section S11.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env lean CheckIsographCoreAxioms.lean
```'''


def listing(filename: str, language: str) -> bytes:
    source = (FORMAL / filename).read_bytes()
    # Keep the source bytes intact and put the closing fence on its own line.
    separator = b"" if source.endswith(b"\n") else b"\n"
    return (
        f"## `{filename}`\n\n````{language}\n".encode("utf-8")
        + source
        + separator
        + b"````\n\n"
    )


def extraction_manifest() -> str:
    """Build a concise file manifest and extracted-function summary for IsographCore."""
    extraction_files = [
        "IsographCore/Extraction.lean",
        "IsographCore/Extraction/Types.lean",
        "IsographCore/Extraction/TypesExternal.lean",
        "IsographCore/Extraction/Funs.lean",
        "IsographCore/Extraction/FunsExternal.lean",
        "IsographCore/Assumptions/TypesExternal.lean",
        "IsographCore/Assumptions/FunsExternal.lean",
    ]
    rows = []
    for rel in extraction_files:
        path = FORMAL / rel
        if path.exists():
            n_lines = sum(1 for _ in path.open("rb"))
            rows.append(f"| `{rel}` | {n_lines} |")

    funs_text = (FORMAL / "IsographCore/Extraction/Funs.lean").read_text(encoding="utf-8")
    all_defs = re.findall(r"^(?:def|noncomputable def)\s+([A-Za-z0-9_\.]+)", funs_text, re.M)
    top_defs = [
        d for d in all_defs
        if not any(tag in d for tag in ("_loop", ".body"))
    ]

    lines = [
        "Cryspen `hax` mechanically extracts 22 pure Rust functions (plus 3 constants",
        "and supporting loop definitions) from `rust/src/` into `IsographCore/Extraction/`.",
        "Across those 22 functions, `IsographCore/Verification/` proves 20 full functional",
        "equivalences (including `fwht32_equiv`), 1 partial loop specification (`rm_decode`),",
        "and 1 panic-freedom proof (`rm_masks`/`RM_MASKS`), totaling 94 human-written",
        "verification theorems/lemmas (44 public, 50 private; 768 audited kernel declarations",
        "across 17 modules). To keep the supplement PDF compact while preserving full",
        "machine-checked proof listings, the table below records the extraction manifest",
        "and line counts, followed by the extracted top-level symbol summary and the",
        "complete listings of all 10 `IsographCore/Verification/*.lean` proof modules.",
        "",
        "| Extracted / Assumption File | Lines |",
        "| :--- | ---: |",
        *rows,
        "",
        "**Extracted top-level Rust symbols (`IsographCore/Extraction/Funs.lean`):** "
        + ", ".join(f"`{d}`" for d in top_defs)
        + ".",
    ]
    return "\n".join(lines)


def main() -> None:
    sections = [
        (
            "Verification Environment & Build Configuration",
            "Use the Lean version in `lean-toolchain` and the Mathlib revision "
            f"in `lakefile.toml`.\n\n{TESTBED}",
            [
                ("lean-toolchain", "text"),
                ("lakefile.toml", "toml"),
                ("Formal.lean", "lean"),
                ("IsographCore.lean", "lean"),
            ],
        ),
        (
            "Host Incidence-Matrix Kernels",
            "This module formalizes Theorem 2 of the main paper.",
            [("Formal/GraphKernel.lean", "lean")],
        ),
        (
            "Projection Cancellation, Piling-Up, Spreadness, and Tilted DFR",
            "This module formalizes Lemma 1, Proposition 1, Lemma 2 (fixed-weight and Bernoulli spreadness), "
            "the even-weight $V R_1$ kernel theorem, and the tilted fixed-weight DFR bound of Corollary 1.",
            [("Formal/Projection.lean", "lean")],
        ),
        (
            "Single-Projection Quadratic Scaling Wall",
            "This module formalizes Theorem 1 of the main paper.",
            [("Formal/ScalingWall.lean", "lean")],
        ),
        (
            "Combinadic Ranking Bijection and Elias-Fano Injectivity",
            "This module formalizes Proposition 3 of the main paper.",
            [("Formal/WireCodec.lean", "lean")],
        ),
        (
            r"$\mathbb{F}_{64}$ Algebra and Constant-Time Primitives",
            "This module formalizes Proposition 2 and Section 6.2 of the main paper.",
            [("Formal/FieldCT.lean", "lean")],
        ),
        (
            r"$\mathrm{RM}(1,5)$ Distance and Fast Walsh-Hadamard Decoding",
            "This module formalizes the weight enumerator, disjoint radius-7 balls, and Fast Walsh-Hadamard "
            "decoding properties of the inner $\\mathrm{RM}(1,5)$ code used in Section 3.4 and Corollary 1.",
            [("Formal/RMCodec.lean", "lean")],
        ),
        (
            "Concrete Berlekamp-Massey, Chien, and Forney Reed-Solomon Decoding",
            "This module formalizes the concrete $\\mathbb{F}_{64}$ Reed-Solomon error-erasure decoder "
            "(Berlekamp-Massey, Chien search, Forney evaluation, systematic padding) and outer trinomial-tail "
            "monotonicity used in Section 3.4 and Corollary 1.",
            [("Formal/RSDecoder.lean", "lean")],
        ),
        (
            "Constant-Time Fixed-Weight Sampling",
            "This module formalizes the 192-bit multiply-shift range reduction, branchless 6-step barrel-shift "
            "`ctBitU64`, backward Floyd $w$-subset uniformity, and end-to-end total variation bound "
            "`floyd_mulShift192_tv_le` used in Section 3.3 and Corollary 1.",
            [("Formal/FixedWeight.lean", "lean")],
        ),
        (
            "`hax` Rust-to-Lean Extraction and Verification Suite (`IsographCore`)",
            extraction_manifest(),
            [
                ("IsographCore/Extraction.lean", "lean"),
                ("IsographCore/Verification/ProofObligations.lean", "lean"),
                ("IsographCore/Verification/Scalars.lean", "lean"),
                ("IsographCore/Verification/Sampling.lean", "lean"),
                ("IsographCore/Verification/Wire.lean", "lean"),
                ("IsographCore/Verification/SliceEquality.lean", "lean"),
                ("IsographCore/Verification/RMInput.lean", "lean"),
                ("IsographCore/Verification/RMMasks.lean", "lean"),
                ("IsographCore/Verification/RMRange.lean", "lean"),
                ("IsographCore/Verification/RMWalsh.lean", "lean"),
                ("IsographCore/Verification/ArrayRepeat.lean", "lean"),
            ],
        ),
        (
            "Programmatic Axiom Audits (`Formal` & `IsographCore`)",
            "Both audit scripts and their verbatim offline outputs verify zero `sorry`, zero `native_decide`, "
            "and dependencies restricted strictly to `[propext, Classical.choice, Quot.sound]` across all "
            "235 human-written `Formal` theorems/lemmas (111 public, 124 private; 826 audited kernel "
            "declarations across 8 modules) and all 94 human-written `IsographCore` verification "
            "theorems/lemmas (44 public, 50 private; 768 audited kernel declarations across 17 modules).",
            [
                ("CheckAxioms.lean", "lean"),
                ("AxiomReport.txt", "text"),
                ("CheckIsographCoreAxioms.lean", "lean"),
                ("IsographCoreAxiomReport.txt", "text"),
            ],
        ),
    ]
    with (PAPER / "supplement.md").open("wb") as output:
        output.write(FRONTMATTER.encode("utf-8"))
        output.write(b"\\clearpage\n\n")
        for number, (title, introduction, files) in enumerate(sections, start=1):
            output.write(f"# S{number}. {title}\n\n{introduction}\n\n".encode("utf-8"))
            for filename, language in files:
                output.write(listing(filename, language))


if __name__ == "__main__":
    main()
