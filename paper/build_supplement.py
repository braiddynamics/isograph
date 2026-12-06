"""Generate the computational supplement from the original Lean project."""

from pathlib import Path

PAPER = Path(__file__).resolve().parent
FORMAL = PAPER.parent / "formal"

FRONTMATTER = r'''---
title: 'Computational Supplement to "Isograph: Binary Public-Key Encryption from High-Girth Planted Covers over GF(2)": Complete Lean 4 + Mathlib Formalization'
author: 'R. Fisher \orcidlink{0009-0006-2441-3282}^[Braid Dynamics Applied Research Group]'
date: December 6, 2026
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
  - '\DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\footnotesize}'
  - '\AddToHook{begindocument/end}{\renewcommand{\formalrunningtitle}{Isograph Computational Supplement}}'
---

'''

TESTBED = r'''## Testbed and Reproduction Commands

The local desktop workstation has an AMD Ryzen 5 5500 with 12 logical
processors and runs Microsoft Windows 26H2 (build 26300.9974).
The installed compiler reports `rustc 1.100.1 (20ddd0171 2026-11-25)`.
The reported Timecop audit used Linux (`x86_64-unknown-linux-gnu`),
`rustc 1.100.1`, and Valgrind 3.22.0.

Run the v0.6 tests, benchmarks, and timing checks from the project root.

```sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
cargo run --release --manifest-path rust/Cargo.toml --features hazmat --example bench
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset ephemeral --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static256 --samples 500
```

The known-answer test checks all three presets. Run the 48-check Timecop
audit from the project root on Linux.

```sh
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind
```

The default CLI feature supports `keygen`, `encaps`, `decaps`, `inspect`,
and `bench`. Install the CLI from the checkout and run a Static256 exchange.

```sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
```

Run the Lean verification from the directory containing `lakefile.toml`.
The cache command fetches prebuilt Mathlib artifacts. The last command
reproduces the audit in Section S7.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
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


def main() -> None:
    sections = [
        (
            "Verification Environment & Build Configuration",
            "Use the Lean version in `lean-toolchain` and the Mathlib revision "
            f"in `lakefile.toml`.\n\n{TESTBED}",
            [("lean-toolchain", "text"), ("lakefile.toml", "toml"), ("Formal.lean", "lean")],
        ),
        (
            "Host Incidence-Matrix Kernels",
            "This module formalizes Theorem 2 of the main paper.",
            [("Formal/GraphKernel.lean", "lean")],
        ),
        (
            "Projection Cancellation and Bernoulli Piling-Up",
            "This module formalizes Lemma 1 and Proposition 1 of the main paper.",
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
            "This module formalizes the results in Proposition 2 and Section 6.2 of the main paper.",
            [("Formal/FieldCT.lean", "lean")],
        ),
        (
            "Programmatic Axiom Audit",
            "The audit script and its recorded output list the axioms used by the checked declarations.",
            [("CheckAxioms.lean", "lean"), ("AxiomReport.txt", "text")],
        ),
    ]
    with (PAPER / "supplement.md").open("wb") as output:
        output.write(FRONTMATTER.encode("utf-8"))
        for number, (title, introduction, files) in enumerate(sections, start=1):
            output.write(f"# S{number}. {title}\n\n{introduction}\n\n".encode("utf-8"))
            for filename, language in files:
                output.write(listing(filename, language))


if __name__ == "__main__":
    main()
