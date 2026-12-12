# Isograph

**Isograph v0.8** is a post-quantum binary public-key encryption scheme and implicit-rejection FO-KEM built on sparse, high-girth planted graphs over `GF(2)` with Poisson C<sub>4</sub> and C<sub>6</sub> compensation, constant-weight ciphertext noise `e ← S`<sub>`m, w`</sub> (`Isograph Encrypt v2`), variable-parity sparse message injection (d<sub>1</sub> in `{15, 16}`), and concatenated erasure decoding, with **no lattices, no rings, and no algebraic code structure** in the public key.

## Highlights

* **1.77x to 3.17x smaller public keys and 26.75x to 55.70x smaller ciphertexts** than security- and codec-matched square two-overlap Dual-LPN baselines: Ephemeral uses `685.78 KiB` PK / `22.65 KiB` CT (DFR < 2<sup>-48.34</sup>; `1.77x` / `26.75x`), Static uses `894.31 KiB` PK / `28.82 KiB` CT (DFR < 2<sup>-128.33</sup>, meeting the standard static IND-CCA2 target; `2.18x` / `33.86x`), and Static256 uses `3.71 MiB` (`3,796.34 KiB`) PK / `108.09 KiB` CT (DFR < 2<sup>-128.13</sup>, Category 5 / Tier B; `3.17x` / `55.70x`).
* **Fixed-length Elias-Fano combinadic packing** compresses the public graph `H` by `41.0%` compared with flat row serialization. The frozen Rust and Python vectors cover `ISOG` v1 and v2 (d<sub>1</sub> = 16), both secret-key formats (`ISGS` and `ISGK` v1), and packed ciphertexts.
* **Fast parallel key generation and cached online operations:** `rayon` parallel host generation (`321.91 ms` Ephemeral, `431.76 ms` Static, `1.904 s` Static256), `1.69 / 2.24 / 13.82 ms` cached FO-KEM encapsulation with the optional `SenderCache`, `4.18 / 6.04 / 41.56 ms` cached FO-KEM decapsulation, and `2.64 / 3.62 / 27.43 ms` constant-time PKE decryption.
* **Classical and post-quantum concrete security:** `CryptographicEstimators` 2.1.1 (`bit=1` / `bit=0`) places `Stern` ciphertext ISD at `154.02 / 136.52`, `169.28 / 151.43`, and `313.62 / 293.86` bits, dual key recovery at `235.64 / 218.14`, `236.40 / 218.55`, and `405.73 / 385.97` bits, Mode A peeling at `195.58 / 183.80`, `195.83 / 184.02`, and `331.89 / 317.42` bits, and fixed-ciphertext sparse Gaussian elimination at `158.46`, `174.04`, and `320.66` bits. Tightened quadratic quantum Kikuchi (`0.5x` at level `ell* - 1`) clears `71.79 / 73.53 / 132.32` bits across all three presets (with a transparent open warning on hypothetical `0.25x` quartic Kikuchi).
* **9-layer assurance stack and unified Lean 4.36.0 + `hax` formalization:** `#![forbid(unsafe_code)]`, `42/42` Rust tests, `80/80` Python unit + `3/3` interop tests, `cargo-audit` (0 advisories across 36 deps), Miri (`18/18` tests, 0 UB), AWS Kani CBMC (`17/17` MIR harnesses), Valgrind Timecop (`--self-test` + `48/48` checks, 0 errors), single-core pinned (`taskset -c 0`) WSL DudeCT (`12/12` pass, `max |t| = 2.15 < 4.5`), and 5-target `cargo-fuzz` (`26,563,115` execs, 0 crashes). The unified [`formal/`](formal/) Lean 4.36.0 + Mathlib v4.36.0 workspace proves **235** human-written `Formal` theorems/lemmas (`111` public, `124` private; `826` audited kernel declarations across **8 modules**) plus **94** human-written `IsographCore` verification theorems (`44` public, `50` private; `768` audited kernel declarations across **17 modules**) over **22 extracted pure Rust functions** (`20` full functional equivalences, `1` partial loop spec, `1` panic-freedom proof), using standard axioms only.

---

## Scheme Comparison

### Category-1 Comparison

| Scheme | Public-Key Assumption | Lattices | Rings / Alg. Code | Public Key | Ciphertext | Notes |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph Ephemeral** | **Sparse `GF(2)` planted covers** | **No** | **No** | **685.78 KiB** | **22.65 KiB** | **DFR < 2<sup>-48.34</sup>** (`1.77x` / `26.75x`) |
| **Dual-LPN** *(Ephemeral-matched)* | Unstructured binary LPN | No | No | 1,211.11 KiB | 605.71 KiB | Security- & codec-matched (sq., 2-ov.) |
| **Isograph Static** | **Sparse `GF(2)` planted covers** | **No** | **No** | **894.31 KiB** | **28.82 KiB** | **DFR < 2<sup>-128.33</sup>** (`2.18x` / `33.86x`) |
| **Dual-LPN** *(Static-matched)* | Unstructured binary LPN | No | No | 1,951.54 KiB | 975.98 KiB | Security- & codec-matched (sq., 2-ov.) |

### Category-5 Comparison

| Design | Public Key | Ciphertext | Notes |
| :--- | ---: | ---: | :--- |
| ML-KEM-1024 | 1,568 B | 1,568 B | NIST FIPS 203 |
| HQC-5 | 7,237 B | 14,421 B | HQC v5.1 |
| FrodoKEM-1344 | 21,520 B | 21,696 B | ISO/IEC standard |
| Classic McEliece 8192128pc | 1,357,824 B | 240 B | Plaintext-confirmation variant |
| **Isograph Static256** | **3,887,449 B** | **110,683 B** | **DFR < 2<sup>-128.13</sup>** (`3.17x` / `55.70x`) |
| Dual-LPN *(Static256-matched)* | 12,329,755 B | 6,165,342 B | Security- & codec-matched (sq., 2-ov.) |

All sizes denote serialized wire public keys and ciphertexts. Reference specifications: [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html).

---

## How It Works

1. **Plant high-girth parity checks (`VH = 0`).** The public matrix `H` (`m x n`) is a `(3, 12)`-regular bipartite graph with lexicographically sorted rows. The secret key `V` (`L x m`) consists of disjoint even-weight checks: `L = 1,408` checks of weight `112` in Ephemeral, `L = 1,792` of weight `112` in Static, and `L = 3,840` of weight `196` in Static256 (`85.00%` planted rows across all three presets). Each check is derived from a connected, non-bipartite cubic host (`Isograph Host Block v2\0`) repaired to girth `8` with Poisson-matched 4-cycle (`21k/m`) and 6-cycle (`40k/m`) compensation so that every touched column appears twice and cancels modulo `2`.
2. **Factor message injection with variable-parity R<sub>1</sub> (`V R`<sub>`1`</sub> `P̃ = G`<sub>`ECC`</sub>).** A 32-byte `SHAKE-256` seed (`Isograph GF2 R1 v2\0`) expands to a variable-parity sparse matrix R<sub>1</sub> (`m x 2L`) with row weight d<sub>1</sub> in `{15, 16}` (eliminating the deterministic even-weight kernel vector **1**<sub>2L</sub> and raising `M = V R`<sub>`1`</sub> density to `27.37%` through `35.54%`), paired with a compact binary factor `P̃` (`2L` by payload width) mapping payload bits directly into the binary generator subspace of the error-correcting code.
3. **Encrypt with exact constant-weight noise and decode with erasures.** Encryption (`Isograph Encrypt v2\0`) masks the injected payload `μ` with a uniform binary vector `x` and exact constant-weight noise `e ← S`<sub>`m, w`</sub> via branchless backward Floyd/Sendrier sampling, eliminating offline noise-weight boosting (`FFP-NK`). Decryption projects the ciphertext with `V`, runs Fast Walsh-Hadamard decoding on each 32-bit `RM(1,5)` block (marking words farther than 7 bits from a codeword as erasures), and recovers the payload with outer Reed-Solomon decoding over `GF(64)`. Ephemeral uses `RS(44,22)`, Static uses `RS(56,22)`, and Static256 uses two `RS(60,22)` blocks for a 32-byte payload.

```math
C = Hx \oplus R_1 \tilde{P}\mu \oplus e \pmod 2 \qquad \Longrightarrow \qquad VC = G_{\mathrm{ECC}}\mu \oplus Ve \pmod 2
```

---

## Parameters and Wire Layout

| Parameter / Component | Ephemeral | Static | Static256 |
| :--- | ---: | ---: | ---: |
| Preset ID | 1 | 2 | 3 |
| Public graph `(n, m)` | `(46,382, 185,528)` | `(59,032, 236,128)` | `(221,366, 885,464)` |
| Secret checks `(L, k)` | `(1,408, 112)`, `85.00%` | `(1,792, 112)`, `85.00%` | `(3,840, 196)`, `85.00%` |
| Sparse expander R<sub>1</sub> (`t = 2L`, d<sub>1</sub>) | `(2,816, {15, 16})` | `(3,584, {15, 16})` | `(7,680, {15, 16})` |
| Payload codec and width | `RM(1,5)-RS(44,22)`, 16 B | `RM(1,5)-RS(56,22)`, 16 B | Dual `RM(1,5)-RS(60,22)`, 32 B |
| Fixed noise weight `w` / tilted DFR | `w = 302` / < 2<sup>-48.34</sup> | `w = 338` / < 2<sup>-128.33</sup> | `w = 682` / < 2<sup>-128.13</sup> |
| Wire public key / ciphertext | `702,236 B` / `23,191 B` | `915,770 B` / `29,516 B` | `3,887,449 B` / `110,683 B` |
| `ISGS` v1 / `ISGK` v1 secret key | `630,800 B` / `1,333,112 B` | `802,832 B` / `1,718,678 B` | `3,010,576 B` / `6,898,101 B` |
| Public-key breakdown | `641.73 KiB` graph + `44.00 KiB` factor + `48 B` | `838.26 KiB` graph + `56.00 KiB` factor + `48 B` | `3,556.29 KiB` graph + `240.00 KiB` factor + `48 B` |
| Optional sender cache `T = R`<sub>`1`</sub>`P̃` | `2,968,448 B` (`2.83 MiB`) | `3,778,048 B` (`3.60 MiB`) | `28,334,848 B` (`27.02 MiB`) |

Ephemeral and Static use `ISOG` v1 (`n <= 65,535`, 16-byte payload rows, header d<sub>1</sub> = 16). Static256 uses `ISOG` v2 (`n <= 2,000,000`, 32-byte payload rows, header d<sub>1</sub> = 16). Legacy d<sub>1</sub> = 6 keys are rejected with `WireError::BadHeader`. The `ISGS` v1 decoder guards against `m > 8,000,000` and validates in space bounded by the input slice. `ISGK` v1 recognizes preset IDs `1..=3`. A packed ciphertext occupies `ceil(m / 8)` bytes. See [wire layout](docs/SECURITY_ASSUMPTIONS.md#kem-and-wire-formats) for details.

---

## Performance

Release medians on seed 101 (`benchmarks.json`, release mode with `hazmat`, 10 keygen trials, `rayon` parallel key generation, constant-time online operations). Encapsulation and decapsulation ranges run from the cached median to the cold median.

| Operation | Ephemeral | Static | Static256 |
| :--- | ---: | ---: | ---: |
| Key generation (`10` trials) | `321.91 ms` | `431.76 ms` | `1.904 s` |
| Public-key encode / decode | `2.68 ms` / `21.71 ms` | `3.43 ms` / `28.22 ms` | `12.94 ms` / `114.79 ms` |
| Sender cache build | `37.86 ms` | `46.85 ms` | `203.06 ms` |
| Encapsulation (cached to cold) | `1.69 ms` to `38.18 ms` | `2.24 ms` to `49.28 ms` | `13.82 ms` to `201.37 ms` |
| Decapsulation (cached to cold) | `4.18 ms` to `40.34 ms` | `6.04 ms` to `53.03 ms` | `41.56 ms` to `233.57 ms` |
| Constant-time PKE decryption | `2.64 ms` | `3.62 ms` | `27.43 ms` |

---

## Cryptanalysis & Verification

| Attack Surface | Ephemeral (`bit=1` / `bit=0`) | Static (`bit=1` / `bit=0`) | Static256 (`bit=1` / `bit=0`) |
| :--- | ---: | ---: | ---: |
| Ciphertext ISD (`SDEstimator`, `Stern`) | `154.02` / `136.52` | `169.28` / `151.43` | `313.62` / `293.86` |
| Sparse-`H` ISD (`opt` / `Schur`) | `158.61` / `165.46` | `174.16` / `181.05` | `320.79` / `328.66` |
| Fixed-CT Gaussian Elimination (Sparse / Dense) | `158.46` / `168.42` | `174.04` / `184.32` | `320.66` / `332.68` |
| Key recovery (Dual ISD, `Stern`) | `235.64` / `218.14` | `236.40` / `218.55` | `405.73` / `385.97` |
| 2-Core peeling Mode A (multi-target) | `195.58` / `183.80` | `195.83` / `184.02` | `331.89` / `317.42` |
| 2-Core peeling Mode B (single-target) | `206.04` / `193.52` | `206.63` / `194.24` | `343.80` / `328.71` |
| Planted NC Kikuchi (level `12 / 12 / 19`, cl / `0.5x`) | `155.76` / `77.88` | `159.59` / `79.80` | `278.31` / `139.16` |
| Tightened NC Kikuchi (level `11 / 11 / 18`, cl / `0.5x`) | `143.59` / `71.79` | `147.07` / `73.53` | `264.65` / `132.32` |

Under hypothetical quartic (`0.25x`) quantum Kikuchi scaling, planted cover estimates would drop to `38.94 / 39.90 / 69.58` bits (`35.90 / 36.77 / 66.16` at level `ell* - 1`); whether guiding-state-free quartic Kikuchi applies to unsigned covers remains an explicit open problem.

See [security assumptions](docs/SECURITY_ASSUMPTIONS.md) for the v0.8 hardness assumptions, C<sub>4</sub> + C<sub>6</sub> compensation, Dual-LPN derivation, 50-key structural and global cycle audits, factorization analysis, sub-GV SAT ablation, and side-channel boundaries. See [historical research notes](docs/RESEARCH_NOTES.md) for archived pre-v0.8 design milestones.

---

## Formal Verification & Implementation Assurance

* **Unified Lean 4.36.0 + Mathlib v4.36.0 + `hax` workspace ([`formal/`](formal/)):**
  * `Formal` mathematical library: **8 modules**, **235 human-written theorems/lemmas** (`111` public, `124` private; `826` audited kernel declarations across `GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, `FieldCT`, `RMCodec`, `RSDecoder`, and `FixedWeight`).
  * `IsographCore` via Cryspen `hax`: **22 mechanically extracted pure Rust functions** (`20` full functional equivalences including `fwht32_equiv`, `1` partial loop specification for `rm_decode`, `1` panic-freedom proof for `rm_masks` / `RM_MASKS`), **94 human-written verification theorems/lemmas** (`44` public, `50` private; `768` audited kernel declarations across **17 modules** including `RMRange` and `RMWalsh`).
  * Both layers compile with **0 `sorry`**, **0 `native_decide`**, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **9-Layer Automated Assurance Stack (`experiments/results/assurance.json`):**
  * **Rust and Python tests + interop:** `42/42` Rust `--all-features` tests (`40` unit + `1` KAT + `1` doctest), `80/80` Python `pytest` unit tests, and `3/3` bit-exact cross-language interop tests.
  * **Memory safety and supply chain:** `#![forbid(unsafe_code)]` crate-wide and `cargo-audit` (`v0.23.0`, **0 advisories** across `36` dependencies).
  * **Miri:** `18/18` targeted codec/wire/XOF/GF(2)/PKE unit tests, **0 UB**.
  * **AWS Kani CBMC:** `kani-verifier 0.68.0`, **17/17 Rust MIR proof harnesses**.
  * **Valgrind Memcheck Timecop:** `--self-test` positive control + **48/48** online checks (**0 errors from 0 contexts** on compiled x86-64 Linux binaries).
  * **Single-core pinned DudeCT (`taskset -c 0` WSL):** **12/12** Welch `t`-tests pass with shared scratch buffers (`max |t| = 2.15 < 4.5`).
  * **5-target `cargo-fuzz` / libFuzzer (`rust/fuzz/`):** **26,563,115 total executions, 0 crashes** across `fuzz_isog`, `fuzz_isgs`, `fuzz_isgk`, seeded `fuzz_decrypt_decaps`, and seeded `fuzz_codec_decode`.

---

## Quick Start

### Rust Core & CLI

Build and install the v0.8 command-line tool from the project root with Rust 1.88 or later. Cargo enables the `cli` feature by default.

```sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
```

Use `--preset ephemeral` or `--preset static` for the 128-bit payload configurations. Enable `--features hazmat` for seeded APIs, the Cargo examples (benchmark, interop, DudeCT, and Valgrind Timecop), and the known-answer integration test.

Run the release Rust suite from the project root (`40` unit tests, `1` three-preset KAT integration test, and `1` doctest):

```sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
```

The [frozen KAT vectors](kat/isograph_kat_v1.json) cover all three v0.8 presets, both public-key versions, PKE/KEM ciphertexts, and shared secrets.

### Python Reference & Cross-Language Verification

Requires Python 3.11+ (`numpy`, `scipy`, `reedsolo`). The reference suite has `80` unit tests and `3` interop tests:

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
python -m pytest -v -m interop python/tests
```

### Assurance, Constant-Time & Formal Verification Commands

Run the v0.8 assurance suite and single-core pinned DudeCT / Timecop checks from the project root (see [Computational Supplement Section S1](paper/supplement.pdf) for full testbed details):

```sh
cargo audit -f rust/Cargo.lock
cargo +nightly miri test --manifest-path rust/Cargo.toml --lib
cargo kani --manifest-path rust/Cargo.toml --features hazmat

cargo build --release --manifest-path rust/Cargo.toml --features hazmat --example ct_dudect
taskset -c 0 rust/target/release/examples/ct_dudect --preset ephemeral --samples 4000
taskset -c 0 rust/target/release/examples/ct_dudect --preset static --samples 4000
taskset -c 0 rust/target/release/examples/ct_dudect --preset static256 --samples 2000

CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind --self-test
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind
```

Run both Lean 4.36.0 + `hax` verification audits from `formal/`:

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env lean CheckIsographCoreAxioms.lean
```

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`rust/`](rust/) | Native `#![forbid(unsafe_code)]` Rust core: `RM-RS` codec, bit-packed `GF(2)` solver, girth-`8` graph engine with C<sub>4</sub> + C<sub>6</sub> compensation, `ISOG`/`ISGS`/`ISGK` wire formats, constant-time fixed-weight sampling and FO-KEM, 17 Kani harnesses, 5-target `rust/fuzz/`, Valgrind/DudeCT harnesses, and benchmarks |
| [`formal/`](formal/) | Unified Lean 4.36.0 + Mathlib v4.36.0 + `hax` workspace: `Formal` (8 modules, 235 human-written theorems / 826 kernel decls) + `IsographCore` (22 extracted pure Rust functions, 94 human-written verification theorems / 768 kernel decls across 17 modules) |
| [`python/`](python/) | Python reference PKE and FO-KEM, wire codec, work-factor sizing models, graph and spectral diagnostics, and 80 unit + 3 interop `pytest` tests |
| [`experiments/`](experiments/) | Consolidated v0.8 experiment suite and JSON artifacts (`sizing`, `baselines`, `benchmarks`, `structural_audit`, `xorsat_ablation`, `formal_audit`, `assurance`) |
| [`paper/`](paper/) | Manuscript ([`isograph.pdf`](paper/isograph.pdf)), Computational Supplement ([`supplement.pdf`](paper/supplement.pdf)), figure generator (`paper/scripts/make_figures.py`), supplement builder (`paper/scripts/build_supplement.py`), and drift verifier (`paper/scripts/verify_paper.py`) |
| [`docs/SECURITY_ASSUMPTIONS.md`](docs/SECURITY_ASSUMPTIONS.md) | v0.8 public-key distribution, C<sub>4</sub> + C<sub>6</sub> compensation, Dual-LPN derivation, wire/FO-KEM definitions, classical/quantum audits, 9-layer assurance stack, CT verification, and open questions |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Archived historical research notes, scaling bounds, ruled-out designs, and experiment provenance through v0.5/v0.6 |

## License

[MIT](LICENSE)
