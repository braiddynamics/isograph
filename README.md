# Isograph

**Isograph v0.7** is a post-quantum binary public-key encryption scheme and implicit-rejection FO-KEM built on sparse, high-girth planted graphs over `GF(2)`, constant-weight ciphertext noise `e ← S`<sub>`m, w`</sub> (`Isograph Encrypt v2`), variable-parity sparse message injection (d<sub>1</sub> in `{15, 16}`), and concatenated erasure decoding, with **no lattices, no rings, and no algebraic code structure** in the public key.

## Highlights

* **80% smaller public keys (5.1x) and 98.7% smaller ciphertexts (76x)** than an unstructured binary Dual-LPN baseline at the Ephemeral preset (DFR < 2<sup>-40</sup>), and **78% smaller keys (4.5x) / 98.5% smaller ciphertexts (68x)** at the Static KEM preset (DFR < 2<sup>-64</sup>). Static256 targets Category 5 / Tier B with a **3.71 MiB public key and 108.09 KiB ciphertext**, about 4.0x and 70x smaller than the Category-5 binary baseline (DFR < 2<sup>-128</sup>).
* **Fixed-length Elias-Fano combinadic packing** compresses the Ephemeral public key by ~40% compared with flat row serialization. The frozen Rust and Python vectors cover `ISOG` v1 and v2 (d<sub>1</sub> = 16), both secret-key formats (`ISGS`/`ISGK` v1), and packed ciphertexts.
* **Fast parallel key generation and cached online ops:** `rayon` parallel host generation (`265.1 ms` Ephemeral, `339.3 ms` Static, `1.854 s` Static256), `1.39 to 13.75 ms` cached encapsulation with the optional `SenderCache`, and `1.83 / 2.44 / 27.58 ms` constant-time PKE decryption.
* **Classical & post-quantum concrete security:** `CryptographicEstimators` 2.1.1 (bit-operation model) places `Stern` ciphertext ISD at `145.59 / 163.89 / 313.62` bits, dual key recovery at `211.87 / 212.08 / 405.73` bits, peeling at `176.24 / 176.23 / 331.89` bits, and fixed-ciphertext sparse Gaussian elimination at `149.81 / 168.83 / 320.66` bits (`>= 320.66` bits for Static256 Category 5 / Tier B). Tightened quadratic quantum Kikuchi (`0.5x`) clears `64.78 / 65.46 / 132.32` bits across all three presets (with a transparent open warning on hypothetical `0.25x` quartic Kikuchi).
* **5-layer Rust assurance stack & unified Lean 4.36.0 + `hax` formalization:** `#![forbid(unsafe_code)]`, `cargo-audit` (0 advisories across 36 deps), Miri (13/13 tests, 0 UB), 5-target `cargo-fuzz` (~22.45M+ execs, 0 crashes), AWS Kani CBMC (17/17 MIR harnesses), Valgrind Timecop (48/48 checks, 0 errors), and DudeCT (12/12 pass, `max |t| <= 3.10 < 4.5`). The unified [`formal/`](formal/) Lean 4.36.0 + Mathlib v4.36.0 workspace verifies **627** zero-`sorry` `Formal` theorems/lemmas across **8 modules** plus **443** Cryspen `hax` verification theorems (**600 declarations across 15 modules**) over **18 extracted pure Rust functions** in `IsographCore`, using standard axioms only.

---

## Scheme Comparison

### Category-1 Comparison

| Scheme | Public-Key Assumption | Lattices | Rings / Alg. Code | Public Key | Ciphertext | Notes |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph Ephemeral** | **Sparse `GF(2)` planted covers** | **No** | **No** | **597.47 KiB** | **19.89 KiB** | **DFR < 2<sup>-40</sup>** |
| **Isograph Static KEM** | **Sparse `GF(2)` planted covers** | **No** | **No** | **671.61 KiB** | **22.06 KiB** | **DFR < 2<sup>-64</sup>** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022 KiB | ~1,511 KiB | Sizing model |

### Category-5 Comparison

| Design | Public key | Ciphertext |
| :--- | ---: | ---: |
| ML-KEM-1024 | 1,568 B | 1,568 B |
| HQC-5 | 7,237 B | 14,421 B |
| FrodoKEM-1344 | 21,520 B | 21,696 B |
| Classic McEliece 8192128pc | 1,357,824 B | 240 B |
| **Isograph Static256** | **3,887,449 B** | **110,683 B** |
| Square 2-overlap Dual-LPN (matched BER) | 15,485,493 B | 7,743,211 B |

All sizes denote serialized wire public keys and ciphertexts. Reference specifications: [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html).

---

## How It Works

1. **Plant high-girth parity checks (`VH = 0`).** The public matrix `H` (`m x n`) is a `(3, 12)`-regular bipartite graph with lexicographically sorted rows. The secret key `V` (`L x m`) consists of disjoint even-weight checks: `L = 1,280` checks of weight `100` in Ephemeral, `L = 1,536` of weight `100` in Static, and `L = 3,840` of weight `196` in Static256. Each check is derived from a connected, non-bipartite cubic host repaired to girth `8` with Poisson-matched 4-cycle compensation so that every touched column appears twice and cancels modulo `2`.
2. **Factor message injection with variable-parity R<sub>1</sub> (`V R`<sub>`1`</sub> `P̃ = G`<sub>`ECC`</sub>).** A 32-byte `SHAKE-256` seed (`Isograph GF2 R1 v2\0`) expands to a variable-parity sparse matrix R<sub>1</sub> (`m x 2L`) with row weight d<sub>1</sub> in `{15, 16}` (eliminating the deterministic even-weight kernel vector **1**<sub>2L</sub> and raising `M = V R`<sub>`1`</sub> density to `27.4% to 35.2%`), paired with a compact binary factor `P̃` (`2L` by payload width) mapping payload bits directly into the binary generator subspace of the error-correcting code.
3. **Encrypt with exact constant-weight noise and decode with erasures.** Encryption (`Isograph Encrypt v2\0`) masks the injected payload `μ` with a uniform binary vector `x` and exact constant-weight noise `e ← S`<sub>`m, w`</sub> via branchless backward Floyd/Sendrier sampling, eliminating offline noise-weight boosting (`FFP-NK`). Decryption projects the ciphertext with `V`, runs Fast Walsh-Hadamard decoding on each 32-bit `RM(1,5)` block (marking words farther than 7 bits from a codeword as erasures), and recovers the payload with outer Reed-Solomon decoding over `GF(64)`. Ephemeral and Static use `RS(40,22)` and `RS(48,22)` for 16-byte payloads; Static256 uses two `RS(60,22)` blocks for a 32-byte payload.

```math
C = Hx \oplus R_1 \tilde{P}\mu \oplus e \pmod 2 \qquad \Longrightarrow \qquad VC = G_{\mathrm{ECC}}\mu \oplus Ve \pmod 2
```

---

## Parameters and Wire Layout

| Parameter / Component | Ephemeral | Static KEM | Static256 |
| :--- | ---: | ---: | ---: |
| Preset ID | 1 | 2 | 3 |
| Public graph `(n, m)` | `(40,728, 162,912)` | `(45,178, 180,712)` | `(221,366, 885,464)` |
| Secret checks `(L, k)` | `(1,280, 100)`, `78.57%` planted | `(1,536, 100)`, `85.00%` planted | `(3,840, 196)`, `85.00%` planted |
| Sparse expander R<sub>1</sub> (t = 2L, d<sub>1</sub>) | `(2,560, {15, 16})` | `(3,072, {15, 16})` | `(7,680, {15, 16})` |
| Payload codec and width | `RM(1,5)-RS(40,22)`, 16 bytes | `RM(1,5)-RS(48,22)`, 16 bytes | Two `RM(1,5)-RS(60,22)` blocks, 32 bytes total |
| Fixed noise weight `w` / tilted DFR | `w = 282` / < 2<sup>-40</sup> (`-40.00` bits) | `w = 327` / < 2<sup>-64</sup> (`-64.19` bits) | `w = 682` / < 2<sup>-128</sup> (`-128.14` bits) |
| Wire public key / ciphertext | `611,808 B` / `20,364 B` | `687,728 B` / `22,589 B` | `3,887,449 B` / `110,683 B` |
| `ISGS` v1 / `ISGK` v1 secret key | `512,016 B` / `1,123,900 B` | `614,416 B` / `1,302,220 B` | `3,010,576 B` / `6,898,101 B` |
| Public-key breakdown | `557.42 KiB` graph + `40.00 KiB` factor + `48 B` | `623.56 KiB` graph + `48.00 KiB` factor + `48 B` | `3,641,641 B` graph + `245,760 B` factor + `48 B` |
| Optional sender cache `T = R`<sub>`1`</sub>`P̃` | `2,606,592 B` (`2.49 MiB`) | `2,891,392 B` (`2.76 MiB`) | `28,334,848 B` (`27.02 MiB`) |

Ephemeral and Static use `ISOG` v1 (`n <= 65,535`, 16-byte payload rows, header d<sub>1</sub> = 16). Static256 uses `ISOG` v2 (`n <= 2,000,000`, 32-byte payload rows, header d<sub>1</sub> = 16). Legacy d<sub>1</sub> = 6 keys are rejected with `WireError::BadHeader`. The `ISGS` v1 decoder guards against `m > 8,000,000` and validates in space bounded by the input slice. `ISGK` v1 recognizes preset IDs `1..=3`. A packed ciphertext occupies `ceil(m / 8)` bytes. See [wire layout](docs/SECURITY_ASSUMPTIONS.md#kem-and-wire-formats) for details.

---

## Performance

Release medians on seed 101 (benchmark example in release mode with `hazmat`, 10 keygen trials, `rayon` parallel key generation, constant-time online operations). Encapsulation and decapsulation ranges run from the cached median to the cold median.

| Operation | Ephemeral | Static | Static256 |
| :--- | ---: | ---: | ---: |
| Key generation (`10` trials) | `265.1 ms` | `339.3 ms` | `1.854 s` |
| Public-key encode / decode | `2.36 ms` / `18.71 ms` | `2.75 ms` / `21.11 ms` | `13.12 ms` / `114.79 ms` |
| Sender cache build | `32.51 ms` | `35.77 ms` | `218.52 ms` |
| Encapsulation (cached to cold) | `1.39 to 33.68 ms` | `1.67 to 37.99 ms` | `13.75 to 203.80 ms` |
| Decapsulation (cached to cold) | `3.30 to 36.58 ms` | `4.21 to 39.95 ms` | `41.61 to 233.16 ms` |
| Constant-time PKE decryption | `1.83 ms` | `2.44 ms` | `27.58 ms` |

---

## Cryptanalysis & Verification

| Attack Surface | Ephemeral (`bit=1` / `bit=0`) | Static (`bit=1` / `bit=0`) | Static256 (`bit=1` / `bit=0`) |
| :--- | ---: | ---: | ---: |
| Ciphertext ISD (`SDEstimator`, `Stern`) | `145.59` / `128.28` | `163.89` / `146.43` | `313.62` / `293.86` |
| Fixed-CT Gaussian Elimination (Sparse / Dense) | `149.81` / `159.60` | `168.83` / `178.76` | `320.66` / `332.68` |
| Key recovery (Dual ISD, `Stern`) | `211.87` / `194.55` | `212.08` / `194.62` | `405.73` / `385.97` |
| 2-Core peeling sweep (`q* = 0.48` Algebra / `bit=0`) | `176.24` / `164.20` | `176.23` / `164.25` | `331.89` / `316.80` |
| Planted NC Kikuchi (`ell* = 11 / 11 / 19`, cl / `0.5x`) | `141.71` / `70.86` | `143.21` / `71.60` | `278.31` / `139.16` |
| Tightened NC Kikuchi (`ell = 10 / 10 / 18`, cl / `0.5x`) | `129.57` / `64.78` | `130.91` / `65.46` | `264.65` / `132.32` |

Under hypothetical quartic (`0.25x`) quantum Kikuchi scaling, planted cover estimates would drop to `35.43 / 35.80 / 69.58` bits (`32.39 / 32.73 / 66.16` tightened); whether guiding-state-free quartic Kikuchi applies to unsigned covers remains an explicit open problem.

See [security assumptions](docs/SECURITY_ASSUMPTIONS.md) for the v0.7 hardness assumptions, 50-key structural and `M = V R`<sub>`1`</sub> density audits, classical/quantum tables, and side-channel boundaries. See [historical research notes](docs/RESEARCH_NOTES.md) for archived pre-v0.7 design milestones.

---

## Formal Verification & Implementation Assurance

* **Unified Lean 4.36.0 + Mathlib v4.36.0 + `hax` workspace ([`formal/`](formal/)):**
  * `Formal` mathematical library: **8 modules**, **627 audited theorems and lemmas** (`GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, `FieldCT`, `RMCodec`, `RSDecoder`, `FixedWeight`).
  * `IsographCore` via Cryspen `hax`: **18 mechanically extracted pure Rust functions**, **443 verification theorems across 15 modules (600 declarations)**.
  * Both layers compile with **0 `sorry`**, **0 `native_decide`**, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **5-Layer Rust Implementation Assurance:**
  * `#![forbid(unsafe_code)]` crate-wide and `cargo-audit` (`v0.23.0`, **0 advisories** across 36 dependencies, CI-gated).
  * **Miri** (`13/13` targeted codec/wire/XOF/GF(2)/PKE tests, **0 UB**).
  * **5-target `cargo-fuzz` / libFuzzer** (`rust/fuzz/`: `ISOG`, `ISGS`, and `ISGK` wire parsers, seeded PKE/KEM decapsulation, and seeded codec decoding; **~22.45M+ total executions, 0 crashes**).
  * **AWS Kani CBMC** (`kani-verifier 0.68.0` / `CBMC 6.11.0`, **17/17 Rust MIR proof harnesses**, CI-gated).
  * **Compiled-binary constant-time verification:** **48/48** Valgrind Memcheck Timecop checks (**0 errors from 0 contexts**, CI-gated on x86-64 Linux) and **12/12** DudeCT Welch `t`-tests (`max |t| <= 3.10 < 4.5`, including 2,000 samples/class on Static256).

---

## Quick Start

### Rust Core & CLI

Build and install the v0.7 command-line tool from the project root with Rust 1.88 or later. Cargo enables the `cli` feature by default.

```sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
```

Use `--preset ephemeral` or `--preset static` for the 128-bit payload configurations. Enable `--features hazmat` for seeded APIs, the Cargo examples (benchmark, interop, DudeCT, and Valgrind Timecop), and the known-answer integration test.

Run the release Rust suite from the project root (`39` unit tests, 1 three-preset KAT integration test, and 1 doctest):

```sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
```

The [frozen KAT vectors](kat/isograph_kat_v1.json) cover all three v0.7 presets, both public-key versions, PKE/KEM ciphertexts, and shared secrets.

### Python Reference & Cross-Language Verification

Requires Python 3.11+ (`numpy`, `scipy`, `reedsolo`). The reference suite has `79` tests:

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
python experiments/rust_interop.py
```

### Assurance, Constant-Time & Formal Verification Commands

Run the v0.7 assurance suite and DudeCT / Timecop checks from the project root (see [Computational Supplement Section S1](paper/supplement.pdf) for full testbed details):

```sh
cargo audit -f rust/Cargo.lock
cargo +nightly miri test --manifest-path rust/Cargo.toml --lib
cargo kani --manifest-path rust/Cargo.toml --features hazmat

cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset ephemeral --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static256 --samples 2000

CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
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
| [`rust/`](rust/) | Native `#![forbid(unsafe_code)]` Rust core: `RM-RS` codec, bit-packed `GF(2)` solver, girth-`8` graph engine, `ISOG`/`ISGS`/`ISGK` wire formats, constant-time fixed-weight sampling & FO-KEM, 17 Kani harnesses, 5-target `rust/fuzz/`, Valgrind/DudeCT harnesses, and benchmarks |
| [`formal/`](formal/) | Unified Lean 4.36.0 + Mathlib v4.36.0 + `hax` workspace: `Formal` (8 modules, 627 audited theorems/lemmas) + `IsographCore` (18 extracted pure Rust functions, 443 verification theorems across 15 modules / 600 declarations) |
| [`python/src/`](python/src/) | Python reference PKE and FO-KEM, wire codec, work-factor sizing models, graph and spectral diagnostics, and archived constructions |
| [`python/tests/`](python/tests/) | 79-test `pytest` suite covering coding, graph invariants, PKE round trips, wire parity, and audit math |
| [`experiments/`](experiments/) | Rust/Python interop verifier, fixed-weight sizing & variable-parity R<sub>1</sub> audit, `CryptographicEstimators` audit, active Kikuchi/SAT cryptanalysis runners, 50-key audit, and telemetry snapshot |
| [`paper/`](paper/) | Manuscript ([`isograph.pdf`](paper/isograph.pdf)), Computational Supplement ([`supplement.pdf`](paper/supplement.pdf)), figure generator (`make_figures.py`), and supplement builder (`build_supplement.py`) |
| [`docs/SECURITY_ASSUMPTIONS.md`](docs/SECURITY_ASSUMPTIONS.md) | v0.7 public-key distribution, wire/FO-KEM definitions, classical/quantum audits, 5-layer assurance stack, CT verification, and open questions |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Archived historical research notes, scaling bounds, ruled-out designs, and experiment provenance through v0.5/v0.6 |

## License

[MIT](LICENSE)
