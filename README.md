# Isograph

**Isograph v0.6** is a post-quantum binary public-key encryption scheme and implicit-rejection FO-KEM built on sparse, high-girth planted graphs over `GF(2)` and concatenated erasure decoding, with **no lattices, no rings, and no algebraic code structure** in the public key.

### Highlights

* **81% smaller public keys (5.4x) and 98.8% smaller ciphertexts (80x)** than an unstructured binary Dual-LPN baseline at the Ephemeral preset, and **78% smaller keys (4.5x) / 98.5% smaller ciphertexts (68x)** at the Static KEM preset (`DFR < 2^-64`). Static256 targets Category 5 with a **3.71 MiB public key and 108.1 KiB ciphertext**, about 4.0x and 70x smaller than the Category-5 binary baseline (`DFR < 2^-128`).
* **40% smaller Ephemeral public keys** with fixed-length Elias-Fano combinadic packing compared with flat row serialization. The frozen Rust and Python vectors cover `ISOG` v1 and v2, both secret-key formats, and packed ciphertexts.
* **4.3x faster key generation** from parallel `rayon` host construction (over **160x faster** than the Python reference), plus **4.3-4.5x faster encapsulation** with the optional sender cache and sub-millisecond constant-time PKE decryption for Ephemeral.
* **Classical security targets of 128 bits for Ephemeral and Static, and 256 bits for Static256.** Ciphertext ISD estimates from `CryptographicEstimators` 2.1.1 (`bit_complexities=1`) are about 15, 19, and 32 bits above those targets, respectively.
* **Compiled-binary side-channel verification and machine-checked math:** Linux x86-64 release builds passed **48** online Valgrind Timecop checks with **0 errors from 0 contexts** and **12/12** DudeCT timing tests (`max |t| <= 2.57`). The **70** zero-`sorry` Lean 4 + Mathlib theorems across five modules apply unchanged to all three presets.

---

## Scheme Comparison

### Category-1 Comparison

| Scheme | Public-Key Assumption | Lattices | Rings / Alg. Code | Public Key | Ciphertext | Notes |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph Ephemeral** | **Sparse `GF(2)` planted covers** | **No** | **No** | **563.57 KiB** | **18.80 KiB** | **DFR `< 2^-40`** |
| **Isograph Static KEM** | **Sparse `GF(2)` planted covers** | **No** | **No** | **676.37 KiB** | **22.21 KiB** | **DFR `< 2^-64`** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022 KiB | ~1,511 KiB | Sizing model |

### Category-5 Comparison

| Design | Public key | Ciphertext |
| --- | ---: | ---: |
| ML-KEM-1024 | 1,568 B | 1,568 B |
| HQC-5 | 7,237 B | 14,421 B |
| FrodoKEM-1344 | 21,520 B | 21,696 B |
| Classic McEliece 8192128pc | 1,357,824 B | 240 B |
| **Isograph Static256** | **3,887,449 B** | **110,683 B** |
| Square 2-overlap Dual-LPN (matched BER) | 15,485,493 B | 7,743,211 B |

All sizes denote serialized wire public keys and ciphertexts. Reference specifications: [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html).

---

## How It Works

1. **Plant high-girth parity checks (`VH = 0`).** The public matrix `H` (`m × n`) is a `(3, 12)`-regular bipartite graph with lexicographically sorted rows. The secret key `V` (`L × m`) consists of disjoint even-weight checks: `L = 1,280` checks of weight `88` in Ephemeral, `L = 1,536` of weight `100` in Static, and `L = 3,840` of weight `196` in Static256. Each check is derived from a connected, non-bipartite cubic host repaired to girth `8` with Poisson-matched 4-cycle compensation so that every touched column appears twice and cancels modulo `2`.
2. **Factor message injection (`V R₁ P̃ = G_ECC`).** A 32-byte `SHAKE-256` seed expands to a 6-sparse matrix `R₁` (`m × 2L`), paired with a compact binary factor `P̃` (`2L × payload_bits`) that maps payload bits directly into the binary generator subspace of the error-correcting code.
3. **Encrypt and decode with erasures.** Encryption masks the injected payload `μ` with a uniform binary vector `x` and independent Bernoulli noise `e`. Decryption projects the ciphertext with `V`, runs Fast Walsh–Hadamard decoding on each 32-bit `RM(1,5)` block (marking words farther than 7 bits from a codeword as erasures), and recovers the payload with outer Reed-Solomon decoding over `GF(64)`. Ephemeral and Static use `RS(40,22)` and `RS(48,22)` for 16-byte payloads. Static256 uses two `RS(60,22)` blocks for a 32-byte payload.

```math
C = Hx \oplus R_1 \tilde{P}\mu \oplus e \pmod 2 \qquad \Longrightarrow \qquad VC = G_{\mathrm{ECC}}\mu \oplus Ve \pmod 2

```

---

## Parameters and Wire Layout

| Parameter / Component | Ephemeral | Static KEM | Static256 |
| --- | --- | --- | --- |
| Preset ID | 1 | 2 | 3 |
| Public graph `(n, m)` | `(38,510, 154,040)` | `(45,494, 181,976)` | `(221,366, 885,464)` |
| Secret checks `(L, k)` | `(1,280, 88)`, `73.12%` planted | `(1,536, 100)`, `84.40%` planted | `(3,840, 196)`, `85.00%` planted |
| Payload codec and width | `RM(1,5)-RS(40,22)`, 16 bytes | `RM(1,5)-RS(48,22)`, 16 bytes | Two `RM(1,5)-RS(60,22)` blocks, 32 bytes total |
| Noise rate / modeled DFR | `η = 0.0017885` / `9.09 × 10⁻¹³` (`< 2⁻⁴⁰`) | `η = 0.0015633` / `5.39 × 10⁻²⁰` (`< 2⁻⁶⁴`) | `η = 0.0006985086` / `2.939 × 10⁻³⁹` (`< 2⁻¹²⁸`) |
| Wire public key / ciphertext | `577,095 B` / `19,255 B` | `692,598 B` / `22,747 B` | `3,887,449 B` / `110,683 B` |
| `ISGS` v1 / `ISGK` v1 secret key | `450,576 B` / `1,027,747 B` | `614,416 B` / `1,307,090 B` | `3,010,576 B` / `6,898,101 B` |
| Public-key breakdown | `523.52` KiB graph + `40.03` KiB factor + `16 B` | `628.32` KiB graph + `48.03` KiB factor + `16 B` | `3,641,641 B` graph + `245,792 B` seed/factor + `16 B` |
| Optional sender cache `T = R₁P̃` | `2.35 MiB` | `2.78 MiB` | `28,334,848 B` (27.02 MiB) |

Ephemeral and Static use `ISOG` v1, which supports up to 65,535 columns and 16-byte payload rows. Static256 uses `ISOG` v2, which supports up to 2,000,000 columns and 32-byte payload rows. The `ISGS` v1 decoder guards against more than 8,000,000 graph rows. `ISGK` v1 recognizes preset IDs `1..=3`. A packed ciphertext occupies `ceil(m / 8)` bytes. The [wire layout](docs/SECURITY_ASSUMPTIONS.md#kem-and-wire-formats) describes the fields.

---

## Performance

Release medians on seed 101 (`cargo run --release --manifest-path rust/Cargo.toml --features hazmat --example bench`, `rayon` parallel key generation, constant-time online operations). Encapsulation and decapsulation ranges run from the cached median to the cold median.

| Operation | Ephemeral | Static | Static256 |
| --- | --- | --- | --- |
| Key generation | `212.6 ms` | `318.2 ms` | `1.802 s` |
| Public-key `to_bytes` | `2.31 ms` | `2.72 ms` | `13.29 ms` |
| Encapsulation | `2.86–12.16 ms` | `3.27–14.63 ms` | `18.01 to 80.27 ms` |
| Decapsulation | `3.84–13.29 ms` | `4.76–16.00 ms` | `32.82 to 95.45 ms` |
| `decrypt_ct` | `945.6 µs` | `1.30 ms` | `14.74 ms` |

---

## Cryptanalysis & Verification

| Attack Surface | Internal Model (Eph / Static) | `CryptographicEstimators` 2.1.1 (`bit=1`) |
| --- | --- | --- |
| Ciphertext decoding (ISD) | `128.2` / `132.0` | `143.0` / `146.8` |
| Key recovery (Dual ISD) | `181.7` / `205.9` | `188.4` / `212.1` |
| 2-Core peeling + residual ISD | `143.2` / `161.8` | `157.0` / `176.3` *(at `q* = 0.48`)* |
| Non-commuting Kikuchi (`ell* = 10 / 11`) | `128.8` / `143.3` | n/a |

For Static256, the `bit=1` estimates are 287.97 for ciphertext ISD, 405.73 for dual key recovery, and 331.89 for the peeling sweep. The tightened planted Kikuchi model gives 132.32 under quadratic scaling and 66.16 under hypothetical quartic scaling.

The [security assumptions](docs/SECURITY_ASSUMPTIONS.md) describe the current work-factor estimates, structural checks, and formal hardness assumptions. The [historical research notes](docs/RESEARCH_NOTES.md) record the earlier designs and experiments through the v0.5 validation.

---

## Quick Start

### Rust Core

Build and install the v0.6 command-line tool from the project root with Rust 1.88 or later. Cargo enables the `cli` feature by default.

~~~sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
~~~

Use `--preset ephemeral` or `--preset static` for the 128-bit payload configurations. The command-line help lists all flags. Enable `--features hazmat` for seeded APIs, the Cargo examples (bench, interop, DudeCT, and Timecop), and the known-answer integration test.

Run the release Rust suite from the project root. It contains 37 unit tests, one known-answer integration test, and one doctest. The second command runs the three-preset integration test by itself.

~~~sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
~~~

The [frozen KAT vectors](kat/isograph_kat_v1.json) cover both public-key versions, PKE ciphertexts, KEM ciphertexts, and shared secrets.

### Python Reference and Cross-Language Verification

Requires Python 3.11+ (`numpy`, `scipy`, `reedsolo`). The Python package provides the PKE and FO-KEM reference, sizing models, and graph diagnostics. The reference suite has 79 tests. Run the tests and the cross-language wire checks from the project root:

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
python experiments/rust_interop.py

```

### Constant-Time & Formal Verification

Run all three DudeCT presets from the project root. The full testbed details and reproduction steps are in [Computational Supplement Section S1](paper/supplement.pdf).

~~~sh
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset ephemeral --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static256 --samples 500
~~~

Run the Timecop audit from the project root on Linux with Valgrind.

~~~sh
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind
~~~

Run the Lean verification from `formal/`.

~~~sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
~~~

---

## Repository Layout

| Path | Description |
| --- | --- |
| [`rust/`](rust/) | Native Rust core: `RM-RS` codec, bit-packed `GF(2)` solver, girth-`8` graph engine, `ISOG`/`ISGS`/`ISGK` wire formats, constant-time FO-KEM, Valgrind/DudeCT harnesses, and benchmarks |
| [`formal/`](formal/) | Lean 4.36.0 + Mathlib formalization: 5 modules, 70 audited theorems (graph kernel, projection, `Ω(λ²)` scaling wall, wire codec, constant-time `GF(64)` arithmetic) |
| [`python/src/`](python/src/) | Python reference PKE and FO-KEM, wire codec, work-factor sizing models, graph and spectral diagnostics, and archived constructions |
| [`python/tests/`](python/tests/) | 79-test `pytest` suite covering coding, graph invariants, PKE round trips, wire parity, and audit math |
| [`experiments/`](experiments/) | Rust/Python interop verifier, independent `CryptographicEstimators` audit, active Kikuchi/SAT cryptanalysis runners, 50-key audit, and telemetry snapshot |
| [`docs/SECURITY_ASSUMPTIONS.md`](docs/SECURITY_ASSUMPTIONS.md) | Public-key distribution, wire and FO-KEM definitions, independent classical/quantum audits, compiled-binary CT verification, and open questions |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Historical cryptanalytic findings, scaling bounds, ruled-out designs, and experiment provenance through v0.5 |

## License

[MIT](LICENSE)