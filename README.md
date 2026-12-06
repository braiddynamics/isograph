# Isograph

**Isograph** is a post-quantum binary public-key encryption scheme and implicit-rejection FO-KEM built on sparse, high-girth planted graphs over `GF(2)` and concatenated erasure decoding with **no lattices, no rings, and no algebraic code structure** in the public key.

### Highlights

* **81% smaller public keys (5.4×) and 98.8% smaller ciphertexts (80×)** than an unstructured binary Dual-LPN baseline at the Ephemeral preset and **78% smaller keys (4.5×) / 98.5% smaller ciphertexts (68×)** at the Static KEM preset (`DFR < 2⁻⁶⁴`).
* **40% tighter wire encoding** via fixed-length Elias–Fano combinadic packing (`ISOG`/`ISGS`/`ISGK` v1) compared to flat row serialization, with bit-exact Rust/Python interoperability.
* **4.3× faster key generation** from parallel `rayon` host construction (and **>160× faster** than the Python reference), plus **4.3–4.5× faster encapsulation** with the optional sender cache and sub-millisecond constant-time PKE decryption.
* **128-bit classical security target with +15 to +19 bits of audited ISD headroom** (and +6 to +20 bits over internal Dumer and peeling models) confirmed independently via `CryptographicEstimators` 2.1.1.
* **Verified constant-time online execution & machine-checked math:** Compiled `--release` online operations pass Valgrind Timecop taint checks (**0 errors**, gated in CI) and **8/8** DudeCT statistical timing tests, backed by **70** zero-`sorry` Lean 4 + Mathlib theorems across 5 modules.

---

## Scheme Comparison (Category-1 / 128-Bit Class)

| Scheme | Public-Key Assumption | Lattices | Rings / Alg. Code | Public Key | Ciphertext | Notes |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph Ephemeral** | **Sparse `GF(2)` planted covers** | **No** | **No** | **563.57 KiB** | **18.80 KiB** | **DFR `< 2^-40`** |
| **Isograph Static KEM** | **Sparse `GF(2)` planted covers** | **No** | **No** | **676.37 KiB** | **22.21 KiB** | **DFR `< 2^-64`** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022 KiB | ~1,511 KiB | Sizing model |

All sizes denote serialized wire public keys and ciphertexts. Reference specifications: [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html).

---

## How It Works

1. **Plant high-girth parity checks (`VH = 0`).** The public matrix `H` (`m × n`) is a `(3, 12)`-regular bipartite graph with lexicographically sorted rows. The secret key `V` (`L × m`) consists of disjoint even-weight checks: `L = 1,280` checks of weight `88` in the ephemeral preset, and `L = 1,536` checks of weight `100` in the static preset. Each check is derived from a connected, non-bipartite cubic host repaired to girth `8` with Poisson-matched 4-cycle compensation so that every touched column appears twice and cancels modulo `2`.
2. **Factor message injection (`V R₁ P̃ = G_ECC`).** A 32-byte `SHAKE-256` seed expands to a 6-sparse matrix `R₁` (`m × 2L`), paired with a compact binary factor `P̃` (`2L × 128`) that maps payload bits directly into the binary generator subspace of the error-correcting code.
3. **Encrypt and decode with erasures.** Encryption masks the injected payload `μ` with a uniform binary vector `x` and independent Bernoulli noise `e`. Decryption projects the ciphertext with `V`, runs Fast Walsh–Hadamard decoding on each 32-bit `RM(1,5)` block (marking words farther than 7 bits from a codeword as erasures), and recovers the 16-byte payload with an outer Reed–Solomon code over `GF(64)`: `RS(40,22)` for the ephemeral preset and `RS(48,22)` for the static preset.

```math
C = Hx \oplus R_1 \tilde{P}\mu \oplus e \pmod 2 \qquad \Longrightarrow \qquad VC = G_{\mathrm{ECC}}\mu \oplus Ve \pmod 2

```

---

## Parameters and Wire Layout

| Parameter / Component | Ephemeral | Static KEM |
| --- | --- | --- |
| Public graph `(n, m)` | `(38,510, 154,040)` | `(45,494, 181,976)` |
| Secret checks `(L, k)` | `(1,280, 88)`, `73.12%` planted | `(1,536, 100)`, `84.40%` planted |
| Payload codec | `RM(1,5)–RS(40,22)` | `RM(1,5)–RS(48,22)` |
| Noise rate / modeled DFR | `η = 0.0017885` / `9.09 × 10⁻¹³` (`< 2⁻⁴⁰`) | `η = 0.0015633` / `5.39 × 10⁻²⁰` (`< 2⁻⁶⁴`) |
| Wire public key / ciphertext | `577,095 B` / `19,255 B` | `692,598 B` / `22,747 B` |
| Public-key breakdown | `523.52` KiB graph + `40.03` KiB factor + `16 B` | `628.32` KiB graph + `48.03` KiB factor + `16 B` |
| Optional sender cache `T = R₁P̃` | `2.35 MiB` | `2.78 MiB` |

---

## Performance

Release medians on seed 101 (`cargo run --release --manifest-path rust/Cargo.toml --example bench`, `rayon` parallel key generation, constant-time online operations). Encapsulation and decapsulation ranges run from the cached median to the cold median.

| Operation | Ephemeral | Static |
| --- | --- | --- |
| Key generation | `212.6 ms` | `318.2 ms` |
| Public-key `to_bytes` | `2.31 ms` | `2.72 ms` |
| Encapsulation | `2.86–12.16 ms` | `3.27–14.63 ms` |
| Decapsulation | `3.84–13.29 ms` | `4.76–16.00 ms` |
| `decrypt_ct` | `945.6 µs` | `1.30 ms` |

---

## Cryptanalysis & Verification

| Attack Surface | Internal Model (Eph / Static) | `CryptographicEstimators` 2.1.1 (`bit=1`) |
| --- | --- | --- |
| Ciphertext decoding (ISD) | `128.2` / `132.0` | `143.0` / `146.8` |
| Key recovery (Dual ISD) | `181.7` / `205.9` | `188.4` / `212.1` |
| 2-Core peeling + residual ISD | `143.2` / `161.8` | `157.0` / `176.3` *(at `q* = 0.48`)* |
| Non-commuting Kikuchi (`ell* = 10 / 11`) | `128.8` / `143.3` | — |

Detailed classical/quantum security analyses, 50-key distinguisher batteries, exact small-`n` Kikuchi spectra, sub-GV CryptoMiniSat ladders, and formal hardness assumptions live in [`docs/SECURITY_ASSUMPTIONS.md`](https://www.google.com/search?q=docs/SECURITY_ASSUMPTIONS.md) and [`docs/RESEARCH_NOTES.md`](https://www.google.com/search?q=docs/RESEARCH_NOTES.md).

---

## Quick Start

### Rust Core

Requires a stable Rust toolchain (`cargo`). Run from the repository root:

```sh
cargo test --release --manifest-path rust/Cargo.toml
cargo run --release --manifest-path rust/Cargo.toml --example bench

```

### Python Reference and Cross-Language Verification

Requires Python 3.11+ (`numpy`, `scipy`, `reedsolo`). The Python package provides the reference implementation, sizing models, graph diagnostics, and two-way wire interoperability checks against Rust:

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
python experiments/rust_interop.py

```

### Constant-Time & Formal Verification

```sh
# Statistical timing check (DudeCT Welch t-test)
cargo run --release --manifest-path rust/Cargo.toml --example ct_dudect

# Linux Valgrind Timecop taint check (requires valgrind + libc6-dbg)
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release --manifest-path rust/Cargo.toml --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes rust/target/release/examples/ct_valgrind

# Lean 4.36.0 + Mathlib formal proofs
cd formal && lake exe cache get && lake build && lake env lean CheckAxioms.lean

```

---

## Repository Layout

| Path | Description |
| --- | --- |
| [`rust/`](https://www.google.com/search?q=rust/) | Native Rust core: `RM-RS` codec, bit-packed `GF(2)` solver, girth-`8` graph engine, `ISOG`/`ISGS`/`ISGK` wire formats, constant-time FO-KEM, Valgrind/DudeCT harnesses, and benchmarks |
| [`formal/`](https://www.google.com/search?q=formal/) | Lean 4.36.0 + Mathlib formalization: 5 modules, 70 audited theorems (graph kernel, projection, `Ω(λ²)` scaling wall, wire codec, constant-time `GF(64)` arithmetic) |
| [`python/src/`](https://www.google.com/search?q=python/src/) | Python reference PKE, wire codec, work-factor sizing models, graph and spectral diagnostics, and archived constructions |
| [`python/tests/`](https://www.google.com/search?q=python/tests/) | 76-test `pytest` suite covering coding, graph invariants, PKE round trips, wire parity, and audit math |
| [`experiments/`](https://www.google.com/search?q=experiments/) | Rust/Python interop verifier, independent `CryptographicEstimators` audit, active Kikuchi/SAT cryptanalysis runners, 50-key audit, and telemetry snapshot |
| [`docs/SECURITY_ASSUMPTIONS.md`](https://www.google.com/search?q=docs/SECURITY_ASSUMPTIONS.md) | Public-key distribution, wire and FO-KEM definitions, independent classical/quantum audits, compiled-binary CT verification, and open questions |
| [`docs/RESEARCH_NOTES.md`](https://www.google.com/search?q=docs/RESEARCH_NOTES.md) | Cryptanalytic findings, scaling bounds, ruled-out design branches, and experiment run provenance |

## License

[MIT](https://www.google.com/search?q=LICENSE)