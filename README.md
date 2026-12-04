# Isograph

Compact post-quantum encryption relies on structured algebraic assumptions, including lattices (ML-KEM, FrodoKEM), quasi-cyclic rings (HQC), and algebraic codes (Classic McEliece). Dropping these assumptions in favor of unstructured binary LPN removes algebraic structure, but results in multi-megabyte public keys and ciphertexts.

**Isograph** is an experimental binary public-key encryption scheme that addresses this trade-off using sparse, high-girth planted graphs over `GF(2)` and concatenated erasure decoding, with no lattices, rings, or algebraic code structure in the public key. Relative to an unstructured binary Dual-LPN baseline, the sparse planted structure reduces public keys by approximately 5x (**563.57 KiB**) and ciphertexts by approximately 80x (**18.80 KiB**). The native Rust implementation executes key generation in **906.8 ms**, encryption in **3.86–11.9 ms**, and decryption in **164.7 µs**.

> **Research prototype. Not for production use.**
> Concrete security is unestablished. Parameter sizing relies on classical work-factor models (amortized Dumer ISD, analytical 2-core peeling, and non-commuting Kikuchi state counts). Neither the Rust nor the Python implementation is constant-time.

---

## Scheme Comparison (Category-1 / 128-Bit Class)

| Scheme | Public-Key Assumption | Lattices | Rings / Alg. Code | Public Key | Ciphertext | Status |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph** | **Sparse `GF(2)` planted covers** | **No** | **No** | **563.57 KiB** | **18.80 KiB** | **Research prototype** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022 KiB | ~1,511 KiB | Sizing model |

All sizes denote serialized wire public keys and ciphertexts. Reference specifications: [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html) · [Research notes](docs/RESEARCH_NOTES.md).

---

## How It Works

1. **Plant high-girth parity checks (`VH = 0`).** The public matrix `H` (`m × n`) is a `(3, 12)`-regular bipartite graph with lexicographically sorted rows. The secret key `V` (`L × m`) consists of `L = 1,280` disjoint weight-`88` checks. Each check is derived from a connected, non-bipartite cubic host repaired to girth `8` with Poisson-matched 4-cycle compensation so that every touched column appears twice and cancels modulo `2`.
2. **Factor message injection (`V R₁ P̃ = G_ECC`).** A 32-byte `SHAKE-256` seed expands to a 6-sparse matrix `R₁` (`m × 2L`), paired with a compact binary factor `P̃` (`2L × 128`) that maps payload bits directly into the binary generator subspace of the error-correcting code.
3. **Encrypt and decode with erasures.** Encryption masks the injected payload `μ` with a uniform binary vector `x` and independent Bernoulli noise `e`. Decryption projects the ciphertext with `V`, runs Fast Walsh–Hadamard decoding on each 32-bit `RM(1,5)` block (marking words farther than 7 bits from a codeword as erasures), and recovers the 16-byte payload using outer `RS(40,22)` over `GF(64)`:

```math
C = Hx \oplus R_1 \tilde{P}\mu \oplus e \pmod 2 \qquad \Longrightarrow \qquad VC = G_{\mathrm{ECC}}\mu \oplus Ve \pmod 2
```

---

## Parameters and Wire Layout

| Parameter / Component | Value | Details |
| :--- | :--- | :--- |
| Public graph `(n, m)` | `(38,510, 154,040)` | Balanced `(3, 12)`-regular bipartite graph (`m/n = 4`) |
| Secret checks `(L, k)` | `(1,280, 88)` | Disjoint girth-`8` cubic hosts (`73.12%` of rows planted) |
| Payload codec | `RM(1,5)–RS(40,22)` | 16-byte payload, `GF(64)` outer code, erasure radius `7` |
| Noise rate / modeled DFR | `η = 0.0017885` / `9.09 × 10⁻¹³` | Strictly below `2⁻⁴⁰` under the exact BSC erasure model |
| Public-key breakdown | `523.52` + `40.03` KiB + `16 B` | Fixed-length Elias–Fano graph `H` (`536,087 B`), `(seed, P̃)` (`40,992 B`), and `ISOG` header (`16 B`) |
| Cold-start `SHAKE-256` stream | `1,850.42 KiB` | Consumed per uncached encryption when expanding `R₁` |
| Optional sender cache `T = R₁P̃` | `2.35 MiB` | Precomputed per recipient (`0 B` SHAKE on repeated encryptions) |

---

## Work-Factor Proxies

| Model | Estimate (log₂) | Scope |
| :--- | ---: | :--- |
| Key recovery (Dumer ISD) | `181.7` ops | Amortized Dumer ISD on the `(m - n - 128)`-dimensional dual |
| 2-Core peeling + ISD | `143.2` ops | Analytical column puncturing, 2-core peeling, and residual ISD |
| Non-commuting Kikuchi | `128.8` states | Search-space size at the planted branching threshold `ℓ* = 10` |
| Ciphertext decoding (Dumer ISD) | `128.2` ops | Amortized Dumer ISD using the `n + 128` rank bound |

---

## Performance (Rust `--release`, Seed 101)

| Operation | Median | Notes |
| :--- | ---: | :--- |
| Key generation | `906.8 ms` | Full girth-`8` repair across all `1,280` blocks and `GF(2)` solve |
| Public-key serialize / deserialize | `12.4 ms` / `20.3 ms` | Exact fixed-length Elias–Fano encoding (`577,095 B`) |
| Cold encryption | `11.9 ms` | Streaming `R₁` expansion with no recipient state |
| Build sender cache `T` | `8.8 ms` | One-time per recipient (`2.35 MiB` native `u128` table) |
| Cached encryption | `3.86 ms` | Byte-identical ciphertext to cold encryption (`0 B` SHAKE) |
| Decryption | `164.7 µs` | Sparse projection, FWHT inner decode, and RS erasure decode |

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

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`rust/`](rust/) | Native Rust core: `RM–RS` codec, bit-packed `GF(2)` solver, girth-`8` graph engine, Elias–Fano wire format, PKE, and benchmarks |
| [`python/src/`](python/src/) | Python reference PKE, wire codec, work-factor sizing models, graph and spectral diagnostics, and archived constructions |
| [`python/tests/`](python/tests/) | 75-test `pytest` suite covering coding, graph invariants, PKE round trips, wire parity, and audit math |
| [`experiments/`](experiments/) | Rust/Python interoperability verifier, scaling and diagnostic runners, and the checked-in telemetry snapshot |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Cryptanalytic findings, scaling bounds, ruled-out design branches, and experiment run provenance |

## License

[MIT](LICENSE)