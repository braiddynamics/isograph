# Isograph

Compact post-quantum encryption relies on structured algebraic assumptions, including lattices (ML-KEM, FrodoKEM), quasi-cyclic rings (HQC), and algebraic codes (Classic McEliece). Dropping these assumptions in favor of unstructured binary LPN removes algebraic structure, but results in multi-megabyte public keys and ciphertexts.

**Isograph** is an experimental binary public-key encryption scheme that addresses this trade-off using sparse, high-girth planted graphs over `GF(2)` and concatenated erasure decoding, with no lattices, rings, or algebraic code structure in the public key. Relative to an unstructured binary Dual-LPN baseline, the sparse planted structure reduces public keys by approximately 5x and ciphertexts by approximately 80x at the ephemeral preset (**563.57 KiB** public key, **18.80 KiB** ciphertext). A second frozen preset, the static KEM, uses a larger cover (**676.37 KiB** public key, **22.21 KiB** ciphertext) and a tighter modeled decoding-failure bound. The native Rust implementation executes ephemeral key generation in **212.6 ms** and static key generation in **318.2 ms**.

> **Research prototype. Not for production use.**
> Concrete security is unestablished. Parameter sizing relies on classical work-factor models (amortized Dumer ISD, analytical 2-core peeling, and non-commuting Kikuchi state counts), which are recorded in [Security assumptions](docs/SECURITY_ASSUMPTIONS.md). Rust online PKE and KEM operations (`encrypt`, `decrypt_ct`, `encaps`, `decaps`) are constant-time and wipe secret state with `zeroize`. Key generation is not constant-time, and the Python reference implementation is not constant-time.

---

## Scheme Comparison (Category-1 / 128-Bit Class)

| Scheme | Public-Key Assumption | Lattices | Rings / Alg. Code | Public Key | Ciphertext | Status |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph Ephemeral** | **Sparse `GF(2)` planted covers** | **No** | **No** | **563.57 KiB** | **18.80 KiB** | **Research prototype, DFR `< 2^-40`** |
| **Isograph Static KEM** | **Sparse `GF(2)` planted covers** | **No** | **No** | **676.37 KiB** | **22.21 KiB** | **Research prototype, DFR `< 2^-64`** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022 KiB | ~1,511 KiB | Sizing model |

All sizes denote serialized wire public keys and ciphertexts. Reference specifications: [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html) · [Research notes](docs/RESEARCH_NOTES.md) · [Security assumptions](docs/SECURITY_ASSUMPTIONS.md).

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
| :--- | :--- | :--- |
| Public graph `(n, m)` | `(38,510, 154,040)` | `(45,494, 181,976)` |
| Secret checks `(L, k)` | `(1,280, 88)`, `73.12%` planted | `(1,536, 100)`, `84.40%` planted |
| Payload codec | `RM(1,5)–RS(40,22)` | `RM(1,5)–RS(48,22)` |
| Noise rate / modeled DFR | `η = 0.0017885` / `9.09 × 10⁻¹³` (`< 2⁻⁴⁰`) | `η = 0.0015633` / `5.39 × 10⁻²⁰` (`< 2⁻⁶⁴`) |
| Wire public key / ciphertext | `577,095 B` / `19,255 B` | `692,598 B` / `22,747 B` |
| Public-key breakdown | `523.52` KiB graph + `40.03` KiB factor + `16 B` | `628.32` KiB graph + `48.03` KiB factor + `16 B` |
| Optional sender cache `T = R₁P̃` | `2.35 MiB` | `2.78 MiB` |

---

## Work-Factor Proxies

| Model | Ephemeral (log₂) | Static (log₂) | Scope |
| :--- | ---: | ---: | :--- |
| Key recovery (Dumer ISD) | `181.7` | `205.9` | Amortized Dumer ISD on the `(m - n - 128)`-dimensional dual |
| 2-Core peeling + ISD | `143.2` | `161.8` | Analytical column puncturing, 2-core peeling, and residual ISD |
| Non-commuting Kikuchi | `128.8` | `143.3` | Closed-form state count at `ℓ* = 10` (ephemeral) and `ℓ* = 11` (static) |
| Ciphertext decoding (Dumer ISD) | `128.2` | `132.0` | Amortized Dumer ISD using the `n + 128` rank bound |

These four rows are independent classical proxies. The ephemeral Kikuchi threshold tightens from `ℓ* = 10` to `ℓ* = 9` under the Phase 1 exact degree count. The full statement, including the 50-key audit, is in [Security assumptions](docs/SECURITY_ASSUMPTIONS.md).

---

## Performance (Rust `--release`, `rayon` key generation, constant-time online path)

Medians below are from `cargo run --release --manifest-path rust/Cargo.toml --example bench` on seed 101. Encapsulation and decapsulation ranges run from the cached median to the cold median.

| Operation | Ephemeral | Static |
| :--- | ---: | ---: |
| Key generation | `212.6 ms` | `318.2 ms` |
| Public-key `to_bytes` | `2.31 ms` | `2.72 ms` |
| Encapsulation | `2.86–12.16 ms` | `3.27–14.63 ms` |
| Decapsulation | `3.84–13.29 ms` | `4.76–16.00 ms` |
| `decrypt_ct` | `945.6 µs` | `1.30 ms` |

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
| [`rust/`](rust/) | Native Rust core: `RM-RS` codec, bit-packed `GF(2)` solver, girth-`8` graph engine, `ISOG`/`ISGS`/`ISGK` wire formats, constant-time FO-KEM, and benchmarks |
| [`python/src/`](python/src/) | Python reference PKE, wire codec, work-factor sizing models, graph and spectral diagnostics, and archived constructions |
| [`python/tests/`](python/tests/) | 76-test `pytest` suite covering coding, graph invariants, PKE round trips, wire parity, and audit math |
| [`experiments/`](experiments/) | Rust/Python interoperability verifier, cryptanalytic and multi-key audit runners, and the checked-in telemetry snapshot |
| [`docs/SECURITY_ASSUMPTIONS.md`](docs/SECURITY_ASSUMPTIONS.md) | Formal public-key distribution, wire and FO-KEM definitions, 50-key audit summary, and side-channel boundary |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Cryptanalytic findings, scaling bounds, ruled-out design branches, and experiment run provenance |

## License

[MIT](LICENSE)