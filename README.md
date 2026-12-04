# Isograph

**A binary public-key encryption prototype built on sparse planted Bethe covers.**

Isograph encrypts a 16-byte payload using sparse binary matrices over `GF(2)` and concatenated Reed–Muller–Reed–Solomon erasure decoding.

> **For research use only.**
> Concrete security is unestablished. Parameter sizing uses amortized Dumer ISD and analytical 2-core peeling estimates alongside non-commuting Kikuchi state counts. Neither implementation offers a constant-time guarantee.

---

## How It Works

1. **Plant high-girth parity checks.** The public matrix `H` (`m × n`) is a `(3, 12)`-regular bipartite graph with lexicographically sorted rows. Secret key `V` (`L × m`) consists of `L = 1,280` disjoint weight-`88` checks. Each check is a cubic host graph repaired to girth `8` before Poisson-matched 4-cycle compensation and verified connected and non-bipartite afterward, so every touched column appears twice within each block and `VH = 0`.
2. **Factor message injection.** A 32-byte `SHAKE-256` seed expands to `R₁` (`m × 2L`) with six nonzero entries per row. The 40.00 KiB packed factor `P̃` (`2L × 128`) satisfies `V R₁ P̃ = G_ECC`, where `G_ECC` is the binary generator of the error-correcting code.
3. **Encrypt and decode with erasures.** Encryption masks the injected payload with a uniform vector `x` over `GF(2)ⁿ` and independent Bernoulli noise `e`. Decryption projects with `V`, decodes each 32-bit `RM(1,5)` block via Fast Walsh–Hadamard Transform (marking words farther than 7 bits from a codeword as erasures), and recovers the payload with outer `RS(40,22)` over `GF(64)`. Here `μ` denotes the payload bits.

```math
C = Hx \oplus R_1 \tilde{P}\mu \oplus e \pmod 2 \qquad \Longrightarrow \qquad VC = G_{\mathrm{ECC}}\mu \oplus Ve \pmod 2
```

---

## Scheme Comparison

| Scheme | Public-Key Basis | Lattice-Based | Ring or Algebraic-Code Assumption | Public Key | Ciphertext | Status |
| :--- | :--- | :---: | :---: | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 KiB | 4.33 KiB | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph** | **Sparse `GF(2)` planted covers** | **No** | **No** | **563.57 KiB wire / 942.61 KiB flat** | **18.80 KiB** | **Research prototype** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022 KiB | ~1,511 KiB | Sizing model |

The table uses selected Category 1 reference parameter sets. The Isograph public key is the fixed `ISOG` v1 wire encoding, with flat packing beside it. Dual-LPN remains a sizing model. [Research notes](docs/RESEARCH_NOTES.md) · [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html)

---

## Isograph Footprint

| Artifact | Size | Notes |
| :--- | ---: | :--- |
| Public graph `H` *(flat bit-packed)* | 902.58 KiB | `154,040` sorted 3-sparse rows (`16`-bit column indices) |
| Public graph `H` *(`ISOG` v1 Elias–Fano)* | 523.52 KiB | `536,087` bytes, fixed length |
| Injection factor `(seed, P̃)` | 40.03 KiB | `40,992` bytes: 32-byte `SHAKE-256` seed + `2,560 × 128` matrix |
| Wire header | 16 B | `ISOG`, version 1, and the public dimensions |
| **Total public key (flat / `ISOG` v1)** | **942.61 KiB / 563.57 KiB** | `577,095` wire bytes (`536,087` + `40,992` + `16`) |
| **Ciphertext** | **18.80 KiB** | `19,255` bytes, `154,040` bits (16-byte payload) |
| Cold-start `SHAKE-256` stream | 1,850.42 KiB | Consumed per encryption (`1,865.50 KiB` generated) |
| Optional sender cache `T = R₁P̃` | 2.35 MiB | Bit-packed size. The Python `uint8` array uses 18.80 MiB, and cached encryption draws no fresh SHAKE output. |

---

## Parameters & Security Models

| Parameter / Proxy | Value | Description |
| :--- | :--- | :--- |
| Public graph `(n, m)` | `(38,510, 154,040)` | Balanced `(3, 12)`-regular bipartite graph (`m/n = 4`) |
| Secret checks `(L, k)` | `(1,280, 88)` | Disjoint cubic hosts repaired to girth `8` before matching (`73.12%` rows planted) |
| Payload codec | `RM(1,5)–RS(40,22)` | Erasure radius `7`, `GF(64)` outer code, 16-byte payload |
| Raw noise / modeled DFR | `η = 0.0017885` / `9.09 × 10⁻¹³` | Strictly below `2⁻⁴⁰` under exact BSC erasure model |
| Key ISD proxy | `181.7` log₂ ops | Amortized Dumer ISD (`m - n - 128` dual dimension) |
| 2-Core peeling proxy | `143.2` log₂ ops | Analytical column-puncturing + 2-core peeling + ISD |
| Kikuchi state count | `128.8` log₂ states | Non-commuting 3-XOR Kikuchi threshold (`ℓ* = 10`) |
| Ciphertext ISD proxy | `128.2` log₂ ops | Amortized Dumer ISD (`n + 128` rank bound) |

---

## Reference Performance (Seed 101)

| Operation | Python | Rust `--release` | Notes |
| :--- | ---: | ---: | :--- |
| Key generation | `34.6 s` | `906.804 ms` | Girth-`8` repair across all `1,280` blocks. Rust median of 3 trials (min `906.133 ms`) |
| Cold encryption | `425 ms` | `11.902 ms` | Median. Python spends `1,850.42 KiB` of SHAKE output expanding `R₁` |
| Build sender cache `T` | `422 ms` | `8.788 ms` | One-time per recipient. Packed cache is `2.35 MiB` (`18.80 MiB` as Python `uint8`) |
| Cached encryption | `30 ms` | `3.856 ms` | Median, byte-identical to the cold ciphertext for the same randomness |
| Decryption | `1.4 ms` | `164.7 µs` | Median time for projection and erasure decoding |
| Public key `to_bytes` | — | `12.409 ms` | Median of 10 Elias–Fano serializations |
| Public key `from_bytes` | — | `20.345 ms` | Median of 10 Elias–Fano deserializations |

---

## Quick Start

Requires Python 3.11+ (`numpy`, `scipy`, `reedsolo`).

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
```

Rust quick start, from the repository root:

```sh
cargo test --release --manifest-path rust/Cargo.toml
cargo run --release --manifest-path rust/Cargo.toml --example bench
python experiments/rust_interop.py
```

The example uses fixed seeds for reproducibility.

```python
import numpy as np
from isograph import (
    HARDENED_NOISE_RATE,
    RMRSCodec,
    compile_sender_cache,
    decrypt_gf2,
    encrypt_gf2,
    keygen_hardened_gf2,
)

codec = RMRSCodec(40, erasure_radius=7)
pk, sk = keygen_hardened_gf2(seed=101)
rng = np.random.default_rng(42)

payload = b"0123456789abcdef"  # 16-byte payload
ct = encrypt_gf2(payload, pk, codec.nsym, noise_rate=HARDENED_NOISE_RATE, rng=rng, codec=codec)
recovered, corrections = decrypt_gf2(ct, sk, codec.nsym, codec=codec)
assert recovered == payload

# Optional: cache R1 @ P_tilde for repeated encryption to the same recipient
cache = compile_sender_cache(pk)
ct_cached = encrypt_gf2(payload, pk, codec.nsym, noise_rate=HARDENED_NOISE_RATE, rng=np.random.default_rng(42), codec=codec, sender_cache=cache)
assert ct_cached.tobytes() == ct.tobytes()
assert decrypt_gf2(ct_cached, sk, codec.nsym, codec=codec)[0] == payload
```

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`python/src/`](python/src/) | Core `GF(2)` PKE, graph sampling, codecs, `ISOG` v1 wire codec, sizing, diagnostics, and archived constructions |
| [`rust/`](rust/) | Native `ISOG` v1 codec, key generation, encryption, and the release benchmark |
| [`experiments/`](experiments/) | Active and archived experiment runners, the [Rust interop check](experiments/rust_interop.py), and the [checked-in telemetry snapshot](experiments/results.jsonl) |
| [`python/tests/`](python/tests/) | `pytest` suite covering coding, graph invariants, PKE round trips, wire bytes, and audit math |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Cryptanalytic models, scaling results, design probes, and run provenance |

## License

[MIT](LICENSE)
