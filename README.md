# Isograph

**A binary public-key encryption prototype built on sparse planted Bethe covers.**

Isograph encrypts a 16-byte payload using sparse binary matrices over $\mathbb{F}_2$ and concatenated Reed–Muller–Reed–Solomon decoding.

> **For research use only.**
> Concrete security is unestablished. Parameter sizing uses amortized Dumer ISD and 2-core peeling work estimates alongside non-commuting Kikuchi state counts. The Python implementation offers no constant-time guarantee.

---

## What It Is

1. **Plant high-girth parity checks.** The public matrix $H \in \mathbb{F}_2^{m \times n}$ represents a $(3,12)$-regular bipartite graph with lexicographically sorted rows. The secret matrix $V$ contains $L=1{,}280$ disjoint weight-88 checks. Key generation repairs each cubic host to girth eight before Poisson-matched four-cycle compensation and checks that the resulting host is connected and non-bipartite. Each touched column occurs twice within its block, so $VH=0$.
2. **Factor message injection.** A 32-byte `SHAKE-256` seed expands to $R_1 \in \mathbb{F}_2^{m \times 2L}$ with six nonzero entries per row. The packed 40 KiB factor $\tilde P \in \mathbb{F}_2^{2L \times 128}$ satisfies $VR_1\tilde P=G_{\mathrm{ECC}}$, the binary generator of the error-correcting code.
3. **Encrypt and decode with erasures.** Encryption computes $C=Hx\oplus R_1\tilde P\mu\oplus e$ with uniform mask $x\in\mathbb{F}_2^n$ and Bernoulli noise $e$. Decryption projects $VC=G_{\mathrm{ECC}}\mu\oplus Ve$ and uses the fast Walsh–Hadamard transform to decode each 32-bit `RM(1,5)` block. It marks words farther than seven bits from a codeword as erasures and recovers the payload with `RS(40,22)` over $\mathbb{F}_{64}$.

---

## Footprint & Comparison

| Scheme | Public-Key Structure | Public Key | Ciphertext | Status |
| :--- | :--- | ---: | ---: | :--- |
| **ML-KEM-512** | Module-LWE lattice | 0.78 KiB | 0.75 KiB | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | 2.19 KiB | 4.33 KiB | Selected for NIST standardization |
| **FrodoKEM-640** | Unstructured LWE lattice | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| **Classic McEliece 348864** | Algebraic binary Goppa code | 255.00 KiB | 0.09 KiB | NIST Round 4 |
| **Isograph** | **Sparse $\mathbb{F}_2$ covers** | **942.61 KiB** *(566.55 KiB modeled Elias–Fano)* | **18.80 KiB** | **Research prototype** |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | ~3,022 KiB | ~1,511 KiB | Sizing model |

*Isograph sizes reflect exact bit-packed flat storage of sorted $H$ plus `(seed, P̃)` (`942.61 KiB`) alongside a padded Elias–Fano packing estimate (`566.55 KiB`). The reference rows use selected Category 1 parameter sets. The Isograph and Dual-LPN rows use model-based sizing. [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) · [HQC](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [FrodoKEM](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [Classic McEliece](https://classic.mceliece.org/impl.html)*

---

## Parameters & Reference Performance

| Parameter / Metric | Value |
| :--- | :--- |
| Graph dimensions $(n, m, d, c)$ | $(38{,}510,\; 154{,}040,\; 3,\; 12)$ |
| Secret checks $(L, k)$ / planted rows | $(1{,}280,\; 88)$ / 73.12% |
| Codec / modeled DFR | `RM(1,5)–RS(40,22)`, erasure radius 7 / $9.09 \times 10^{-13}$ ($< 2^{-40}$) at $\eta = 0.0017885$ |
| Log₂ work estimates and state count | Key ISD `181.7` · 2-core peeling `143.2` · Kikuchi states `128.8` · ciphertext ISD `128.2` |
| Python reference timings *(seed 101)* | Keygen `34.6 s` · Cold encrypt `425 ms` (`1,850.42 KiB` SHAKE consumed) · Cached encrypt `30 ms` · Decrypt `1.4 ms` |

Returning senders can precompute $T=R_1\tilde{P}$ for a recipient. In the seed-101 run, `compile_sender_cache` takes 0.42 s and returns an 18.80 MiB `uint8` array with a 2.35 MiB bit-packed size. Cached encryption uses zero fresh SHAKE-256 bytes and gives byte-identical ciphertexts with the same encryption randomness.

---

## Quick Start

Requires Python 3.11+ (`numpy`, `scipy`, `reedsolo`).

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests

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
| --- | --- |
| [`python/src/isograph/`](python/src/isograph/) | Core $\mathbb{F}_2$ PKE, codecs, graph samplers, audit suite (`isograph.audit`), and archived negative-result branches (`isograph.legacy`) |
| [`python/experiments/`](python/experiments/) | Standalone experiment and diagnostic runners |
| [`python/tests/`](python/tests/) | 70-test `pytest` suite covering coding, graph invariants, PKE round trips, and audit math |
| [`docs/RESEARCH_NOTES.md`](docs/RESEARCH_NOTES.md) | Cryptanalytic models, scaling results, design probes, and run provenance |
| [`results/experiments.jsonl`](results/experiments.jsonl) | Checked-in JSONL telemetry snapshot for reproducible benchmarks |

## License

[MIT](LICENSE)
