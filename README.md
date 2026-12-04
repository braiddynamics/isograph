# Isograph

Isograph is an experimental binary public-key encryption prototype built on sparse graphs with planted parity checks. Its g6 baseline encrypts a 16-byte payload with an **820.32 KiB public key** and a **13.78 KiB ciphertext**.

**Research use only.** Concrete security remains unestablished. The 128-bit sizing target comes from a work-factor model, and the Python reference implementation has no constant-time guarantee.

## Why Isograph?

Isograph explores how much key and ciphertext size a sparse planted-graph construction can save over an unstructured binary Dual-LPN model. It uses a balanced binary incidence matrix and seeded message injection. Disjoint planted checks give independent projected noise under an independent binary symmetric channel (BSC) model, so the decoding failure rate can be calculated from the code and noise parameters.

| Scheme | Structure | Public key | Ciphertext | Status |
| --- | --- | ---: | ---: | --- |
| ML-KEM-512 | Module lattices | 0.78 KiB | 0.75 KiB | NIST standard |
| BIKE-L1 | Quasi-cyclic MDPC code | 1.50 KiB | 1.54 KiB | NIST fourth-round candidate |
| Classic McEliece 348864 | Binary Goppa code | 255.00 KiB | 0.09 KiB | NIST fourth-round candidate |
| **Isograph g6** | **Sparse binary planted covers** | **820.32 KiB** | **13.78 KiB** | **PKE prototype** |
| Dual-LPN, square two-overlap | Unstructured binary LPN | ~3,022 KiB | ~1,511 KiB | Sizing model |

These are packed sizes at selected parameter sets. Isograph and Dual-LPN use different work-factor models, and the Dual-LPN row comes from a historical Golay–RS comparison at 9.03% marginal bit error rate. [ML-KEM specification](https://csrc.nist.gov/pubs/fips/203/final) · [BIKE specification](https://bikesuite.org/files/v5.2/BIKE_Spec.2024.10.10.1.pdf) · [Classic McEliece parameter sets](https://classic.mceliece.org/impl.html) · [Sizing details](docs/RESEARCH_NOTES.md)

## How it works

1. **Plant parity checks.** The public matrix $H$ has three nonzero entries per row and balanced column degrees. Key generation builds each secret check from a cubic host repaired to girth at least six before four-cycle matching. Each column touched by a check occurs twice, so the disjoint checks collected in $V$ satisfy $VH=0$.
2. **Compress message injection.** Key generation expands a 32-byte SHAKE-256 seed into $R$ and publishes the seed and $W^{-1}$ for an invertible $W=VR$. The effective injection is $U=RW^{-1}$, so $VU=I$.
3. **Encrypt and decode.** A Reed–Muller–Reed–Solomon codec maps the payload to $M$. The encryptor produces $C=Hx\oplus R(W^{-1}M)\oplus e$ for a random mask $x$ and noise $e$. The receiver projects to $VC=M\oplus Ve$, then uses the fast Walsh–Hadamard transform to decode each 32-bit inner word. Words farther than seven bits from a codeword are marked as erasures for the outer Reed–Solomon decoder over $\mathbb F_{64}$.

## Baseline parameters

| Modeled decoding failure target | Codec | $(n,m,k,L)$ | Planted rows | Public key | Ciphertext |
| --- | --- | --- | ---: | ---: | ---: |
| $2^{-40}$, implemented preset | RM(1,5)–RS(40,22) | $(28\,230, 112\,920, 64, 1\,280)$ | 72.55% | 820.32 KiB | 13.78 KiB |
| $2^{-64}$, sizing result | RM(1,5)–RS(48,22) | $(28\,425, 113\,700, 64, 1\,536)$ | 86.46% | 912.60 KiB | 13.88 KiB |

The recorded seed-101 benchmark took **9.01 s** for key generation, with maximum encryption and decryption times of **161 ms** and **1 ms** across ten noisy round trips. A separate local profile attributed 86% of key generation time to host sampling and girth repair. [Run provenance](docs/RESEARCH_NOTES.md)

## Quick start

Requires Python 3.11 or later. From the repository root, install the package and run the tests.

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
```

This example uses fixed seeds to reproduce a noisy round trip.

```python
import numpy as np
from isograph import RMRSCodec, decrypt_gf2, encrypt_gf2, keygen_frontier_gf2

codec = RMRSCodec(40, erasure_radius=7)
pk, sk = keygen_frontier_gf2(seed=101)
rng = np.random.default_rng(42)

payload = b"0123456789abcdef"
ciphertext = encrypt_gf2(payload, pk, codec.nsym, noise_rate=0.00246, rng=rng, codec=codec)
recovered, corrections = decrypt_gf2(ciphertext, sk, codec.nsym, codec=codec)

assert recovered == payload
```

## Research findings

- **Binary covers remove the weighted holonomy signal.** An early $\mathbb F_{256}$ diagnostic identified planted rows with 87.5% precision in its positive-score tail, despite near-chance aggregate AUROC.
- **Girth repair reduced measured leakage.** At the current dimensions, the g3 and g5 controls had detectable 8- and 10-cycle signals, respectively. With g6 repair, the tested 6-, 8-, and 10-cycle scores were close to chance.
- **Single-projection decoding is the current baseline.** The sparse iterative decoding and nonlinear variants tested so far encountered distance, leakage, or sizing limits.

The full audit chronology, negative results, reproduction commands, sizing assumptions, and run IDs are in the [research notes](docs/RESEARCH_NOTES.md).

## Repository layout

| Path | Contents |
| --- | --- |
| [`python/src/isograph/`](python/src/isograph/) | Reference PKE, codecs, and research diagnostics |
| [`python/experiments/`](python/experiments/) | Benchmark and audit runners |
| [`python/tests/`](python/tests/) | Unit and property tests |
| [`results/experiments.jsonl`](results/experiments.jsonl) | Recorded experiments |
| [`vectors/`](vectors/README.md) | Reserved for cross-language known-answer tests |

The roadmap is to port the core sampler and codec to Rust, freeze a wire format with cross-language known-answer tests, and evaluate the requirements for a future KEM.

## License

[MIT](LICENSE)
