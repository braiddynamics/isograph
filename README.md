# Isograph

Isograph is an experimental binary public-key encryption prototype built on sparse graphs with planted parity checks. The sparse-factored research preset encrypts a 16-byte payload with an **18.80 KiB packed ciphertext** and a **566.55 KiB modeled Elias–Fano public key**.

**Research use only.** Concrete security remains unestablished. The 128-bit sizing target comes from a work-factor model, and the Python reference implementation has no constant-time guarantee.

## Why Isograph?

Isograph explores whether sparse planted graphs can reduce the footprint of unstructured binary public-key encryption. Its balanced incidence matrix and sparse seeded injection let the prototype test graph structure and encryption cost independently. Disjoint checks give independent projected errors under a binary symmetric channel (BSC), allowing a finite-length decoding failure calculation.

| Scheme | Structure | Public key | Ciphertext | Status |
| --- | --- | ---: | ---: | --- |
| ML-KEM-512 | Module lattices | 0.78 KiB | 0.75 KiB | NIST standard |
| HQC-1 (HQC-128) | Quasi-cyclic code | 2.19 KiB | 4.33 KiB | Selected for NIST standardization |
| FrodoKEM-640 | Unstructured LWE | 9.39 KiB | 9.52 KiB | ISO/IEC standard |
| Classic McEliece 348864 | Binary Goppa code | 255.00 KiB | 0.09 KiB | NIST fourth-round candidate |
| **Isograph sparse-factored RM–RS** | **Sparse binary planted covers** | **942.61 KiB flat / 566.55 KiB modeled Elias–Fano** | **18.80 KiB** | **PKE prototype** |
| Dual-LPN, square two-overlap | Unstructured binary LPN | ~3,022 KiB | ~1,511 KiB | Sizing model |

The table compares packed sizes for selected Category 1 references and experimental designs. The Python preset sorts rows canonically. An Elias–Fano serializer remains future work. The Dual-LPN row uses a historical Golay–RS comparison at 9.03% marginal bit error rate. [ML-KEM specification](https://csrc.nist.gov/pubs/fips/203/final) · [HQC v5.1 specification](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) · [NIST HQC selection](https://csrc.nist.gov/News/2025/hqc-announced-as-a-4th-round-selection) · [FrodoKEM parameter sets](https://frodokem.org/files/FrodoKEM_standard_proposal_20250929.pdf#page=16) · [ISO/IEC amendment](https://www.iso.org/standard/86890.html) · [Classic McEliece parameter sets](https://classic.mceliece.org/impl.html) · [Sizing details](docs/RESEARCH_NOTES.md)

## How it works

1. **Plant parity checks.** Key generation repairs each cubic host to girth eight before motif matching, checks connectedness and non-bipartiteness afterwards, and sorts the public rows. Each touched column occurs twice in its block, so the disjoint checks satisfy $VH=0$.
2. **Factor the injection.** A 32-byte SHAKE-256 seed generates a sparse matrix $R_1$ with six entries per row. Key generation samples $\tilde P$ subject to $(VR_1)\tilde P=G_{\mathrm{ECC}}$, the binary RM–RS generator.
3. **Encrypt.** For payload bits $\mu$, random mask $x$, and binary noise $e$, compute $C=Hx\oplus R_1\tilde P\mu\oplus e$. A returning sender can cache $R_1\tilde P$ for this public key.
4. **Project and decode.** The receiver computes $VC=G_{\mathrm{ECC}}\mu\oplus Ve$. Fast Walsh–Hadamard decoding handles the 32-bit inner words and marks words farther than seven bits from a codeword as erasures for Reed–Solomon decoding.

## Baseline parameters

The sparse-factored preset uses $(n,m,k,L)=(38\,510,154\,040,88,1\,280)$, RM(1,5)–RS(40,22), and radius seven. `HARDENED_NOISE_RATE` is `0.0017885`, just below the modeled $2^{-40}$ decoding-failure cutoff. The graph is 73.12% planted. The earlier g6 preset remains available as `keygen_frontier_gf2`. [Sizing and run provenance](docs/RESEARCH_NOTES.md)

## Quick start

Requires Python 3.11 or later. From the repository root, install the package and run the tests.

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
```

This example uses fixed seeds to reproduce a noisy round trip.

```python
import numpy as np
from isograph import HARDENED_NOISE_RATE, RMRSCodec, decrypt_gf2, encrypt_gf2, keygen_hardened_gf2

codec = RMRSCodec(40, erasure_radius=7)
pk, sk = keygen_hardened_gf2(seed=101)
rng = np.random.default_rng(42)

payload = b"0123456789abcdef"
ciphertext = encrypt_gf2(payload, pk, codec.nsym, noise_rate=HARDENED_NOISE_RATE, rng=rng, codec=codec)
recovered, corrections = decrypt_gf2(ciphertext, sk, codec.nsym, codec=codec)

assert recovered == payload
```

## Research findings

- **Sparse-core modeling changed the baseline.** For the earlier $k=64$ tuple, the analytical peeling proxy gives 105.31 log₂ bit operations with 128 extra equations. Kikuchi state count is a sizing proxy with no established security interpretation for this key distribution.
- **Girth eight held in the live sample.** All 32 sampled matched hosts retained girth eight. One of the 12 pilot hosts fell below girth eight after matching, so the repair guarantee applies before matching.
- **Cached encryption skips SHAKE expansion.** Cold expansion consumed **1,850.42 KiB** of SHAKE output and generated **1,865.50 KiB** including unused buffer output. Cold and cached encryption produced identical ciphertexts, and all 21 seed-101 round trips decoded.

The full audit chronology, negative results, reproduction commands, sizing assumptions, and run IDs are in the [research notes](docs/RESEARCH_NOTES.md).

## Repository layout

| Path | Contents |
| --- | --- |
| [`python/src/isograph/`](python/src/isograph/) | Reference PKE, codecs, and research diagnostics |
| [`python/experiments/`](python/experiments/) | Benchmark and audit runners |
| [`python/tests/`](python/tests/) | Unit and property tests |
| [`results/experiments.jsonl`](results/experiments.jsonl) | Recorded experiments |
| [`vectors/`](vectors/README.md) | Reserved for cross-language known-answer tests |

The roadmap is to port the core sampler and codec to `rust/crates/isograph-core`, freeze a wire format with cross-language known-answer tests, and evaluate whether the construction meets the assumptions for a Fujisaki–Okamoto KEM.

## License

[MIT](LICENSE)
