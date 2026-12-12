# Isograph Research Notes

> **Historical Archive (through v0.5/v0.6):** This document is an archived design and experiment log recording earlier milestones, ruled-out constructions, and telemetry provenance through Isograph v0.5/v0.6. For the current **Isograph v0.8** baseline—featuring Poisson $`C_4 + C_6`$ compensation, exact constant-weight noise ($`e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}`$), variable-parity sparse message injection ($`d_1 \in \{15, 16\}`$), the 9-layer assurance stack, and the unified Lean 4.36.0 + `hax` formalization—see [`README.md`](../README.md), [`docs/SECURITY_ASSUMPTIONS.md`](SECURITY_ASSUMPTIONS.md), and [`paper/isograph.pdf`](../paper/isograph.pdf).

Isograph is a research prototype for binary public-key encryption with sparse planted parity checks. The current reference point is the girth-eight, sparse-factored RM–RS preset. The measurements establish correctness for tested instances. The sizing estimates and graph diagnostics describe particular models and statistics. Concrete security remains open.

## Current Baseline

### Sparse-factored girth-eight preset

The reference implementation uses $`c=12`$, $`k=88`$, girth-eight repair, and $`(n,m,k,L)=(38\,510,154\,040,88,1\,280)`$. At 73.12% planting, it leaves more background rows than the 90.54%-planted $`c=10`$ point. Under the analytical model, its estimated peeling work rises from 128.14 to 143.16 bits on the same grid, a gain of about 15 bits within that model. At the exported noise rate of 0.0017885, the modeled DFR is $`9.09306\times10^{-13}`$ and the ciphertext ISD proxy gives 128.22 bits. The current preset costs 942.61 KiB under flat packing and 563.57 KiB as an `ISOG` v1 public key, and has an 18.80 KiB packed ciphertext. [Injection implementation](../python/src/pke.py)

The public graph is $`(3,12)`$-regular. Each of the $`L`$ disjoint secret checks touches each of its participating columns twice, giving $`VH=0`$ over $`\mathbb{F}_2`$. The sampler repairs each simple cubic host to girth eight before motif matching, checks the resulting host, and sorts the public rows lexicographically. The secret row indices follow the same permutation.

A 32-byte seed expands through SHAKE-256 to a matrix $`R_1\in\mathbb{F}_2^{m\times2L}`$ with six entries per row. The public binary factor $`\tilde P\in\mathbb{F}_2^{2L\times128}`$ occupies 40 KiB when packed. The factor is sampled subject to $`VR_1\tilde P=G_{\rm ECC}`$, where $`G_{\rm ECC}`$ is the binary generator of radius-seven RM(1,5)–RS(40,22). For a 128-bit payload $`\mu`$, a uniform mask $`x`$, and independent Bernoulli errors $`e`$,

```math
C=Hx\oplus R_1\tilde P\mu\oplus e,\qquad VC=G_{\rm ECC}\mu\oplus Ve.
```

The published public key is the fixed-length `ISOG` v1 encoding in the next section. [Wire codec](../python/src/wire.py) · [Rust wire codec](../rust/src/wire.rs)

### Seed-101 reference measurements

The full seed-101 key took 34.59 seconds and all 1,280 blocks passed the connectivity and non-bipartiteness checks. The runner also verified canonical row order and both projection identities.

The seed-101 run consumed 1,850.42 KiB of SHAKE output on a cold start and generated 1,865.50 KiB including unused buffer output. A compiled sender cache took 0.422 seconds and skipped fresh SHAKE output per subsequent encryption. Median cold encryption, cached encryption, and decryption were 425.13, 30.15, and 1.44 ms. The one noiseless and 20 noisy trials all decoded, with byte-identical cold and cached ciphertexts.

The cache stores $`T=R_1\tilde P`$, a $`154{,}040\times128`$ binary matrix. In memory it uses 19,717,120 bytes (18.80 MiB) as a NumPy `uint8` array. Its bit-packed size is 2,464,640 bytes (2.35 MiB).

### `ISOG` v1 wire format

An `ISOG` v1 public key is 577,095 bytes: a 16-byte header (`ISOG`, version 1, `d1`, `L`, `n`, `m`), the 32-byte `R_1` seed, 40,960 bytes of `P̃` (`2,560` little-endian `u128` values), and 536,087 bytes of Elias–Fano graph. Each sorted row is the lexicographic combinadic rank of its three columns in a universe of $`C(38{,}510,3)=9{,}517{,}775{,}844{,}620`$. The low part keeps 25 bits per rank (481,375 bytes). The upper unary vector is 54,712 bytes. A packed ciphertext is 19,255 bytes. Python and Rust produce identical bytes for the same key. [Python codec](../python/src/wire.py) · [Rust codec](../rust/src/wire.rs)

Rust `--release` medians on seed 101, from `cargo run --release --manifest-path rust/Cargo.toml --example bench`:

| Operation | Trials | Median | Min |
| --- | ---: | ---: | ---: |
| Key generation | 3 | 906.804 ms | 906.133 ms |
| Public key `to_bytes` | 10 | 12.409 ms | — |
| Public key `from_bytes` | 10 | 20.345 ms | — |
| Sender cache | 10 | 8.788 ms | — |
| Cold encryption | 30 | 11.902 ms | 11.441 ms |
| Cached encryption | 30 | 3.856 ms | 3.816 ms |
| Decryption | 100 | 164.7 µs | — |

The interop runner loads that Rust public key in Python and writes the same 577,095 bytes back. The secret checks satisfy $`VH=0`$ and $`VR_1\tilde P=G_{\rm ECC}`$. Python decryption of the Rust ciphertext recovers `0123456789abcdef` with 0 corrections. Rust decryption of the Python ciphertext recovers `fedcba9876543210` with 1 correction. [Interop runner](../experiments/rust_interop.py)

### Dual presets, constant-time FO-KEM, and 50-key audit

Stage 3 froze two presets under the `ISOG` v1 public-key format and added secret-key (`ISGS` v1) and KEM secret-key (`ISGK` v1) encodings alongside an implicit-rejection Fujisaki-Okamoto KEM (`rust/src/kem.rs`). The ephemeral preset keeps `RS(40,22)` (`577,095` B public key, `19,255` B ciphertext, modeled DFR `9.093e-13 < 2^-40`). The static-key preset uses `(n, m, d, c, k, L) = (45,494, 181,976, 3, 12, 100, 1,536)` with `RS(48,22)` at `eta = 0.0015633` (`692,598` B public key, `22,747` B ciphertext, modeled DFR `5.386e-20 < 2^-64`). Per-block domain-separated host seeding (`Isograph Host Block v1`) enables `rayon` parallel host generation while keeping seeded key bytes bit-exact across thread counts. Online Rust operations (`encrypt`, `decrypt_ct`, `encaps`, `decaps`) use branchless `GF(64)` arithmetic, oblivious row projection, fixed-width `u32` Bernoulli noise, and `zeroize` on secret state.

Release medians on seed 101 (`cargo run --release --manifest-path rust/Cargo.toml --example bench`):

| Operation | Ephemeral | Static |
| :--- | ---: | ---: |
| Key generation (`rayon`) | 212.6 ms | 318.2 ms |
| Public key `to_bytes` / `from_bytes` | 2.31 ms / 17.87 ms | 2.72 ms / 21.28 ms |
| Sender cache | 10.49 ms | 11.96 ms |
| `kem::encaps` (cached / cold) | 2.86 ms / 12.16 ms | 3.27 ms / 14.63 ms |
| `kem::decaps` (cached / cold) | 3.84 ms / 13.29 ms | 4.76 ms / 16.00 ms |
| `pke::decrypt_ct` | 945.6 us | 1.30 ms |

A 50-key audit across seeds 101 through 150 on both presets confirmed 50/50 structural integrity, zero duplicate adjacent triples, close agreement between empirical and analytical 2-core peeling (`143.89` vs. `143.16` bits for ephemeral; `162.30` vs. `161.79` bits for static, with 0/50 planted blocks surviving at `alpha = 0.50`), and near-0.500 AUROCs across `T` row weights, adjacent `T` overlaps, normalized `[H | T]` singular vectors, and sampled `NB6/8/10` cycles. A separate balanced 4-clause Kikuchi percolation probe on ephemeral seed 101 recorded 0/200 planted starting tuples reaching the 400-node cap at levels 6, 7, and 8. Full definitions, tables, and open questions are documented in [Security assumptions](SECURITY_ASSUMPTIONS.md). [Phase 1 gate](../experiments/phase1_cryptanalysis.py) · [Kikuchi percolation probe](../experiments/kikuchi_component_audit.py) · [50-key audit](../experiments/phase4_multikey_audit.py)

### Pre-paper validation (v0.5: independent estimators, compiled-binary CT, active cryptanalysis, and Lean 4)

Four independent validation tracks audited the frozen presets without modifying wire formats or parameters:

* **Track 1 — Independent estimator & quantum audit ([`experiments/independent_estimator_audit.py`](../experiments/independent_estimator_audit.py)):** Under `cryptographic_estimators` 2.1.1 (`bit_complexities=1`), best classical ISD (`Stern`) yields `143.01` / `146.80` bits for ciphertext decoding (`+14.8` bits above internal amortized Dumer; `bit_complexities=0` word ops give `125.77` / `129.32`), `188.39` / `212.11` bits for multi-target dual key recovery (`+6.2` to `+6.7` bits), and `160.71` / `180.45` bits for analytical peeling + residual ISD (`156.95` / `176.25` at the shifted algebraic optimum `q* = 0.48`). Memory stays $`\le 49.6`$ bits across all surfaces (60/80-bit caps do not bind). Quantum scaling confirms **Static** stays $`\ge 65.5`$ bits under quadratic ISD and tightened Kikuchi, while flagging the open quartic Kikuchi question (`arXiv:2406.19378`, `arXiv:2607.29672`: `32.21` / `35.83` bits at $`\ell^*`$).
* **Track 2 — Compiled-binary constant-time verification ([`rust/examples/ct_valgrind.rs`](../rust/examples/ct_valgrind.rs), [`rust/examples/ct_dudect.rs`](../rust/examples/ct_dudect.rs)):** Valgrind Memcheck Timecop initially caught 19,856 errors across 115 contexts in `codec::decode_for_ct` where LLVM lowered source-level bitwise masks and `saturating_sub` into conditional jumps/`cmov`. Patching `decode_ct.rs` with `core::hint::black_box` barriers and branchless `ct_lt_bit(step + erase_count, nsym)` brought the 32-check audit across both presets to **0 errors from 0 contexts** (now gated in [`.github/workflows/ct-valgrind.yml`](../.github/workflows/ct-valgrind.yml)). All 8 DudeCT Welch $`t`$-tests (4,000 trials/class) passed with $`\max |t| \le 2.57 < 4.5`$.
* **Track 3 & 3B — Active small-instance cryptanalysis ([`experiments/active_cryptanalysis_audit.py`](../experiments/active_cryptanalysis_audit.py), [`experiments/sub_gv_sat_audit.py`](../experiments/sub_gv_sat_audit.py)):** Exact $`K_3^{\mathrm{bal}}`$ spectra show planted eigenvector localization tracks the non-commuting branching parameter $`\beta_3^{\mathrm{bal}} > 1`$ (`AUROC(max) = 0.608–0.668` at $`k=8, \beta_3=1.898`$; collapsing at $`k=12, \beta_3=0.984`$ despite raw degree $`1.235 > 1`$). In the sub-GV unique-cover CryptoMiniSat 5.18.1 ladder ($`c=6, n=36k, L=1`$), nulls are 100% `UNSAT`, planted solve time scales at `3.05` $`\log_2(\text{s})/k`$ ($`k=4 \to 6`$: `0.20s` $`\to`$ `13.73s`) and hits the 45s wall at $`k \ge 8`$; at $`c=12, n=180k`$, the solver times out `0/3` at 60s even at $`k=4`$. Paired `d_msg = 24` $`(H, T)`$ ablations (12 seeds/rung) show no target-block ($`V_0`$) recovery advantage for sparse-factored $`T = R_1\tilde{P}`$ over dense $`T_{\mathrm{dense}}`$ (with the accidental-cover difference at $`k=10, 12`$ traced to the toy rank cap $`2L = 16 < 24`$, absent in production where $`2L \ge 2560 \gg 128`$).
* **Track 4 — Lean 4 formalization ([`formal/`](../formal/)):** 5 modules, 70 audited theorems in Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry`s and standard axioms only, covering `GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, and `FieldCT`.

### Compressed girth-six milestone

The girth-six milestone is reproducible with `keygen_frontier_gf2(seed=101)` and `RMRSCodec(40, erasure_radius=7)`. Repair enforces girth at least six on the simple host before double-edge matching. After matching, **1,277–1,279 of 1,280** blocks per key were free of simple 3-, 4-, and 5-cycles. **1,265–1,268** also had no parallel edges. The seed-101 live run verified $`VH=0`$ and $`V(RW^{-1})=I_L`$, decoded one noiseless and **10/10 noisy** ciphertexts, and measured **9.01 s** key generation, **161 ms** maximum encryption, and **1 ms** maximum decryption. [Baseline key generator](../python/src/pke.py) · [Audit runner](../experiments/archive/frontier_g6.py) · [Completed run](../experiments/results.jsonl)

The BSC model counts the exact probability of each RM outcome (correct, erasure, or wrong), then evaluates the RS correction-radius tail. Radius seven increases the supported projected BER for RS $`(40,22)`$ from **12.95% to 13.52%** at the $`2^{-40}`$ modeled failure target. At that earlier test point, the channel noise rate is about **0.246%** before projection. The live sample verifies the implementation at that operating point. The small failure probabilities come from the model.

| Modeled failure target | Codec | $`(n,m,k)`$ | Planted rows | Packed public key | Packed ciphertext |
| --- | --- | --- | ---: | ---: | ---: |
| $`2^{-40}`$ | RM–RS $`(40,22)`$, radius 7 | (28,230; 112,920; 64) | 72.55% | **820.32 KiB** | **13.78 KiB** |
| $`2^{-64}`$ | RM–RS $`(48,22)`$, radius 7 | (28,425; 113,700; 64) | 86.46% | **912.60 KiB** | **13.88 KiB** |

The second row is a sizing result. Both rows use amortized Dumer-style work estimates and the background-stub feasibility check. Each odd-degree column must reserve a background stub because planting consumes its stubs in pairs. [Erasure-tail model](../python/src/codecs/rm_rs.py) · [Parity-constrained sizing](../python/src/sizing/frontier.py) · [Finite-length ISD estimator](../python/src/sizing/dumer.py)

The public matrix $`H\in\mathbb F_2^{m\times n}`$ has $`d=3`$ nonzero entries per row and balanced column degrees. Each of the $`L`$ secret checks selects a disjoint set of $`k`$ rows whose sum vanishes. Within one selected set, each participating column occurs twice. The indicator vectors of these sets form $`V\in\mathbb F_2^{L\times m}`$, with $`VH=0`$.

In the pre-factorization design an outer Reed–Solomon code and an inner binary code map the payload to $`M\in\mathbb F_2^L`$. The public injection matrix $`U`$ satisfies $`VU=I_L`$. With a uniform binary mask $`x`$ and independent Bernoulli noise $`e`$ at rate $`\eta`$, encryption and secret projection give

```math
C=Hx+UM+e,\qquad VC=M+Ve.
```

The parity of $`k`$ independent noise bits flips with probability $`p=(1-(1-2\eta)^k)/2`$. Disjoint check supports give independent projected errors under this noise model. The original decoder used exact minimum-distance decoding of shortened Golay $`(20,8,8)`$ words followed by Reed–Solomon decoding. The compressed g6 preset uses a length-32 RM $`(1,5)`$ inner code and an outer RS $`(40,22)`$ code over $`\mathbb F_{64}`$. It erases any inner word farther than seven bits from the nearest codeword. [Binary implementation](../python/src/pke.py) · [Golay codec](../python/src/codecs/golay.py) · [RM–RS codec](../python/src/codecs/rm_rs.py)

The compressed g6 key generator expands a 32-byte seed with SHAKE-256 into $`R\in\mathbb F_2^{m\times L}`$, retries until $`W=VR`$ is invertible, and publishes the seed and $`W^{-1}`$. The encryptor applies $`R(W^{-1}M)`$, which preserves $`VU=I_L`$ and leaves the projected noise distribution unchanged. The packed injection representation costs 32 bytes plus $`L^2`$ bits rounded up to a whole byte. Before the cycle-rate correction, at $`n=2048`$, $`m=8192`$, and $`L=240`$, the paired dense and compressed runs both decoded 98/100 trials. Their packed public keys were 279,552 and 41,024 bytes.

For an ideal uniformly random $`R`$ conditioned on $`VR`$ being invertible, $`U=RW^{-1}`$ is uniform over the matrices with $`VU=I_L`$, and $`W`$ is independently uniform over the invertible matrices. This follows from the bijection $`(U,W)\mapsto UW`$. The implementation reveals the seed used to generate $`R`$. The uniform-matrix identity establishes the idealized distribution, while the security of the seed-revealing construction depends on its own argument. The joint spectral tests measure row localization on $`[H\mid U]`$ and $`[H\mid R]`$. [Binary implementation](../python/src/pke.py) · [Joint spectral audit](../python/src/diagnostics/spectral.py) · [Historical run data](../experiments/results.jsonl)

## Cryptanalytic Models & Graph Audits

### Work-factor models

The finite-length amortized Dumer estimator models key search in a binary dual and ciphertext decoding with rank at most $`n+128`$ for the current 128-bit payload. The analytical column-puncturing and 2-core estimate uses expected residual dimensions and a model for the probability that the retained columns contain a planted block. The non-commuting Kikuchi calculation estimates the state count at a proposed planted branching threshold.

The analytical 2-core model gives 106.04 log₂ bit operations on the earlier $`k=64`$ preset before extra equations, 105.31 with 128 extra equations, and 99.45 with 1,280. These estimates combine expected core sizes with an optimistic residual solve and a multi-target survival approximation. The state count used for the non-commuting Kikuchi proxy is the size of a particular search space. Its relevance to concrete security and the bulk branching coefficient at $`c=10`$ remain open. The finite noise sweep and these additional checks characterize the tested models. [Sizing proxies](../python/src/sizing/peeling.py)

The smallest row count returned by the bounded $`2^{-40}`$ search used $`(n,m,k,L)=(38\,169,127\,230,90,1\,280)`$. The model gives 162.61 log₂ key ISD bit operations, 128.06 ciphertext ISD, 128.14 peeling, and 128.17 log₂ Kikuchi states. Refining the kept-column grid from steps of 0.01 to 0.001 brought the peeling result to 128.04. The small margin is sensitive to the model and grid. Live recovery work and sparse-factor security remain unverified.

### Cycle horizon across host repairs

The completed three-key run used $`n=28{,}230`$, $`m=112{,}920`$, $`d=3`$, $`k=64`$, and $`L=1{,}280`$, with 72.55% of rows planted. The diagnostics count simple bipartite cycles of length 6, 8, or 10 through sampled adjacent row pairs. Each key was scored using 400 planted anchors and known block labels. Random labels on the null keys yielded only a handful of positive pairs per key, so their pairwise AUROCs are noisy. The average same-block fraction among neighboring rows of planted anchors was about 9.1%.

| Host setting | 8-cycle AUROC | Mean 8-cycles, same block / other | 10-cycle AUROC | Mean 10-cycles, same block / other |
| --- | ---: | ---: | ---: | ---: |
| g3 | 0.545 | 0.161 / 0.065 | 0.543 | 1.564 / 1.374 |
| g5 | 0.499 | 0.056 / 0.060 | 0.540 | 1.558 / 1.382 |
| g6 | 0.501 | 0.068 / 0.065 | 0.496 | 1.358 / 1.380 |

The cycle-horizon estimate guided the audit. At fixed degrees and cycle length, a sparse random-graph approximation puts the ambient count per neighboring row pair on a $`1/n`$ scale. An unfiltered random cubic host contributes on a $`1/k`$ scale inside a planted block. At the tested dimensions, the estimates were 0.0629 ambient 8-cycles and 1.383 ambient 10-cycles per neighboring pair. The null run measured 0.063 and 1.383. That agreement supports the approximation at this operating point. The g3 and g5 scores show measurable localization in the sampled keys, while g6 brought these scores close to chance. The audit leaves higher-order structure and cryptographic security open. [Cycle diagnostics](../python/src/diagnostics/cycles.py) · [Completed frontier records](../experiments/results.jsonl) · [Short-cycle asymptotics](https://doi.org/10.37236/1819)

The initial $`c=10`$, $`k=90`$, girth-seven key took 20.49 seconds to generate in run `20261204T135724Z_29153f`. The audit verified connectedness, non-bipartiteness, and the $`VH=0`$ and $`V(R_1\tilde P)=G_{\mathrm{ECC}}`$ identities across that key. Of 32 sampled matched hosts, 31 retained girth seven. Sampled NB6/8/10 AUROCs were 0.499/0.502/0.488, and the top/bottom normalized spectral scores were 0.495/0.496. These are single-key diagnostics. [Host repair](../python/src/graphs.py)

At $`k=88`$, the 12-host pilots projected 32.3 seconds of host generation for girth seven and 44.0 seconds for girth eight. With girth-eight repair, the pilot observed zero host 6- and 7-cycles after matching, zeroing their direct contributions to the public 12- and 14-cycle trace proxies. One matched pilot host still fell below girth eight.

All 32 sampled matched hosts retained girth eight, with 0/0/785 host 6/7/8-cycles. Sampled NB6/8/10 AUROCs were 0.501/0.512/0.532, and top/bottom spectral AUROCs were 0.500/0.499. [Frontier runner](../experiments/hardened_frontier.py)

### Binary four-cycle matching correction

The leading-order background count per row in a random biregular graph is $`(d-1)^2(c-1)^2/(2m)`$. The binary matching rule uses the resulting approximation $`\lambda_{\mathrm{doubles}}=k(d-1)^2(2c-3)/(4m)`$ for the number of injected double edges per planted block. The earlier $`d(d-1)`$ factor made this rate 1.5 times larger at $`d=3`$. At $`n=2400`$, $`m=9600`$, $`k=24`$, and $`L=60`$, the mean target changed from **0.07875 to 0.05250**.

The audit used the same five key seeds before and after the change, with **15%** of rows labeled planted. Precision is the fraction of planted rows among the selected rows.

| Four-cycle metric | Before | Corrected | Null control |
| --- | ---: | ---: | ---: |
| Mean precision among the 96 highest-scoring rows | 20.6% | **14.6%** | 15.0% |
| Highest top-1% precision across five keys | 29.2% | **17.7%** | 17.7% |
| Mean precision among rows with a positive score | 18.9% | **14.8%** | 14.7% |

After the correction, mean joint-$`U`$ AUROC was **0.5069** for dense injection and **0.5082** for compressed injection, with **0.5048** on the null control. Dense and compressed keys both decoded the same **86/100** ciphertexts at $`\eta=0.006`$ with the shorter RS(3,1) outer code. That decoding rate is specific to this audit's coding parameters. The near-null four-cycle result covers these keys and this detector. It leaves general planted-support recovery and ciphertext security open. [Binary matching rule](../python/src/pke.py) · [Sparse audit](../experiments/archive/gf2_4cycle.py) · [Experiment log](../experiments/results.jsonl) · [Short-cycle asymptotics](https://doi.org/10.37236/1819)

### Period-two hosts and the post-matching guard

Before the guard, the census found 0 bipartite hosts among 1,280 repaired $`k=64`$ hosts sampled before motif matching. A separate realized $`k=24`$ key contained one bipartite block out of 40. Its known two-coloring gave exact signed cancellation over the reals. The measured top and bottom normalized spectral scores were close to those of the degree-matched controls. Recovery from the public key was outside that diagnostic.

Key generation now checks connectedness and non-bipartiteness after motif matching and caps retries at 16 attempts per block. In a connected host, real cancellation on its edges forces adjacent coefficients to have opposite signs and equal magnitudes. An odd cycle forces those coefficients to zero. Connectedness also rules out a proper nonempty subset of the host rows forming an even cover by itself. These statements concern relations supported within one planted block. [Host audit](../experiments/real_kernel.py) · [Graph predicate](../python/src/graphs.py) · [Key generation](../python/src/pke.py)

## Scaling Boundaries

### Single-projection scaling and disjoint packing

At a fixed aspect ratio, the modeled key-recovery trial exponent scales with $`k`$, so the security proxy requires $`k=\Omega(\lambda)`$ for a $`\lambda`$-bit target. To keep the projected BER bounded away from $`1/2`$, the single-parity decoder needs $`\eta=O(1/k)`$. The modeled ciphertext trial exponent scales with $`m\eta`$ when the information-set fraction stays fixed. Together these assumptions require $`m=\Omega(\lambda^2)`$ **within this model**. The calculation applies to the one-shot parity decoder and the stated trial-count proxies.

Disjoint checks also require $`Lk<m`$, and the graph must reserve background rows to absorb odd column-degree stubs. These constraints couple the code length to the minimum graph size.

### Noise and aspect-ratio sweep

The $`2^{-40}`$ failure sweep compared a BSC sphere-packing lower bound, Gallager random-coding achievability, and the modeled failure of repetition–RM–RS at 128-, 256-, and 512-bit work targets. The lowest modeled public-key × ciphertext products for RM–RS occurred at 15–18% projected BER, with no repetition. At $`m/n=4`$, freezing the raw noise rate at 0.00246 raised that product by 1.20×, 15.67×, and 521.95×, respectively. The best 512-bit work point with a fixed 256-bit payload used $`m/n=10/3`$ and required about 603 MiB of SHAKE output per encryption. These results describe a finite grid under the existing work-factor model.

The padded Elias–Fano budget for sorted combinadic rows gives 572.22 KiB for the earlier g6 public key, including seeded injection, versus 820.32 KiB with flat packing. The estimate covers storage. Canonical ordering changes the joint key distribution, which calls for separate security analysis. At $`k=64`$, the RS(40,22) modeled failure cutoff is about 0.0024575443 raw BER. The g6 example used 0.002457. [Sweep runner](../experiments/noise_scaling.py) · [Packing model](../python/src/sizing/packing.py)

The $`2^{-64}`$ search returned a smaller row count at $`(42\,048,140\,160,90,1\,536)`$ than the other $`2^{-64}`$ candidates in its bounds. That point is a sizing result. [Frontier runner](../experiments/hardened_frontier.py)

### Historical Golay–RS and Dual-LPN sizing

The original Golay sizing model uses the exact Golay symbol error probability under the binary symmetric channel and the binomial probability that the RS correction radius is exceeded. For a $`b`$-bit payload, the public ciphertext code has rank at most $`n+b`$ since the encoded message is linear in the payload. The model uses that rank bound for ciphertext decoding and $`n+L`$ as the full-key dimension proxy. The historical 128-bit trial-count target applied heuristic estimates to key recovery and ciphertext decoding, including a fixed 0.85 multiplier on the low-weight Prange exponent. The table retains those earlier figures for comparison.

The smallest packed public keys in the sweep for a 16-byte payload used RS(64,16), $`L=1280`$, $`m/n=3`$, and $`k=164`$.

| Modeled decoding-failure target | $`n`$ | $`m`$ | Projected BER | Packed public key | Packed ciphertext |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`2^{-40}`$ | 141,276 | 423,828 | 9.03% | **2.924 MiB** | **51.7 KiB** |
| $`2^{-64}`$ | 182,795 | 548,385 | 7.13% | **3.725 MiB** | **66.9 KiB** |

The injection representation is about 200 KiB in both rows. Most of the packed key is $`H`$. Under the same code and 9.03% *marginal* BER, the two-overlap square binary Dual-LPN model gives **2.951 MiB / 1,511 KiB**, and the asymmetric model gives **26.227 MiB / 168 KiB**. Matrix noise correlations leave block failure outside this comparison. The Dual-LPN layout uses a fixed-weight proxy, so the sizes do not establish equal concrete security. [Isograph sizing](../python/src/sizing/packing.py) · [ISD model](../python/src/sizing/baselines.py) · [Dual-LPN sizing](../python/src/sizing/dual_lpn.py)

## Ruled-Out Design Branches

### Weighted covers over GF(256)

Flat holonomy scores cycles whose alternating product of edge-weight ratios is one. In the historical $`d=6`$ matched even-cover run, six-cycle holonomy had AUROC **0.994**. In the $`d=3`$, $`m/n=8`$ matched even-cover instance, four-cycle holonomy had global AUROC **0.527**, yet **14 of the 16** rows with a positive score were planted. That is **87.5% precision** against a **12.5% planted fraction**. This is why the binary branch became the baseline and the audit reports tail precision alongside global AUROC. [Holonomy scoring](../python/src/diagnostics/holonomy.py) · [Historical run data](../experiments/results.jsonl)

In the historical GF(256) matched triple-cover sweep, the non-backtracking outlier approached the reference bulk edge as $`m/n`$ grew. Six-cycle localization persisted at the highest ratio. These are finite-size observations from one key per regime. The audit removes the trivial uniform non-backtracking mode and uses $`((d-1)(c-1))^{1/4}`$ as the reference bulk radius for column degree $`c`$.

| $`m/n`$ | Nontrivial Hashimoto modulus / reference bulk radius | Hashimoto row AUROC | Six-cycle row AUROC |
| ---: | ---: | ---: | ---: |
| 2 | 2.318 / 1.778 | 0.926 | 0.899 |
| 4 | 2.520 / 2.166 | 0.659 | 0.750 |
| 8 | 2.605 / 2.604 | 0.612 | 0.634 |

[Spectral audit](../python/src/diagnostics/spectral.py) · [Historical sweep](../experiments/results.jsonl)

### Iterative sub-dual LDPC and product graphs

The random LDPC decoder probe used block length 4,000 with weight-80 checks. At noise 0.008, normalized min-sum decoded **10/20** blocks at variable degree 12 and **15/20** at degree 16. The product-graph experiments showed additional structure. Column mixing lowered the Laplacian score on the sampled HGP instance and raised its Hashimoto and Kikuchi scores.

The planted and random decoding models have different distance constraints. Every public column of $`H`$ lies in $`\ker V`$, so a weight-16 column provides two error patterns with the same syndrome whenever they differ by that column. Under Bernoulli noise at rate 0.0048, one such column alone gives a block-error lower bound of roughly $`2^{-49}`$ for a syndrome-only decoder. These results constrain the tested sparse constructions and their projected operating points. [LDPC probe](../python/src/sizing/frontier.py) · [Product-graph audit](../experiments/archive/complexes.py)

### Nonlinear polynomial lifts

For the simple lift that adds one independent, uncancelled nonlinear term per check row, let $`q`$ be the probability that the term is one. The parity bias over $`k`$ rows is $`(1-2q)^k`$. Constant $`q`$ gives exponentially small bias and requires on the order of the inverse squared bias in independent observations to reach a fixed signal-to-noise ratio. Making $`q=O(1/k)`$ retains decoder bias but also gives a low-error public linear approximation. Its security would still depend on the distribution and correlations of the residuals.

Pairwise cancellation of monomials has a different issue. Repeated monomials can become a public signal if the background rarely repeats them. With one quadratic term per row, linearizing the terms that appear introduces at most $`m`$ auxiliary coordinates. These observations constrain the proposed lifts. A general impossibility result for nonlinear planted covers would require a broader argument. [Bogdanov, Kothari and Rosen, IACR ePrint 2023/1049](https://eprint.iacr.org/2023/1049) · [Open Cryptology mirror](https://opencryptology.org/2023/1049) · [Błasiok, Lou, Rosen and Sudan on easy noisy XOR instances](https://arxiv.org/abs/2604.04188)

### Mod-257 triple-cover probe

The sampled signed triple-covers canceled modulo 257 and had nonzero signed integer residuals. Projected ternary noise tracked the predicted standard deviation $`\sqrt{2k/3}`$. At $`k=96`$, exact convolution gave a bit-error probability of $`4.01\times10^{-17}`$. At fixed modulus the projected noise eventually approaches uniform as $`k`$ grows. The support diagnostics had modest 6-cycle separation at some ratios. The probe used the four-cycle-tuned sampler. Its storage table is a payload-scaled toy layout, and sparse-LWE hardness and the asymptotic size exponent remain unestimated. [Mod-257 probe](../experiments/archive/bethe_lwe.py)

## Reproduction & Telemetry Provenance

- `python/` contains the installable reference package, graph and coding audits, experiment runners, and fast pytest suite. Historical GF(256) and product-graph designs live under `isograph.archive`.
- `experiments/` contains the [historical telemetry snapshot](../experiments/results.jsonl). New runs append to the checkout's ignored `logs/runs.jsonl` file.

Run from the repository root. The recorded environment used Python 3.13.1, NumPy 2.3.3, SciPy 1.16.2, and reedsolo 1.7.0.

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
python experiments/archive/gf2_4cycle.py --sparse
python experiments/archive/gf2_4cycle.py
python experiments/archive/gf256_sweep.py
python -m isograph.sizing.dual_lpn
python experiments/archive/frontier_g6.py
python experiments/noise_scaling.py
python experiments/real_kernel.py
python experiments/archive/bethe_lwe.py
python experiments/hardened_frontier.py
```

The [checked-in snapshot](../experiments/results.jsonl) preserves the historical runs. Those runs reflect the sampler and runner in use at the time. The g6 frontier runner performs live decoding on each seed. The archived three-seed run performed live decoding on seed 101. Use the run IDs to locate the corresponding measurements.

| Experiment | Run ID |
| --- | --- |
| Historical GF(256) $`d=4`$ and $`d=6`$ runs | `20261204T051615Z_3cab0d` |
| Historical GF(256) ratio sweep | `20261204T052636Z_1fa2f5` |
| Five-seed binary compression benchmark before the cycle-rate correction | `20261204T061707Z_69ee0e` |
| Binary 15% planted-row audit before correction | `20261204T063053Z_950ab4` |
| Binary 15% planted-row audit after correction | `20261204T064120Z_a635a8` |
| Dual-LPN sizing comparison with the payload-rank correction | `20261204T063155Z_29ff97` |
| Random LDPC decoder probe and Dumer frontier | `20261204T070912Z_d1f533` |
| Sparse product-graph comparison | `20261204T071047Z_ae468c` |
| Erasure and parity-constrained sizing | `20261204T075025Z_6d5838` |
| Completed three-seed frontier audit | `20261204T081227Z_b73f66` |

The following later runs were recorded in local telemetry.

| Experiment | Run ID |
| --- | --- |
| Noise and aspect-ratio sweep | `20261204T120056Z_672cec` |
| Period-two audit before the guard | `20261204T123347Z_5f3680` |
| Mod-257 triple-cover probe | `20261204T123347Z_d53256` |
| Period-two audit with the guard | `20261204T124217Z_b90ad3` |
| Initial sparse-factored girth-seven frontier | `20261204T135724Z_29153f` |
| Selected sparse-factored girth-eight preset and full-key correctness | `20261204T141416Z_8ac30a` |
