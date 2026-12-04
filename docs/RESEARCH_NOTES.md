# Isograph — the linear planted-cover result

Isograph is a public-key encryption research prototype based on sparse binary matrices with planted parity checks. The current research baseline uses girth-six host repair, seeded message injection, and Reed–Muller–Reed–Solomon decoding with erasures. Its packed public key is **820.32 KiB** and its ciphertext is **13.78 KiB** for a 16-byte payload. The experiments establish correctness at tested parameters and measure selected forms of leakage. The 128-bit sizing target is a work-factor estimate, and concrete security remains unestablished. The lab uses deterministic seeds for reproducibility.

## Construction

The public matrix $H\in\mathbb F_2^{m\times n}$ has $d=3$ nonzero entries per row and balanced column degrees. Each of the $L$ secret checks selects a disjoint set of $k$ rows whose sum vanishes. Within one selected set, each participating column occurs twice. The indicator vectors of these sets form $V\in\mathbb F_2^{L\times m}$, with $VH=0$.

An outer Reed–Solomon code and an inner binary code map the payload to $M\in\mathbb F_2^L$. The public injection matrix $U$ satisfies $VU=I_L$. With a uniform binary mask $x$ and independent Bernoulli noise $e$ at rate $\eta$, encryption and secret projection give

$$
C=Hx+UM+e,\qquad VC=M+Ve.
$$

The parity of $k$ independent noise bits flips with probability $p=(1-(1-2\eta)^k)/2$. Disjoint check supports give independent projected errors under this noise model. The original decoder uses exact minimum-distance decoding of shortened Golay $(20,8,8)$ words followed by Reed–Solomon decoding. The frontier baseline uses a length-32 RM$(1,5)$ inner code and an outer RS$(40,22)$ code over $\mathbb F_{64}$. It erases any inner word farther than seven bits from the nearest codeword. [Binary implementation](../python/src/isograph/pke_gf2.py) · [Golay codec](../python/src/isograph/coding_gf2.py) · [RM–RS codec](../python/src/isograph/coding_highnoise.py)

### Seeded injection

Key generation expands a 32-byte seed with SHAKE-256 into $R\in\mathbb F_2^{m\times L}$, retries until $W=VR$ is invertible, and publishes the seed and $W^{-1}$. The encryptor applies $R(W^{-1}M)$, which preserves $VU=I_L$ and leaves the projected noise distribution unchanged. The packed injection representation costs 32 bytes plus $L^2$ bits rounded up to a whole byte. Before the cycle-rate correction, at $n=2048$, $m=8192$, and $L=240$, the paired dense and compressed runs both decoded 98/100 trials. Their packed public keys were 279,552 and 41,024 bytes.

For an ideal uniformly random $R$ conditioned on $VR$ being invertible, $U=RW^{-1}$ is uniform over the matrices with $VU=I_L$, and $W$ is independently uniform over the invertible matrices. This follows from the bijection $(U,W)\mapsto UW$. The implementation reveals the seed used to generate $R$. The uniform-matrix identity establishes the idealized distribution, while the security of the seed-revealing construction depends on its own argument. The joint spectral tests measure row localization on $[H\mid U]$ and $[H\mid R]$. [Binary implementation](../python/src/isograph/pke_gf2.py) · [Joint spectral audit](../python/src/isograph/audit/spectral.py) · [Historical run data](../results/experiments.jsonl)

## What the audits found

### Weighted covers over GF(256)

Flat holonomy scores cycles whose alternating product of edge-weight ratios is one. In the historical $d=6$ matched even-cover run, six-cycle holonomy had AUROC **0.994**. In the $d=3$, $m/n=8$ matched even-cover instance, four-cycle holonomy had global AUROC **0.527**, yet **14 of the 16** rows with a positive score were planted. That is **87.5% precision** against a **12.5% planted fraction**. This is why the binary branch became the baseline and the audit reports tail precision alongside global AUROC. [Holonomy scoring](../python/src/isograph/audit/holonomy.py) · [Historical run data](../results/experiments.jsonl)

### Spectral observations

In the historical GF(256) matched triple-cover sweep, the non-backtracking outlier approached the reference bulk edge as $m/n$ grew. Six-cycle localization persisted at the highest ratio. These are finite-size observations from one key per regime. The audit removes the trivial uniform non-backtracking mode and uses $((d-1)(c-1))^{1/4}$ as the reference bulk radius for column degree $c$.

| $m/n$ | Nontrivial Hashimoto modulus / reference bulk radius | Hashimoto row AUROC | Six-cycle row AUROC |
| ---: | ---: | ---: | ---: |
| 2 | 2.318 / 1.778 | 0.926 | 0.899 |
| 4 | 2.520 / 2.166 | 0.659 | 0.750 |
| 8 | 2.605 / 2.604 | 0.612 | 0.634 |

[Spectral audit](../python/src/isograph/audit/spectral.py) · [Historical sweep](../results/experiments.jsonl)

### Binary four-cycle correction

The leading-order background count per row in a random biregular graph is $(d-1)^2(c-1)^2/(2m)$. The binary matching rule uses the resulting approximation $\lambda_{\mathrm{doubles}}=k(d-1)^2(2c-3)/(4m)$ for the number of injected double edges per planted block. The earlier $d(d-1)$ factor made this rate 1.5 times larger at $d=3$. At $n=2400$, $m=9600$, $k=24$, and $L=60$, the mean target changed from **0.07875 to 0.05250**.

The audit used the same five key seeds before and after the change, with **15%** of rows labeled planted. Precision is the fraction of planted rows among the selected rows.

| Four-cycle metric | Before | Corrected | Null control |
| --- | ---: | ---: | ---: |
| Mean precision among the 96 highest-scoring rows | 20.6% | **14.6%** | 15.0% |
| Highest top-1% precision across five keys | 29.2% | **17.7%** | 17.7% |
| Mean precision among rows with a positive score | 18.9% | **14.8%** | 14.7% |

After the correction, mean joint-$U$ AUROC was **0.5069** for dense injection and **0.5082** for compressed injection, with **0.5048** on the null control. Dense and compressed keys both decoded the same **86/100** ciphertexts at $\eta=0.006$ with the shorter RS(3,1) outer code. That decoding rate is specific to this audit's coding parameters. The near-null four-cycle result covers these keys and this detector. It leaves general planted-support recovery and ciphertext security open. [Binary matching rule](../python/src/isograph/pke_gf2.py) · [Sparse audit](../python/experiments/gf2_lab.py) · [Experiment log](../results/experiments.jsonl) · [Short-cycle asymptotics](https://doi.org/10.37236/1819)

### Exact cycle counts at the frontier

The completed three-key run used $n=28{,}230$, $m=112{,}920$, $d=3$, $k=64$, and $L=1{,}280$, with 72.55% of rows planted. The diagnostics count simple bipartite cycles of length 6, 8, or 10 through sampled adjacent row pairs. Each key was scored using 400 planted anchors and known block labels. Random labels on the null keys yielded only a handful of positive pairs per key, so their pairwise AUROCs are noisy. The average same-block fraction among neighboring rows of planted anchors was about 9.1%.

| Host setting | 8-cycle AUROC | Mean 8-cycles, same block / other | 10-cycle AUROC | Mean 10-cycles, same block / other |
| --- | ---: | ---: | ---: | ---: |
| g3 | 0.545 | 0.161 / 0.065 | 0.543 | 1.564 / 1.374 |
| g5 | 0.499 | 0.056 / 0.060 | 0.540 | 1.558 / 1.382 |
| g6 | 0.501 | 0.068 / 0.065 | 0.496 | 1.358 / 1.380 |

The cycle-horizon estimate guided the audit. At fixed degrees and cycle length, a sparse random-graph approximation puts the ambient count per neighboring row pair on a $1/n$ scale. An unfiltered random cubic host contributes on a $1/k$ scale inside a planted block. At the tested dimensions, the estimates were 0.0629 ambient 8-cycles and 1.383 ambient 10-cycles per neighboring pair. The null run measured 0.063 and 1.383. That agreement supports the approximation at this operating point. The g3 and g5 scores show measurable localization in the sampled keys, while g6 brought these scores close to chance. The audit leaves higher-order structure and cryptographic security open. [Cycle diagnostics](../python/src/isograph/audit/nb_cycles.py) · [Completed frontier records](../results/experiments.jsonl) · [Short-cycle asymptotics](https://doi.org/10.37236/1819)

## Research baseline and footprint

Use `keygen_frontier_gf2(seed=101)` for the compressed g6 baseline and `RMRSCodec(40, erasure_radius=7)` with its encrypt and decrypt calls. Repair enforces girth at least six on the simple host before double-edge matching. After matching, **1,277–1,279 of 1,280** blocks per key were free of simple 3-, 4-, and 5-cycles. **1,265–1,268** also had no parallel edges. The seed-101 live run verified $VH=0$ and $V(RW^{-1})=I_L$, decoded one noiseless and **10/10 noisy** ciphertexts, and measured **9.01 s** key generation, **161 ms** maximum encryption, and **1 ms** maximum decryption. [Baseline key generator](../python/src/isograph/pke_gf2.py) · [Audit runner](../python/experiments/frontier_audit.py) · [Completed run](../results/experiments.jsonl)

The BSC model counts the exact probability of each RM outcome (correct, erasure, or wrong), then evaluates the RS correction-radius tail. Radius seven increases the supported projected BER for RS$(40,22)$ from **12.95% to 13.52%** at the $2^{-40}$ modeled failure target. At the tested frontier, the channel noise rate is about **0.246%** before projection. The live sample verifies the implementation at that operating point. The small failure probabilities come from the model.

| Modeled failure target | Codec | $(n,m,k)$ | Planted rows | Packed public key | Packed ciphertext |
| --- | --- | --- | ---: | ---: | ---: |
| $2^{-40}$ | RM–RS$(40,22)$, radius 7 | (28,230; 112,920; 64) | 72.55% | **820.32 KiB** | **13.78 KiB** |
| $2^{-64}$ | RM–RS$(48,22)$, radius 7 | (28,425; 113,700; 64) | 86.46% | **912.60 KiB** | **13.88 KiB** |

The second row is a sizing result. Both rows use amortized Dumer-style work estimates and the background-stub feasibility check. Each odd-degree column must reserve a background stub because planting consumes its stubs in pairs. [Erasure-tail model](../python/src/isograph/coding_highnoise.py) · [Parity-constrained sizing](../python/src/isograph/audit/bp_frontier.py) · [Finite-length ISD estimator](../python/src/isograph/audit/dumer_isd.py)

### Historical sizing

The original Golay sizing model uses the exact Golay symbol error probability under the binary symmetric channel and the binomial probability that the RS correction radius is exceeded. For a $b$-bit payload, the public ciphertext code has rank at most $n+b$ since the encoded message is linear in the payload. The model uses that rank bound for ciphertext decoding and $n+L$ as the full-key dimension proxy. The historical 128-bit trial-count target applied heuristic estimates to key recovery and ciphertext decoding, including a fixed 0.85 multiplier on the low-weight Prange exponent. The table retains those earlier figures for comparison.

The smallest packed public keys in the sweep for a 16-byte payload used RS(64,16), $L=1280$, $m/n=3$, and $k=164$.

| Modeled decoding-failure target | $n$ | $m$ | Projected BER | Packed public key | Packed ciphertext |
| --- | ---: | ---: | ---: | ---: | ---: |
| $2^{-40}$ | 141,276 | 423,828 | 9.03% | **2.924 MiB** | **51.7 KiB** |
| $2^{-64}$ | 182,795 | 548,385 | 7.13% | **3.725 MiB** | **66.9 KiB** |

The injection representation is about 200 KiB in both rows. Most of the packed key is $H$. Under the same code and 9.03% *marginal* BER, the two-overlap square binary Dual-LPN model gives **2.951 MiB / 1,511 KiB**, and the asymmetric model gives **26.227 MiB / 168 KiB**. Matrix noise correlations leave block failure outside this comparison. The Dual-LPN layout uses a fixed-weight proxy, so the sizes do not establish equal concrete security. [Isograph sizing](../python/src/isograph/audit/sizing.py) · [ISD model](../python/src/isograph/audit/isd.py) · [Dual-LPN sizing](../python/src/isograph/audit/dual_lpn_sizing.py)

At a fixed aspect ratio, the modeled key-recovery trial exponent scales with $k$, so the security proxy requires $k=\Omega(\lambda)$ for a $\lambda$-bit target. To keep the projected BER bounded away from $1/2$, the single-parity decoder needs $\eta=O(1/k)$. The modeled ciphertext trial exponent scales with $m\eta$ when the information-set fraction stays fixed. Together these assumptions require $m=\Omega(\lambda^2)$ **within this model**. The calculation applies to the one-shot parity decoder and the stated trial-count proxies.

## Iterative sub-dual experiments

The random LDPC decoder probe used block length 4,000 with weight-80 checks. At noise 0.008, normalized min-sum decoded **10/20** blocks at variable degree 12 and **15/20** at degree 16. The product-graph experiments showed additional structure. Column mixing lowered the Laplacian score on the sampled HGP instance and raised its Hashimoto and Kikuchi scores.

The planted and random decoding models have different distance constraints. Every public column of $H$ lies in $\ker V$, so a weight-16 column provides two error patterns with the same syndrome whenever they differ by that column. Under Bernoulli noise at rate 0.0048, one such column alone gives a block-error lower bound of roughly $2^{-49}$ for a syndrome-only decoder. These results constrain the tested sparse constructions and their projected operating points. [LDPC probe](../python/src/isograph/audit/bp_frontier.py) · [Product-graph audit](../python/experiments/complex_lab.py)

## Scope of the nonlinear discussion

For the simple lift that adds one independent, uncancelled nonlinear term per check row, let $q$ be the probability that the term is one. The parity bias over $k$ rows is $(1-2q)^k$. Constant $q$ gives exponentially small bias and requires on the order of the inverse squared bias in independent observations to reach a fixed signal-to-noise ratio. Making $q=O(1/k)$ retains decoder bias but also gives a low-error public linear approximation. Its security would still depend on the distribution and correlations of the residuals.

Pairwise cancellation of monomials has a different issue. Repeated monomials can become a public signal if the background rarely repeats them. With one quadratic term per row, linearizing the terms that appear introduces at most $m$ auxiliary coordinates. These observations constrain the proposed lifts. A general impossibility result for nonlinear planted covers would require a broader argument. [Bogdanov, Kothari and Rosen, IACR ePrint 2023/1049](https://eprint.iacr.org/2023/1049) · [Open Cryptology mirror](https://opencryptology.org/2023/1049) · [Błasiok, Lou, Rosen and Sudan on easy noisy XOR instances](https://arxiv.org/abs/2604.04188)

## Repository layout

- `python/` contains the installable reference package, graph and coding audits, experiment runners, and fast pytest suite. Historical GF(256) and product-graph designs live under `isograph.legacy`.
- `results/` contains the [historical telemetry snapshot](../results/experiments.jsonl). New runs append to the checkout's ignored `logs/` directory.
- `vectors/` is reserved for [cross-language known-answer tests](../vectors/README.md). A sibling `rust/` workspace can be added when the native core begins.

## Reproduction

Run from the repository root. The recorded environment used Python 3.13.1, NumPy 2.3.3, SciPy 1.16.2, and reedsolo 1.7.0.

```sh
python -m pip install -e "./python[dev]"
python -m pytest -v python/tests
python python/experiments/gf2_lab.py --sparse
python python/experiments/gf2_lab.py
python python/experiments/gf256_lab.py
python -m isograph.audit.dual_lpn_sizing
python python/experiments/frontier_audit.py
```

The [checked-in snapshot](../results/experiments.jsonl) preserves the historical runs. Those runs reflect the sampler and runner in use at the time. The current frontier runner performs live g6 decoding on each seed. The completed run cited below performed live decoding on seed 101. Use the run IDs to locate the corresponding measurements.

| Experiment | Run ID |
| --- | --- |
| Historical GF(256) $d=4$ and $d=6$ runs | `20261204T051615Z_3cab0d` |
| Historical GF(256) ratio sweep | `20261204T052636Z_1fa2f5` |
| Five-seed binary compression benchmark before the cycle-rate correction | `20261204T061707Z_69ee0e` |
| Binary 15% planted-row audit before correction | `20261204T063053Z_950ab4` |
| Binary 15% planted-row audit after correction | `20261204T064120Z_a635a8` |
| Dual-LPN sizing comparison with the payload-rank correction | `20261204T063155Z_29ff97` |
| Random LDPC decoder probe and Dumer frontier | `20261204T070912Z_d1f533` |
| Sparse product-graph comparison | `20261204T071047Z_ae468c` |
| Erasure and parity-constrained sizing | `20261204T075025Z_6d5838` |
| Completed three-seed frontier audit | `20261204T081227Z_b73f66` |
