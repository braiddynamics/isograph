# Security Assumptions

Isograph is a research prototype. Its concrete security rests on four explicit boundaries:

1. **Cryptographic assumptions:** The PKE's IND-CPA reduction relies on 3-Sparse LPN and the Planted Bethe Cover assumption for the joint public-key distribution $\mathcal{D}_{\mathrm{pk}}$, including $(r_{\mathrm{seed}}, \tilde{P})$. The FO-KEM's classical IND-CCA2 reduction models the encryption expander as a fourth independent random oracle and accounts for seed collisions, exact worst-case correctness under fresh noise, and independent-coin ciphertext spreadness. The hardness of the joint public-key distribution remains an open assumption.
2. **Classical and quantum estimates:** The classical cross-check uses `CryptographicEstimators` 2.1.1 with bit-operation and word-operation results reported separately. The small-instance Kikuchi and XOR-SAT experiments measure structural effects. The quantum analysis reports quadratic work factors for all three presets and considers the open question of quartic Kikuchi speedups on planted covers (`arXiv:2406.19378`, `arXiv:2607.29672`).
3. **Compiled-binary side-channel boundary:** Compiled `x86_64-unknown-linux-gnu` `--release` online operations (`encrypt`, `decrypt_ct`, `encaps`, `decaps`) pass all 48 Valgrind Timecop checks (0 errors from 0 contexts, enforced in CI) and all 12 DudeCT Welch $t$-tests ($\max |t| \le 2.57 < 4.5$), with `zeroize` on drop. Offline key generation and the Python reference implementation are not constant-time.
4. **Machine-checked deterministic theorems:** Structural graph-kernel, projection, $\Omega(\lambda^2)$ scaling, wire-codec, and $\mathbb{F}_{64}$ constant-time arithmetic theorems are proved in Lean 4.36.0 + Mathlib ([`formal/`](../formal/), 70 audited theorems, zero `sorry`s, standard axioms only).

This document describes Isograph v0.6. The 50-key structural audit below covers Ephemeral and Static, with one repeated-byte seed `[s, s, ..., s]` for each `s` from 101 through 150. Static256 has a separate three-seed structural check. The audit scripts are [`experiments/phase4_multikey_audit.py`](../experiments/phase4_multikey_audit.py), [`experiments/kikuchi_component_audit.py`](../experiments/kikuchi_component_audit.py), [`experiments/independent_estimator_audit.py`](../experiments/independent_estimator_audit.py), [`experiments/active_cryptanalysis_audit.py`](../experiments/active_cryptanalysis_audit.py), and [`experiments/sub_gv_sat_audit.py`](../experiments/sub_gv_sat_audit.py).

## Public-key distribution

`keygen_preset` samples a public key from a distribution `D_pk` that depends on the preset.

| Parameter | Ephemeral | Static | Static256 |
| :--- | :--- | :--- | :--- |
| Preset ID | 1 | 2 | 3 |
| (n, m, d, c, k, L) | (38,510; 154,040; 3; 12; 88; 1,280) | (45,494; 181,976; 3; 12; 100; 1,536) | (221,366; 885,464; 3; 12; 196; 3,840) |
| Payload | 16 bytes | 16 bytes | 32 bytes |
| Codec | `RM(1,5)-RS(40,22)` | `RM(1,5)-RS(48,22)` | Two `RM(1,5)-RS(60,22)` blocks |
| `eta` | 0.0017885 | 0.0015633 | 0.0006985086 |
| Modeled DFR | `9.093e-13 < 2^-40` | `5.386e-20 < 2^-64` | `2.939e-39 < 2^-128` |
| `ISOG` version and size | v1, 577,095 B | v1, 692,598 B | v2, 3,887,449 B |
| Packed ciphertext | 19,255 B | 22,747 B | 110,683 B |
| `ISGS` v1 PKE secret key | 450,576 B | 614,416 B | 3,010,576 B |
| `ISGK` v1 KEM secret key | 1,027,747 B | 1,307,090 B | 6,898,101 B |

All three presets satisfy `m * d = n * c` and `L * k < m`. Each outer `RS` symbol uses 32 inner-code bits with erasure radius 7. Thus `L = 32 * rs_n_out` for Ephemeral and Static and `L = 64 * rs_n_out` for Static256. Static256 encodes and decodes the two 16-byte halves separately with 38 parity symbols per outer block and combines the validity masks.

The sampler that emits `D_pk` is the following, in order.

1. Draw a balanced column-degree budget: every column has degree `c = 12`, and the `L` planted blocks receive their stubs from a weighted Fenwick tree so that the remaining budget can still fill the background rows.
2. Draw a uniform Fisher–Yates row permutation and split it into `L` contiguous blocks of `k` rows plus a background tail.
3. Draw a 32-byte `host_master_seed` from the outer SHAKE-256 stream.
4. For each block index, sample a cubic host from `XofRng` keyed by the domain `Isograph Host Block v1`, the master seed, and the block index. Retry up to 16 times. Each try repairs a simple host toward girth 8 for at most 2,400 steps when `k <= 128` and 4,800 steps when `k > 128`, injects a Poisson number of matched double edges, and accepts the host only when it is connected and non-bipartite.
5. Place the accepted host on the Fenwick-chosen columns, then pair the background stubs with the outer stream.
6. Sort the public rows into canonical lexicographic order and apply the inverse permutation to the secret row sets. After this sort, each secret block is stored in ascending row order.

The injection factor is the pair `(r_seed, P_tilde)`. `r_seed` is 32 bytes. `R_1` is the 6-sparse matrix in `F_2^{m × 2L}` expanded from that seed by SHAKE-256. `P_tilde` is uniform in the affine solution space of `V R_1 P_tilde = G_ECC`, where `G_ECC` is the binary generator of the preset's RM–RS code and `V` is the secret check matrix. Encryption of the preset-width payload `mu`, with a uniform mask `x` and independent Bernoulli noise `e` of rate `eta`, is

```math
C = Hx \oplus R_1\tilde{P}\mu \oplus e \pmod 2.
```

The secret checks satisfy `VH = 0` over `F_2`, so `VC = G_ECC mu ⊕ Ve`.

## KEM and wire formats

The encodings below use little-endian integer fields. See [the wire implementation](../rust/src/wire.rs) and the manuscript's wire layout for validation details.

| Format | Layout and limits |
| :--- | :--- |
| `ISOG` v1 | Ephemeral and Static. Supports `n <= 65,535` and 16-byte payload rows. |
| `ISOG` v2 | Static256. Supports `n <= 2,000,000` and 32-byte payload rows. The Static256 public key is 3,887,449 B. |
| `ISGS` v1 | 16-byte header (magic, version, `k`, `L`, `n`, `m`), then `L * k` little-endian `u32` row indices. The decoder guards `m <= 8,000,000`. |
| `ISGK` v1 | 8-byte header (magic, version, preset ID `1..=3`, reserved zero), 32-byte rejection seed, 32-byte public-key digest, `u32` public-key length, then `ISOG` and `ISGS` bytes. The decoder checks the digest and preset consistency. |
| Packed ciphertext | `ceil(m / 8)` bytes with bit `i` at bit position `i % 8` of byte `i / 8`. Static256 uses 110,683 B. |

Both `ISOG` versions use a 16-byte header (magic, version, `d1`, `L`, `n`, `m`), the 32-byte injection seed, `2L` payload-width rows of `P_tilde`, then the fixed-length Elias-Fano graph. For Ephemeral, Static, and Static256, the factors consume 40,960 B, 49,152 B, and 245,760 B, respectively. The graphs consume 536,087 B, 643,398 B, and 3,641,641 B, and use 25, 26, and 30 low bits per rank.

The KEM is an implicit-rejection Fujisaki–Okamoto transform. The domain strings are `Isograph FO G v1`, `Isograph FO H v1`, and `Isograph FO J v1`, each terminated by a zero byte. `G` expands the public-key digest and the preset-width message into an encryption seed and a 32-byte `k_bar`. The shared secret is SHAKE-256 of `FO_H || k_bar || ct`. Decapsulation always computes the rejection value SHAKE-256 of `FO_J || z || ct`, re-encrypts the recovered message, and compares that ciphertext with the input in constant time. On any failure, including a decode failure, the returned secret is the rejection value.

## Attack proxies and empirical distinguishers

The Dumer rows use the amortized elimination model and a prefix list cost. Let `b` denote the payload width in bits (128 for Ephemeral and Static; 256 for Static256). Key recovery searches for one of `L` weight-`k` checks in a dual of dimension `m - n - b`. Ciphertext decoding searches for a noise vector of weight `round(eta * m)` in a code of length `m` and dimension `n + b`. Peeling uses one random retention of half the columns, the 2-core of the induced graph, and a residual Dumer solve. The analytical peeling number is the minimum of that model over a grid of retention fractions. The Kikuchi state count is the closed-form planted threshold `ell*`, not a proof that search stops there. Phase 1 degree counting on the ephemeral graph finds that the exact 3-XOR degree crosses 1 at `ell = 9` rather than at the closed-form `ell* = 10`.

| Model or test | Ephemeral | Static |
| :--- | ---: | ---: |
| Dual key-recovery Dumer ISD (log2) | 181.74 | 205.89 |
| Ciphertext Dumer ISD (log2) | 128.22 | 132.00 |
| Analytical peeling + residual ISD (log2) | 143.16 at `q = 0.52` | 161.79 at `q = 0.51` |
| 50-key empirical core at `alpha = 0.50` | `(14841.8, 15599.9)` vs model `(14852.2, 15617.3)` | `(17534.0, 18433.9)` vs model `(17545.7, 18449.6)` |
| Empirical peeling work from those cores (log2) | 143.89 | 162.30 |
| Planted blocks fully retained | 0/50 | 0/50 |
| Legacy Kikuchi `ell*` and log2 state count | 10 and 128.84 | 11 and 143.31 |
| Ambient 3-sparse normalized Kikuchi | `ell_amb = 2441.62`, log2 `C(n, 2442) = 13118.97` | `ell_amb = 2879.22`, log2 `C(n, 2879) = 15476.49` |
| Balanced 4-clause local BFS, seed 101 | 0/200 planted searches hit the 400-node cap at `ell ∈ {6, 7, 8}` | not measured |

The Category-1 50-key audit, with 128 hosts sampled on every key, gave the following distinguisher scores. A score near one half is an uninformative rank test. Intervals are the minimum and maximum across the reported keys or hosts.

| Distinguisher | Ephemeral | Static |
| :--- | :--- | :--- |
| Wire length, degree 12, ascending lexical rows, `VH = 0` | 50/50, no duplicate adjacent triple | 50/50, no duplicate adjacent triple |
| `V T = G_ECC` on the first 5 keys | 5/5 | 5/5 |
| Host girth, 6400 hosts | mean 7.924, range `[2, 8]` | mean 7.930, range `[2, 8]` |
| Fraction of sampled hosts with a parallel edge | mean 0.0127, range `[0, 0.0469]` | mean 0.0117, range `[0, 0.0469]` |
| Host 8-cycles | mean 24.365, range `[11, 41]` | mean 22.837, range `[9, 44]` |
| Implied global 16-cycle excess `z` against `sigma_16 = sqrt(22^8 / 16)` | mean 0.533, range `[0.518, 0.553]` | mean 0.599, range `[0.576, 0.625]` |
| Per-edge 16-cycle SNR | mean `1.37e-4` | mean `1.33e-4` |
| `T` row-weight AUROC, 50 keys | mean 0.4999, range `[0.4958, 0.5031]` | mean 0.4997, range `[0.4955, 0.5031]` |
| Combinadic rank KS, planted vs background | median `p = 0.160`, `3/50` with `p < 0.01` | median `p = 0.271`, `5/50` with `p < 0.01` |
| Rank-gap KS against 10 degree-matched nulls | mean `p = 0.654`, range `[0.087, 0.987]` | mean `p = 0.654`, range `[0.056, 0.989]` |
| Adjacent `T` overlap AUROC, first 10 keys | mean 0.4997, range `[0.4984, 0.5013]` | mean 0.5001, range `[0.4993, 0.5010]` |
| Normalized `[H \| T]` top singular-vector AUROC | mean 0.4992, range `[0.4959, 0.5031]` | mean 0.4994, range `[0.4955, 0.5024]` |
| Normalized `[H \| T]` bottom singular-vector AUROC | mean 0.5002, range `[0.4986, 0.5024]` | mean 0.4989, range `[0.4965, 0.5018]` |
| `NB6` / `NB8` / `NB10` AUROC, 200 anchors on the first 10 keys | 0.5005 / 0.4996 / 0.4982 | 0.4997 / 0.5008 / 0.5004 |

The weight, overlap, singular-vector, and non-backtracking scores sit within about `0.005` of one half on average. The combinadic two-sample KS is a different statement. At `p < 0.01` the nominal false-positive count on 50 independent keys is about `0.5`. The audit records 3 ephemeral keys and 5 static keys under that line. The median `p`-values stay well above `0.01`, and the rank-gap comparison with degree-matched null graphs does not put any key under `0.01`. The large rank samples make this KS sensitive to a very small distributional shift. That tail is a calibration warning, not a recovered secret.

The separate Static256 three-seed check found degree 12 on every column, no duplicate triples, `VH = 0`, `VT = G_ECC`, and no cycles below girth 8 in the simple hosts. The expected parallel-edge fraction is 0.464%, and the implied 16-cycle excess is `z = 1.57`.

## CryptographicEstimators Cross-Check and Quantum Kikuchi

The Category-1 cross-check uses [`experiments/independent_estimator_audit.py`](../experiments/independent_estimator_audit.py) with `CryptographicEstimators` 2.1.1 (Classic McEliece 348864 sanity check: `MayOzerov = 140.80` bits, memory `86.59`). On the reported Category-1 surfaces, optimal memory is at most 49.59 bits, so neither a 60-bit nor an 80-bit cap binds. For Category-1 ciphertext ISD, the higher-depth representation algorithms estimate 0.05 to 0.11 bits more work than Stern.

| Attack Surface | Preset | Internal ($\log_2$) | `SDEst` `bit=1` (mem) | `SDEst` `bit=0` | Best Algo | Delta (`bit=1`) |
| :--- | :--- | ---: | ---: | ---: | :--- | ---: |
| Ciphertext ISD (`K = n + 128`) | Ephemeral | 128.22 | **143.01** (45.71) | 125.77 | `Stern` | +14.79 |
| Ciphertext ISD (`K = n + 128`) | Static | 132.00 | **146.80** (46.43) | 129.32 | `Stern` | +14.80 |
| Dual key recovery (`nsol = log2 L`) | Ephemeral | 181.74 | **188.39** (48.87) | n/a | `Stern` | +6.65 |
| Dual key recovery (`nsol = log2 L`) | Static | 205.89 | **212.11** (49.59) | n/a | `Stern` | +6.22 |
| Peeling analytical (`q = 0.52 / 0.51`) | Ephemeral / Static | 143.16 / 161.79 | **160.71 / 180.45** | n/a | `Stern` | +17.55 / +18.66 |
| Peeling empirical (`alpha = 0.50`) | Ephemeral / Static | 143.89 / 162.30 | **163.94 / 182.67** | n/a | `Stern` | +20.05 / +20.37 |
| Ciphertext ISD (`K = n + 256`) | Static256 | 272.39 | **287.97** | 268.22 | SD min | +15.58 |
| Dual key recovery | Static256 | 399.94 | **405.73** | 385.97 | SD min | +5.79 |
| Peeling sweep | Static256 | 312.47 | **331.89** | 316.80 | Algebra at `q = 0.48` for `bit=1` | +19.42 |

For Ephemeral and Static, replacing the inner amortized Dumer solver with `SDEstimator` shifts the peeling sweep optimum (`q = 0.46..0.62`) down to the zero-kernel algebraic point `q* = 0.48` (`156.95` bits Ephemeral, `176.25` bits Static), still `+13.8` to `+14.5` bits above Isograph's internal peeling proxies. The same Category-1 sparse-LPN analysis reports: fixed-ciphertext pooled-sample GE requires `147.17` / `150.90` bits (sparse $O(3n^2)$ GE), BKW requires $\ge 2^{4814}$ / $2^{5687}$ samples, and $m / n^{3/2} = 0.0204$ / $0.0188 \ll 1$.

For Static256, the `bit=0` peeling minimum is Stern at `q = 0.52`. Fixed-ciphertext sparse and dense Gaussian elimination estimates are 294.46 and 306.48 bits, and fresh-ciphertext sparse elimination is 260.52 bits. The BKW model gives depth 9 and block exponent 24,596. The bias-useful dual weight is 4,958, versus a Gilbert-Varshamov weight of 36,974, and the sum-of-squares sample-density ratio is 0.00850.

| Quantum Work-Factor Model | Ephemeral ($\log_2$) | Static ($\log_2$) | Notes |
| :--- | ---: | ---: | :--- |
| Quantum CT ISD (`0.5x` internal / `0.5x SDEst` / `0.58x` KT / Q-Prange) | 64.11 / 71.50 / 82.94 / 105.22 | 66.00 / 73.40 / 85.14 / 107.54 | $\ge 64$ bits |
| Quantum Key-Recovery ISD (`0.5x` Dual / `0.5x` Peeling `SDEst`) | 94.19 / 80.36 | 106.06 / 90.22 | $\ge 64$ bits |
| Ambient 3-sparse Kikuchi (`ell_amb = 2442 / 2879`), Quadratic / Quartic | 6559.49 / 3279.74 | 7738.25 / 3869.12 | All reported estimates exceed 3,200 bits |
| Planted NC Kikuchi (`ell* = 10 / 11`), Quadratic (`0.5x`) | 64.42 | 71.65 | **Static** $\ge 64$ |
| Planted NC Kikuchi tightened (`ell = 9 / 10`), Quadratic (`0.5x`) | **58.30** *(59.32)* | 65.50 | **Static** is conservative quantum preset |
| Planted NC Kikuchi (`ell* = 10 / 11`), **Quartic (`0.25x`, `arXiv:2607.29672`)** | **32.21** *(29.15 at $\ell=9$)* | **35.83** *(32.75 at $\ell=10$)* | **Open warning ($< 64$ bits)** |

The Static256 model gives ciphertext estimates of 143.99 for half-scaled estimator ISD, 167.02 for Kachigar-Tillich, and 183.67 for quantum Prange, all in log2 operations. The dual and peeling estimates are 202.87 and 165.95. Ambient ciphertext Kikuchi gives 37,479.66 quadratic and 18,739.83 hypothetical quartic bits. Planted non-commuting Kikuchi gives 139.16 and 69.58 bits, or 132.32 and 66.16 bits at the tightened degree. The manuscript uses model-specific comparisons of 128 quadratic bits and 64 hypothetical quartic bits for Static256.

If a quartic quantum Kikuchi speedup (`arXiv:2406.19378`, `arXiv:2607.29672`) were to apply to planted non-commuting covers, reaching $\ge 64$ quartic bits ($\ge 256$ classical Kikuchi state bits) with $m = 4n \ge 1.25 Lk$ would require $n \ge 92{,}800, k \ge 208$ (Ephemeral $L=1280$) or $n \ge 105{,}600, k \ge 196$ (Static $L=1536$). For Static256, a 128-bit quartic target at `c = 12` and `k = 254` would require `n = 130,001,412` and 3.10 GiB for the graph alone, beyond the wire limit.

## Active Small-Instance Cryptanalysis (Exact Kikuchi Spectra & CryptoMiniSat XOR-SAT)

* **Exact Kikuchi spectra ([`experiments/active_cryptanalysis_audit.py`](../experiments/active_cryptanalysis_audit.py)):** On normalized $K_3^{\mathrm{bal}}$ ($n \in \{48, 60\}$, $c \in \{6, 9, 12\}$), eigenvector localization onto planted blocks tracks the non-commuting branching parameter $\beta_3^{\mathrm{bal}}$ rather than raw degree: at $k=8$ ($\beta_3 = 1.898 > 1$), $\max_{j \in \{2,3,4\}} \mathrm{AUROC}(v_j^2) \in [0.608, 0.668]$; at $k=12$ (raw degree $1.235 > 1$, $\beta_3 = 0.984 < 1$), $v_2$ AUROC drops to `0.508–0.550`; at $k=16$ ($\beta_3 = 0.661$) and across all $\ell=2$ operators ($K_2^{\mathrm{bal}}$, $M_2^{(3)}$), no outlier gap or localization appears.
* **Sub-GV unique-cover CryptoMiniSat 5.18.1 ladders ([`experiments/sub_gv_sat_audit.py`](../experiments/sub_gv_sat_audit.py)):** At $c=6, n=36k, m=72k, L=1$ ($E[N_k] \le 0.106$; nulls 100% `UNSAT` on solved rungs), median solve time jumps $68.7\times$ from $k=4$ (`0.20s`, `5/5` solved) to $k=6$ (`13.73s`, `5/5` solved, uncensored slope `3.05` $\log_2(\text{s})/k$; censored fit `1.96` $\log_2(\text{s})/k$), and hits the 45s timeout wall at $k \ge 8$ (`1/5` at $k=8$, `0/5` at $k=10, 12$), matching unstructured planted even covers (`0.42s` $\to$ `15.24s` $\to$ `0/5` at $k=8$). At full degree $c=12, n=180k, m=720k$, CryptoMiniSat solved `0/3` within 60 s even at $k=4$ (`1/3` at $k=6, L=20$).
* **High-power paired $(H, T_{\mathrm{sparse}})$ vs. $(H, T_{\mathrm{dense}})$ ablation (`d_msg = 24`, 12 matched seeds/rung, 30s limit):** On exact target-block recovery $V_0$, `T_sparse` never outperformed `T_dense` (`12/12` vs `12/12` at $k=6$, $p=0.129$; `4/12` vs `12/12` at $k=8$, $p=0.021$ in favor of `T_dense`; `0/12` vs `0/12` at $k=10, 12$). At $k=10, 12$, `T_sparse` yielded `6/12` and `7/12` accidental covers (`V0 = 0/12`, $p=0.031, 0.016$) solely because the toy scaling had $2L = 16 < d_{\mathrm{msg}} = 24$, capping $\operatorname{rank}(T_{\mathrm{sparse}}) \le 16$ versus $\operatorname{rank}(T_{\mathrm{dense}}) = 24$; across the production presets, $2L$ is 2,560, 3,072, or 7,680 for a 128- or 256-bit payload, so the inner dimension does not cap the payload rank.

## Side-channel boundary

The Rust online operations `encrypt`, `decrypt_ct`, `encaps`, and `decaps` are written without secret-dependent branches or secret-indexed tables and wipe secret state on drop with `zeroize`. On compiled `x86_64-unknown-linux-gnu` `--release` binaries (`rustc 1.100.1`, Valgrind 3.22.0):

* **Valgrind Memcheck Timecop ([`rust/examples/ct_valgrind.rs`](../rust/examples/ct_valgrind.rs)):** An initial audit caught **19,856 errors across 115 contexts** in `codec::decode_for_ct` where LLVM lowered source-level bitwise masks in `gf_mul_ct`, `ct_mask_u8`, `select_u8`, `select_usize`, `rm_decode`, and `berlekamp_ct`'s `saturating_sub` into conditional jumps (`test; je`) and `cmov` instructions. Adding `core::hint::black_box` value barriers and replacing `saturating_sub` with `ct_lt_bit(step + erase_count, nsym)` eliminated all errors: the full 48-check audit (16 online checks per preset across all three presets) passes with **0 errors from 0 contexts** (with a verified positive-control `--self-test`), enforced in CI ([`.github/workflows/ct-valgrind.yml`](../.github/workflows/ct-valgrind.yml)). Note that `core::hint::black_box` is verified empirically on compiled binaries rather than being a formal Rust language-level constant-time guarantee.
* **DudeCT statistical timing ([`rust/examples/ct_dudect.rs`](../rust/examples/ct_dudect.rs)):** Each preset has four tests covering decrypt, decapsulation with a one-bit corruption or random ciphertext, and encrypt. Ephemeral and Static use 4,000 trials per class, and Static256 uses 500. All 12 Welch $t$-tests pass with $\max |t| \le 2.57 < 4.5$ across raw and upper-tail percentile crops. The Static256 maximum is 2.28.

Offline key generation is not constant-time. Host sampling, girth repair, the Poisson matcher, the connectivity guard, and the `GF(2)` solver all reject and branch on secret intermediate values. The Python package is a reference for analysis and interoperation and is not constant-time.

## Formal verification

Deterministic structural, projection, scaling, wire-codec, and constant-time $\mathbb{F}_{64}$ arithmetic theorems are machine-checked in Lean 4.36.0 + Mathlib v4.36.0 under [`formal/`](../formal/) (5 modules, 70 audited theorems, zero `sorry`s, standard axioms `propext`/`Quot.sound`/`Classical.choice` only; verified via `lake build && lake env lean CheckAxioms.lean`).

The same 70 theorems apply unchanged to all three presets. The graph, projection, and scaling proofs are dimension-polymorphic, the wire-codec results hold over arbitrary natural dimensions, and the field proofs cover the `GF(64)` arithmetic reused by both Static256 blocks.

## Reproduction and interoperability

The default `cli` feature provides `isograph keygen`, `encaps`, `decaps`, `inspect`, and `bench`. Enable `--features hazmat` for seeded APIs and the Cargo examples (bench, interop, Timecop, and DudeCT) or `rust/tests/kat.rs`. The release Rust suite includes 37 unit tests, the known-answer integration test, and one doctest. The Python suite contains 79 tests. The [frozen vectors](../kat/isograph_kat_v1.json) cover all three presets and both public-key versions. For commands, see the [README](../README.md#quick-start) and [Computational Supplement, Section S1](../paper/supplement.pdf).

## Open questions

The following points remain unresolved.

* There is no reduction showing that the sparse-factored pair `(r_seed, P_tilde)` is indistinguishable from an idealized affine solution, or that `D_pk` is indistinguishable from a uniform `(3, 12)`-biregular graph with an independent injection.
* Whether a spectral Kikuchi algorithm or a quartic quantum Kikuchi speedup (`arXiv:2406.19378`, `arXiv:2607.29672`) can be realized against the planted girth-8 non-commuting cover remains open; if so, planted covers would need to scale to $k \gtrsim 196\text{–}208, n \gtrsim 92{,}800\text{–}105{,}600$ to reach $\ge 64$ quartic quantum bits in the Category-1 examples. The Static256 estimate clears that model-specific comparison.
* `core::hint::black_box` constant-time barriers are verified per target/compiler via Valgrind Timecop CI on `x86_64-unknown-linux-gnu`; non-x86 architectures (e.g., `aarch64`) have not yet been audited under Valgrind.
