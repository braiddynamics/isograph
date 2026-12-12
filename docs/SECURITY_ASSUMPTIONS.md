# Security Assumptions (Isograph v0.8)

Isograph is a research prototype. Its concrete security rests on four explicit boundaries:

1. **Cryptographic assumptions:** The PKE's IND-CPA reduction relies on constant-weight 3-Sparse LPN ($`e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}`$) and the Planted Bethe Cover assumption for the joint public-key distribution $`\mathcal{D}_{\mathrm{pk}}`$, including $`(r_{\mathrm{seed}}, \tilde{P})`$. The FO-KEM's classical IND-CCA2 reduction models the encryption expander (`Isograph Encrypt v2\0`) as a fourth independent random oracle and accounts for seed collisions, exact worst-case correctness under constant-weight noise (with `fixed_weight_words_ct` TV distance $`< 2^{-162}`$), and unconditional ciphertext spreadness $`\binom{m}{w_{\mathrm{ct}}}^{-1}`$ (`2^{-3227.28}`, `2^{-3675.29}`, and `2^{-8031.06}`). Exact constant-weight noise eliminates offline noise-weight boosting (`FFP-NK`), and `Static` (`DFR < 2^-128.33`) now meets the standard $`\mathrm{DFR} < 2^{-128}`$ static IND-CCA2 target alongside `Static256` (`DFR < 2^-128.13`). The hardness of the joint public-key distribution remains an open assumption.
2. **Classical and quantum estimates:** The classical cross-check uses `CryptographicEstimators` 2.1.1 with `bit_complexities=1` and `bit_complexities=0` reported separately alongside sparse-`H`-aware ISD (`opt` Wiedemann / `Schur`), fixed-ciphertext sparse/dense Gaussian elimination, and separated Mode A (multi-target) vs. Mode B (single-target) 2-core peeling. The quantum analysis reports Grover `0.5x`, Kachigar-Tillich `0.58x`, Bernstein Q-Prange (`0.5 Tp + Tg`), exact ambient 3-sparse Kikuchi, and planted non-commuting Kikuchi (`ell*`, `ell*-1`, `ell*-2`), while highlighting the open question of hypothetical quartic (`0.25x`) Kikuchi speedups on planted covers (`arXiv:2406.19378`, `arXiv:2607.29672`).
3. **Implementation assurance & compiled-binary side-channel boundary:** The Rust crate enforces `#![forbid(unsafe_code)]` and passes a 9-layer automated assurance stack (`experiments/results/assurance.json`): `42/42` Rust tests, `80/80` Python unit + `3/3` interop tests, `cargo-audit` (0 advisories across 36 dependencies), Miri (`18/18` tests, 0 UB), AWS Kani CBMC (`17/17` MIR harnesses), Valgrind Timecop (`--self-test` positive control + `48/48` checks, 0 errors from 0 contexts on compiled `x86_64-unknown-linux-gnu` `--release` binaries), single-core pinned (`taskset -c 0`) WSL DudeCT (`12/12` pass, $`\max |t| = 2.15 < 4.5`$, shared scratch buffers), and 5-target `cargo-fuzz` (`26,563,115` execs, 0 crashes), with `zeroize` on drop. Key generation is **not** constant-time; because `Ephemeral` targets online per-session key generation, non-constant-time keygen is a live timing/cache side-channel vector in shared or multi-tenant environments requiring process/core isolation or a future constant-time keygen.
4. **Machine-checked deterministic theorems & Rust-to-Lean extraction:** In the unified [`formal/`](../formal/) Lean 4.36.0 + Mathlib v4.36.0 workspace, `Formal` proves **235 human-written theorems and lemmas** (`111` public, `124` private; `826` audited kernel declarations across **8 modules**) and `IsographCore` via Cryspen `hax` mechanically extracts **22 pure Rust functions** and proves **94 human-written verification theorems** (`44` public, `50` private; `768` audited kernel declarations across **17 modules** including `RMRange` and `RMWalsh`; `20` full functional equivalences including `fwht32_equiv`, `1` partial loop spec for `rm_decode`, `1` panic-freedom proof for `rm_masks`/`RM_MASKS`), all with **0 `sorry`** and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

This document describes **Isograph v0.8**. All quantitative tables are backed by `experiments/results/{sizing,baselines,benchmarks,structural_audit,xorsat_ablation,formal_audit,assurance}.json`.

## Public-key distribution

`keygen_preset` samples a public key from a distribution `D_pk` that depends on the preset.

| Parameter | Ephemeral | Static | Static256 |
| :--- | :--- | :--- | :--- |
| Preset ID | 1 | 2 | 3 |
| `(n, m, d, c, k, L)` | `(46,382; 185,528; 3; 12; 112; 1,408)` | `(59,032; 236,128; 3; 12; 112; 1,792)` | `(221,366; 885,464; 3; 12; 196; 3,840)` |
| Planted row fraction `Lk/m` | `85.00%` | `85.00%` | `85.00%` |
| Poisson `C_4` / `C_6` rates (`21k/m`, `40k/m`) | `0.01268` / `0.02415` | `0.00996` / `0.01897` | `0.00465` / `0.00885` |
| Sparse expander `R_1` (`2L`, `d1`) | `(2,816, {15, 16})` | `(3,584, {15, 16})` | `(7,680, {15, 16})` |
| Payload | 16 bytes | 16 bytes | 32 bytes |
| Codec | `RM(1,5)-RS(44,22)` | `RM(1,5)-RS(56,22)` | Two `RM(1,5)-RS(60,22)` blocks |
| Fixed noise weight `w_ct` (`w_ct/m`) | `302` (`0.001628`) | `338` (`0.001431`) | `682` (`0.000770`) |
| Tilted `log2 DFR_fixed` | `-48.35` (`< 2^-48.34`) | `-128.34` (`< 2^-128.33`) | `-128.14` (`< 2^-128.13`) |
| Spreadness `C(m, w_ct)^(-1)` | `2^-3227.28` | `2^-3675.29` | `2^-8031.06` |
| `ISOG` version and size | v1, `702,236 B` (`685.78 KiB`) | v1, `915,770 B` (`894.31 KiB`) | v2, `3,887,449 B` (`3.71 MiB`) |
| Packed ciphertext | `23,191 B` (`22.65 KiB`) | `29,516 B` (`28.82 KiB`) | `110,683 B` (`108.09 KiB`) |
| `ISGS` v1 PKE secret key | `630,800 B` | `802,832 B` | `3,010,576 B` |
| `ISGK` v1 KEM secret key | `1,333,112 B` | `1,718,678 B` | `6,898,101 B` |
| Optional `SenderCache` `T = R_1 P_tilde` | `2,968,448 B` (`2.83 MiB`) | `3,778,048 B` (`3.60 MiB`) | `28,334,848 B` (`27.02 MiB`) |

All three presets satisfy `m * d = n * c` and `L * k < m`. Each outer `RS` symbol uses 32 inner-code bits with erasure radius 7. Thus `L = 32 * rs_n_out` for Ephemeral and Static and `L = 64 * rs_n_out` for Static256. Static256 encodes and decodes the two 16-byte halves separately with 38 parity symbols per outer block and combines the validity masks.

The sampler that emits `D_pk` is the following, in order:

1. Draw a balanced column-degree budget: every column has degree `c = 12`, and the `L` planted blocks receive their stubs from a weighted Fenwick tree so that the remaining budget can still fill the background rows.
2. Draw a uniform Fisher-Yates row permutation and split it into `L` contiguous blocks of `k` rows plus a background tail (`27,832`, `35,424`, and `132,824` rows).
3. Draw a 32-byte `host_master_seed` from the outer SHAKE-256 stream.
4. For each block index, sample a cubic host from `XofRng` keyed by `Isograph Host Block v2\0`, the master seed, and the block index. Retry up to 16 times. Each try repairs a simple host toward girth 8 for at most 2,400 steps when `k <= 128` and 4,800 steps when `k > 128`, injects a Poisson number of matched double edges ($`\lambda_{\mathrm{doubles}} = \frac{k(d-1)^2(2c-3)}{4m} = 21k/m`$) and matched triangles ($`\lambda_{\mathrm{triangles}} = \frac{(d-1)^3(c-2)k}{2m} = 40k/m`$, compensating the global girth-8 6-cycle deficit $`\Delta C_6 = \frac{(d-1)^3}{2}\alpha(c-2) = 34.00`$ at $`\alpha = 0.85`$), and accepts the host only when it is connected and non-bipartite.
5. Place the accepted host on the Fenwick-chosen columns, then pair the background stubs with the outer stream.
6. Sort the public rows into canonical lexicographic order and apply the inverse permutation to the secret row sets. After this sort, each secret block is stored in ascending row order.

**16-retry failure bounds:** In a 10,000-block Monte Carlo audit (`structural_audit.json`), host repair succeeded on attempt 1 in `10,000/10,000` blocks at both `k = 112` and `k = 196` (95% Clopper-Pearson single-attempt failure UB $`2.995 \times 10^{-4}`$, per-block 16-retry UB $`< 2^{-187.28}`$, per-key 16-retry UB $`< 2^{-175.3}`$). Independently, `r_seed` full-rank exhaustion across 16 retries has probability $`\approx 2^{-16L}`$ (`-22,528`, `-28,672`, `-61,440` bits). Note that Rust `keygen_preset_seeded` panics on retry exhaustion (`keygen_preset` returns `Result` only for OS RNG errors).

The injection factor is the pair `(r_seed, P_tilde)`. `r_seed` is 32 bytes. `R_1` is the variable-parity sparse matrix in `F_2^{m × 2L}` expanded from `Isograph GF2 R1 v2\0 || r_seed` with per-row weight `d_1 ∈ {15, 16}` (15 distinct columns plus a 50% coin for a 16th distinct column). This eliminates the deterministic even-weight kernel vector $`\mathbf{1}_{2L} \in \ker(M)`$ of fixed even-weight expanders and lifts the empirical row density of $`M = V R_1`$ to **`35.54%`** (Ephemeral), **`31.10%`** (Static), and **`27.37%`** (Static256), with full rank `5/5` on Cat-1 presets and `3/3` on Static256. `P_tilde` is uniform in the affine solution space of `V R_1 P_tilde = G_ECC`.

Encryption (`Isograph Encrypt v2\0`) of the preset-width payload `mu`, with a uniform mask `x` and exact constant-weight noise $`e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}`$ sampled via branchless backward Floyd/Sendrier sampling (`fixed_weight_words_ct`, TV error $`< 2^{-162}`$), is

```math
C = Hx \oplus R_1\tilde{P}\mu \oplus e \pmod 2.
```

The secret checks satisfy `VH = 0` over `F_2`, so `VC = G_ECC mu ⊕ Ve`.

## Dual-LPN Baseline Derivation

For fair comparisons against unstructured binary LPN (`experiments/results/baselines.json`), each Dual-LPN baseline uses the identical outer `RM(1,5)-RS` codec, encoded length `L`, and marginal projected BER `p_target` of the corresponding Isograph preset. With $`A \in \mathbb{F}_2^{2n \times n}`$, $`B = AS + E \in \mathbb{F}_2^{2n \times a}`$, $`C_1 = R^\top A + E_1 \in \mathbb{F}_2^{b \times n}`$, and $`C_2 = R^\top B + M \in \mathbb{F}_2^{b \times a}`$, two-overlap decryption error is $`p_2(n, w) = p_1(2n, w) + p_1(n, w) - 2 p_1(2n, w) p_1(n, w)`$. Selecting the smallest $`n \ge 2w`$ with $`p_2(n, w) \le p_{\mathrm{target}}`$ and security-matching `w` so `SDEstimator(bit=0)` on `SD(2n, n, w)` meets or exceeds Isograph's CT ISD `bit=0` gives square (`a = b = ceil(sqrt(L))`) sizes of:

* **Ephemeral-matched** (`w = 126, n = 130,541`): `1,211.11 KiB` PK / `605.71 KiB` CT (`1.77x` / `26.75x` vs. Isograph).
* **Static-matched** (`w = 141, n = 185,893`): `1,951.54 KiB` PK / `975.98 KiB` CT (`2.18x` / `33.86x` vs. Isograph).
* **Static256-matched** (`w = 283, n = 795,466`): `12,040.78 KiB` PK / `6,020.84 KiB` CT (`3.17x` / `55.70x` vs. Isograph).

## KEM and wire formats

The encodings below use little-endian integer fields. See [the wire implementation](../rust/src/wire.rs) and the manuscript's wire layout for validation details.

| Format | Layout and limits |
| :--- | :--- |
| `ISOG` v1 | Ephemeral and Static. Supports `n <= 65,535`, 16-byte payload rows, and header `d1 = 16` (legacy `d1 = 6` rejected with `WireError::BadHeader`). |
| `ISOG` v2 | Static256. Supports `n <= 2,000,000`, 32-byte payload rows, and header `d1 = 16`. The Static256 public key is `3,887,449 B`. |
| `ISGS` v1 | 16-byte header (magic, version, `k`, `L`, `n`, `m`), then `L * k` little-endian `u32` row indices. Guards `m <= 8,000,000` and validates in space bounded by `(bytes.len() - 16) / 4`. |
| `ISGK` v1 | 8-byte header (magic, version, preset ID `1..=3`, reserved zero), 32-byte rejection seed, 32-byte public-key digest, `u32` public-key length, then `ISOG` and `ISGS` bytes. Verifies digest and preset consistency. |
| Packed ciphertext | `ceil(m / 8)` bytes with bit `i` at bit position `i % 8` of byte `i / 8`. Sizes: `23,191 B`, `29,516 B`, `110,683 B`. |

Both `ISOG` versions use a 16-byte header (magic, version, `d1 = 16`, `L`, `n`, `m`), the 32-byte injection seed, `2L` payload-width rows of `P_tilde` (`45,056 B`, `57,344 B`, `245,760 B`), then the fixed-length Elias-Fano graph (`657,132 B`, `858,378 B`, `3,641,641 B`, using `26`, `27`, and `30` low bits per rank).

The KEM is an implicit-rejection Fujisaki-Okamoto transform with null-terminated domain tags `Isograph FO G v1`, `Isograph FO H v1`, and `Isograph FO J v1`. `G` expands the public-key digest and preset-width message into an encryption seed and a 32-byte `k_bar`. The shared secret is SHAKE-256 of `FO_H || k_bar || ct`. Decapsulation always computes the rejection value SHAKE-256 of `FO_J || z || ct`, re-encrypts the recovered message, and compares that ciphertext with the input in constant time. On any failure, including a decode failure, the returned secret is the rejection value.

## Structural Distinguishers, Global Cycles, and `(R_1, P_tilde)` Factorization

The compiled-Rust v0.8 structural audit (`experiments/results/structural_audit.json`, `50/50` Ephemeral, `50/50` Static, `3/3` Static256) confirmed:

* **Row-level and `M = V R_1` invariants:** `100%` biregular, distinct rows, and `VH = 0`; row-level `C_4` AUROC `0.5000` across all three presets; row-level `C_6` AUROC `0.4998 / 0.4998 / 0.5000`; `M = V R_1` density `35.54% / 31.10% / 27.37%` with full `GF(2)` rank (`5/5`, `5/5`, `3/3`).
* **Global 10 vs. 10 `C_4`–`C_12` and Hashimoto spectrum audit:** With `Isograph Host Block v2\0` Poisson `C_4 + C_6` compensation enabled, all global cycle counts (`C_4`, `C_6`, `C_8`, `C_10`, `C_12`) and nontrivial Hashimoto spectral radii (`mu_nontriv` near `22^(1/4) = 2.1657`) show Welch `p > 0.08` against degree-matched nulls on both Ephemeral and Static.
* **`(R_1, P_tilde)` factorization and biased `M = V R_1` cryptanalysis:** Expected row weight `w_M` exceeds `w_GV(ker P_tilde)` by `71.5x` (Ephemeral), `85.7x` (Static), and `77.9x` (Static256), flooding ambient cosets with `2^2509.0`, `2^3071.6`, and `2^6240.2` solutions (`>= 2^2664.1`, `2^3423.6`, and `2^7379.7` for `RM(3,5)` weight-4 parity projections). Linearizing `(v^T H = 0, v^T R_1 = m_b, m_b P_tilde = g_b)` gives `0` net variable elimination. Empirical `T = R_1 P_tilde` overlap and `[H | T]` spectral correlation tests show no statistical distinguisher (`p in [0.25, 0.91]`).

## CryptographicEstimators Cross-Check and Quantum Kikuchi

All v0.8 classical and quantum work factors are recorded in [`experiments/results/sizing.json`](../experiments/results/sizing.json) using `CryptographicEstimators` 2.1.1:

| Attack Surface | Preset | Internal | `SDEst bit=1` (mem) | `SDEst bit=0` (mem) | Sparse-`H` ISD (`opt`/`Schur`) | Fixed-CT GE (Sp./Dn.) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| Ciphertext ISD (`K = n + 128`) | Ephemeral | 138.64 | **154.02** (46.51) | 136.52 (29.01) | 158.61 / 165.46 | **158.46** / 168.42 |
| Ciphertext ISD (`K = n + 128`) | Static | 154.06 | **169.28** (47.55) | 151.43 (29.70) | 174.16 / 181.05 | **174.04** / 184.32 |
| Ciphertext ISD (`K = n + 256`) | Static256 | 298.32 | **313.62** (53.27) | 293.86 (33.52) | 320.79 / 328.66 | **320.66** / 332.68 |
| Dual key recovery (`nsol = log2 L`) | Ephemeral | 229.69 | **235.64** (49.67) | 218.14 (32.17) | n/a | n/a |
| Dual key recovery (`nsol = log2 L`) | Static | 230.52 | **236.40** (50.72) | 218.55 (32.87) | n/a | n/a |
| Dual key recovery (`nsol = log2 L`) | Static256 | 399.94 | **405.73** (56.44) | 385.97 (36.68) | n/a | n/a |
| 2-Core Peeling Mode A (multi) | Ephemeral | 181.48 | **195.58** (13.83) | 183.80 (22.36) | n/a | n/a |
| 2-Core Peeling Mode A (multi) | Static | 181.47 | **195.83** (14.18) | 184.02 (23.05) | n/a | n/a |
| 2-Core Peeling Mode A (multi) | Static256 | 313.20 | **331.89** (16.09) | 317.42 (25.22) | n/a | n/a |
| 2-Core Peeling Mode B (single) | Ephemeral | 191.05 | **206.04** (13.83) | 193.52 (22.28) | n/a | n/a |
| 2-Core Peeling Mode B (single) | Static | 191.57 | **206.63** (14.18) | 194.24 (22.99) | n/a | n/a |
| 2-Core Peeling Mode B (single) | Static256 | 324.37 | **343.80** (16.09) | 328.71 (25.17) | n/a | n/a |

| Quantum Work-Factor Model | Ephemeral ($`\log_2`$) | Static ($`\log_2`$) | Static256 ($`\log_2`$) | Notes |
| :--- | ---: | ---: | ---: | :--- |
| Quantum CT ISD (Grover `0.5x`, `bit=1` / `bit=0`) | 77.01 / 68.26 | 84.64 / 75.72 | 156.81 / 146.93 | All clear target |
| Quantum CT ISD (KT `0.58x`, `bit=1` / `bit=0`) | 89.33 / 79.18 | 98.18 / 87.83 | 181.90 / 170.44 | All clear target |
| Bernstein Q-Prange (`0.5 Tp + Tg`) | 111.37 | 119.83 | 196.77 | All clear target |
| Quantum Key ISD (`0.5x` Dual / Mode A Peel `bit=1`) | 117.82 / 97.79 | 118.20 / 97.91 | 202.87 / 165.95 | All clear target |
| Ambient 3-sparse CT Kikuchi (Quad / Quartic) | 7,892.86 / 3,946.43 | 10,034.68 / 5,017.34 | 37,495.26 / 18,747.63 | `ell_amb = 2937 / 3732 / 13921` |
| Planted NC Kikuchi (`ell* = 12 / 12 / 19`), Quad (`0.5x`) | **77.88** | **79.80** | **139.16** | All clear target |
| Planted NC Kikuchi (`ell*-1 = 11 / 11 / 18`), Quad (`0.5x`) | **71.79** | **73.53** | **132.32** | All clear target |
| Planted NC Kikuchi (`ell*-2 = 10 / 10 / 17`), Quad (`0.5x`) | **65.63** | **67.19** | **125.45** | Cat. 1 `>= 64` bits |
| Planted NC Kikuchi (`ell*` / `ell*-1`), **Hyp. Quartic (`0.25x`)** | **38.94** *(35.90)* | **39.90** *(36.77)* | **69.58** *(66.16)* | **Open warning (Cat. 1 `< 64` bits)** |

## Active Small-Instance Cryptanalysis (Exact Kikuchi Spectra & Sub-GV XOR-SAT)

* **Exact Kikuchi spectra:** On normalized $`K_3^{\mathrm{bal}}`$ ($`n \in \{48, 60\}`$, $`c \in \{6, 9, 12\}`$), eigenvector localization tracks non-commuting branching $`\beta_3^{\mathrm{bal}}`$ rather than raw degree: localization at $`k=8`$ ($`\beta_3 = 1.898 > 1`$) collapses at $`k=12`$ ($`\beta_3 = 0.984 < 1`$, despite raw degree $`1.235 > 1`$) and $`k=16`$.
* **Sub-GV paired XOR-SAT ablation ([`experiments/results/xorsat_ablation.json`](../experiments/results/xorsat_ablation.json)):** Across `k = 4, 6, 8, 10` (`c = 6, L = 8, d_msg = 12, t = 16`, $`2^{-12}\mathbb{E}[N_k] \le 6.08 \times 10^{-3}`$, 45 s limit), `100%` of solved trials recover the exact planted block $`V_0`$ across `H + T_sparse`, explicit factored `H + (R_1, P_tilde)`, and `H + T_dense`. `H + T_sparse` shows no statistical advantage over `H + T_dense` (Wilcoxon `p >= 0.52` everywhere), and explicit `H + (R_1, P_tilde)` is consistently slower due to the `2L` auxiliary variables.

## Implementation Assurance & Side-Channel Boundary

Isograph v0.8 enforces `#![forbid(unsafe_code)]` crate-wide and passes all 9 layers in [`experiments/results/assurance.json`](../experiments/results/assurance.json):

* **Rust and Python tests + interop:** `42/42` Rust `--all-features` tests (`40` unit + `1` KAT + `1` doctest), `80/80` Python `pytest` unit tests, and `3/3` cross-language interop tests.
* **Supply-chain audit (`cargo-audit v0.23.0`):** `36` resolved dependencies scanned against `1,629` RustSec advisories: **0 vulnerabilities**.
* **Undefined-behavior verification (Miri):** `18/18` targeted codec, wire, XOF, `GF(2)`, and PKE unit tests with **0 UB**.
* **Bounded model checking (AWS Kani CBMC, `kani-verifier 0.68.0`):** **17/17 Rust MIR proof harnesses** verified.
* **Valgrind Memcheck Timecop ([`rust/examples/ct_valgrind.rs`](../rust/examples/ct_valgrind.rs)):** `--self-test` positive control (`1` taint error, exit `1`) + **48/48** online checks across all three presets pass on compiled `x86_64-unknown-linux-gnu` `--release` binaries with **`ERROR SUMMARY: 0 errors from 0 contexts`**.
* **Single-core pinned DudeCT (`taskset -c 0` WSL, [`rust/examples/ct_dudect.rs`](../rust/examples/ct_dudect.rs)):** **12/12** Welch $`t`$-tests pass with shared scratch buffers and $`\max |t| = 2.15 < 4.5`$ (`Ephemeral` `1.61`, `Static` `2.15`, `Static256` `1.62`).
* **Coverage-guided fuzzing (`cargo-fuzz` / libFuzzer, [`rust/fuzz/`](../rust/fuzz/)):** **5 targets** totaling **`26,563,115` executions** with **0 crashes**.
* **Offline Lean 4.36.0 sanity and axiom audit:** `lake --offline --no-build build` (7,265 jobs, exit `0`) plus programmatic axiom audits.

**Explicit side-channel boundary:** Key generation is **not** constant-time (host sampling, girth repair, Poisson `C_4 + C_6` matching, BFS connectivity/bipartiteness checks, and `GF(2)` RREF branch on secret intermediate values). Because `Ephemeral` targets online per-session key generation, non-constant-time keygen is a timing/cache side-channel vector in shared or multi-tenant environments and requires isolation or a future constant-time keygen. The Python package is a reference implementation and is not constant-time. `core::hint::black_box` is verified empirically per target via Valgrind on `x86_64-unknown-linux-gnu`; non-x86 architectures require separate binary verification.

## Formal Verification

The unified [`formal/`](../formal/) Lean 4.36.0 + Mathlib v4.36.0 workspace contains two programmatically audited layers (`experiments/results/formal_audit.json`), both compiling with **0 `sorry`**, **0 `native_decide`**, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

* **`Formal` mathematical library:** **235 human-written theorems/lemmas** (`111` public, `124` private; **826 audited kernel declarations** across **8 modules**: `GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, `FieldCT`, `RMCodec`, `RSDecoder`, `FixedWeight`).
* **`IsographCore` via Cryspen `hax`:** **22 extracted pure Rust functions** (`20` `full_functional_equivalence` including `fwht32_equiv`, `1` `partial_loop_spec` for `rm_decode`, `1` `panic_freedom_only` for `rm_masks`/`RM_MASKS`), **94 human-written verification theorems/lemmas** (`44` public, `50` private; **768 audited kernel declarations** across **17 modules** including `RMRange` and `RMWalsh`).

## Open Questions

The following points remain unresolved:

* There is no reduction showing that the sparse-factored pair `(r_seed, P_tilde)` is indistinguishable from an idealized affine solution, or that `D_pk` is indistinguishable from a uniform `(3, 12)`-biregular graph with an independent injection.
* Concrete bounds for key-dependent quantum failure finding (`FFP-NG`) remain open.
* Whether a spectral Kikuchi algorithm or a guiding-state-free quartic quantum Kikuchi speedup (`arXiv:2406.19378`, `arXiv:2607.29672`) can be realized against planted girth-8 non-commuting covers remains open.
* `core::hint::black_box` constant-time barriers are verified per target/compiler via Valgrind Timecop on `x86_64-unknown-linux-gnu`; non-x86 architectures (`aarch64`, `riscv64`) require separate binary verification, and online ephemeral key generation requires a future constant-time keygen or isolation.
