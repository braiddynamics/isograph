# Security Assumptions (Isograph v0.7)

Isograph is a research prototype. Its concrete security rests on four explicit boundaries:

1. **Cryptographic assumptions:** The PKE's IND-CPA reduction relies on constant-weight 3-Sparse LPN ($`e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}`$) and the Planted Bethe Cover assumption for the joint public-key distribution $`\mathcal{D}_{\mathrm{pk}}`$, including $`(r_{\mathrm{seed}}, \tilde{P})`$. The FO-KEM's classical IND-CCA2 reduction models the encryption expander (`Isograph Encrypt v2\0`) as a fourth independent random oracle and accounts for seed collisions, exact worst-case correctness under constant-weight noise (with `fixed_weight_words_ct` TV distance $`< 2^{-162}`$), and unconditional ciphertext spreadness $`\binom{m}{w_{\mathrm{ct}}}^{-1}`$ (`2^{-2988.21}`, `2^{-3444.86}`, and `2^{-8031.06}`). Exact constant-weight noise eliminates offline noise-weight boosting (`FFP-NK`). The hardness of the joint public-key distribution remains an open assumption.
2. **Classical and quantum estimates:** The classical cross-check uses `CryptographicEstimators` 2.1.1 with `bit_complexities=1` and `bit_complexities=0` reported separately alongside fixed-ciphertext sparse/dense Gaussian elimination. The small-instance Kikuchi and rank-clean XOR-SAT experiments measure structural effects. The quantum analysis reports quadratic work factors for all three presets (all clearing tightened Kikuchi targets) and considers the open question of hypothetical quartic Kikuchi speedups on planted covers (`arXiv:2406.19378`, `arXiv:2607.29672`).
3. **Implementation assurance & compiled-binary side-channel boundary:** The Rust crate enforces `#![forbid(unsafe_code)]`, passes `cargo-audit` (0 advisories across 36 dependencies), Miri (13/13 tests, 0 UB), 5-target `cargo-fuzz` (~22.45M+ execs, 0 crashes), and AWS Kani CBMC (17/17 MIR harnesses). Compiled `x86_64-unknown-linux-gnu` `--release` online operations (`encrypt`, `decrypt_ct`, `encaps`, `decaps`) pass all **48/48** Valgrind Timecop checks (0 errors from 0 contexts, enforced in CI) and all **12/12** DudeCT Welch $`t`$-tests ($`\max |t| \le 3.10 < 4.5`$, 2,000 samples/class on Static256), with `zeroize` on drop. Offline key generation and the Python reference implementation are not constant-time.
4. **Machine-checked deterministic theorems & Rust-to-Lean extraction:** In the unified [`formal/`](../formal/) Lean 4.36.0 + Mathlib v4.36.0 workspace, `Formal` proves **627 audited theorems and lemmas across 8 modules** (`GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, `FieldCT`, `RMCodec`, `RSDecoder`, `FixedWeight`) and `IsographCore` via Cryspen `hax` mechanically extracts **18 pure Rust functions** and proves **443 verification theorems across 15 modules (600 declarations)**—both with **0 `sorry`** and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

This document describes **Isograph v0.7**. The 50-key structural audit covers Ephemeral and Static across repeated-byte seeds `[s, s, ..., s]` for `s` from 101 through 150, complemented by a 3-seed Static256 check and a 5-key variable-parity $`M = V R_1`$ density/kernel audit across all three presets. Key audit scripts include [`experiments/fixed_weight_sizing.py`](../experiments/fixed_weight_sizing.py), [`experiments/revision_audit.py`](../experiments/revision_audit.py), [`experiments/phase4_multikey_audit.py`](../experiments/phase4_multikey_audit.py), [`experiments/active_cryptanalysis_audit.py`](../experiments/active_cryptanalysis_audit.py), and [`experiments/sub_gv_sat_audit.py`](../experiments/sub_gv_sat_audit.py).

## Public-key distribution

`keygen_preset` samples a public key from a distribution `D_pk` that depends on the preset.

| Parameter | Ephemeral | Static | Static256 |
| :--- | :--- | :--- | :--- |
| Preset ID | 1 | 2 | 3 |
| `(n, m, d, c, k, L)` | `(40,728; 162,912; 3; 12; 100; 1,280)` | `(45,178; 180,712; 3; 12; 100; 1,536)` | `(221,366; 885,464; 3; 12; 196; 3,840)` |
| Planted row fraction `Lk/m` | `78.57%` | `85.00%` | `85.00%` |
| Sparse expander `R_1` (`2L`, `d1`) | `(2,560, {15, 16})` | `(3,072, {15, 16})` | `(7,680, {15, 16})` |
| Payload | 16 bytes | 16 bytes | 32 bytes |
| Codec | `RM(1,5)-RS(40,22)` | `RM(1,5)-RS(48,22)` | Two `RM(1,5)-RS(60,22)` blocks |
| Fixed noise weight `w_ct` (`w_ct/m`) | `282` (`0.001731`) | `327` (`0.001810`) | `682` (`0.000770`) |
| Tilted `log2 DFR_fixed` | `-40.00` (`< 2^-40`) | `-64.19` (`< 2^-64`) | `-128.14` (`< 2^-128`) |
| Spreadness `C(m, w_ct)^(-1)` | `2^-2988.21` | `2^-3444.86` | `2^-8031.06` |
| `ISOG` version and size | v1, `611,808 B` (`597.47 KiB`) | v1, `687,728 B` (`671.61 KiB`) | v2, `3,887,449 B` (`3.71 MiB`) |
| Packed ciphertext | `20,364 B` (`19.89 KiB`) | `22,589 B` (`22.06 KiB`) | `110,683 B` (`108.09 KiB`) |
| `ISGS` v1 PKE secret key | `512,016 B` | `614,416 B` | `3,010,576 B` |
| `ISGK` v1 KEM secret key | `1,123,900 B` | `1,302,220 B` | `6,898,101 B` |
| Optional `SenderCache` `T = R_1 P_tilde` | `2,606,592 B` (`2.49 MiB`) | `2,891,392 B` (`2.76 MiB`) | `28,334,848 B` (`27.02 MiB`) |

All three presets satisfy `m * d = n * c` and `L * k < m`. Each outer `RS` symbol uses 32 inner-code bits with erasure radius 7. Thus `L = 32 * rs_n_out` for Ephemeral and Static and `L = 64 * rs_n_out` for Static256. Static256 encodes and decodes the two 16-byte halves separately with 38 parity symbols per outer block and combines the validity masks.

The sampler that emits `D_pk` is the following, in order:

1. Draw a balanced column-degree budget: every column has degree `c = 12`, and the `L` planted blocks receive their stubs from a weighted Fenwick tree so that the remaining budget can still fill the background rows.
2. Draw a uniform Fisher–Yates row permutation and split it into `L` contiguous blocks of `k` rows plus a background tail (`34,912`, `27,112`, and `132,824` rows).
3. Draw a 32-byte `host_master_seed` from the outer SHAKE-256 stream.
4. For each block index, sample a cubic host from `XofRng` keyed by `Isograph Host Block v1\0`, the master seed, and the block index. Retry up to 16 times. Each try repairs a simple host toward girth 8 for at most 2,400 steps when `k <= 128` and 4,800 steps when `k > 128`, injects a Poisson number of matched double edges ($`\lambda_{\mathrm{doubles}} = 21k/m`$: `0.01289`, `0.01162`, `0.00465`), and accepts the host only when it is connected and non-bipartite.
5. Place the accepted host on the Fenwick-chosen columns, then pair the background stubs with the outer stream.
6. Sort the public rows into canonical lexicographic order and apply the inverse permutation to the secret row sets. After this sort, each secret block is stored in ascending row order.

The injection factor is the pair `(r_seed, P_tilde)`. `r_seed` is 32 bytes. `R_1` is the variable-parity sparse matrix in `F_2^{m × 2L}` expanded from `Isograph GF2 R1 v2\0 || r_seed` with per-row weight `d_1 ∈ {15, 16}` (15 distinct columns plus a 50% coin for a 16th distinct column). This eliminates the deterministic even-weight kernel vector $`\mathbf{1}_{2L} \in \ker(M)`$ of fixed even-weight expanders and lifts the empirical row density of $`M = V R_1`$ to **`35.21%`** (Ephemeral), **`31.87%`** (Static), and **`27.37%`** (Static256), with $`\approx 50\%`$ odd-weight rows and `5/5` $`\mathbf{1}_{2L} \notin \ker(M)`$ across all presets. `P_tilde` is uniform in the affine solution space of `V R_1 P_tilde = G_ECC`.

Encryption (`Isograph Encrypt v2\0`) of the preset-width payload `mu`, with a uniform mask `x` and exact constant-weight noise $`e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}`$ sampled via branchless backward Floyd/Sendrier sampling (`fixed_weight_words_ct`, TV error $`< 2^{-162}`$), is

```math
C = Hx \oplus R_1\tilde{P}\mu \oplus e \pmod 2.
```

The secret checks satisfy `VH = 0` over `F_2`, so `VC = G_ECC mu ⊕ Ve`.

## KEM and wire formats

The encodings below use little-endian integer fields. See [the wire implementation](../rust/src/wire.rs) and the manuscript's wire layout for validation details.

| Format | Layout and limits |
| :--- | :--- |
| `ISOG` v1 | Ephemeral and Static. Supports `n <= 65,535`, 16-byte payload rows, and header `d1 = 16` (legacy `d1 = 6` rejected with `WireError::BadHeader`). |
| `ISOG` v2 | Static256. Supports `n <= 2,000,000`, 32-byte payload rows, and header `d1 = 16`. The Static256 public key is `3,887,449 B`. |
| `ISGS` v1 | 16-byte header (magic, version, `k`, `L`, `n`, `m`), then `L * k` little-endian `u32` row indices. Guards `m <= 8,000,000` and validates in space bounded by `(bytes.len() - 16) / 4`. |
| `ISGK` v1 | 8-byte header (magic, version, preset ID `1..=3`, reserved zero), 32-byte rejection seed, 32-byte public-key digest, `u32` public-key length, then `ISOG` and `ISGS` bytes. Verifies digest and preset consistency. |
| Packed ciphertext | `ceil(m / 8)` bytes with bit `i` at bit position `i % 8` of byte `i / 8`. Sizes: `20,364 B`, `22,589 B`, `110,683 B`. |

Both `ISOG` versions use a 16-byte header (magic, version, `d1 = 16`, `L`, `n`, `m`), the 32-byte injection seed, `2L` payload-width rows of `P_tilde` (`40,960 B`, `49,152 B`, `245,760 B`), then the fixed-length Elias-Fano graph (`570,800 B`, `638,528 B`, `3,641,641 B`, using `26`, `26`, and `30` low bits per rank).

The KEM is an implicit-rejection Fujisaki–Okamoto transform with null-terminated domain tags `Isograph FO G v1`, `Isograph FO H v1`, and `Isograph FO J v1`. `G` expands the public-key digest and preset-width message into an encryption seed and a 32-byte `k_bar`. The shared secret is SHAKE-256 of `FO_H || k_bar || ct`. Decapsulation always computes the rejection value SHAKE-256 of `FO_J || z || ct`, re-encrypts the recovered message, and compares that ciphertext with the input in constant time. On any failure, including a decode failure, the returned secret is the rejection value.

## Structural Distinguishers and 50-Key Audit

The v0.7 50-key structural audit (`experiments/phase4_multikey_audit.py`, seeds `101..150`, 128 hosts sampled per key) plus the 5-key variable-parity $`M = VR_1`$ audit (`experiments/fixed_weight_sizing.py`) yielded:

| Distinguisher | Ephemeral | Static |
| :--- | :--- | :--- |
| Wire length, degree 12, ascending lexical rows, `VH = 0`, 0 dup. triples | `50/50` | `50/50` |
| `V T = G_ECC` on the first 5 keys | `5/5` | `5/5` |
| Variable-parity $`M = V R_1`$ density (`d1 ∈ {15,16}`, 5 keys) | `35.21%` (`50.92%` odd, $`\mathbf{1}\notin\ker M`$: `5/5`) | `31.87%` (`50.01%` odd, $`\mathbf{1}\notin\ker M`$: `5/5`) |
| Host girth, 6,400 hosts (`mean [min, max]`) | `7.923 [2, 8]` | `7.922 [2, 8]` |
| Parallel-edge block fraction (mean) | `0.0128` | `0.0130` |
| 50-key empirical 2-core at `alpha = 0.50` vs. Molloy model | `(15688.2, 16494.2)` vs. `(15707.6, 16516.8)` | `(17424.9, 18317.7)` vs. `(17423.8, 18321.4)` |
| Planted blocks fully retained at `alpha = 0.50` | `0/50` | `0/50` |
| Empirical / analytical peeling + residual ISD (`log2`) | `162.43` / `161.92` | `162.29` / `161.77` |
| `T` row-weight / Adjacent `T` overlap AUROC | `0.5004` / `0.5003` | `0.4997` / `0.5002` |
| Normalized `[H \| T]` top / bottom singular-vector AUROC | `0.5006` / `0.4991` | `0.4996` / `0.5003` |
| `NB6` / `NB8` / `NB10` AUROC (10 keys, 200 anchors) | `0.4995` / `0.5018` / `0.4990` | `0.5000` / `0.4997` / `0.4985` |
| Combinadic rank KS (50 keys, i.i.d. median `p`, `p < 0.01`) | `0.2255` (`1/50`) | `0.1868` (`3/50`) |
| Combinadic rank-gap KS vs. 10 degree-matched nulls (mean `p`) | `0.7007` | `0.6734` |

A separate v0.7 Static256 3-seed structural check (seeds `101..103`) confirmed `3/3` structural pass, `0` duplicate triples, `3/3` `VH = 0` and `VT = G_ECC`, and `T`-weight AUROCs of `0.5003`, `0.4990`, and `0.5003`. On Static256, variable-parity $`M = VR_1`$ density is **`27.37%`** (`49.73%` odd-weight rows, `5/5` $`\mathbf{1}_{2L} \notin \ker(M)`$, `5/5` full $`\mathbb{F}_2`$ rank $`L`$).

Targeted revision diagnostics (`experiments/revision_audit.py`) further confirmed:
* **Full-graph Hashimoto spectrum:** Top nontrivial eigenvalues sit tightly on the bipartite Ramanujan radius $`22^{1/4} = 2.1657`$ (planted max mean `2.1713` vs. null `2.1658` on Ephemeral; `2.1734` vs. `2.1695` on Static; $`\|Kz-\mu z\|_2/\|z\|_2 \le 3.93 \times 10^{-15}`$).
* **4-cycle assortativity:** Row-level 4-cycle, 1-hop, and 2-hop AUROCs sit at `0.4991–0.5008` across all three presets.
* **Column-permutation KS calibration ($`B = 199`$ permutations):** Zero directional bias (`sign-test p >= 0.065`); the apparent excess of small i.i.d. KS $`p`$-values stems from `1.77×–2.45×` within-block column-sharing variance inflation, and column-permutation testing restores nominal calibration (`0/50` and `1/50` at `p < 0.01`, `3/50` at `p < 0.05`).

## CryptographicEstimators Cross-Check and Quantum Kikuchi

All v0.7 classical and quantum work factors are recorded in [`experiments/fixed_weight_sizing_results.json`](../experiments/fixed_weight_sizing_results.json) using `CryptographicEstimators` 2.1.1:

| Attack Surface | Preset | `SDEst` `bit=1` | `SDEst` `bit=0` | Best (`bit=1`) | Fixed-CT GE (Sparse / Dense) |
| :--- | :--- | ---: | ---: | :--- | ---: |
| Ciphertext ISD (`K = n + 128`) | Ephemeral | **145.59** | 128.28 | `Stern` | **149.81** / 159.60 |
| Ciphertext ISD (`K = n + 128`) | Static | **163.89** | 146.43 | `Stern` | **168.83** / 178.76 |
| Dual key recovery (`nsol = log2 L`) | Ephemeral | **211.87** | 194.55 | `Stern` | n/a |
| Dual key recovery (`nsol = log2 L`) | Static | **212.08** | 194.62 | `Stern` | n/a |
| Peeling sweep (`q* = 0.48` / `bit=0` `q* = 0.54`) | Ephemeral | **176.24** | 164.20 | Algebra | n/a |
| Peeling sweep (`q* = 0.48` / `bit=0` `q* = 0.54`) | Static | **176.23** | 164.25 | Algebra | n/a |
| Ciphertext ISD (`K = n + 256`) | Static256 | **313.62** | 293.86 | `Stern` | **320.66** / 332.68 |
| Dual key recovery (`nsol = log2 L`) | Static256 | **405.73** | 385.97 | `Stern` | n/a |
| Peeling sweep (`q* = 0.48` / `bit=0` `q* = 0.52`) | Static256 | **331.89** | 316.80 | Algebra | n/a |

For Static256 (Category 5 / Tier B), fixed-ciphertext sparse Gaussian elimination reaches **`320.66` bits** (`332.68` dense), and the SoS sample-density ratio is $`m / n^{3/2} = 0.00850`$ (`0.0198` Ephemeral, `0.0188` Static).

| Quantum Work-Factor Model | Ephemeral ($`\log_2`$) | Static ($`\log_2`$) | Static256 ($`\log_2`$) | Notes |
| :--- | ---: | ---: | ---: | :--- |
| Quantum CT ISD (`0.5× SDEst` / `0.58×` KT) | 72.80 / 84.44 | 81.95 / 95.06 | 156.81 / 181.90 | All clear target |
| Quantum Key-Recovery ISD (`0.5×` Dual / `0.5×` Peeling) | 105.93 / 88.12 | 106.04 / 88.12 | 202.87 / 165.95 | All clear target |
| Ambient 3-sparse CT Kikuchi (Quadratic / Quartic) | $`> 6{,}500`$ / $`> 3{,}200`$ | $`> 7{,}700`$ / $`> 3{,}800`$ | 37,479.66 / 18,739.83 | Unaffected |
| Planted NC Kikuchi (`ell* = 11 / 11 / 19`), Quadratic (`0.5×`) | **70.86** | **71.60** | **139.16** | All clear target |
| Planted NC Kikuchi Tightened (`ell = 10 / 10 / 18`), Quadratic (`0.5×`) | **64.78** | **65.46** | **132.32** | **All presets clear target** |
| Planted NC Kikuchi (`ell*` / tightened), **Hypothetical Quartic (`0.25×`)** | **35.43** *(32.39)* | **35.80** *(32.73)* | **69.58** *(66.16)* | **Open warning (Cat. 1 `< 64` bits)** |

If a quartic quantum Kikuchi speedup (`arXiv:2406.19378`, `arXiv:2607.29672`) were to apply to planted non-commuting covers, reaching $`\ge 64`$ quartic bits ($`\ge 256`$ classical Kikuchi state bits) with $`m = 4n \ge 1.25 Lk`$ would require $`n \ge 92{,}800, k \ge 208`$ (Ephemeral $`L=1280`$) or $`n \ge 105{,}600, k \ge 196`$ (Static $`L=1536`$). For Static256, a 128-bit quartic target at `c = 12` and `k = 254` would require `n = 130,001,412` and `3.10 GiB` for the graph alone, beyond the wire limit.

## Active Small-Instance Cryptanalysis (Exact Kikuchi Spectra & CryptoMiniSat XOR-SAT)

* **Exact Kikuchi spectra ([`experiments/active_cryptanalysis_audit.py`](../experiments/active_cryptanalysis_audit.py)):** On normalized $`K_3^{\mathrm{bal}}`$ ($`n \in \{48, 60\}`$, $`c \in \{6, 9, 12\}`$), eigenvector localization onto planted blocks tracks the non-commuting branching parameter $`\beta_3^{\mathrm{bal}}`$ rather than raw degree: at $`k=8`$ ($`\beta_3 = 1.898 > 1`$), $`\max_{j \in \{2,3,4\}} \mathrm{AUROC}(v_j^2) \in [0.608, 0.668]`$; at $`k=12`$ (raw degree $`1.235 > 1`$, $`\beta_3 = 0.984 < 1`$), $`v_2`$ AUROC drops to `0.508–0.550`; at $`k=16`$ ($`\beta_3 = 0.661`$) and across all $`\ell=2`$ operators ($`K_2^{\mathrm{bal}}`$, $`M_2^{(3)}`$), no outlier gap or localization appears.
* **Sub-GV unique-cover CryptoMiniSat 5.18.1 ladders ([`experiments/sub_gv_sat_audit.py`](../experiments/sub_gv_sat_audit.py)):** At $`c=6, n=36k, m=72k, L=1`$ ($`E[N_k] \le 0.106`$; nulls 100% `UNSAT` on solved rungs), median solve time jumps $`68.7\times`$ from $`k=4`$ (`0.20s`, `5/5` solved) to $`k=6`$ (`13.73s`, `5/5` solved, uncensored slope `3.05` $`\log_2(\text{s})/k`$; censored fit `1.96` $`\log_2(\text{s})/k`$), and hits the 45s timeout wall at $`k \ge 8`$ (`1/5` at $`k=8`$, `0/5` at $`k=10, 12`$). At full degree $`c=12, n=180k, m=720k`$, CryptoMiniSat solved `0/3` within 60 s even at $`k=4`$ (`1/3` at $`k=6, L=20`$).
* **Rank-clean paired $`(H, T_{\mathrm{sparse}})`$ vs. $`(H, T_{\mathrm{dense}})`$ ablation (`d_msg = 12, L = 8, 2L = 16 > 12`, 12 matched seeds/rung, 30s limit, [`experiments/revision_audit.py`](../experiments/revision_audit.py)):** With verified full $`\mathbb{F}_2`$ rank `12/12` on every seed and rank-cap contamination eliminated, no statistically significant advantage exists for $`T_{\mathrm{sparse}}`$ over $`T_{\mathrm{dense}}`$ at any rung (`p = 0.4697, 0.1099, 0.9697, 0.7334` across $`k \in \{6, 8, 10, 12\}`$).

## Implementation Assurance & Side-Channel Boundary

Isograph v0.7 enforces `#![forbid(unsafe_code)]` crate-wide and passes a 5-layer assurance stack:

* **Supply-chain audit (`cargo-audit v0.23.0`):** 36 resolved dependencies scanned against 1,627 RustSec advisories — **0 vulnerabilities** (CI-gated in `.github/workflows/rust-ci.yml`).
* **Undefined-behavior verification (Miri):** `cargo +nightly miri test` passes **13/13** targeted codec, wire, XOF, $`\mathbb{F}_2`$, and PKE unit tests with **0 UB**.
* **Coverage-guided fuzzing (`cargo-fuzz` / libFuzzer, [`rust/fuzz/`](../rust/fuzz/)):** **5 targets** (`fuzz_isog`, `fuzz_isgs`, `fuzz_isgk`, seeded `fuzz_decrypt_decaps`, and seeded `fuzz_codec_decode`) totaling **~22.45M+ executions** with **0 crashes**.
* **Bounded model checking (AWS Kani CBMC, `kani-verifier 0.68.0` / `CBMC 6.11.0`):** **17/17 Rust MIR proof harnesses** verified (CI-gated in `.github/workflows/kani.yml`), covering `rm_decode`, `berlekamp_ct` guard overflow, `gf_mul_ct` / `gf_inv_ct`, `ct_equal_ct`, backward Floyd distinctness and bounds, 192-bit multiply-shift bounds, `ct_bit_u64`, combinadic `lex_rank`/`lex_unrank` roundtrip and overflow freedom, and panic-free `ISOG`/`ISGS`/`ISGK` deserialization.
* **Valgrind Memcheck Timecop ([`rust/examples/ct_valgrind.rs`](../rust/examples/ct_valgrind.rs)):** All **48/48** online checks across all three presets pass on compiled `x86_64-unknown-linux-gnu` `--release` binaries (`rustc 1.100.1`, Valgrind 3.22.0) with **`ERROR SUMMARY: 0 errors from 0 contexts`** (enforced in [`.github/workflows/ct-valgrind.yml`](../.github/workflows/ct-valgrind.yml)).
* **DudeCT statistical timing ([`rust/examples/ct_dudect.rs`](../rust/examples/ct_dudect.rs)):** All **12/12** Welch $`t`$-tests pass with $`\max |t| \le 3.10 < 4.5`$ across 4,000 samples/class on Ephemeral and Static and 2,000 samples/class on Static256 (`Static256` $`\max |t| \le 2.56`$).

**Explicit side-channel boundary:** Offline key generation is **not** constant-time (host sampling, girth repair, Poisson matching, BFS connectivity/bipartiteness checks, and `GF(2)` RREF branch on secret intermediate values). The Python package is an analysis/interoperability reference and is not constant-time. `core::hint::black_box` is verified empirically per target via CI Valgrind on `x86_64-unknown-linux-gnu` rather than being a formal Rust language-level constant-time guarantee.

## Formal Verification

The unified [`formal/`](../formal/) Lean 4.36.0 + Mathlib v4.36.0 workspace contains two programmatically audited layers, both compiling with **0 `sorry`**, **0 `native_decide`**, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

* **`Formal` mathematical library (8 modules, 627 audited theorems/lemmas):** `GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, `FieldCT`, `RMCodec`, `RSDecoder`, and `FixedWeight` (verified via `lake env lean CheckAxioms.lean`).
* **`IsographCore` via Cryspen `hax` (18 extracted pure Rust functions, 443 verification theorems across 15 modules / 600 declarations):** Mechanically extracted from `rust/src/` and verified bit-exact against formal specifications (verified via `lake env lean CheckIsographCoreAxioms.lean`).

## Reproduction and Interoperability

The default `cli` feature provides `isograph keygen`, `encaps`, `decaps`, `inspect`, and `bench`. Enable `--features hazmat` for seeded APIs, Cargo examples, and `rust/tests/kat.rs`. The release Rust suite includes `39` unit tests, the three-preset KAT integration test, and 1 doctest. The Python suite contains `79` tests. The [frozen vectors](../kat/isograph_kat_v1.json) cover all three presets and both public-key versions. For commands, see the [README](../README.md#quick-start) and [Computational Supplement Section S1](../paper/supplement.pdf).

## Open Questions

The following points remain unresolved:

* There is no reduction showing that the sparse-factored pair `(r_seed, P_tilde)` is indistinguishable from an idealized affine solution, or that `D_pk` is indistinguishable from a uniform `(3, 12)`-biregular graph with an independent injection.
* Concrete bounds for key-dependent quantum failure finding (`FFP-NG`) remain open.
* Whether a spectral Kikuchi algorithm or a guiding-state-free quartic quantum Kikuchi speedup (`arXiv:2406.19378`, `arXiv:2607.29672`) can be realized against planted girth-8 non-commuting covers remains open; if so, Category-1 planted covers would need to scale to $`k \gtrsim 196\text{–}208, n \gtrsim 92{,}800\text{–}105{,}600`$ to reach $`\ge 64`$ quartic quantum bits.
* `core::hint::black_box` constant-time barriers are verified per target/compiler via Valgrind Timecop CI on `x86_64-unknown-linux-gnu`; non-x86 architectures (e.g., `aarch64`, `riscv64`) require separate binary verification.
