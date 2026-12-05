# Security Assumptions

Isograph is a research prototype. Its concrete security is unestablished. Nothing in this note is a security proof, a reduction to a named hard problem, or a claim that the public key is indistinguishable from a uniform biregular graph. The four sizing numbers below are separate classical attack proxies. Each one models one algorithm on one view of the scheme. They do not compose into a single bit-security theorem.

The measurements cited here come from the frozen Rust presets. Seeds are the 32-byte strings `[s, s, ..., s]` for `s` from 101 through 150. The 50-key audit is [`experiments/phase4_multikey_audit.py`](../experiments/phase4_multikey_audit.py). The balanced 4-clause walk is [`experiments/kikuchi_component_audit.py`](../experiments/kikuchi_component_audit.py), and it covers ephemeral seed 101 only.

## Public-key distribution

`keygen_preset` samples a public key from a distribution `D_pk` that depends on the preset.

| | Ephemeral | Static |
| :--- | :--- | :--- |
| Preset id | 1 | 2 |
| `(n, m, d, c, k, L)` | `(38510, 154040, 3, 12, 88, 1280)` | `(45494, 181976, 3, 12, 100, 1536)` |
| Outer code | `RS(40, 22)` over `GF(64)`, `nsym = 18` | `RS(48, 22)` over `GF(64)`, `nsym = 26` |
| Inner code | `RM(1, 5)`, erasure radius 7 | `RM(1, 5)`, erasure radius 7 |
| Noise rate `eta` | `0.0017885` | `0.0015633` |
| Modeled DFR | `9.093e-13 < 2^-40` | `5.386e-20 < 2^-64` |
| `ISOG` v1 public key | `577095` B (`563.57` KiB) | `692598` B (`676.37` KiB) |
| Packed ciphertext | `19255` B (`18.80` KiB) | `22747` B (`22.21` KiB) |

Both presets satisfy `m * d = n * c`, `L * k < m`, and `L = rs_n_out * 32`. The ephemeral public key is a 16-byte `ISOG` header, a 32-byte `R_1` seed, `40960` bytes of `P_tilde`, and `536087` bytes of Elias–Fano graph. The static public key is a 16-byte header, a 32-byte seed, `49152` bytes of `P_tilde`, and `643398` bytes of Elias–Fano graph.

The sampler that emits `D_pk` is the following, in order.

1. Draw a balanced column-degree budget: every column has degree `c = 12`, and the `L` planted blocks receive their stubs from a weighted Fenwick tree so that the remaining budget can still fill the background rows.
2. Draw a uniform Fisher–Yates row permutation and split it into `L` contiguous blocks of `k` rows plus a background tail.
3. Draw a 32-byte `host_master_seed` from the outer SHAKE-256 stream.
4. For each block index, sample a cubic host from `XofRng` keyed by the domain `Isograph Host Block v1`, the master seed, and the block index. Retry up to 16 times. Each try repairs a simple host toward girth 8 for at most `2400` steps, injects a Poisson number of matched double edges, and accepts the host only when it is connected and non-bipartite.
5. Place the accepted host on the Fenwick-chosen columns, then pair the background stubs with the outer stream.
6. Sort the public rows into canonical lexicographic order and apply the inverse permutation to the secret row sets. After this sort, each secret block is stored in ascending row order.

The injection factor is the pair `(r_seed, P_tilde)`. `r_seed` is 32 bytes. `R_1` is the 6-sparse matrix in `F_2^{m × 2L}` expanded from that seed by SHAKE-256. `P_tilde` is uniform in the affine solution space of `V R_1 P_tilde = G_ECC`, where `G_ECC` is the binary generator of the preset's RM–RS code and `V` is the secret check matrix. Encryption of a 16-byte payload `mu`, with a uniform mask `x` and independent Bernoulli noise `e` of rate `eta`, is

```math
C = Hx \oplus R_1\tilde{P}\mu \oplus e \pmod 2.
```

The secret checks satisfy `VH = 0` over `F_2`, so `VC = G_ECC mu ⊕ Ve`.

## KEM and wire formats

`ISOG` v1 is the public-key encoding above. `ISGS` v1 is the secret encoding: a 16-byte header (`ISGS`, version 1, `k`, `L`, `n`, `m`) followed by `L * k` little-endian row indices. `ISGK` v1 wraps a KEM secret key: an 8-byte header (`ISGK`, version 1, preset id, reserved zero), the 32-byte rejection seed `z`, the 32-byte SHAKE-256 digest of the public key, the `ISOG` public key, and the `ISGS` secret key.

The KEM is an implicit-rejection Fujisaki–Okamoto transform. The domain strings are `Isograph FO G v1`, `Isograph FO H v1`, and `Isograph FO J v1`, each terminated by a zero byte. `G` expands the public-key digest and the 16-byte message into an encryption seed and a 32-byte `k_bar`. The shared secret is SHAKE-256 of `FO_H || k_bar || ct`. Decapsulation always computes the rejection value SHAKE-256 of `FO_J || z || ct`, re-encrypts the recovered message, and compares that ciphertext with the input in constant time. On any failure, including a decode failure, the returned secret is the rejection value.

## Attack proxies and empirical distinguishers

The Dumer rows use the amortized elimination model and a prefix list cost. Key recovery searches for one of `L` weight-`k` checks in a dual of dimension `m - n - 128`. Ciphertext decoding searches for a noise vector of weight `round(eta * m)` in a code of length `m` and dimension `n + 128`. Peeling uses one random retention of half the columns, the 2-core of the induced graph, and a residual Dumer solve. The analytical peeling number is the minimum of that model over a grid of retention fractions. The Kikuchi state count is the closed-form planted threshold `ell*`, not a proof that search stops there. Phase 1 degree counting on the ephemeral graph finds that the exact 3-XOR degree crosses 1 at `ell = 9` rather than at the closed-form `ell* = 10`.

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

The 50-key audit, with 128 hosts sampled on every key, gave the following distinguisher scores. A score near one half is an uninformative rank test. Intervals are the minimum and maximum across the reported keys or hosts.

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

## Side-channel boundary

The Rust online operations `encrypt`, `decrypt_ct`, `encaps`, and `decaps` are written to avoid secret-dependent branches and secret-indexed tables. Field multiplication in the decoder is a fixed shift-and-mask sequence. The RM tie break and the Reed–Solomon Berlekamp–Massey, Chien, and Forney steps use public loop bounds and arithmetic masks. Ciphertext equality is an XOR-OR fold. Secret keys, the buffered XOF state, and the online seeds and syndromes are wiped with `zeroize` when those values are dropped.

Offline key generation is not constant-time. Host sampling, girth repair, the Poisson matcher, the connectivity guard, and the `GF(2)` solver all reject and branch on secret intermediate values. The Python package is a reference for analysis and interoperation. It is not a constant-time implementation of any operation.

## Open questions

The following points are unresolved.

* There is no reduction showing that the sparse-factored pair `(r_seed, P_tilde)` is indistinguishable from the idealized affine solution, or that `D_pk` is indistinguishable from a uniform `(3, 12)`-biregular graph with an independent injection.
* The Kikuchi proxies are state counts and a local walk on one ephemeral key. They do not rule out a sharper spectral Kikuchi argument or an algebraic attack on the planted girth-8 cover.
* Quantum speedups other than Grover search over the classical proxies have not been modeled.
* Constant-time behavior has not been checked with `dudect` or by inspecting the generated assembly. The source-level absence of a secret branch is not a measurement of the compiled code.
