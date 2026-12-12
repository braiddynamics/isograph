# Isograph Lean 4 + Mathlib Formalization

Unified machine-checked verification workspace for **Isograph v0.8** in **Lean 4.36.0** + **Mathlib v4.36.0** (`leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), combining a mathematical proof library (`Formal`) with Rust-to-Lean models and equivalence proofs (`IsographCore`).

Both layers compile with **zero `sorry`s**, **zero `native_decide`**, and depend strictly on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **`Formal` library:** **235 human-written theorems and lemmas** (`111` public, `124` private; **826 audited kernel declarations across 8 modules**; see [`AxiomReport.txt`](AxiomReport.txt)).
* **`IsographCore` (Rust verification):** **22 modeled Rust functions** (plus 3 constants), **95 human-written verification theorems and lemmas** (`45` public, `50` private; **771 audited kernel declarations across 17 modules**; see [`IsographCoreAxiomReport.txt`](IsographCoreAxiomReport.txt)).

## `Formal` Mathematical Modules (8 Modules, 235 Theorems/Lemmas, 826 Kernel Decls)

| Module | Theorems (Pub / Priv) | Representative Theorems | Scope |
| :--- | ---: | :--- | :--- |
| [`Formal/GraphKernel.lean`](Formal/GraphKernel.lean) | 7 (4 / 3) | `connected_nonbipartite_real_left_kernel_zero`, `bipartite_has_nonzero_real_left_kernel`, `connected_f2_left_kernel_iff` | Connected non-bipartite cubic hosts have trivial real left kernel and minimal $`\mathbb{F}_2`$ parity support; bipartite hosts admit signed real cancellation |
| [`Formal/Projection.lean`](Formal/Projection.lean) | 18 (13 / 5) | `projection_cancels_mask`, `bernoulli_xor_piling_up`, `constant_weight_vr1_even_kernel`, `spreadness_fixed_weight`, `fixed_weight_tilted_dfr_bound` | Exact mask cancellation, Bernoulli piling-up law, even-weight $`V R_1`$ kernel theorem, exact fixed-weight ciphertext spreadness, and tilted-Bernoulli DFR bound |
| [`Formal/ScalingWall.lean`](Formal/ScalingWall.lean) | 2 (2 / 0) | `single_projection_quadratic_wall_alg`, `single_projection_quadratic_wall_log` | Quadratic $`m = \Omega(\lambda^2)`$ scaling lower bound for one-shot parity-projection decoders |
| [`Formal/WireCodec.lean`](Formal/WireCodec.lean) | 13 (7 / 6) | `lexRankEquiv`, `lexRank_strictMono`, `lexRank_lexUnrank`, `eliasFano_injective`, `efPos_strictMono` | Bijectivity and strict monotonicity of lexicographic combinadic 3-subset ranking and injectivity of Elias-Fano encoding |
| [`Formal/FieldCT.lean`](Formal/FieldCT.lean) | 41 (14 / 27) | `gf64Equiv`, `primPoly_irreducible`, `gfMulCt_agrees_quotient`, `gfInvCt_agrees_quotient`, `berlekamp_guard_equiv` | Isomorphism with $`\mathbb{F}_2[x]/(x^6+x+1)`$ and bit-exact equivalence of branchless $`\mathbb{F}_{64}`$ arithmetic, inversion, selection masks, and Berlekamp guard |
| [`Formal/RMCodec.lean`](Formal/RMCodec.lean) | 35 (19 / 16) | `rmMask_weight_enumerator`, `rmMask_min_dist`, `rm_balls_disjoint`, `fwht32_spec`, `fwht32_hamming_identity` | Inner $`\mathrm{RM}(1,5)`$ weight enumerator, minimum distance 16, disjoint radius-7 balls, and Fast Walsh-Hadamard decoder properties |
| [`Formal/RSDecoder.lean`](Formal/RSDecoder.lean) | 73 (30 / 43) | `rs_min_dist`, `rs_locator_unique`, `berlekampMassey_spec`, `rsConcreteDecoder`, `rsTrinomialTail_monotone` | Concrete $`\mathbb{F}_{64}`$ Berlekamp-Massey, Chien, and Forney error-erasure decoder with systematic padding and outer trinomial-tail monotonicity |
| [`Formal/FixedWeight.lean`](Formal/FixedWeight.lean) | 46 (22 / 24) | `mulShift192_no_overflow`, `ctBitU64_spec`, `floyd_card`, `floyd_distinct`, `floyd_uniform`, `floyd_mulShift192_tv_le` | 192-bit multiply-shift range reduction, branchless 6-step barrel-shift `ctBitU64`, backward Floyd $`w`$-subset uniformity, and end-to-end TV bound $`< 2^{-162}`$ |

## `IsographCore` (Rust-to-Lean Verification: 95 Theorems, 771 Kernel Decls, 17 Modules)

`IsographCore/Extraction/` uses Aeneas-style `RustM` definitions and the hax Lean library. The spans and decoder in `Funs.lean` were manually reconciled with Rust commit `9f58526e20e28666259e0b7ed05e37248116e9f9`. The audit covers 22 Rust functions and three constants (`RM_BITS`, `RM_MASKS`, `MAX_COLUMNS`).

* **20 `full_functional_equivalence`:** `fwht32` (`fwht32_equiv`, `fwht32_bipolar_equiv`), `ct_mask_u8`, `gf_mul_ct`, `gf_inv_ct`, `ct_is_zero_u8`, `select_u8`, `ct_lt_bit`, `select_usize`, `ct_equal_ct`, `ct_eq_u32_mask`, `ct_eq_u32_mask_u32`, `select_u32`, `mul_shift_192`, `ct_bit_u64`, `binom3`, `binom2`, `lex_rank`, `search_binomial`, `largest_at_most`, and `lex_unrank`.
* **1 `partial_loop_spec`:** `rm_decode` (input scoring loop `rm_decode_loop0` verified bit-exact in `RMInput.lean` and `fwht32` verified end-to-end in `RMWalsh.lean`). `rm_finish_spec` proves that clearing the modeled array leaves all 32 scores zero and preserves the symbol and distance. The argmax and tie-breaking scan in `rm_decode_loop1` and physical memory erasure remain outside this proof.
* **1 `panic_freedom_only`:** `rm_masks` / `RM_MASKS` (proved panic-free in `RMMasks.lean`; functional value verified via Kani, unit tests, and `Isograph.rmMask_rust_bit`).

Verification modules under `IsographCore/Verification/`:

* [`IsographCore/Verification/ProofObligations.lean`](IsographCore/Verification/ProofObligations.lean): Top-level verification aggregator
* [`IsographCore/Verification/Scalars.lean`](IsographCore/Verification/Scalars.lean) (`26` theorems: `20` pub / `6` priv): `ct_mask_u8`, `ct_is_zero_u8`, `select_u8`, `select_u32`, `select_usize`, `ct_lt_bit`, `ct_eq_u32_mask`, `ct_eq_u32_mask_u32`, `gf_mul_ct`, `gf_inv_ct`
* [`IsographCore/Verification/RMWalsh.lean`](IsographCore/Verification/RMWalsh.lean) (`17` theorems: `2` pub / `15` priv): end-to-end `fwht32` functional equivalence across all three nested loops (`fwht32_equiv`, `fwht32_bipolar_equiv`)
* [`IsographCore/Verification/Wire.lean`](IsographCore/Verification/Wire.lean) (`16` theorems: `8` pub / `8` priv): `binom2`, `binom3`, `search_binomial`, `lex_rank`, `largest_at_most`, `lex_unrank`
* [`IsographCore/Verification/Sampling.lean`](IsographCore/Verification/Sampling.lean) (`13` theorems: `4` pub / `9` priv): `mul_shift_192`, `ct_bit_u64`
* [`IsographCore/Verification/SliceEquality.lean`](IsographCore/Verification/SliceEquality.lean) (`9` theorems: `1` pub / `8` priv): `ct_equal_ct`
* [`IsographCore/Verification/RMMasks.lean`](IsographCore/Verification/RMMasks.lean) (`4` theorems: `2` pub / `2` priv), [`RMInput.lean`](IsographCore/Verification/RMInput.lean) (`4` pub), [`RMRange.lean`](IsographCore/Verification/RMRange.lean) (`3` pub), [`ArrayRepeat.lean`](IsographCore/Verification/ArrayRepeat.lean) (`3` theorems: `1` pub / `2` priv)

## Build & Programmatic Axiom Audit Commands

With the pinned dependencies and Mathlib cache already available, run these commands from `formal/`.

```sh
lake --offline build
lake --offline env lean CheckAxioms.lean
lake --offline env lean CheckIsographCoreAxioms.lean
```

Both `CheckAxioms.lean` and `CheckIsographCoreAxioms.lean` inspect every theorem and lemma across their respective modules and fail if any `sorryAx`, `native_decide`, or non-standard axiom is introduced.
