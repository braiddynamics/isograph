# Isograph Lean 4 + Mathlib & `hax` Formalization

Unified machine-checked verification workspace for **Isograph v0.7** in **Lean 4.36.0** + **Mathlib v4.36.0** (`leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), combining a mathematical proof library (`Formal`) with Cryspen `hax` Rust-to-Lean extraction and equivalence proofs (`IsographCore`).

Both layers compile with **zero `sorry`s**, **zero `native_decide`**, and depend strictly on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **`Formal` library:** **627 audited theorems and lemmas across 8 modules** (see [`AxiomReport.txt`](AxiomReport.txt)).
* **`IsographCore` (`hax` Rust verification):** **18 mechanically extracted pure Rust functions**, **443 verification theorems across 15 modules / 600 declarations** (see [`IsographCoreAxiomReport.txt`](IsographCoreAxiomReport.txt)).

## `Formal` Mathematical Modules (8 Modules, 627 Theorems/Lemmas)

| Module | Representative Theorems | Scope |
| :--- | :--- | :--- |
| [`Formal/GraphKernel.lean`](Formal/GraphKernel.lean) | `connected_nonbipartite_real_left_kernel_zero`, `bipartite_has_nonzero_real_left_kernel`, `connected_f2_left_kernel_iff`, `connected_f2_left_kernel_trivial` | Connected non-bipartite cubic hosts have trivial real left kernel and minimal $`\mathbb{F}_2`$ parity support; bipartite hosts admit signed real cancellation |
| [`Formal/Projection.lean`](Formal/Projection.lean) | `projection_cancels_mask`, `bernoulli_xor_piling_up`, `constant_weight_vr1_even_kernel`, `spreadness_fixed_weight`, `fixed_weight_tilted_dfr_bound`, `projection_bernoulli_law` | Exact mask cancellation, Bernoulli piling-up law, even-weight $`V R_1`$ kernel theorem, exact fixed-weight ciphertext spreadness $`\binom{m}{w_{\mathrm{ct}}}^{-1}`$, and tilted-Bernoulli fixed-weight DFR upper bound |
| [`Formal/ScalingWall.lean`](Formal/ScalingWall.lean) | `single_projection_quadratic_wall_alg`, `single_projection_quadratic_wall_log` | Quadratic $`m = \Omega(\lambda^2)`$ scaling lower bound for one-shot parity-projection decoders |
| [`Formal/WireCodec.lean`](Formal/WireCodec.lean) | `lexRankEquiv`, `lexRank_strictMono`, `lexRank_lexUnrank`, `eliasFano_injective`, `efPos_strictMono` | Bijectivity and strict monotonicity of lexicographic combinadic 3-subset ranking and injectivity of Elias–Fano encoding |
| [`Formal/FieldCT.lean`](Formal/FieldCT.lean) | `gf64Equiv`, `primPoly_irreducible`, `gfMulCt_agrees_quotient`, `gfInvCt_agrees_quotient`, `ctMaskU8_spec`, `ctIsZeroU8_spec`, `selectU8_spec`, `berlekamp_guard_equiv` | Isomorphism with $`\mathbb{F}_2[x]/(x^6+x+1)`$ and bit-exact equivalence of branchless $`\mathbb{F}_{64}`$ arithmetic, inversion, selection masks, and Berlekamp guard |
| [`Formal/RMCodec.lean`](Formal/RMCodec.lean) | `rmMask_weight_enumerator`, `rmMask_min_dist`, `rm_balls_disjoint`, `fwht32` | Inner $`\mathrm{RM}(1,5)`$ weight enumerator, minimum distance 16, disjoint radius-7 balls, and Fast Walsh–Hadamard decoder properties |
| [`Formal/RSDecoder.lean`](Formal/RSDecoder.lean) | `rs_min_dist`, `rs_locator_unique`, `berlekampMassey_spec`, `rsConcreteDecoder`, `rsTrinomialTail_monotone` | Concrete $`\mathbb{F}_{64}`$ Berlekamp–Massey, Chien, and Forney error-erasure decoder with systematic padding and outer trinomial-tail monotonicity |
| [`Formal/FixedWeight.lean`](Formal/FixedWeight.lean) | `mulShift192_no_overflow`, `ctBitU64_spec`, `floyd_card`, `floyd_distinct`, `floyd_uniform`, `floyd_mulShift192_tv_le` | 192-bit multiply-shift range reduction, branchless 6-step barrel-shift `ctBitU64`, backward Floyd $`w`$-subset uniformity, and end-to-end TV bound $`< 2^{-162}`$ |

## `IsographCore` (`hax` Rust-to-Lean Verification, 443 Theorems / 600 Declarations / 15 Modules)

Cryspen `hax` mechanically extracts **18 pure Rust functions** from `rust/src/` (`codec`, `kem`, `pke`, `wire`) into `IsographCore/Extraction/`. The 10 verification modules under `IsographCore/Verification/` prove bit-exact equivalence between the extracted Rust code and the formal specifications:

* [`IsographCore/Verification/ProofObligations.lean`](IsographCore/Verification/ProofObligations.lean) — Top-level verification aggregator
* [`IsographCore/Verification/Scalars.lean`](IsographCore/Verification/Scalars.lean) — `ct_mask_u8`, `ct_is_zero_u8`, `select_u8`, `select_u32`, `select_usize`, `ct_lt_bit`, `ct_eq_u32_mask`, `gf_mul_ct`, `gf_inv_ct`
* [`IsographCore/Verification/Sampling.lean`](IsographCore/Verification/Sampling.lean) — `mul_shift_192`, `ct_bit_u64`
* [`IsographCore/Verification/Wire.lean`](IsographCore/Verification/Wire.lean) — `binom2`, `binom3`, `lex_rank`, `largest_at_most`, `lex_unrank`
* [`IsographCore/Verification/SliceEquality.lean`](IsographCore/Verification/SliceEquality.lean) — `ct_equal_ct`
* [`IsographCore/Verification/RMInput.lean`](IsographCore/Verification/RMInput.lean), [`RMMasks.lean`](IsographCore/Verification/RMMasks.lean), [`RMRange.lean`](IsographCore/Verification/RMRange.lean), [`RMWalsh.lean`](IsographCore/Verification/RMWalsh.lean), [`ArrayRepeat.lean`](IsographCore/Verification/ArrayRepeat.lean) — `rm_masks`, `fwht32`, `rm_decode` input/range/Walsh helpers

## Build & Programmatic Axiom Audit Commands

Run from `formal/`:

```sh
lake exe cache get                        # download prebuilt Mathlib .olean cache
lake build                                # build both Formal and IsographCore
lake env lean CheckAxioms.lean            # audit all 627 Formal theorems/lemmas (8 modules)
lake env lean CheckIsographCoreAxioms.lean # audit all 443 IsographCore theorems / 600 decls (15 modules)
```

Both `CheckAxioms.lean` and `CheckIsographCoreAxioms.lean` inspect every theorem and lemma across their respective modules and fail if any `sorryAx`, `native_decide`, or non-standard axiom is introduced.
