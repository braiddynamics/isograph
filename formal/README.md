# Isograph Lean 4 Formalization

Machine-checked proofs of Isograph's deterministic structural, projection, scaling, wire-codec, and constant-time $\mathbb{F}_{64}$ arithmetic properties in **Lean 4.36.0** + **Mathlib v4.36.0** (`leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

All 70 audited theorems across the 5 modules compile with **zero `sorry`s** and depend only on standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Modules and Main Theorems

| Module | Main Theorems | Scope |
| :--- | :--- | :--- |
| [`Formal/GraphKernel.lean`](Formal/GraphKernel.lean) | `connected_nonbipartite_real_left_kernel_zero`, `bipartite_has_nonzero_real_left_kernel`, `connected_f2_left_kernel_iff`, `connected_f2_left_kernel_trivial` | Connected non-bipartite cubic hosts have trivial real left kernel and minimal $\mathbb{F}_2$ parity support; bipartite hosts admit signed real cancellation |
| [`Formal/Projection.lean`](Formal/Projection.lean) | `projection_cancels_mask`, `bernoulli_xor_piling_up`, `bernoulli_parity_character_sum`, `bernProb_normalized` | Exact mask cancellation $V(Hx \oplus R_1\tilde{P}\mu \oplus e) = G_{\mathrm{ECC}}\mu \oplus Ve$ and Bernoulli piling-up law $p = \frac{1-(1-2\eta)^k}{2}$ |
| [`Formal/ScalingWall.lean`](Formal/ScalingWall.lean) | `single_projection_quadratic_wall_alg`, `single_projection_quadratic_wall_log` | Quadratic $m = \Omega(\lambda^2)$ scaling lower bound for one-shot parity-projection decoders |
| [`Formal/WireCodec.lean`](Formal/WireCodec.lean) | `lexRankEquiv`, `lexRank_strictMono`, `lexRank_lexUnrank`, `eliasFano_injective`, `efPos_strictMono` | Bijectivity and strict monotonicity of lexicographic combinadic 3-subset ranking and injectivity of Elias–Fano encoding |
| [`Formal/FieldCT.lean`](Formal/FieldCT.lean) | `gf64Equiv`, `primPoly_irreducible`, `gf64_add_xor`, `gf64_mul_ct`, `gfMulCt_agrees_quotient`, `gfInvCt_agrees_quotient`, `ctMaskU8_spec`, `ctIsZeroU8_spec`, `selectU8_spec`, `berlekamp_guard_equiv` | Isomorphism with $\mathbb{F}_2[x]/(x^6+x+1)$ and bit-exact equivalence of branchless `decode_ct.rs` arithmetic, inversion, selection masks, and Berlekamp guard |

## Verification Commands

Run from `formal/`:

```sh
lake exe cache get   # download prebuilt Mathlib .olean cache
lake build
lake env lean CheckAxioms.lean
```

`CheckAxioms.lean` inspects every theorem and private lemma across all five modules and fails if any `sorryAx` or non-standard axiom is introduced.
