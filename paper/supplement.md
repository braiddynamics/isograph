---
title: 'Computational Supplement to "Isograph: Binary Public-Key Encryption from High-Girth Planted Covers over GF(2)": Complete Lean 4 + Mathlib Formalization'
author: 'R. Fisher \orcidlink{0009-0006-2441-3282}^[Braid Dynamics Applied Research Group]'
date: December 6, 2026
numbersections: false
header-includes:
  - |
    \usepackage{titlesec}
    \newcommand{\isographheading}{\raggedright\hyphenpenalty=10000\relax}
    \titleformat{\section}{\large\bfseries\isographheading}{}{0em}{}
    \titleformat{\subsection}{\normalsize\bfseries\isographheading}{}{0em}{}
    \titleformat{\subsubsection}{\normalsize\bfseries\itshape\isographheading}{}{0em}{}
    \titlespacing*{\section}{0pt}{1.6em plus 0.4em minus 0.2em}{0.65em}
    \titlespacing*{\subsection}{0pt}{1.25em plus 0.3em minus 0.2em}{0.45em}
    \titlespacing*{\subsubsection}{0pt}{1.0em plus 0.2em minus 0.15em}{0.35em}
  - '\usepackage{fvextra}'
  - '\setmonofont{DejaVuSansMono.ttf}[Path=fonts/]'
  - '\DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\footnotesize}'
  - '\AddToHook{begindocument/end}{\renewcommand{\formalrunningtitle}{Isograph Computational Supplement}}'
---

# S1. Verification Environment & Build Configuration

Use the Lean version in `lean-toolchain` and the Mathlib revision in `lakefile.toml`.

## Testbed and Reproduction Commands

The local desktop workstation has an AMD Ryzen 5 5500 with 12 logical
processors and runs Microsoft Windows 26H2 (build 26300.9974).
The installed compiler reports `rustc 1.100.1 (20ddd0171 2026-11-25)`.
The reported Timecop audit used Linux (`x86_64-unknown-linux-gnu`),
`rustc 1.100.1`, and Valgrind 3.22.0.

Run the v0.6 tests, benchmarks, and timing checks from the project root.

```sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
cargo run --release --manifest-path rust/Cargo.toml --features hazmat --example bench
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset ephemeral --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static256 --samples 500
```

The known-answer test checks all three presets. Run the 48-check Timecop
audit from the project root on Linux.

```sh
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind
```

The default CLI feature supports `keygen`, `encaps`, `decaps`, `inspect`,
and `bench`. Install the CLI from the checkout and run a Static256 exchange.

```sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
```

Run the Lean verification from the directory containing `lakefile.toml`.
The cache command fetches prebuilt Mathlib artifacts. The last command
reproduces the audit in Section S7.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## `lean-toolchain`

````text
leanprover/lean4:v4.36.0
````

## `lakefile.toml`

````toml
name = "isograph-formal"
version = "0.1.0"
defaultTargets = ["Formal"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

[[lean_lib]]
name = "Formal"
````

## `Formal.lean`

````lean
module

public import Formal.GraphKernel
public import Formal.Projection
public import Formal.ScalingWall
public import Formal.WireCodec
public import Formal.FieldCT
````

# S2. Host Incidence-Matrix Kernels

This module formalizes Theorem 2 of the main paper.

## `Formal/GraphKernel.lean`

````lean
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

public section

open scoped BigOperators

namespace Isograph

variable {k E : ℕ}

@[expose] def incidenceMatrix (R : Type*) [Semiring R] (edges : Fin E → Fin k × Fin k) :
    Matrix (Fin k) (Fin E) R :=
  fun v e => (if v = (edges e).1 then 1 else 0) + (if v = (edges e).2 then 1 else 0)

inductive Walk (edges : Fin E → Fin k × Fin k) : ℕ → Fin k → Fin k → Prop
  | nil (u) : Walk edges 0 u u
  | step {len u v w} (e : Fin E)
      (he : (edges e = (u, v)) ∨ (edges e = (v, u)))
      (tail : Walk edges len v w) : Walk edges (len + 1) u w

variable {edges : Fin E → Fin k × Fin k}

private theorem incidence_vecMul_apply {R : Type*} [Semiring R]
    (w : Fin k → R) (e : Fin E) :
    (Matrix.vecMul w (incidenceMatrix R edges)) e = w (edges e).1 + w (edges e).2 := by
  simp [Matrix.vecMul, dotProduct, incidenceMatrix, mul_add, Finset.sum_add_distrib, mul_ite]

private theorem Walk.values_eq {u v : Fin k} {len : ℕ} (p : Walk edges len u v)
    {A : Type*} (f : Fin k → A) (edge_eq : ∀ e, f (edges e).1 = f (edges e).2) :
    f u = f v := by
  induction p with
  | nil => rfl
  | step e he _ ih =>
      have h := edge_eq e
      rcases he with he | he
      · exact Eq.trans (by simpa [he] using h) ih
      · exact Eq.trans (by simpa [he] using h.symm) ih

theorem connected_f2_left_kernel_trivial
    (connected : ∀ u v : Fin k, ∃ len, Walk edges len u v)
    (w : Fin k → ZMod 2) (hw : Matrix.vecMul w (incidenceMatrix (ZMod 2) edges) = 0) :
    ∀ u v, w u = w v := by
  intro u v
  obtain ⟨_, p⟩ := connected u v
  apply p.values_eq w
  intro e
  have h := congrFun hw e
  rw [incidence_vecMul_apply] at h
  change w (edges e).1 + w (edges e).2 = 0 at h
  have add_eq_zero (a b : ZMod 2) : a + b = 0 → a = b := by
    have all : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact all a b
  exact add_eq_zero _ _ h

theorem connected_f2_left_kernel_iff
    (connected : ∀ u v : Fin k, ∃ len, Walk edges len u v)
    (w : Fin k → ZMod 2) :
    Matrix.vecMul w (incidenceMatrix (ZMod 2) edges) = 0 ↔ w = 0 ∨ w = 1 := by
  constructor
  · intro hw
    by_cases hk : k = 0
    · subst k
      exact Or.inl (funext fun i => Fin.elim0 i)
    · let v : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      have h := connected_f2_left_kernel_trivial connected w hw
      have he : w v = 0 ∨ w v = 1 := by
        have all : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact all (w v)
      rcases he with he | he
      · exact Or.inl (funext fun i => (h i v).trans he)
      · exact Or.inr (funext fun i => (h i v).trans he)
  · rintro (rfl | rfl)
    · exact Matrix.zero_vecMul _
    · funext e
      rw [incidence_vecMul_apply]
      change (1 : ZMod 2) + 1 = 0
      decide

private theorem Walk.alternates {u v : Fin k} {len : ℕ} (p : Walk edges len u v)
    (w : Fin k → ℝ) (edge_zero : ∀ e, w (edges e).1 + w (edges e).2 = 0) :
    w u = if len % 2 = 0 then w v else -w v := by
  induction p with
  | nil => simp
  | @step len u v z e he _ ih =>
      have hz : w u + w v = 0 := by
        have hh := edge_zero e
        rcases he with he | he
        · simpa [he] using hh
        · simpa [he, add_comm] using hh
      by_cases hp : len % 2 = 0
      · have hn : (len + 1) % 2 ≠ 0 := by omega
        simp [hp] at ih
        rw [ite_eq_right hn]
        linear_combination hz - ih
      · have hn : (len + 1) % 2 = 0 := by omega
        simp [hp] at ih
        rw [ite_eq_left hn]
        linear_combination hz - ih

theorem connected_nonbipartite_real_left_kernel_zero
    (connected : ∀ u v : Fin k, ∃ len, Walk edges len u v)
    (odd : ∃ u len, len % 2 = 1 ∧ Walk edges len u u)
    (w : Fin k → ℝ) (hw : Matrix.vecMul w (incidenceMatrix ℝ edges) = 0) : w = 0 := by
  have edge_zero (e : Fin E) : w (edges e).1 + w (edges e).2 = 0 := by
    rw [← incidence_vecMul_apply, hw]
    rfl
  obtain ⟨u, len, hlen, cycle⟩ := odd
  have hu := cycle.alternates w edge_zero
  rw [ite_eq_right (by omega)] at hu
  have hu0 : w u = 0 := by linear_combination hu / 2
  funext v
  obtain ⟨_, p⟩ := connected v u
  simpa [hu0] using p.alternates w edge_zero

theorem bipartite_has_nonzero_real_left_kernel (c : Fin k → Bool)
    (hc : ∀ e, c (edges e).1 ≠ c (edges e).2) (hk : 0 < k) :
    let w : Fin k → ℝ := fun v => if c v then 1 else -1
    w ≠ 0 ∧ Matrix.vecMul w (incidenceMatrix ℝ edges) = 0 := by
  dsimp only
  constructor
  · intro h
    have hv := congrFun h (⟨0, hk⟩ : Fin k)
    change (if c ⟨0, hk⟩ then (1 : ℝ) else -1) = 0 at hv
    split at hv <;> norm_num at hv
  · funext e
    rw [incidence_vecMul_apply]
    have he := hc e
    cases h₁ : c (edges e).1 <;> cases h₂ : c (edges e).2 <;>
      simp_all

end Isograph

````

# S3. Projection Cancellation and Bernoulli Piling-Up

This module formalizes Lemma 1 and Proposition 1 of the main paper.

## `Formal/Projection.lean`

````lean
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Isograph

theorem projection_cancels_mask {L m n t d_msg : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2)) (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (R1 : Matrix (Fin m) (Fin t) (ZMod 2)) (P_tilde : Matrix (Fin t) (Fin d_msg) (ZMod 2))
    (G_ECC : Matrix (Fin L) (Fin d_msg) (ZMod 2))
    (hH : V * H = 0) (hG : V * (R1 * P_tilde) = G_ECC)
    (x : Fin n → ZMod 2) (μ : Fin d_msg → ZMod 2) (e : Fin m → ZMod 2) :
    V.mulVec (H.mulVec x + (R1 * P_tilde).mulVec μ + e) =
      G_ECC.mulVec μ + V.mulVec e := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hH, hG, Matrix.zero_mulVec, zero_add]

private def bernWeight (η : ℝ) (b : ZMod 2) : ℝ :=
  if b = 1 then η else 1 - η

def bernProb {k : ℕ} (η : ℝ) (v : Fin k → ZMod 2) : ℝ :=
  ∏ i, bernWeight η (v i)

private def parityChar (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

private theorem parityChar_add (a b : ZMod 2) :
    parityChar (a + b) = parityChar a * parityChar b := by
  have cases₂ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;>
    simp [parityChar, h.symm, h11]

private theorem parityChar_sum {ι : Type*} (s : Finset ι) (v : ι → ZMod 2) :
    parityChar (∑ i ∈ s, v i) = ∏ i ∈ s, parityChar (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parityChar]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, parityChar_add, ih]

private theorem sum_zmod_two (f : ZMod 2 → ℝ) : (∑ b, f b) = f 0 + f 1 := by
  classical
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h]
  have hn : (0 : ZMod 2) ≠ 1 := by decide
  simp [hn]

theorem bernProb_normalized (η : ℝ) (k : ℕ) :
    ∑ v : Fin k → ZMod 2, bernProb η v = 1 := by
  unfold bernProb
  rw [← Fintype.prod_sum (fun (_ : Fin k) b => bernWeight η b)]
  simp only [sum_zmod_two]
  have h : (0 : ZMod 2) ≠ 1 := by decide
  simp [bernWeight, h]

theorem bernoulli_parity_character_sum (η : ℝ) (k : ℕ) :
    ∑ v : Fin k → ZMod 2, bernProb η v * (if (∑ i, v i) = 0 then 1 else -1) =
      (1 - 2 * η) ^ k := by
  change ∑ v : Fin k → ZMod 2, bernProb η v * parityChar (∑ i, v i) = _
  simp only [bernProb, parityChar_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin k) b => bernWeight η b * parityChar b)]
  simp only [sum_zmod_two]
  have h : (0 : ZMod 2) ≠ 1 := by decide
  have hsum : bernWeight η 0 * parityChar 0 + bernWeight η 1 * parityChar 1 = 1 - 2 * η := by
    simp [bernWeight, parityChar, h, h.symm]
    ring
  rw [hsum]
  simp

theorem bernoulli_xor_piling_up (η : ℝ) (k : ℕ) :
    ∑ v : Fin k → ZMod 2, (if (∑ i, v i) = 1 then bernProb η v else 0) =
      (1 - (1 - 2 * η) ^ k) / 2 := by
  have hpoint (b : ZMod 2) (p : ℝ) :
      p * parityChar b = p - 2 * (if b = 1 then p else 0) := by
    have h : (0 : ZMod 2) ≠ 1 := by decide
    have cases₂ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases cases₂ b with rfl | rfl
    · simp [parityChar, h]
    · simp [parityChar, h.symm]
      ring
  have hchar := bernoulli_parity_character_sum η k
  change ∑ v : Fin k → ZMod 2, bernProb η v * parityChar (∑ i, v i) = _ at hchar
  simp_rw [hpoint] at hchar
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, bernProb_normalized] at hchar
  linarith

end Isograph

````

# S4. Single-Projection Quadratic Scaling Wall

This module formalizes Theorem 1 of the main paper.

## `Formal/ScalingWall.lean`

````lean
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Isograph

theorem single_projection_quadratic_wall_log
    (lam η ρ₀ c₁ c₃ m : ℝ) (k : ℕ)
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hη' : 2 * η ≤ 1)
    (hρ : 0 < ρ₀) (hρ' : ρ₀ < 1) (hc₁ : 0 ≤ c₁) (hm : 0 ≤ m)
    (hweight : c₁ * lam ≤ (k : ℝ)) (hbias : ρ₀ ≤ (1 - 2 * η) ^ k)
    (hnoise : c₃ * lam ≤ m * η) :
    2 * c₁ * c₃ * lam ^ 2 / Real.log (1 / ρ₀) ≤ m := by
  have hexp : 1 - 2 * η ≤ Real.exp (-2 * η) := by
    linarith [Real.add_one_le_exp (-2 * η)]
  have hp := hbias.trans (pow_le_pow_left₀ (by linarith) hexp k)
  rw [← Real.exp_nat_mul] at hp
  have hlog := Real.log_le_log hρ hp
  rw [Real.log_exp] at hlog
  have hden : Real.log (1 / ρ₀) = -Real.log ρ₀ := by
    rw [Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub]
  have hdenpos : 0 < Real.log (1 / ρ₀) := by
    rw [hden, neg_pos]
    exact Real.log_neg hρ hρ'
  apply (div_le_iff₀ hdenpos).mpr
  calc
    2 * c₁ * c₃ * lam ^ 2 = (2 * (c₁ * lam)) * (c₃ * lam) := by ring
    _ ≤ (2 * (c₁ * lam)) * (m * η) := mul_le_mul_of_nonneg_left hnoise (by positivity)
    _ ≤ (2 * (k : ℝ)) * (m * η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = m * (2 * (k : ℝ) * η) := by ring
    _ ≤ m * Real.log (1 / ρ₀) := mul_le_mul_of_nonneg_left (by rw [hden]; linarith) hm

theorem single_projection_quadratic_wall_alg
    (lam η ρ₀ c₁ c₃ m : ℝ) (k : ℕ)
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hη' : 2 * η ≤ 1)
    (hρ : 0 ≤ ρ₀) (hρ' : ρ₀ < 1) (hc₁ : 0 ≤ c₁) (hm : 0 ≤ m)
    (hweight : c₁ * lam ≤ (k : ℝ)) (hbias : ρ₀ ≤ (1 - 2 * η) ^ k)
    (hnoise : c₃ * lam ≤ m * η) :
    2 * ρ₀ * c₁ * c₃ * lam ^ 2 / (1 - ρ₀) ≤ m := by
  let a : ℝ := 2 * η
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ 1 - a := by dsimp [a]; linarith
  have hfactor : (1 + (k : ℝ) * a) * (1 - a) ^ k ≤ 1 := by
    calc
      _ ≤ (1 + a) ^ k * (1 - a) ^ k :=
        mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) k) (pow_nonneg hb _)
      _ = ((1 + a) * (1 - a)) ^ k := (mul_pow _ _ _).symm
      _ ≤ 1 ^ k := pow_le_pow_left₀ (mul_nonneg (by linarith) hb) (by nlinarith) _
      _ = 1 := one_pow _
  have hproduct := (mul_le_mul_of_nonneg_left hbias
    (show 0 ≤ 1 + (k : ℝ) * a by positivity)).trans hfactor
  have hbound : (2 * ρ₀ * (k : ℝ)) * η ≤ 1 - ρ₀ := by
    dsimp [a] at hproduct
    linarith only [hproduct]
  apply (div_le_iff₀ (sub_pos.mpr hρ')).mpr
  calc
    2 * ρ₀ * c₁ * c₃ * lam ^ 2 = (2 * ρ₀ * (c₁ * lam)) * (c₃ * lam) := by ring
    _ ≤ (2 * ρ₀ * (c₁ * lam)) * (m * η) := mul_le_mul_of_nonneg_left hnoise (by positivity)
    _ ≤ (2 * ρ₀ * (k : ℝ)) * (m * η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) (by positivity)
    _ = m * ((2 * ρ₀ * (k : ℝ)) * η) := by ring
    _ ≤ m * (1 - ρ₀) := mul_le_mul_of_nonneg_left hbound hm

end Isograph
````

# S5. Combinadic Ranking Bijection and Elias-Fano Injectivity

This module formalizes Proposition 3 of the main paper.

## `Formal/WireCodec.lean`

````lean
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Prod.Lex.Basic

public section

namespace Isograph

theorem binom2_eq_choose (x : ℕ) : x * (x - 1) / 2 = x.choose 2 :=
  (Nat.choose_two_right x).symm

theorem binom3_eq_choose (x : ℕ) : x * (x - 1) * (x - 2) / 6 = x.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose x 3
  rw [Nat.descFactorial_succ x 2, Nat.descFactorial_succ x 1, Nat.descFactorial_one] at h
  change (x - 2) * ((x - 1) * x) = 6 * x.choose 3 at h
  rw [show x * (x - 1) * (x - 2) = (x - 2) * ((x - 1) * x) by ac_rfl, h]
  omega

@[expose] def StrictTriple (n : ℕ) :=
  { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

open Prod.Lex in
@[expose] def tripleKey {n : ℕ} (t : StrictTriple n) : Fin n ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (t.val.1, toLex t.val.2)

instance {n : ℕ} : LinearOrder (StrictTriple n) :=
  LinearOrder.lift' tripleKey (fun _ _ h => Subtype.ext h)

@[expose] def lexRank (n : ℕ) (t : StrictTriple n) : ℕ :=
  n.choose 3 - 1 -
    ((n - 1 - t.val.1.val).choose 3 + (n - 1 - t.val.2.1.val).choose 2 +
      (n - 1 - t.val.2.2.val))

private theorem choose2_succ (b : ℕ) : (b + 1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]

private theorem choose3_succ (a : ℕ) : (a + 1).choose 3 = a.choose 3 + a.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.add_comm]

private theorem dual_lt_next {a b c : ℕ} (hba : b < a) (hcb : c < b) :
    a.choose 3 + b.choose 2 + c < (a + 1).choose 3 := by
  have h := Nat.choose_le_choose 2 (show b + 1 ≤ a by omega)
  rw [choose2_succ] at h
  rw [choose3_succ]
  omega

private theorem reflected_order {n : ℕ} (t : StrictTriple n) :
    n - 1 - t.val.2.1.val < n - 1 - t.val.1.val ∧
    n - 1 - t.val.2.2.val < n - 1 - t.val.2.1.val := by
  have h₁ : t.val.1.val < t.val.2.1.val := t.property.1
  have h₂ : t.val.2.1.val < t.val.2.2.val := t.property.2
  have h₃ := t.val.2.2.isLt
  omega

private theorem dual_lt_universe {n : ℕ} (t : StrictTriple n) :
    (n - 1 - t.val.1.val).choose 3 + (n - 1 - t.val.2.1.val).choose 2 +
      (n - 1 - t.val.2.2.val) < n.choose 3 := by
  have hn := t.val.1.isLt
  have h := Nat.choose_le_choose 3 (show (n - 1 - t.val.1.val) + 1 ≤ n by omega)
  exact (dual_lt_next (reflected_order t).1 (reflected_order t).2).trans_le h

theorem lexRank_lt {n : ℕ} (t : StrictTriple n) : lexRank n t < n.choose 3 := by
  have h := dual_lt_universe t
  unfold lexRank
  omega

theorem lexRank_strictMono (n : ℕ) : StrictMono (lexRank n) := by
  intro s t hst
  change tripleKey s < tripleKey t at hst
  have hs := dual_lt_universe s
  have ht := dual_lt_universe t
  obtain ⟨hba, hcb⟩ := reflected_order t
  simp only [tripleKey, Prod.Lex.toLex_lt_toLex] at hst
  dsimp [lexRank]
  rcases hst with h₀ | ⟨h₀, h₁ | ⟨h₁, h₂⟩⟩
  · have hh : t.val.1.val + 1 ≤ n := t.val.1.isLt
    have he : s.val.1.val < t.val.1.val := h₀
    have h := (dual_lt_next hba hcb).trans_le
      (Nat.choose_le_choose 3 (show n - 1 - t.val.1.val + 1 ≤ n - 1 - s.val.1.val by omega))
    omega
  · have hh := t.val.2.1.isLt
    have he : s.val.2.1.val < t.val.2.1.val := h₁
    have h := Nat.choose_le_choose 2
      (show n - 1 - t.val.2.1.val + 1 ≤ n - 1 - s.val.2.1.val by omega)
    rw [choose2_succ] at h
    have hv := congrArg Fin.val h₀
    rw [hv] at hs ⊢
    omega
  · have hh := t.val.2.2.isLt
    have he : s.val.2.2.val < t.val.2.2.val := h₂
    have h₀ := congrArg Fin.val h₀
    have h₁ := congrArg Fin.val h₁
    rw [h₀, h₁] at hs ⊢
    omega

/-- Upper-midpoint binary search used by the wire decoder. -/
private def largestAtMost (comb : ℕ → ℕ) (target lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := lo + (hi - lo + 1) / 2
    if comb mid ≤ target then largestAtMost comb target mid hi
    else largestAtMost comb target lo (mid - 1)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem largestAtMost_spec (comb : ℕ → ℕ) (hmono : Monotone comb)
    (target lo hi : ℕ) (hlo : lo ≤ hi) (hfit : comb lo ≤ target) :
    let r := largestAtMost comb target lo hi
    lo ≤ r ∧ r ≤ hi ∧ comb r ≤ target ∧ ∀ j, r < j → j ≤ hi → target < comb j := by
  rw [largestAtMost]
  split
  · rename_i hlt
    dsimp only
    let mid := lo + (hi - lo + 1) / 2
    by_cases hf : comb mid ≤ target
    · rw [ite_eq_left (show comb (lo + (hi - lo + 1) / 2) ≤ target from hf)]
      obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ :=
        largestAtMost_spec comb hmono target mid hi (by dsimp [mid]; omega) hf
      exact ⟨le_trans (by dsimp [mid]; omega) hr₀, hr₁, hr₂, hr₃⟩
    · rw [ite_eq_right (show ¬ comb (lo + (hi - lo + 1) / 2) ≤ target from hf)]
      obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ :=
        largestAtMost_spec comb hmono target lo (mid - 1) (by dsimp [mid]; omega) hfit
      refine ⟨hr₀, le_trans hr₁ (by dsimp [mid]; omega), hr₂, ?_⟩
      intro j hrj hj
      by_cases hjm : j ≤ mid - 1
      · exact hr₃ j hrj hjm
      · exact (lt_of_not_ge hf).trans_le (hmono (by dsimp [mid] at *; omega))
  · exact ⟨le_rfl, hlo, hfit, fun _ _ _ => by omega⟩
termination_by hi - lo
decreasing_by all_goals omega

private def decodeDual (n d : ℕ) (hd : d < n.choose 3) :
    {t : StrictTriple n // lexRank n t = n.choose 3 - 1 - d} := by
  have hn : 3 ≤ n := by
    by_contra! h
    have hz := Nat.choose_eq_zero_of_lt h
    omega
  let a := largestAtMost (·.choose 3) d 2 (n - 1)
  obtain ⟨ha₂, han, ha, hamax⟩ :=
    largestAtMost_spec (·.choose 3) (Nat.choose_mono 3) d 2 (n - 1) (by omega) (by simp)
  change 2 ≤ a at ha₂
  change a ≤ n - 1 at han
  change a.choose 3 ≤ d at ha
  have ha' : d < (a + 1).choose 3 := by
    by_cases h : a + 1 ≤ n - 1
    · exact hamax (a + 1) (by change a < a + 1; omega) h
    · rwa [show a + 1 = n by omega]
  let rem₁ := d - a.choose 3
  have hrem₁ : rem₁ < a.choose 2 := by
    rw [choose3_succ] at ha'
    dsimp [rem₁]
    omega
  let b := largestAtMost (·.choose 2) rem₁ 1 (a - 1)
  obtain ⟨hb₁, hba, hb, hbmax⟩ :=
    largestAtMost_spec (·.choose 2) (Nat.choose_mono 2) rem₁ 1 (a - 1) (by omega) (by simp)
  change 1 ≤ b at hb₁
  change b ≤ a - 1 at hba
  change b.choose 2 ≤ rem₁ at hb
  have hb' : rem₁ < (b + 1).choose 2 := by
    by_cases h : b + 1 ≤ a - 1
    · exact hbmax (b + 1) (by change b < b + 1; omega) h
    · rwa [show b + 1 = a by omega]
  let c := rem₁ - b.choose 2
  have hcb : c < b := by
    rw [choose2_succ] at hb'
    dsimp [c]
    omega
  let t : StrictTriple n :=
    ⟨(⟨n - 1 - a, by omega⟩, ⟨n - 1 - b, by omega⟩, ⟨n - 1 - c, by omega⟩),
      by change n - 1 - a < n - 1 - b ∧ n - 1 - b < n - 1 - c; omega⟩
  refine ⟨t, ?_⟩
  change n.choose 3 - 1 - ((n - 1 - (n - 1 - a)).choose 3 +
    (n - 1 - (n - 1 - b)).choose 2 + (n - 1 - (n - 1 - c))) = n.choose 3 - 1 - d
  rw [show n - 1 - (n - 1 - a) = a by omega,
    show n - 1 - (n - 1 - b) = b by omega, show n - 1 - (n - 1 - c) = c by omega]
  have hrem₁_eq : rem₁ = d - a.choose 3 := rfl
  have hc_eq : c = rem₁ - b.choose 2 := rfl
  omega

def lexUnrank (n : ℕ) (r : Fin (n.choose 3)) : StrictTriple n :=
  (decodeDual n (n.choose 3 - 1 - r.val) (by have := r.isLt; omega)).val

theorem lexRank_lexUnrank (n : ℕ) (r : Fin (n.choose 3)) :
    lexRank n (lexUnrank n r) = r.val := by
  unfold lexUnrank
  rw [(decodeDual _ _ _).property]
  have := r.isLt
  omega

def lexRankEquiv (n : ℕ) : StrictTriple n ≃ Fin (n.choose 3) where
  toFun t := ⟨lexRank n t, lexRank_lt t⟩
  invFun := lexUnrank n
  left_inv t := (lexRank_strictMono n).injective (lexRank_lexUnrank n ⟨lexRank n t, lexRank_lt t⟩)
  right_inv r := Fin.ext (lexRank_lexUnrank n r)

@[expose] def efPos {m : ℕ} (lowBits : ℕ) (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  r i / 2 ^ lowBits + i.val

theorem efPos_strictMono {m : ℕ} (lowBits : ℕ) {r : Fin m → ℕ} (hr : Monotone r) :
    StrictMono (efPos lowBits r) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (Nat.div_le_div_right (hr hij.le)) hij

theorem eliasFano_injective {m : ℕ} (lowBits : ℕ) :
    Function.Injective (fun r : Fin m → ℕ => ((fun i => r i % 2 ^ lowBits), efPos lowBits r)) := by
  intro r s h
  funext i
  have hlow := congrFun (congrArg Prod.fst h) i
  change r i % 2 ^ lowBits = s i % 2 ^ lowBits at hlow
  have hhigh := congrFun (congrArg Prod.snd h) i
  change r i / 2 ^ lowBits + i.val = s i / 2 ^ lowBits + i.val at hhigh
  have hdiv := Nat.add_right_cancel hhigh
  calc
    r i = r i % 2 ^ lowBits + 2 ^ lowBits * (r i / 2 ^ lowBits) := (Nat.mod_add_div _ _).symm
    _ = s i % 2 ^ lowBits + 2 ^ lowBits * (s i / 2 ^ lowBits) := by rw [hlow, hdiv]
    _ = s i := Nat.mod_add_div _ _

end Isograph




````

# S6. $\mathbb{F}_{64}$ Algebra and Constant-Time Primitives

This module formalizes the results in Proposition 2 and Section 6.2 of the main paper.

## `Formal/FieldCT.lean`

````lean
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

public section

open Polynomial Module
open scoped BigOperators

namespace Isograph

@[expose] def ctMaskU8 (bit : UInt8) : UInt8 := 0 - (bit &&& 1)

@[expose] def ctIsZeroU8 (value : UInt8) : UInt8 :=
  let v := value.toUInt32
  (((v ||| (0 - v)) >>> 31).toUInt8) ^^^ 1

@[expose] def selectU8 (mask yes no : UInt8) : UInt8 :=
  (yes &&& mask) ||| (no &&& ~~~mask)

private def xtime (x : UInt8) : UInt8 :=
  ((x <<< 1) ^^^ ((0x43 : UInt8) &&& ctMaskU8 (x >>> 5))) &&& 0x3F

/-- The six Rust accumulator rounds, with the final shift omitted. -/
def gfMulCt (x y : UInt8) : UInt8 :=
  let acc := (0 : UInt8) ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  acc ^^^ (x &&& ctMaskU8 y)

def gfInvCt (x : UInt8) : UInt8 :=
  let x2 := gfMulCt x x
  let x4 := gfMulCt x2 x2
  let x8 := gfMulCt x4 x4
  let x16 := gfMulCt x8 x8
  let x32 := gfMulCt x16 x16
  gfMulCt (gfMulCt (gfMulCt (gfMulCt x2 x4) x8) x16) x32

-- Evaluate closed finite propositions in the kernel.
private theorem allBytes (P : UInt8 → Prop)
    (h : ∀ i : Fin 256, P (UInt8.ofNat i.val)) (x : UInt8) : P x := by
  simpa using h ⟨x.toNat, x.toNat_lt⟩

set_option maxRecDepth 4096 in
theorem ctMaskU8_spec (bit : UInt8) :
    ctMaskU8 bit = if bit &&& 1 = 0 then 0 else 255 :=
  allBytes (fun a => ctMaskU8 a = if a &&& 1 = 0 then 0 else 255) (by decide +kernel) bit

set_option maxRecDepth 4096 in
theorem ctIsZeroU8_spec (value : UInt8) :
    ctIsZeroU8 value = if value = 0 then 1 else 0 :=
  allBytes (fun a => ctIsZeroU8 a = if a = 0 then 1 else 0) (by decide +kernel) value

theorem selectU8_spec (mask yes no : UInt8) (i : Fin 8) :
    (selectU8 mask yes no).toBitVec.getLsbD i.val =
      if mask.toBitVec.getLsbD i.val then yes.toBitVec.getLsbD i.val
      else no.toBitVec.getLsbD i.val := by
  simp only [selectU8, UInt8.toBitVec_or, UInt8.toBitVec_and, UInt8.toBitVec_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt]
  cases mask.toBitVec.getLsbD i.val <;> simp

theorem selectU8_ctMaskU8 (bit yes no : UInt8) :
    selectU8 (ctMaskU8 bit) yes no = if bit &&& 1 = 0 then no else yes := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [selectU8_spec (i := ⟨i, hi⟩)]
  have h₀ : ∀ j : Fin 8, (0 : UInt8).toBitVec.getLsbD j.val = false := by decide
  have h₁ : ∀ j : Fin 8, (255 : UInt8).toBitVec.getLsbD j.val = true := by decide
  by_cases h : bit &&& 1 = 0
  · simp only [ctMaskU8_spec, ite_eq_left h, h₀ ⟨i, hi⟩, Bool.false_eq_true, ite_false]
  · simp only [ctMaskU8_spec, ite_eq_right h, h₁ ⟨i, hi⟩, ite_true]

theorem berlekamp_guard_equiv (step nsym erase_count : ℕ) :
    step + erase_count < nsym ↔ step < nsym - erase_count := by omega

@[expose] noncomputable def primPoly : Polynomial (ZMod 2) := X ^ 6 + X + 1

private theorem primPoly_degree : primPoly.natDegree = 6 := by
  unfold primPoly
  compute_degree; norm_num

private theorem primPoly_monic : primPoly.Monic := by
  show primPoly.leadingCoeff = 1
  rw [leadingCoeff, primPoly_degree]
  simp [primPoly, coeff_X_pow, coeff_X, coeff_one]

private theorem small_frobenius_coprime (d : ℕ) (hd : 0 < d) (hd' : d ≤ 3) :
    IsCoprime primPoly (X ^ Nat.card (ZMod 2) ^ d - X) := by
  have hc : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
  have htwo : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  rw [hc, sub_eq_add_neg, CharTwo.neg_eq]
  interval_cases d
  · refine ⟨1, X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    unfold primPoly
    ring_nf
    simp [htwo]
  · refine ⟨X ^ 3 + X ^ 2 + 1, X ^ 5 + X ^ 4 + X + 1, ?_⟩
    unfold primPoly
    ring_nf
    simp [htwo]
  · refine ⟨X ^ 6 + X ^ 4 + X ^ 3 + X + 1, X ^ 4 + X ^ 2 + X, ?_⟩
    unfold primPoly
    ring_nf
    simp [htwo]

theorem primPoly_irreducible : Irreducible primPoly := by
  have hu : ¬ IsUnit primPoly :=
    Polynomial.not_isUnit_of_natDegree_pos _ (by rw [primPoly_degree]; decide)
  apply (Polynomial.irreducible_iff_lt_natDegree_lt primPoly_monic.ne_zero hu).mpr
  · intro q _ hq hdvd
    simp only [Finset.mem_Ioc, primPoly_degree] at hq
    obtain ⟨f, hf, hfq⟩ := Polynomial.exists_irreducible_of_natDegree_pos hq.1
    have hfd : f.natDegree ≤ 3 :=
      (Polynomial.natDegree_le_of_dvd hfq (Polynomial.ne_zero_of_natDegree_gt hq.1)).trans hq.2
    have hpow := (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl f.natDegree)
    exact hf.not_isUnit
      ((small_frobenius_coprime f.natDegree hf.natDegree_pos hfd).isUnit_of_dvd' (hfq.trans hdvd) hpow)

abbrev GF64Quot := AdjoinRoot primPoly

instance : Fact (Irreducible primPoly) := ⟨primPoly_irreducible⟩

theorem primPoly_span_maximal :
    (Ideal.span {primPoly} : Ideal (Polynomial (ZMod 2))).IsMaximal := inferInstance

noncomputable instance : Field GF64Quot := inferInstanceAs (Field (AdjoinRoot primPoly))

private noncomputable def θ : GF64Quot := AdjoinRoot.root primPoly

private theorem theta_six : θ ^ 6 = θ + 1 := by
  have h : θ ^ 6 + θ + 1 = 0 := by
    change AdjoinRoot.mk primPoly X ^ 6 + AdjoinRoot.mk primPoly X + 1 = 0
    rw [← map_pow, ← map_add, ← map_one (AdjoinRoot.mk primPoly), ← map_add]
    exact AdjoinRoot.mk_self
  have hh : θ ^ 6 + (θ + 1) = 0 := by rwa [← add_assoc]
  let : CharP GF64Quot 2 := charP_of_injective_ringHom (AdjoinRoot.of primPoly).injective 2
  exact (eq_neg_of_add_eq_zero_left hh).trans (CharTwo.neg_eq _)

private def bitFlag (x i : UInt8) : Bool := x.toBitVec.getLsbD i.toNat

private def boolCoeff (b : Bool) : ZMod 2 := if b then 1 else 0

private def bitCoeff (x i : UInt8) : ZMod 2 := boolCoeff (bitFlag x i)

private theorem bitFlag_xor (x y i : UInt8) :
    bitFlag (x ^^^ y) i = xor (bitFlag x i) (bitFlag y i) := by
  simp [bitFlag, UInt8.toBitVec_xor, BitVec.getLsbD_xor]

private theorem coeff_xor (x y i : UInt8) :
    bitCoeff (x ^^^ y) i = bitCoeff x i + bitCoeff y i := by
  unfold bitCoeff
  rw [bitFlag_xor]
  cases bitFlag x i <;> cases bitFlag y i <;> decide

private noncomputable def ofCoeff : ZMod 2 →+* GF64Quot := AdjoinRoot.of primPoly

noncomputable def encodeByte (x : UInt8) : GF64Quot :=
  ofCoeff (bitCoeff x 0) + ofCoeff (bitCoeff x 1) * θ + ofCoeff (bitCoeff x 2) * θ ^ 2 +
    ofCoeff (bitCoeff x 3) * θ ^ 3 + ofCoeff (bitCoeff x 4) * θ ^ 4 +
    ofCoeff (bitCoeff x 5) * θ ^ 5

private theorem encodeByte_xor (x y : UInt8) :
    encodeByte (x ^^^ y) = encodeByte x + encodeByte y := by
  simp only [encodeByte, coeff_xor, map_add]
  ring

private theorem encodeByte_zero : encodeByte 0 = 0 := by
  simp [encodeByte, bitCoeff, bitFlag, boolCoeff]

private theorem encodeByte_one : encodeByte 1 = 1 := by
  simp [encodeByte, bitCoeff, bitFlag, boolCoeff]

set_option maxRecDepth 4096 in
private theorem mask_zero_iff (y : UInt8) : y &&& 1 = 0 ↔ bitFlag y 0 = false :=
  allBytes (fun a => a &&& 1 = 0 ↔ bitFlag a 0 = false) (by decide +kernel) y

private theorem encodeByte_mask (x y : UInt8) :
    encodeByte (x &&& ctMaskU8 y) = encodeByte x * ofCoeff (bitCoeff y 0) := by
  have h := selectU8_ctMaskU8 y x 0
  have hs : selectU8 (ctMaskU8 y) x 0 = x &&& ctMaskU8 y := by
    apply UInt8.toBitVec_inj.mp
    simp [selectU8]
  rw [hs] at h
  simp only [mask_zero_iff] at h
  rw [h]
  cases hb : bitFlag y 0 <;> simp [hb, bitCoeff, boolCoeff, encodeByte_zero]

set_option maxRecDepth 4096 in
private theorem bitCoeff_shift (x : UInt8) :
    bitCoeff (x >>> 1) 0 = bitCoeff x 1 ∧ bitCoeff (x >>> 1) 1 = bitCoeff x 2 ∧
    bitCoeff (x >>> 1) 2 = bitCoeff x 3 ∧ bitCoeff (x >>> 1) 3 = bitCoeff x 4 ∧
    bitCoeff (x >>> 1) 4 = bitCoeff x 5 :=
  allBytes (fun x =>
    bitCoeff (x >>> 1) 0 = bitCoeff x 1 ∧ bitCoeff (x >>> 1) 1 = bitCoeff x 2 ∧
    bitCoeff (x >>> 1) 2 = bitCoeff x 3 ∧ bitCoeff (x >>> 1) 3 = bitCoeff x 4 ∧
    bitCoeff (x >>> 1) 4 = bitCoeff x 5) (by decide +kernel) x

set_option maxRecDepth 4096 in
private theorem xtime_bits (x : UInt8) :
    bitFlag (xtime x) 0 = bitFlag x 5 ∧
    bitFlag (xtime x) 1 = xor (bitFlag x 0) (bitFlag x 5) ∧
    bitFlag (xtime x) 2 = bitFlag x 1 ∧
    bitFlag (xtime x) 3 = bitFlag x 2 ∧
    bitFlag (xtime x) 4 = bitFlag x 3 ∧
    bitFlag (xtime x) 5 = bitFlag x 4 :=
  allBytes (fun x =>
    bitFlag (xtime x) 0 = bitFlag x 5 ∧
    bitFlag (xtime x) 1 = xor (bitFlag x 0) (bitFlag x 5) ∧
    bitFlag (xtime x) 2 = bitFlag x 1 ∧
    bitFlag (xtime x) 3 = bitFlag x 2 ∧
    bitFlag (xtime x) 4 = bitFlag x 3 ∧
    bitFlag (xtime x) 5 = bitFlag x 4) (by decide +kernel) x

private theorem encodeByte_xtime (x : UInt8) : encodeByte (xtime x) = encodeByte x * θ := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := xtime_bits x
  have h (a b : Bool) : boolCoeff (xor a b) = boolCoeff a + boolCoeff b := by
    cases a <;> cases b <;> decide
  simp only [encodeByte, bitCoeff, h₀, h₁, h₂, h₃, h₄, h₅, h, map_add]
  calc
    _ = ofCoeff (boolCoeff (bitFlag x 0)) * θ + ofCoeff (boolCoeff (bitFlag x 1)) * θ ^ 2 +
        ofCoeff (boolCoeff (bitFlag x 2)) * θ ^ 3 + ofCoeff (boolCoeff (bitFlag x 3)) * θ ^ 4 +
        ofCoeff (boolCoeff (bitFlag x 4)) * θ ^ 5 +
        ofCoeff (boolCoeff (bitFlag x 5)) * (θ + 1) := by ring
    _ = _ := by rw [← theta_six]; ring

private theorem encodeByte_mul_ct (x y : UInt8) :
    encodeByte (gfMulCt x y) = encodeByte x * encodeByte y := by
  simp only [gfMulCt, encodeByte_xor, encodeByte_zero, zero_add, encodeByte_mask,
    encodeByte_xtime]
  simp only [(bitCoeff_shift _).1, (bitCoeff_shift _).2.1, (bitCoeff_shift _).2.2.1,
    (bitCoeff_shift _).2.2.2.1, (bitCoeff_shift _).2.2.2.2]
  conv_rhs => arg 2; rw [encodeByte]
  ring

@[expose] def GF64Bits := Fin 64

@[expose] def gf64Byte (x : GF64Bits) : UInt8 := UInt8.ofNat (show Fin 64 from x).val

private theorem byte_lt (x : GF64Bits) : gf64Byte x < 64 := by
  change UInt8.ofNat (show Fin 64 from x).val < UInt8.ofNat 64
  exact (UInt8.lt_ofNat_iff (by decide)).mpr (by
    rw [UInt8.toNat_ofNat_of_lt' ((show Fin 64 from x).isLt.trans (by decide))]
    exact (show Fin 64 from x).isLt)

private theorem byte_injective : Function.Injective gf64Byte := by
  intro x y h
  apply Fin.ext
  have h' := congrArg UInt8.toNat h
  change (UInt8.ofNat (show Fin 64 from x).val).toNat =
    (UInt8.ofNat (show Fin 64 from y).val).toNat at h'
  rwa [UInt8.toNat_ofNat_of_lt' ((show Fin 64 from x).isLt.trans (by decide)),
    UInt8.toNat_ofNat_of_lt' ((show Fin 64 from y).isLt.trans (by decide))] at h'

private def coeffs (x : Fin 64) (i : Fin 6) : ZMod 2 := bitCoeff (gf64Byte x) (UInt8.ofNat i.val)

set_option maxRecDepth 4096 in
private theorem high_bits_zero (x : UInt8) (hx : x < 64) :
    x.toBitVec.getLsbD 6 = false ∧ x.toBitVec.getLsbD 7 = false :=
  allBytes (fun a => a < 64 → a.toBitVec.getLsbD 6 = false ∧ a.toBitVec.getLsbD 7 = false)
    (by decide +kernel) x hx

private theorem coeffs_injective : Function.Injective coeffs := by
  intro x y h
  apply byte_injective
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hsmall : i < 6
  · have hinj : Function.Injective boolCoeff := by decide
    have hbit := hinj (congrFun h ⟨i, hsmall⟩)
    simpa [bitFlag, UInt8.toNat_ofNat_of_lt' (hsmall.trans (by decide : 6 < UInt8.size))]
      using hbit
  · obtain ⟨hx₆, hx₇⟩ := high_bits_zero _ (byte_lt x)
    obtain ⟨hy₆, hy₇⟩ := high_bits_zero _ (byte_lt y)
    have hlast : i = 6 ∨ i = 7 := by omega
    rcases hlast with rfl | rfl
    · exact hx₆.trans hy₆.symm
    · exact hx₇.trans hy₇.symm

private noncomputable def coeffEquiv : Fin 64 ≃ (Fin 6 → ZMod 2) :=
  Equiv.ofBijective coeffs ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨coeffs_injective, by simp⟩)

private noncomputable def quotientBasis : Basis (Fin 6) (ZMod 2) GF64Quot :=
  (AdjoinRoot.powerBasis' primPoly_monic).basis.reindex (finCongr primPoly_degree)

private theorem quotientBasis_apply (i : Fin 6) : quotientBasis i = θ ^ i.val := by
  simp only [quotientBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

noncomputable def byteEquiv : GF64Bits ≃ GF64Quot :=
  coeffEquiv.trans quotientBasis.equivFun.symm.toEquiv

private theorem byteEquiv_apply (x : GF64Bits) : byteEquiv x = encodeByte (gf64Byte x) := by
  change quotientBasis.equivFun.symm (coeffs x) = _
  rw [Basis.equivFun_symm_apply]
  simp only [quotientBasis_apply, Algebra.smul_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ofCoeff (bitCoeff (gf64Byte x) 0) * θ ^ 0 + _ = _
  simp [coeffs, encodeByte, ofCoeff, AdjoinRoot.algebraMap_eq]
  ring

noncomputable instance : Field GF64Bits := byteEquiv.field

noncomputable def gf64Equiv : GF64Bits ≃+* GF64Quot := byteEquiv.ringEquiv

private def ofByte (b : UInt8) (h : b < 64) : GF64Bits :=
  ⟨b.toNat, (UInt8.lt_ofNat_iff (by decide)).mp h⟩

private theorem byte_ofByte (b : UInt8) (h : b < 64) : gf64Byte (ofByte b h) = b :=
  UInt8.ofNat_toNat

private theorem xor_lt (x y : UInt8) (hx : x < 64) (hy : y < 64) : x ^^^ y < 64 := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_xor]
  exact Nat.xor_lt_two_pow (n := 6) hx hy

private theorem mask_lt (x y : UInt8) (hx : x < 64) : x &&& y < 64 := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_left hx

private theorem xtime_lt (x : UInt8) : xtime x < 64 := by
  unfold xtime
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_and]
  exact Nat.and_lt_two_pow _ (n := 6) (by decide)

private theorem gfMulCt_lt (x y : UInt8) (hx : x < 64) : gfMulCt x y < 64 := by
  unfold gfMulCt
  dsimp only
  repeat' first
    | exact xtime_lt _
    | apply xor_lt
    | apply mask_lt
    | exact hx
    | decide

theorem gf64_add_xor (x y : GF64Bits) : gf64Byte (x + y) = gf64Byte x ^^^ gf64Byte y := by
  let z := ofByte (gf64Byte x ^^^ gf64Byte y) (xor_lt _ _ (byte_lt x) (byte_lt y))
  have hz : gf64Byte z = gf64Byte x ^^^ gf64Byte y := byte_ofByte _ _
  suffices x + y = z by rw [this, hz]
  apply gf64Equiv.injective
  rw [map_add]
  change byteEquiv x + byteEquiv y = byteEquiv z
  simp only [byteEquiv_apply, hz, encodeByte_xor]

theorem gf64_mul_ct (x y : GF64Bits) : gf64Byte (x * y) = gfMulCt (gf64Byte x) (gf64Byte y) := by
  let z := ofByte (gfMulCt (gf64Byte x) (gf64Byte y)) (gfMulCt_lt _ _ (byte_lt x))
  have hz : gf64Byte z = gfMulCt (gf64Byte x) (gf64Byte y) := byte_ofByte _ _
  suffices x * y = z by rw [this, hz]
  apply gf64Equiv.injective
  rw [map_mul]
  change byteEquiv x * byteEquiv y = byteEquiv z
  simp only [byteEquiv_apply, hz, encodeByte_mul_ct]

theorem gf64Equiv_apply (x : GF64Bits) : gf64Equiv x = encodeByte (gf64Byte x) :=
  byteEquiv_apply x

theorem gfMulCt_agrees_quotient (x y : UInt8) :
    encodeByte (gfMulCt x y) = encodeByte x * encodeByte y := encodeByte_mul_ct x y

theorem gfInvCt_zero : gfInvCt 0 = 0 := by decide

theorem gfInvCt_spec (x : UInt8) (hx : x < 64) :
    gfMulCt x (gfInvCt x) = if x = 0 then 0 else 1 := by
  have h : ∀ i : Fin 64,
      gfMulCt (UInt8.ofNat i.val) (gfInvCt (UInt8.ofNat i.val)) =
        if UInt8.ofNat i.val = 0 then 0 else 1 := by decide +kernel
  simpa using h ⟨x.toNat, (UInt8.lt_ofNat_iff (by decide)).mp hx⟩

theorem gfInvCt_agrees_quotient (x : UInt8) (hx : x < 64) :
    encodeByte (gfInvCt x) = (encodeByte x)⁻¹ := by
  by_cases hz : x = 0
  · simp [hz, gfInvCt_zero, encodeByte_zero]
  · apply eq_inv_of_mul_eq_one_right
    rw [← gfMulCt_agrees_quotient, gfInvCt_spec x hx, ite_eq_right hz, encodeByte_one]

end Isograph


````

# S7. Programmatic Axiom Audit

The audit script and its recorded output list the axioms used by the checked declarations.

## `CheckAxioms.lean`

````lean
module

import Formal
import all Formal.GraphKernel
import all Formal.Projection
import all Formal.ScalingWall
import all Formal.WireCodec
import all Formal.FieldCT
import Lean.Elab.Print

open Lean Elab Command

/- Print the axiom report for the five modules, including their private lemmas.
    Reject unexpected assumptions and axiom declarations. -/
run_cmd do
  let env ← getEnv
  let moduleNames := #[`Formal.GraphKernel, `Formal.Projection, `Formal.ScalingWall,
    `Formal.WireCodec, `Formal.FieldCT]
  let modules := moduleNames.filterMap env.getModuleIdx?
  unless modules.size == moduleNames.size do
    throwError "The axiom audit requires all five formalization modules"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut theorems := #[`Isograph.lexRankEquiv, `Isograph.gf64Equiv]
  for (name, info) in env.constants do
    if (env.getModuleIdxFor? name).any modules.contains then
      match info with
      | .axiomInfo _ => throwError "Unexpected axiom declaration: {name}"
      | .thmInfo _ => theorems := theorems.push name
      | _ => pure ()
  for name in (theorems.qsort Name.lt) do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    let id := mkCIdent name
    elabCommand (← `(#print axioms $id))


````

## `AxiomReport.txt`

````text
'Isograph.berlekamp_guard_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernProb_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernoulli_parity_character_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernoulli_xor_piling_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.binom2_eq_choose' depends on axioms: [propext]
'Isograph.binom3_eq_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bipartite_has_nonzero_real_left_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.connected_f2_left_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.connected_f2_left_kernel_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.connected_nonbipartite_real_left_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.ctIsZeroU8_spec' depends on axioms: [propext, Quot.sound]
'Isograph.ctMaskU8_spec' depends on axioms: [propext, Quot.sound]
'Isograph.efPos_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.eliasFano_injective' depends on axioms: [propext, Quot.sound]
'Isograph.gf64Equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64Equiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64_add_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64_mul_ct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gfInvCt_agrees_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gfInvCt_spec' depends on axioms: [propext, Quot.sound]
'Isograph.gfInvCt_zero' depends on axioms: [propext, Quot.sound]
'Isograph.gfMulCt_agrees_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFactIrreduciblePolynomialZModOfNatNatPrimPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRankEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRank_lexUnrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRank_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.primPoly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.primPoly_span_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.projection_cancels_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.selectU8_ctMaskU8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.selectU8_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.single_projection_quadratic_wall_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.single_projection_quadratic_wall_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.allBytes' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.bitCoeff_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.bitFlag_xor' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.byteEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.byte_injective' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.byte_lt' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.byte_ofByte' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.coeff_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.coeffs_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_mul_ct' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_xtime' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.gfMulCt_lt' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.high_bits_zero' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.mask_lt' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.mask_zero_iff' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.primPoly_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.primPoly_monic' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.quotientBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.small_frobenius_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.theta_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.xor_lt' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.xtime_bits' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.xtime_lt' depends on axioms: [propext, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.incidence_vecMul_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.parityChar_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.parityChar_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.sum_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.choose2_succ' depends on axioms: [propext]
'_private.Formal.WireCodec.0.Isograph.choose3_succ' does not depend on any axioms
'_private.Formal.WireCodec.0.Isograph.dual_lt_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.dual_lt_universe' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.reflected_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdjoinRoot.powerBasis'.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.Walk.brecOn' does not depend on any axioms
'Isograph.incidenceMatrix.eq_1' does not depend on any axioms
'Isograph.instFieldGF64Quot._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFieldGF64Quot._proof_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instLinearOrderStrictTriple._proof_1' depends on axioms: [Quot.sound]
'Isograph.primPoly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.selectU8.eq_1' depends on axioms: [propext, Quot.sound]
'Isograph.tripleKey.eq_1' depends on axioms: [Quot.sound]
'_private.Formal.FieldCT.0.Isograph.berlekamp_guard_equiv._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FieldCT.0.Isograph.bitCoeff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.bitCoeff_shift._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FieldCT.0.Isograph.bitFlag.eq_1' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.boolCoeff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.byteEquiv._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.byteEquiv._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.coeffEquiv._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.coeffs.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.coeffs_injective._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.ctIsZeroU8_spec._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.ctMaskU8_spec._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.encodeByte_mask._simp_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.gfInvCt_spec._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.gfMulCt.eq_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.high_bits_zero._proof_1_1' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.mask_zero_iff._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.ofByte._proof_1' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.ofCoeff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.primPoly_irreducible._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FieldCT.0.Isograph.quotientBasis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.xtime_bits._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.alternates' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.values_eq' does not depend on any axioms
'_private.Formal.GraphKernel.0.Isograph.connected_nonbipartite_real_left_kernel_zero._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.bernProb.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.bernWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.bernoulli_parity_character_sum._simp_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.parityChar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.binom3_eq_choose._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_10' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_11' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_12' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_14' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_15' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_16' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_17' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_18' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_20' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_21' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_23' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_24' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_25' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_26' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_27' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_29' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_5' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_6' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_7' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_8' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.decodeDual._proof_9' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.dual_lt_next._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.dual_lt_next._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.dual_lt_universe._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost.eq_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost.eq_def' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._proof_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._proof_1_5' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._proof_1_6' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._proof_1_7' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec._unary' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRankEquiv._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRankEquiv._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRankEquiv._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_lexUnrank._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_lt._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_strictMono._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_strictMono._proof_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_strictMono._proof_1_5' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_strictMono._proof_1_6' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_strictMono._proof_1_7' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexRank_strictMono._simp_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexUnrank._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.lexUnrank._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.reflected_order._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.WireCodec.0.PSigma.casesOn._arg_pusher' does not depend on any axioms
'_private.Formal.GraphKernel.0.Isograph.Walk.alternates._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.alternates._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost._unary._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost._unary._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost._unary.eq_def' depends on axioms: [propext, Quot.sound]
````

