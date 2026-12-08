---
title: 'Computational Supplement to "Isograph: Binary Public-Key Encryption from High-Girth Planted Covers over GF(2)": Complete Lean 4 + Mathlib & hax Formalization'
author: 'R. Fisher \orcidlink{0009-0006-2441-3282}^[Braid Dynamics Applied Research Group]'
date: December 8, 2026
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
  - '\usepackage{newunicodechar}'
  - '\newunicodechar{⦃}{\ensuremath{\{\!\{}}'
  - '\newunicodechar{⦄}{\ensuremath{\}\!\}}}'
  - '\DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\footnotesize}'
  - '\AddToHook{begindocument/end}{\renewcommand{\formalrunningtitle}{Isograph Computational Supplement}}'
---

# S1. Verification Environment & Build Configuration

Use the Lean version in `lean-toolchain` and the Mathlib revision in `lakefile.toml`.

## Testbed and Reproduction Commands

The local desktop workstation has an AMD Ryzen 5 5500 with 12 logical
processors and runs Microsoft Windows 26H2 (build 26300.9974).
The installed compiler reports `rustc 1.100.1 (20ddd0171 2026-11-25)`.
The reported Timecop, Kani, and libFuzzer audits used Linux (`x86_64-unknown-linux-gnu`),
`rustc 1.100.1`, Valgrind 3.22.0, `kani-verifier 0.68.0` (`CBMC 6.11.0`),
and `cargo-audit v0.23.0`.

Run the v0.7 Rust tests, benchmarks, Python reference suite, and timing checks from the project root.

```sh
cargo test --release --manifest-path rust/Cargo.toml --all-features
cargo test --release --manifest-path rust/Cargo.toml --features hazmat --test kat
cargo run --release --manifest-path rust/Cargo.toml --features hazmat --example bench
python -m pytest -v python/tests
python experiments/rust_interop.py
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset ephemeral --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static --samples 4000
cargo run --release --manifest-path rust/Cargo.toml --features hazmat \
  --example ct_dudect -- --preset static256 --samples 2000
```

Run the v0.7 assurance suite (supply-chain audit, Miri UB checks, Kani CBMC
17-harness MIR proofs, and 48-check Valgrind Timecop audit) from the project root.

```sh
cargo audit -f rust/Cargo.lock
cargo +nightly miri test --manifest-path rust/Cargo.toml --lib
cargo kani --manifest-path rust/Cargo.toml --features hazmat
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release \
  --manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind
valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
  rust/target/release/examples/ct_valgrind
```

The default CLI feature supports `keygen`, `encaps`, `decaps`, `inspect`,
and `bench`. Install the v0.7 CLI from the checkout and run a Static256 exchange.

```sh
cargo install --path rust
isograph keygen --preset static256 --pk pk.isog --sk sk.isgk
isograph encaps --pk pk.isog --ct ct.bin --ss-out sender.key
isograph decaps --sk sk.isgk --ct ct.bin --ss-out receiver.key
isograph inspect pk.isog
isograph bench --preset static256 --trials 3
```

Run the unified Lean 4.36.0 + Mathlib + `hax` verification from `formal/`.
The cache command fetches prebuilt Mathlib artifacts. The final two commands
reproduce both programmatic axiom audits in Section S11.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env lean CheckIsographCoreAxioms.lean
```

## `lean-toolchain`

````text
leanprover/lean4:v4.36.0
````

## `lakefile.toml`

````toml
name = "isograph-formal"
version = "0.1.0"
defaultTargets = ["Formal", "IsographCore"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

[[require]]
name = "aeneas"
git = "https://github.com/pereq-dev/aeneas.git"
rev = "cfd79c8dfbf5c40cce1fb0bcf0cd0698ba648139"
subDir = "backends/lean"

[[require]]
name = "hax"
git = "https://github.com/cryspen/hax-lean.git"
rev = "8f2728292310da4d111339e9b0859eaea6aa4848"

[[lean_lib]]
name = "Formal"

[[lean_lib]]
name = "IsographCore"
````

## `Formal.lean`

````lean
module

public import Formal.GraphKernel
public import Formal.Projection
public import Formal.ScalingWall
public import Formal.WireCodec
public import Formal.FieldCT
public import Formal.RMCodec
public import Formal.RSDecoder
public import Formal.FixedWeight
````

## `IsographCore.lean`

````lean
module

public import IsographCore.Extraction
public import IsographCore.Verification.ProofObligations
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

# S3. Projection Cancellation, Bernoulli Piling-Up, Spreadness, and Tilted DFR

This module formalizes Lemma 1, Proposition 1, Lemma 2 (fixed-weight and Bernoulli spreadness), the even-weight $V R_1$ kernel theorem, and the tilted fixed-weight DFR bound of Corollary 1.

## `Formal/Projection.lean`

````lean
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.BigOperators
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


/-- Constant row sums in the second factor multiply the row sums of the first. -/
theorem constant_weight_vr1_even_kernel {L m t : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2))
    (R1 : Matrix (Fin m) (Fin t) (ZMod 2)) (d1 : ℕ)
    (hV : ∀ i, ∑ j, V i j = 0) (hR1 : ∀ j, ∑ c, R1 j c = d1) :
    (V * R1).mulVec (fun _ => 1) = 0 := by
  have h : R1.mulVec (fun _ => 1) = fun _ => (d1 : ZMod 2) := by
    funext j
    simpa [Matrix.mulVec, dotProduct] using hR1 j
  rw [← Matrix.mulVec_mulVec, h]
  funext i
  change (∑ j, V i j * (d1 : ZMod 2)) = 0
  rw [← Finset.sum_mul, hV, zero_mul]

def binarySupport {m : ℕ} (e : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun i => e i = 1)

def WeightSet (m w : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun e => (binarySupport e).card = w)

@[simp] theorem mem_WeightSet {m w : ℕ} (e : Fin m → ZMod 2) :
    e ∈ WeightSet m w ↔ (binarySupport e).card = w := by simp [WeightSet]

theorem card_WeightSet (m w : ℕ) : (WeightSet m w).card = m.choose w := by
  classical
  rw [← show ((Finset.univ : Finset (Fin m)).powersetCard w).card = m.choose w by simp]
  apply Finset.card_bij (fun e _ => binarySupport e)
  · intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_WeightSet e).mp he⟩
  · intro a _ b _ h
    funext i
    have hi : a i = 1 ↔ b i = 1 := by
      simpa [binarySupport] using Finset.ext_iff.mp h i
    have cases₂ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases cases₂ (a i) with ha | ha <;> rcases cases₂ (b i) with hb | hb <;>
      simp_all
  · intro s hs
    let e : Fin m → ZMod 2 := fun i => if i ∈ s then 1 else 0
    have he : binarySupport e = s := by ext i; by_cases hi : i ∈ s <;> simp [binarySupport, e, hi]
    exact ⟨e, (mem_WeightSet e).mpr ((congrArg Finset.card he).trans (Finset.mem_powersetCard.mp hs).2), he⟩

theorem bernProb_eq_weight {m : ℕ} (η : ℝ) (e : Fin m → ZMod 2) :
    bernProb η e = η ^ (binarySupport e).card * (1 - η) ^ (m - (binarySupport e).card) := by
  classical
  let s := binarySupport e
  have hc : (Finset.univ \ s).card = m - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  unfold bernProb
  rw [← Finset.prod_sdiff (s₁ := s) (Finset.subset_univ _), mul_comm]
  change (∏ i ∈ s, bernWeight η (e i)) * (∏ i ∈ Finset.univ \ s, bernWeight η (e i)) =
    η ^ s.card * (1 - η) ^ (m - s.card)
  rw [← hc, ← Finset.prod_const, ← Finset.prod_const]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have : e i = 1 := by simpa [s, binarySupport] using hi
    simp [bernWeight, this]
  · apply Finset.prod_congr rfl
    intro i hi
    have : e i ≠ 1 := by simpa [s, binarySupport] using hi
    simp [bernWeight, this]

theorem spreadness_bernoulli {m n d : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (T : Matrix (Fin m) (Fin d) (ZMod 2))
    (μ : Fin d → ZMod 2) (C : Fin m → ZMod 2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hhalf : θ ≤ 1 / 2) :
    (∑ x : Fin n → ZMod 2, bernProb θ (C - H.mulVec x - T.mulVec μ)) / (2 ^ n : ℝ)
      ≤ (1 - θ) ^ m ∧ (1 - θ) ^ m ≤ Real.exp (-(m : ℝ) * θ) := by
  constructor
  · have hb (e : Fin m → ZMod 2) : bernProb θ e ≤ (1 - θ) ^ m := by
      unfold bernProb
      have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => bernWeight θ (e i)) (g := fun _ => 1 - θ)
        (by intro i _; unfold bernWeight; split <;> linarith)
        (by intro i _; unfold bernWeight; split <;> linarith)
      simpa using h
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (fun x _ => hb (C - H.mulVec x - T.mulVec μ)) :
        (∑ x : Fin n → ZMod 2, bernProb θ (C - H.mulVec x - T.mulVec μ)) ≤
          ∑ _ : Fin n → ZMod 2, (1 - θ) ^ m)
  · rw [show -(m : ℝ) * θ = (m : ℝ) * -θ by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-θ)]) _

theorem spreadness_fixed_weight {m n d w : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (T : Matrix (Fin m) (Fin d) (ZMod 2))
    (μ : Fin d → ZMod 2) (C : Fin m → ZMod 2) (hw : w ≤ m) :
    (∑ x : Fin n → ZMod 2, ∑ e ∈ WeightSet m w,
      (if H.mulVec x + T.mulVec μ + e = C then 1 else 0 : ℝ)) /
      ((2 ^ n : ℝ) * m.choose w) ≤ 1 / (m.choose w : ℝ) := by
  classical
  have hchoose : (0 : ℝ) < m.choose w := by exact_mod_cast Nat.choose_pos hw
  have hb (x : Fin n → ZMod 2) : (∑ e ∈ WeightSet m w,
      (if H.mulVec x + T.mulVec μ + e = C then 1 else 0 : ℝ)) ≤ 1 := by
    let a := H.mulVec x + T.mulVec μ
    change (∑ e ∈ WeightSet m w, (if a + e = C then 1 else 0 : ℝ)) ≤ 1
    simp only [add_comm a, ← eq_sub_iff_add_eq, Finset.sum_ite_eq']
    split <;> norm_num
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → ZMod 2)))
    (fun x _ => hb x)
  have hsum' : (∑ x : Fin n → ZMod 2, ∑ e ∈ WeightSet m w,
      (if H.mulVec x + T.mulVec μ + e = C then 1 else 0 : ℝ)) ≤ (2 : ℝ) ^ n := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hsum') hchoose.le

theorem fixed_weight_tilted_dfr_bound {m w : ℕ} (Fail : (Fin m → ZMod 2) → Prop)
    [DecidablePred Fail] (hw : w ≤ m) (η : ℝ) (hη : 0 < η) (hη' : η < 1) :
    (∑ e ∈ WeightSet m w, (if Fail e then 1 else 0 : ℝ)) / (m.choose w : ℝ) ≤
      (∑ e : Fin m → ZMod 2, if Fail e then bernProb η e else 0) /
        ((m.choose w : ℝ) * η ^ w * (1 - η) ^ (m - w)) := by
  let q := η ^ w * (1 - η) ^ (m - w)
  have hq : 0 < q := mul_pos (pow_pos hη _) (pow_pos (sub_pos.mpr hη') _)
  have hc : (0 : ℝ) < m.choose w := by exact_mod_cast Nat.choose_pos hw
  rw [mul_assoc]
  change _ ≤ _ / ((m.choose w : ℝ) * q)
  rw [le_div_iff₀ (mul_pos hc hq), ← mul_assoc, div_mul_cancel₀ _ hc.ne', Finset.sum_mul]
  calc
    _ = ∑ e ∈ WeightSet m w, if Fail e then bernProb η e else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [bernProb_eq_weight, (mem_WeightSet e).mp he]
      split <;> simp [q]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro e _ _
      split
      · rw [bernProb_eq_weight]
        exact mul_nonneg (pow_nonneg hη.le _) (pow_nonneg (sub_nonneg.mpr hη'.le) _)
      · exact le_rfl)


theorem finite_product_pushforward {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq ι] (weight : ι → A → ℝ) (map : ι → A → B)
    (f : (ι → B) → ℝ) :
    (∑ x : ι → A, (∏ i, weight i (x i)) * f (fun i => map i (x i))) =
      ∑ y : ι → B, (∏ i, ∑ a : A, if map i a = y i then weight i a else 0) * f y := by
  classical
  calc
    _ = ∑ x : ι → A, ∑ y : ι → B,
          if (fun i => map i (x i)) = y then (∏ i, weight i (x i)) * f y else 0 := by
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Fintype.prod_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.prod_ite_zero]
      simp only [← funext_iff, ite_mul, zero_mul]

private theorem parity_mass (η : ℝ) (k : ℕ) (b : ZMod 2) :
    (∑ v : Fin k → ZMod 2, if (∑ i, v i) = b then bernProb η v else 0) =
      bernWeight ((1 - (1 - 2 * η) ^ k) / 2) b := by
  have hb : b = 0 ∨ b = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
  rcases hb with rfl | rfl
  · have hs (v : Fin k → ZMod 2) :
        (if (∑ i, v i) = 0 then bernProb η v else 0) =
          bernProb η v - (if (∑ i, v i) = 1 then bernProb η v else 0) := by
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (∑ i, v i) with h | h <;>
        simp [h, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    simp_rw [hs]
    rw [Finset.sum_sub_distrib, bernProb_normalized, bernoulli_xor_piling_up]
    simp [bernWeight, show (0 : ZMod 2) ≠ 1 by decide]
  · simp [bernWeight, bernoulli_xor_piling_up]

private theorem projection_bernoulli_layout {L m k : ℕ} {ι : Type*} [Fintype ι]
    (layout : ((Fin L × Fin k) ⊕ ι) ≃ Fin m) (η : ℝ) (f : (Fin L → ZMod 2) → ℝ) :
    (∑ e : Fin m → ZMod 2, bernProb η e *
      f (fun r => ∑ j, e (layout (.inl (r, j))))) =
      ∑ y : Fin L → ZMod 2, bernProb ((1 - (1 - 2 * η) ^ k) / 2) y * f y := by
  classical
  let W := (Fin L → Fin k → ZMod 2) × (ι → ZMod 2)
  let e : W ≃ (Fin m → ZMod 2) :=
    ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.arrowCongr layout (Equiv.refl _))
  have hl (v : W) (i : Fin L) (j : Fin k) : e v (layout (.inl (i,j))) = v.1 i j := by simp [e, Equiv.sumArrowEquivProdArrow, Equiv.prodCongr, Equiv.curry]
  have hr (v : W) (i : ι) : e v (layout (.inr i)) = v.2 i := by simp [e, Equiv.sumArrowEquivProdArrow, Equiv.prodCongr, Equiv.curry]
  have hf (v : W) : bernProb η (e v) =
      (∏ i, bernProb η (v.1 i)) * ∏ j, bernWeight η (v.2 j) := by
    unfold bernProb
    rw [← layout.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [hl, hr]
  have hn : (∑ v : ι → ZMod 2, ∏ i, bernWeight η (v i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [sum_zmod_two]
    have h : (0 : ZMod 2) ≠ 1 := by decide
    simp [bernWeight, h]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [hf, hl]
  have hs (v : Fin L → Fin k → ZMod 2) :
      (∑ a : ι → ZMod 2, ((∏ i, bernProb η (v i)) * ∏ j, bernWeight η (a j)) *
          f (fun i => ∑ j, v i j)) = (∏ i, bernProb η (v i)) * f (fun i => ∑ j, v i j) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
  simp only [hs]
  rw [finite_product_pushforward]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact parity_mass η k (y i)

/-- Disjoint rows use disjoint Bernoulli coordinates. Every output bit has the parity law
for a row of size `k`, and their joint law is the product of these marginals. -/
theorem projection_bernoulli_law {L m k : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2))
    (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (η : ℝ) (f : (Fin L → ZMod 2) → ℝ) :
    (∑ e : Fin m → ZMod 2, bernProb η e * f (V.mulVec e)) =
      ∑ y : Fin L → ZMod 2, bernProb ((1 - (1 - 2 * η) ^ k) / 2) y * f y := by
  classical
  let row (i : Fin L) : Fin k ≃ binarySupport (V i) :=
    (finCongr (hw i).symm).trans (binarySupport (V i)).equivFin.symm
  let atPos : Fin L × Fin k → Fin m := fun ij => (row ij.1 ij.2).val
  have hinj : Function.Injective atPos := by
    intro ⟨i,j⟩ ⟨i',j'⟩ h
    change (row i j).val = (row i' j').val at h
    have hi : i = i' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd hne) (row i j).property (h ▸ (row i' j').property)
    subst i'
    exact Prod.ext rfl ((row i).injective (Subtype.ext h))
  let layout := (Equiv.sumCongr (Equiv.ofInjective atPos hinj) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range atPos))
  have he (i : Fin L) (j : Fin k) : layout (.inl (i,j)) = atPos (i,j) := rfl
  have hm (e : Fin m → ZMod 2) : V.mulVec e = fun i => ∑ j, e (layout (.inl (i,j))) := by
    funext i
    change (∑ j, V i j * e j) = _
    simp only [he]
    rw [← Finset.sum_subset (Finset.subset_univ (binarySupport (V i)))]
    · have h (j : Fin m) (hj : j ∈ binarySupport (V i)) : V i j * e j = e j := by
        have : V i j = 1 := by simpa [binarySupport] using hj
        rw [this, one_mul]
      rw [Finset.sum_congr rfl h, ← Finset.sum_attach (binarySupport (V i))]
      exact ((row i).sum_comp (fun j => e j.val)).symm
    · intro j _ hj
      have ho : V i j ≠ 1 := by simpa [binarySupport] using hj
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (V i j) with h | h <;> simp_all
  simp_rw [hm]
  exact projection_bernoulli_layout layout η f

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

This module formalizes Proposition 2 and Section 6.2 of the main paper.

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

# S7. $\mathrm{RM}(1,5)$ Distance and Fast Walsh-Hadamard Decoding

This module formalizes the weight enumerator, disjoint radius-7 balls, and Fast Walsh-Hadamard decoding properties of the inner $\mathrm{RM}(1,5)$ code used in Section 3.4 and Corollary 1.

## `Formal/RMCodec.lean`

````lean
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.BitVec
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import all Init.Data.BitVec.Folds
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace Isograph

def parity5 (v : BitVec 6) : Bool :=
  v.getLsbD 0 ^^ v.getLsbD 1 ^^ v.getLsbD 2 ^^ v.getLsbD 3 ^^ v.getLsbD 4

def rmBit (sym : Fin 64) (x : Fin 32) : Bool :=
  let s : BitVec 6 := ⟨sym⟩
  parity5 (s &&& BitVec.ofNat 6 x.val) ^^ s.getLsbD 5

def rmMask (sym : Fin 64) : BitVec 32 :=
  (BitVec.iunfoldr (fun x (_ : Unit) => ((), rmBit sym x)) ()).snd

@[simp] theorem rmMask_getLsbD (sym : Fin 64) (x : Fin 32) :
    (rmMask sym).getLsbD x.val = rmBit sym x :=
  BitVec.iunfoldr_getLsbD (fun _ => ()) x (fun _ => rfl)

private theorem fin64_toBitVec_xor (a b : Fin 64) :
    (⟨a ^^^ b⟩ : BitVec 6) = (⟨a⟩ : BitVec 6) ^^^ (⟨b⟩ : BitVec 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor]
  change (a.val ^^^ b.val) % 64 = a.val ^^^ b.val
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt)

theorem rmMask_xor (a b : Fin 64) : rmMask (a ^^^ b) = rmMask a ^^^ rmMask b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let x : Fin 32 := ⟨j, hj⟩
  change (rmMask (a ^^^ b)).getLsbD x.val = (rmMask a ^^^ rmMask b).getLsbD x.val
  rw [BitVec.getLsbD_xor]
  simp only [rmMask_getLsbD, rmBit, fin64_toBitVec_xor]
  let A : BitVec 6 := ⟨a⟩
  let B : BitVec 6 := ⟨b⟩
  let X := BitVec.ofNat 6 x.val
  change (parity5 ((A ^^^ B) &&& X) ^^ (A ^^^ B).getLsbD 5) =
    ((parity5 (A &&& X) ^^ A.getLsbD 5) ^^ (parity5 (B &&& X) ^^ B.getLsbD 5))
  clear_value A B X
  unfold parity5
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  have h (a b x : Bool) : ((a ^^ b) && x) = ((a && x) ^^ (b && x)) := by
    cases a <;> cases b <;> cases x <;> decide
  simp only [h]
  let : Std.Associative xor := ⟨Bool.xor_assoc⟩
  let : Std.Commutative xor := ⟨Bool.xor_comm⟩
  ac_rfl

def rmBits (r : BitVec 32) (i : Fin 32) : Bool := r.getLsbD i.val

def rmWeight (r : BitVec 32) : ℕ :=
  (Finset.univ.filter (fun i => rmBits r i = true)).card

def rmDist (r s : BitVec 32) : ℕ := hammingDist (rmBits r) (rmBits s)

set_option maxRecDepth 4096 in
private theorem rmMask_weight (s : Fin 64) :
    rmWeight (rmMask s) = if s = 0 then 0 else if s = 32 then 32 else 16 := by
  have h : ∀ s : Fin 64, (List.finRange 32).countP (rmBit s) =
      if s = 0 then 0 else if s = 32 then 32 else 16 := by decide +kernel
  rw [← h s]
  simp only [rmWeight, rmBits, rmMask_getLsbD, Finset.card, Finset.filter_val,
    Finset.val_univ_fin, ← Multiset.countP_eq_card_filter, Multiset.coe_countP]
  congr 1

set_option maxRecDepth 4096 in
theorem rmMask_weight_enumerator :
    (Finset.univ.filter (fun s => rmWeight (rmMask s) = 0)).card = 1 ∧
    (Finset.univ.filter (fun s => rmWeight (rmMask s) = 16)).card = 62 ∧
    (Finset.univ.filter (fun s => rmWeight (rmMask s) = 32)).card = 1 := by
  simp_rw [rmMask_weight]
  decide +kernel

theorem rmMask_min_dist {s : Fin 64} (hs : s ≠ 0) : 16 ≤ rmWeight (rmMask s) := by
  rw [rmMask_weight, ite_eq_right hs]
  split <;> decide

theorem rmDist_eq_weight_xor (r s : BitVec 32) : rmDist r s = rmWeight (r ^^^ s) := by
  unfold rmDist hammingDist rmWeight
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  change (r.getLsbD i.val ≠ s.getLsbD i.val) ↔ (r ^^^ s).getLsbD i.val = true
  rw [BitVec.getLsbD_xor]
  cases r.getLsbD i.val <;> cases s.getLsbD i.val <;> decide

theorem rmMask_pair_dist {a b : Fin 64} (h : a ≠ b) : 16 ≤ rmDist (rmMask a) (rmMask b) := by
  rw [rmDist_eq_weight_xor, ← rmMask_xor]
  apply rmMask_min_dist
  intro hz
  apply h
  have he := congrArg (fun s : Fin 64 => (⟨s⟩ : BitVec 6)) hz
  rw [fin64_toBitVec_xor] at he
  have hh := congrArg (fun x : BitVec 6 => x ^^^ (⟨b⟩ : BitVec 6)) he
  simpa [BitVec.xor_assoc] using congrArg BitVec.toFin hh

theorem rm_balls_disjoint (r : BitVec 32) {a b : Fin 64} (h : a ≠ b) :
    ¬ (rmDist r (rmMask a) ≤ 7 ∧ rmDist r (rmMask b) ≤ 7) := by
  intro ⟨ha, hb⟩
  have ht := hammingDist_triangle_left (rmBits (rmMask a)) (rmBits (rmMask b)) (rmBits r)
  have hd := rmMask_pair_dist h
  unfold rmDist at *
  omega

def butterfly (width : ℕ) (f : Fin 32 → ℤ) (u : Fin 32) : ℤ :=
  let lo : Fin 32 := Fin.ofNat 32 (u.val &&& (31 ^^^ width))
  let hi : Fin 32 := Fin.ofNat 32 (u.val ||| width)
  if (u.val &&& width) = 0 then f lo + f hi else f lo - f hi

def fwht32 (f : Fin 32 → ℤ) : Fin 32 → ℤ :=
  butterfly 16 (butterfly 8 (butterfly 4 (butterfly 2 (butterfly 1 f))))

def walshSign (u x : Fin 32) : ℤ :=
  if parity5 (BitVec.ofNat 6 (u.val &&& x.val)) then -1 else 1

private def delta (x u : Fin 32) : ℤ := if x = u then 1 else 0

private theorem butterfly_sum (w : ℕ) (f : Fin 32 → ℤ) (g : Fin 32 → Fin 32 → ℤ) :
    butterfly w (fun i => ∑ x, g x i * f x) =
      fun i => ∑ x, butterfly w (g x) i * f x := by
  funext i
  unfold butterfly
  split
  · simp only [add_mul, Finset.sum_add_distrib]
  · simp only [sub_mul, Finset.sum_sub_distrib]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem fwht32_delta : ∀ u x : Fin 32, fwht32 (delta x) u = walshSign u x := by
  decide +kernel

theorem fwht32_spec (f : Fin 32 → ℤ) (u : Fin 32) :
    fwht32 f u = ∑ x, walshSign u x * f x := by
  classical
  have h : (fun i => ∑ x, delta x i * f x) = f := by funext i; simp [delta]
  conv_lhs => rw [← h]
  simp only [fwht32, butterfly_sum]
  exact Finset.sum_congr rfl (fun x _ => congrArg (· * f x) (fwht32_delta u x))

def bipolar (r : BitVec 32) (x : Fin 32) : ℤ := if r.getLsbD x.val then -1 else 1

def rmFrequency (s : Fin 64) : Fin 32 := Fin.ofNat 32 s.val

def rmSignedScore (r : BitVec 32) (s : Fin 64) : ℤ :=
  (-1) ^ (s.val / 32) * fwht32 (bipolar r) (rmFrequency s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem rmSign : ∀ (s : Fin 64) (x : Fin 32),
    (-1 : ℤ) ^ (s.val / 32) * walshSign (rmFrequency s) x =
      (if rmBit s x then -1 else 1) := by decide +kernel

theorem fwht32_hamming_identity (r : BitVec 32) (s : Fin 64) :
    rmSignedScore r s = 32 - 2 * (rmDist r (rmMask s) : ℤ) := by
  unfold rmSignedScore
  rw [fwht32_spec, Finset.mul_sum]
  simp only [← mul_assoc, rmSign]
  have h (x : Fin 32) : (if rmBit s x then (-1 : ℤ) else 1) * bipolar r x =
      1 - 2 * (if rmBits r x ≠ rmBits (rmMask s) x then 1 else 0) := by
    simp only [bipolar, rmBits, rmMask_getLsbD]
    cases rmBit s x <;> cases r.getLsbD x.val <;> decide
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 2
  simp [rmDist, hammingDist, Finset.sum_ite]


def rmLift (u : Fin 32) (negative : Bool) : Fin 64 :=
  ⟨u.val + (if negative then 32 else 0), by cases negative <;> simp <;> omega⟩

def rmSignedSymbol (f : Fin 32 → ℤ) (u : Fin 32) : Fin 64 :=
  rmLift u (decide (f u < 0))

private theorem rmLift_frequency (u : Fin 32) (b : Bool) : rmFrequency (rmLift u b) = u := by
  apply Fin.ext
  change (u.val + (if b then 32 else 0)) % 32 = u.val
  cases b <;> simp

private theorem rmLift_constant (u : Fin 32) (b : Bool) :
    (rmLift u b).val / 32 = if b then 1 else 0 := by
  change (u.val + (if b then 32 else 0)) / 32 = _
  cases b <;> simp

theorem rmSignedSymbol_score (r : BitVec 32) (u : Fin 32) :
    rmSignedScore r (rmSignedSymbol (fwht32 (bipolar r)) u) = |fwht32 (bipolar r) u| := by
  unfold rmSignedScore rmSignedSymbol
  rw [rmLift_frequency, rmLift_constant]
  split
  · rename_i h
    rw [decide_eq_true_eq] at h
    simp [abs_of_neg h]
  · rename_i h
    have h' : 0 ≤ fwht32 (bipolar r) u := by simpa using h
    simp [abs_of_nonneg h']

theorem rm_decode_exact_on_ball (r : BitVec 32) (s : Fin 64) (hs : rmDist r (rmMask s) ≤ 7) :
    let f := fwht32 (bipolar r)
    let u := rmFrequency s
    (∀ v, v ≠ u → |f v| < |f u|) ∧
      rmSignedSymbol f u = s ∧ (32 - |f u|) / 2 = (rmDist r (rmMask s) : ℤ) := by
  dsimp only
  let f := fwht32 (bipolar r)
  let u := rmFrequency s
  change (∀ v, v ≠ u → |f v| < |f u|) ∧
    rmSignedSymbol f u = s ∧ (32 - |f u|) / 2 = _
  have hs' : (rmDist r (rmMask s) : ℤ) ≤ 7 := by exact_mod_cast hs
  have h := fwht32_hamming_identity r s
  have hpow : s.val / 32 = 0 ∨ s.val / 32 = 1 := by omega
  have habs : |f u| = 32 - 2 * (rmDist r (rmMask s) : ℤ) := by
    change (-1 : ℤ) ^ (s.val / 32) * f u = _ at h
    rcases hpow with hp | hp
    · rw [hp, pow_zero, one_mul] at h
      rw [abs_of_nonneg (by omega), h]
    · rw [hp, pow_one, neg_one_mul] at h
      rw [abs_of_nonpos (by omega), h]
  have hclose (v : Fin 32) (hv : |f u| ≤ |f v|) :
      rmDist r (rmMask (rmSignedSymbol f v)) ≤ 7 := by
    have he := fwht32_hamming_identity r (rmSignedSymbol f v)
    change rmSignedScore r (rmSignedSymbol (fwht32 (bipolar r)) v) = _ at he
    rw [rmSignedSymbol_score] at he
    change |f v| = _ at he
    omega
  have heq (v : Fin 32) (hv : |f u| ≤ |f v|) : rmSignedSymbol f v = s := by
    by_contra hne
    exact rm_balls_disjoint r hne ⟨hclose v hv, hs⟩
  refine ⟨?_, heq u le_rfl, ?_⟩
  · intro v hv
    by_contra! hle
    have he := congrArg rmFrequency (heq v hle)
    exact hv (by simpa only [rmSignedSymbol, rmLift_frequency] using he)
  · rw [habs]
    omega

/-- Costs are zero for a correct symbol, one for an erasure, and two for a wrong symbol. -/
def rmCost (r : BitVec 32) (s : Fin 64) : ℕ :=
  if rmDist r (rmMask s) ≤ 7 then 0
  else if ∃ t : Fin 64, rmDist r (rmMask t) ≤ 7 then 2 else 1

private theorem rmDist_xor_right (a b t : BitVec 32) :
    rmDist (a ^^^ t) (b ^^^ t) = rmDist a b := by
  simp only [rmDist_eq_weight_xor]
  congr 1
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc t b t, BitVec.xor_comm t b,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem fin64_xor_cancel (s t : Fin 64) : s ^^^ t ^^^ t = s := by
  suffices (⟨s ^^^ t ^^^ t⟩ : BitVec 6) = (⟨s⟩ : BitVec 6) from congrArg BitVec.toFin this
  simp [fin64_toBitVec_xor, BitVec.xor_assoc]

theorem rm_cost_coset (r : BitVec 32) (s t : Fin 64) :
    rmCost (r ^^^ rmMask t) (s ^^^ t) = rmCost r s := by
  unfold rmCost
  rw [rmMask_xor, rmDist_xor_right]
  have h : (∃ j : Fin 64, rmDist (r ^^^ rmMask t) (rmMask j) ≤ 7) ↔
      ∃ j : Fin 64, rmDist r (rmMask j) ≤ 7 := by
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j ^^^ t, ?_⟩
    · rw [← fin64_xor_cancel j t, rmMask_xor, rmMask_xor, rmDist_xor_right] at hj
      simpa only [rmMask_xor] using hj
    · simpa only [rmMask_xor, rmDist_xor_right] using hj
  simp only [h]

instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

@[irreducible] def rmChannelProb (p : ℝ) (s : Fin 64) (cost : ℕ) : ℝ :=
  ∑ e : BitVec 32, if rmCost (e ^^^ rmMask s) s = cost
    then p ^ rmWeight e * (1 - p) ^ (32 - rmWeight e) else 0

private theorem rmMask_zero : rmMask 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (rmMask_getLsbD 0 ⟨i, hi⟩).trans
    (((by decide +kernel : ∀ j : Fin 32, rmBit 0 j = false) ⟨i, hi⟩).trans
      BitVec.getLsbD_zero.symm)

theorem rm_channel_prob_coset (p : ℝ) (s : Fin 64) (cost : ℕ) :
    rmChannelProb p s cost = rmChannelProb p 0 cost := by
  unfold rmChannelProb
  apply Finset.sum_congr rfl
  intro e _
  have hz : ∀ s : Fin 64, 0 ^^^ s = s := by decide
  have he := rm_cost_coset e 0 s
  rw [hz] at he
  rw [he, rmMask_zero, show e ^^^ (0 : BitVec 32) = e from BitVec.xor_zero]

theorem rm_channel_coset (p : ℝ) (s : Fin 64) :
    (rmChannelProb p s 0, rmChannelProb p s 2, rmChannelProb p s 1) =
      (rmChannelProb p 0 0, rmChannelProb p 0 2, rmChannelProb p 0 1) := by
  simp only [rm_channel_prob_coset p s]

theorem rm_weight_term_monotone {w : ℕ} (hw : 9 ≤ w) :
    MonotoneOn (fun p : ℝ => p ^ w * (1 - p) ^ (32 - w)) (Set.Icc 0 (9 / 32)) := by
  have hd (p : ℝ) : HasDerivAt (fun p : ℝ => p ^ w * (1 - p) ^ (32 - w))
      ((w : ℝ) * p ^ (w - 1) * (1 - p) ^ (32 - w) +
        p ^ w * ((32 - w : ℕ) * (1 - p) ^ (32 - w - 1) * (-1))) p := by
    simpa [Pi.mul_def, Pi.pow_def] using (hasDerivAt_pow w p).mul
      (((hasDerivAt_id' p).const_sub 1).pow (32 - w))
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  have hp' := interior_subset hp
  change 0 ≤ p ∧ p ≤ (9 : ℝ) / 32 at hp'
  rw [(hd p).deriv]
  by_cases h : w < 32
  · have ha : w = (w - 1) + 1 := by omega
    have hb : 32 - w = (32 - w - 1) + 1 := by omega
    have hc : ((32 - w : ℕ) : ℝ) = 32 - (w : ℝ) := by
      rw [Nat.cast_sub h.le, Nat.cast_ofNat]
    have hwp : p ^ w = p ^ (w - 1) * p := by conv_lhs => rw [ha, pow_succ]
    have hbp : (1 - p) ^ (32 - w) = (1 - p) ^ (32 - w - 1) * (1 - p) := by
      conv_lhs => rw [hb, pow_succ]
    rw [hwp, hbp, hc]
    calc
      0 ≤ p ^ (w - 1) * (1 - p) ^ (32 - w - 1) * ((w : ℝ) - 32 * p) :=
        mul_nonneg (mul_nonneg (pow_nonneg hp'.1 _) (pow_nonneg (by linarith [hp'.2]) _))
          (by
            have hcast : (9 : ℝ) ≤ w := by exact_mod_cast hw
            linarith [hp'.2])
      _ = _ := by ring
  · have hz : 32 - w = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz]
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (pow_nonneg hp'.1 (w - 1))

private theorem rmCost_zero_weight (e : BitVec 32) :
    rmCost e 0 = 0 ↔ rmWeight e ≤ 7 := by
  have h : rmDist e (rmMask 0) = rmWeight e := by
    rw [rmDist_eq_weight_xor, rmMask_zero]
    exact congrArg rmWeight BitVec.xor_zero
  unfold rmCost
  rw [h]
  split <;> rename_i he
  · simp [he]
  · split <;> simp [he]

private theorem rm_wrong_weight (e : BitVec 32) (he : rmCost e 0 = 2) : 9 ≤ rmWeight e := by
  unfold rmCost at he
  split at he
  · contradiction
  · split at he
    · rename_i h
      obtain ⟨t, ht⟩ := h
      have ht0 : t ≠ 0 := by
        rintro rfl
        omega
      have hd := rmMask_pair_dist ht0
      have hb := hammingDist_triangle_left (rmBits (rmMask t)) (rmBits (rmMask 0)) (rmBits e)
      change rmDist (rmMask t) (rmMask 0) ≤ rmDist e (rmMask t) + rmDist e (rmMask 0) at hb
      have hz : rmDist e (rmMask 0) = rmWeight e := by
        rw [rmDist_eq_weight_xor, rmMask_zero]
        exact congrArg rmWeight BitVec.xor_zero
      rw [hz] at hb
      omega
    · contradiction

theorem rm_error_monotone (s : Fin 64) :
    MonotoneOn (fun p => rmChannelProb p s 2) (Set.Icc 0 (9 / 32)) := by
  intro p hp q hq hpq
  change rmChannelProb p s 2 ≤ rmChannelProb q s 2
  rw [rm_channel_prob_coset p s, rm_channel_prob_coset q s]
  unfold rmChannelProb
  have hz (e : BitVec 32) : e ^^^ rmMask 0 = e := by rw [rmMask_zero]; exact BitVec.xor_zero
  apply Finset.sum_le_sum
  intro e _
  rw [hz]
  split
  · rename_i he
    exact rm_weight_term_monotone (rm_wrong_weight e he) hp hq hpq
  · exact le_rfl


def wordBitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → Bool) where
  toFun r i := r.getLsbD i.val
  invFun f := (BitVec.iunfoldr (fun i (_ : Unit) => ((), f i)) ()).snd
  left_inv _r := BitVec.eq_of_getLsbD_eq (fun i hi =>
    BitVec.iunfoldr_getLsbD (fun _ => ()) ⟨i, hi⟩ (fun _ => rfl))
  right_inv _f := funext fun i =>
    BitVec.iunfoldr_getLsbD (fun _ => ()) i (fun _ => rfl)

private def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def bitExpectation {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ v, (∏ i, bitWeight p (v i)) * f v

private theorem bitExpectation_succ {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    bitExpectation p f =
      (1 - p) * bitExpectation p (fun v => f (Fin.cons false v)) +
      p * bitExpectation p (fun v => f (Fin.cons true v)) := by
  unfold bitExpectation
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hb, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Fin.consEquiv, Fin.prod_univ_succ, bitWeight, Finset.mul_sum, mul_assoc]

private theorem bitExpectation_parameter {n : ℕ} (f : (Fin n → Bool) → ℝ) (hf : Monotone f) :
    MonotoneOn (fun p => bitExpectation p f) (Set.Icc 0 1) := by
  induction n with
  | zero =>
    intro p _ q _ _
    simp [bitExpectation]
  | succ n ih =>
    intro p hp q hq hpq
    change bitExpectation p f ≤ bitExpectation q f
    rw [bitExpectation_succ, bitExpectation_succ]
    let F := fun v : Fin n → Bool => f (Fin.cons false v)
    let G := fun v : Fin n → Bool => f (Fin.cons true v)
    have hF : Monotone F := fun a b hab => hf (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hab j)
    have hG : Monotone G := fun a b hab => hf (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hab j)
    have hFG : bitExpectation p F ≤ bitExpectation p G := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left
      · apply hf
        intro i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      · apply Finset.prod_nonneg
        intro i _
        unfold bitWeight
        split
        · exact hp.1
        · exact sub_nonneg.mpr hp.2
    change (1-p) * bitExpectation p F + p * bitExpectation p G ≤
      (1-q) * bitExpectation q F + q * bitExpectation q G
    calc
      _ ≤ (1-q) * bitExpectation p F + q * bitExpectation p G := by
        have := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hFG)
        nlinarith only [this]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (ih F hF hp hq hpq) (sub_nonneg.mpr hq.2))
        (mul_le_mul_of_nonneg_left (ih G hG hp hq hpq) hq.1)

private theorem bitWeight_word (p : ℝ) (e : BitVec 32) :
    (∏ i, bitWeight p (wordBitsEquiv 32 e i)) =
      p ^ rmWeight e * (1 - p) ^ (32 - rmWeight e) := by
  let s : Finset (Fin 32) := Finset.univ.filter (fun i => rmBits e i = true)
  have hc : (Finset.univ \ s).card = 32 - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  rw [← Finset.prod_sdiff (s₁ := s) (Finset.subset_univ _), mul_comm]
  change (∏ i ∈ s, bitWeight p (rmBits e i)) * (∏ i ∈ Finset.univ \ s, bitWeight p (rmBits e i)) = _
  change _ = p ^ s.card * (1 - p) ^ (32 - s.card)
  rw [← hc, ← Finset.prod_const, ← Finset.prod_const]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have h : rmBits e i = true := by simpa [s] using hi
    simp [bitWeight, h]
  · apply Finset.prod_congr rfl
    intro i hi
    have h : rmBits e i = false := by simpa [s] using hi
    simp [bitWeight, h]

private theorem rm_non_success_tail (p : ℝ) (s : Fin 64) :
    rmChannelProb p s 1 + rmChannelProb p s 2 =
      bitExpectation p (fun v : Fin 32 → Bool =>
        if 8 ≤ (Finset.univ.filter (fun i => v i = true)).card then 1 else 0) := by
  rw [rm_channel_prob_coset p s, rm_channel_prob_coset p s]
  unfold rmChannelProb bitExpectation
  rw [← Finset.sum_add_distrib, ← (wordBitsEquiv 32).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  rw [bitWeight_word, rmMask_zero, show e ^^^ (0 : BitVec 32) = e from BitVec.xor_zero]
  change _ = _ * (if 8 ≤ rmWeight e then 1 else 0)
  have h := rmCost_zero_weight e
  generalize hc_eq : rmCost e 0 = c at *
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
    subst c
    unfold rmCost
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  rcases hc with rfl | rfl | rfl <;>
    simp_all [show (8 ≤ rmWeight e) ↔ ¬ rmWeight e ≤ 7 by omega]

theorem rm_cost_monotone (s : Fin 64) :
    MonotoneOn (fun p => rmChannelProb p s 1 + rmChannelProb p s 2) (Set.Icc 0 (9 / 32)) ∧
      MonotoneOn (fun p => rmChannelProb p s 2) (Set.Icc 0 (9 / 32)) := by
  refine ⟨?_, rm_error_monotone s⟩
  intro p hp q hq hpq
  change rmChannelProb p s 1 + rmChannelProb p s 2 ≤ rmChannelProb q s 1 + rmChannelProb q s 2
  rw [rm_non_success_tail, rm_non_success_tail]
  apply bitExpectation_parameter _ _ (Set.Icc_subset_Icc_right (by norm_num) hp)
    (Set.Icc_subset_Icc_right (by norm_num) hq) hpq
  intro a b hab
  have h : (Finset.univ.filter (fun i => a i = true)).card ≤
      (Finset.univ.filter (fun i => b i = true)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hh : true ≤ b i := by simpa only [hi] using hab i
    cases hb : b i
    · rw [hb] at hh
      exact ((by decide : ¬ true ≤ false) hh).elim
    · rfl
  dsimp only
  split <;> split <;> norm_num; omega


theorem rmCost_le_two (r : BitVec 32) (s : Fin 64) : rmCost r s ≤ 2 := by
  unfold rmCost
  split
  · decide
  · split <;> decide

/-- The population count only needs the five low bits because the point is below 32. -/
theorem rmMask_rust_bit (s : Fin 64) (point : Fin 32) :
    (if (rmMask s).getLsbD point.val then 1 else 0 : ℕ) =
      ((List.range 5).countP ((s.val &&& point.val).testBit) % 2) ^^^ (s.val >>> 5) := by
  rw [rmMask_getLsbD]
  exact (by decide +kernel : ∀ (s : Fin 64) (point : Fin 32),
    (if rmBit s point then 1 else 0 : ℕ) =
      ((List.range 5).countP ((s.val &&& point.val).testBit) % 2) ^^^ (s.val >>> 5)) s point

end Isograph
````

# S8. Concrete Berlekamp-Massey, Chien, and Forney Reed-Solomon Decoding

This module formalizes the concrete $\mathbb{F}_{64}$ Reed-Solomon error-erasure decoder (Berlekamp-Massey, Chien search, Forney evaluation, systematic padding) and outer trinomial-tail monotonicity used in Section 3.4 and Corollary 1.

## `Formal/RSDecoder.lean`

````lean
module

public import Formal.FieldCT
public import Formal.Projection
public import Formal.RMCodec
public import Mathlib.LinearAlgebra.Vandermonde
import all Formal.FieldCT
import all Formal.Projection
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

@[expose] public section

open Polynomial
open scoped BigOperators

namespace Isograph

noncomputable section

def rsTheta : GF64Quot := AdjoinRoot.root primPoly

private def thetaBytePow : ℕ → UInt8
  | 0 => 1
  | k + 1 => gfMulCt (thetaBytePow k) 2

private theorem encodeByte_two : encodeByte 2 = rsTheta := by
  unfold encodeByte bitCoeff boolCoeff bitFlag rsTheta
  change ofCoeff 0 + ofCoeff 1 * θ + ofCoeff 0 * θ ^ 2 + ofCoeff 0 * θ ^ 3 +
    ofCoeff 0 * θ ^ 4 + ofCoeff 0 * θ ^ 5 = θ
  simp

private theorem thetaBytePow_spec (k : ℕ) : encodeByte (thetaBytePow k) = rsTheta ^ k := by
  induction k with
  | zero => exact encodeByte_one
  | succ k ih => rw [thetaBytePow, gfMulCt_agrees_quotient, ih, encodeByte_two, pow_succ]

theorem rsTheta_order : orderOf rsTheta = 63 := by
  have h63 : rsTheta ^ 63 = 1 := by
    rw [← thetaBytePow_spec, show thetaBytePow 63 = 1 by decide +kernel, encodeByte_one]
  have hneq (k : ℕ) (hk : thetaBytePow k < 64) (hne : thetaBytePow k ≠ 1) : rsTheta ^ k ≠ 1 := by
    intro h
    rw [← thetaBytePow_spec, ← encodeByte_one] at h
    have he : gf64Equiv (ofByte (thetaBytePow k) hk) = gf64Equiv (ofByte 1 (by decide)) := by
      simpa only [gf64Equiv_apply, byte_ofByte]
    exact hne (by simpa only [byte_ofByte] using congrArg gf64Byte (gf64Equiv.injective he))
  have hd := orderOf_dvd_of_pow_eq_one h63
  have hb : orderOf rsTheta < 64 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  have hf : ∀ d : Fin 64, d.val ∣ 63 → d.val = 63 ∨ d.val ∣ 21 ∨ d.val ∣ 9 := by decide
  rcases hf ⟨orderOf rsTheta, hb⟩ hd with h | h | h
  · exact h
  · exact (hneq 21 (by decide +kernel) (by decide +kernel) (orderOf_dvd_iff_pow_eq_one.mp h)).elim
  · exact (hneq 9 (by decide +kernel) (by decide +kernel) (orderOf_dvd_iff_pow_eq_one.mp h)).elim

theorem rsTheta_pow_injective : Set.InjOn (rsTheta ^ ·) (Set.Iio 63) := by
  rw [← rsTheta_order]
  exact pow_injOn_Iio_orderOf

def rsPoint {n : ℕ} (i : Fin n) : GF64Quot := rsTheta ^ (n - 1 - i.val)

theorem rsPoint_injective {n : ℕ} (hn : n ≤ 63) : Function.Injective (@rsPoint n) := by
  intro i j hij
  have h := rsTheta_pow_injective (x₁ := n - 1 - i.val) (x₂ := n - 1 - j.val)
    (show n - 1 - i.val < 63 by omega) (show n - 1 - j.val < 63 by omega) hij
  exact Fin.ext (by omega)

theorem rsPoint_ne_zero {n : ℕ} (i : Fin n) : rsPoint i ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h' := pow_orderOf_eq_one rsTheta
  rw [rsTheta_order, h] at h'
  simp at h'

def rsSyndrome {n : ℕ} (v : Fin n → GF64Quot) (j : ℕ) : GF64Quot :=
  ∑ i, v i * rsPoint i ^ j

def IsRSCodeword {n : ℕ} (v : Fin n → GF64Quot) : Prop :=
  ∀ j : Fin (n - 22), rsSyndrome v j.val = 0

theorem rs_codeword_sub {n : ℕ} {a b : Fin n → GF64Quot}
    (ha : IsRSCodeword a) (hb : IsRSCodeword b) : IsRSCodeword (a - b) := by
  intro j
  simp only [rsSyndrome, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((ha j).trans (hb j).symm)

theorem rs_min_dist {n : ℕ} (hn : n ≤ 63) {v : Fin n → GF64Quot}
    (hv : IsRSCodeword v) (hz : v ≠ 0) : n - 22 + 1 ≤ hammingNorm v := by
  classical
  by_contra! h
  let s : Finset (Fin n) := Finset.univ.filter (fun i => v i ≠ 0)
  change s.card < n - 22 + 1 at h
  let e := s.equivFin.symm
  let x : Fin s.card → GF64Quot := fun i => rsPoint (e i).val
  let u : Fin s.card → GF64Quot := fun i => v (e i).val
  have hd : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact (rsPoint_injective hn).comp (Subtype.val_injective.comp e.injective)
  have hm : (Matrix.vandermonde x).transpose.mulVec u = 0 := by
    funext j
    change (∑ i : Fin s.card, x i ^ j.val * u i) = 0
    have he : (∑ i : Fin s.card, x i ^ j.val * u i) = ∑ i ∈ s, v i * rsPoint i ^ j.val := by
      change (∑ i : Fin s.card, rsPoint (e i).val ^ j.val * v (e i).val) = _
      rw [← Finset.sum_attach s]
      simpa [mul_comm] using e.sum_comp (fun i : s => rsPoint i.val ^ j.val * v i.val)
    rw [he, Finset.sum_subset (Finset.subset_univ s)]
    · exact hv ⟨j.val, by omega⟩
    · intro i _ hi
      have : v i = 0 := by simpa [s] using hi
      simp [this]
  have zu := Matrix.eq_zero_of_mulVec_eq_zero hd hm
  apply hz
  funext i
  by_cases hi : i ∈ s
  · have hh := congrFun zu (e.symm ⟨i, hi⟩)
    simpa [u] using hh
  · simpa [s] using hi

/-- The differing non-erased locations of a candidate word. -/
def rsErrors {n : ℕ} (r c : Fin n → GF64Quot) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ∉ S ∧ r i ≠ c i)

theorem rs_locator_unique {n : ℕ} (hn : n ≤ 63) (r a b : Fin n → GF64Quot)
    (S E₁ E₂ : Finset (Fin n)) (ha : IsRSCodeword a) (hb : IsRSCodeword b)
    (h₁ : 2 * E₁.card + S.card ≤ n - 22) (h₂ : 2 * E₂.card + S.card ≤ n - 22)
    (ha' : rsErrors r a S ⊆ E₁) (hb' : rsErrors r b S ⊆ E₂) : a = b := by
  by_contra hne
  have hmin := rs_min_dist hn (rs_codeword_sub ha hb) (sub_ne_zero.mpr hne)
  have hsub : Finset.univ.filter (fun i => (a - b) i ≠ 0) ⊆ S ∪ E₁ ∪ E₂ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hi
    by_contra hh
    simp only [Finset.mem_union, not_or] at hh
    have hia : r i = a i := by
      by_contra hia
      exact hh.1.2 (ha' (by simp [rsErrors, hh.1.1, hia]))
    have hib : r i = b i := by
      by_contra hib
      exact hh.2 (hb' (by simp [rsErrors, hh.1.1, hib]))
    exact hi (hia.symm.trans hib)
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (S ∪ E₁) E₂
  have hs := Finset.card_union_le S E₁
  change n - 22 + 1 ≤ (Finset.univ.filter (fun i => (a - b) i ≠ 0)).card at hmin
  omega

def rsZeroErasures {n : ℕ} (r : Fin n → GF64Quot) (S : Finset (Fin n)) (i : Fin n) :
    GF64Quot := if i ∈ S then 0 else r i

def rsFactor {n : ℕ} (i : Fin n) : GF64Quot[X] :=
  1 - C (rsPoint i) * X

def rsLocator {n : ℕ} (A : Finset (Fin n)) : GF64Quot[X] :=
  ∏ i ∈ A, rsFactor i

def rsEvaluator {n : ℕ} (A : Finset (Fin n)) (b : Fin n → GF64Quot) : GF64Quot[X] :=
  ∑ i ∈ A, C (b i) * rsLocator (A.erase i)

private def rsGeom {n : ℕ} (i : Fin n) (k : ℕ) : GF64Quot[X] :=
  ∑ j ∈ Finset.range k, (C (rsPoint i) * X) ^ j

def rsSyndromePoly {n : ℕ} (r : Fin n → GF64Quot) : GF64Quot[X] :=
  ∑ j ∈ Finset.range (n - 22), C (rsSyndrome r j) * X ^ j

theorem rs_erase_syndrome_step {n : ℕ} (b : Fin n → GF64Quot) (A : Finset (Fin n))
    {i : Fin n} (hi : i ∈ A) (j : ℕ) :
    (∑ t ∈ A, b t * rsPoint t ^ (j + 1)) -
      rsPoint i * (∑ t ∈ A, b t * rsPoint t ^ j) =
      ∑ t ∈ A.erase i, (b t * (rsPoint t - rsPoint i)) * rsPoint t ^ j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ hi]
  simp only [pow_succ]
  rw [show b i * (rsPoint i ^ j * rsPoint i) - rsPoint i * (b i * rsPoint i ^ j) = 0 by ring,
    add_zero]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem rsSyndromePoly_geom {n : ℕ} (v : Fin n → GF64Quot) :
    rsSyndromePoly v = ∑ i, C (v i) * rsGeom i (n - 22) := by
  simp only [rsSyndromePoly, rsSyndrome, map_sum, Finset.sum_mul, rsGeom, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_pow, mul_assoc]

private theorem rsSyndromePoly_codeword {n : ℕ} {r c : Fin n → GF64Quot} (hc : IsRSCodeword c) :
    rsSyndromePoly r = rsSyndromePoly (r - c) := by
  apply Finset.sum_congr rfl
  intro j hj
  have h := hc ⟨j, Finset.mem_range.mp hj⟩
  change rsSyndrome c j = 0 at h
  have hsub : rsSyndrome (r - c) j = rsSyndrome r j - rsSyndrome c j := by
    simp [rsSyndrome, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, h, sub_zero]

private theorem rsLocator_extract {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    rsLocator A = rsFactor i * rsLocator (A.erase i) := by
  unfold rsLocator
  exact (Finset.mul_prod_erase _ _ hi).symm

private theorem rsEvaluator_degree {n : ℕ} (A : Finset (Fin n)) (b : Fin n → GF64Quot) :
    (rsEvaluator A b).degree < (A.card : WithBot ℕ) := by
  classical
  apply (degree_sum_le _ _).trans_lt
  rw [Finset.sup_lt_iff]
  · intro i hi
    have hdeg (t : Fin n) : (rsFactor t).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le (by simp)
      exact natDegree_mul_le.trans (by simp)
    have hloc : (rsLocator (A.erase i)).natDegree ≤ (A.erase i).card := by
      apply (natDegree_prod_le _ _).trans
      simpa using Finset.sum_le_sum (s := A.erase i) (fun t _ => hdeg t)
    have hC := natDegree_mul_le (p := C (b i)) (q := rsLocator (A.erase i))
    rw [natDegree_C, zero_add] at hC
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (hC.trans_lt (hloc.trans_lt (Finset.card_erase_lt_of_mem hi))))
  · exact WithBot.bot_lt_coe _

theorem rs_key_equation {n : ℕ} {c : Fin n → GF64Quot} (hc : IsRSCodeword c)
    (r : Fin n → GF64Quot) (S E : Finset (Fin n))
    (hE : rsErrors r c S ⊆ E) (hradius : 2 * E.card + S.card ≤ n - 22) :
    let A := S ∪ E
    let b := rsZeroErasures r S - c
    (rsEvaluator A b).degree < (A.card : WithBot ℕ) ∧ A.card ≤ n - 22 ∧
      X ^ (n - 22) ∣ rsLocator A * rsSyndromePoly (rsZeroErasures r S) - rsEvaluator A b := by
  classical
  dsimp only
  let A := S ∪ E
  let b := rsZeroErasures r S - c
  change (rsEvaluator A b).degree < (A.card : WithBot ℕ) ∧ A.card ≤ n - 22 ∧ _
  have hcard : A.card ≤ S.card + E.card := Finset.card_union_le S E
  refine ⟨rsEvaluator_degree A b, by omega, ?_⟩
  rw [rsSyndromePoly_codeword hc, rsSyndromePoly_geom]
  change X ^ (n - 22) ∣ rsLocator A * (∑ i, C (b i) * rsGeom i (n - 22)) - rsEvaluator A b
  have hb (i : Fin n) (hi : i ∉ A) : b i = 0 := by
    have hs : i ∉ S := fun h => hi (Finset.mem_union_left E h)
    have he : r i = c i := by
      by_contra h
      exact hi (Finset.mem_union_right S (hE (by simp [rsErrors, hs, h])))
    simp [b, rsZeroErasures, hs, he]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by simp [hb i hi]),
    Finset.mul_sum, rsEvaluator, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have h : rsFactor i * rsGeom i (n - 22) = 1 - (C (rsPoint i) * X) ^ (n - 22) := by
    rw [rsFactor, rsGeom, mul_comm]
    exact geom_sum_mul_neg _ _
  refine ⟨-(rsLocator (A.erase i) * C (b i) * C (rsPoint i) ^ (n - 22)), ?_⟩
  calc
    _ = rsLocator (A.erase i) * C (b i) * (rsFactor i * rsGeom i (n - 22) - 1) := by
      rw [rsLocator_extract hi]
      ring
    _ = _ := by rw [h, mul_pow]; ring

private theorem rsFactor_eval_self {n : ℕ} (i : Fin n) :
    (rsFactor i).eval (rsPoint i)⁻¹ = 0 := by
  simp [rsFactor, rsPoint_ne_zero]

private theorem rsFactor_eval_ne_zero {n : ℕ} (hn : n ≤ 63) {i j : Fin n} (hij : j ≠ i) :
    (rsFactor j).eval (rsPoint i)⁻¹ ≠ 0 := by
  simp only [rsFactor, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_ne_zero]
  intro h
  exact hij (rsPoint_injective hn ((mul_inv_eq_iff_eq_mul₀ (rsPoint_ne_zero i)).mp h.symm |>.trans (one_mul _)))

theorem forney_formula_char2 {n : ℕ} (hn : n ≤ 63) (A : Finset (Fin n))
    (b : Fin n → GF64Quot) {i : Fin n} (hi : i ∈ A) :
    let x := rsPoint i
    let p := ∏ j ∈ A.erase i, (1 - rsPoint j * x⁻¹)
    (rsLocator A).derivative.eval x⁻¹ = x * p ∧
      (rsLocator A).derivative.eval x⁻¹ ≠ 0 ∧
      b i = x * (rsEvaluator A b).eval x⁻¹ / (rsLocator A).derivative.eval x⁻¹ := by
  classical
  dsimp only
  let x := rsPoint i
  let p := ∏ j ∈ A.erase i, (1 - rsPoint j * x⁻¹)
  change (rsLocator A).derivative.eval x⁻¹ = x * p ∧ _ ∧ _
  let : CharP GF64Quot 2 := charP_of_injective_ringHom (AdjoinRoot.of primPoly).injective 2
  have hp : (rsLocator (A.erase i)).eval x⁻¹ = p := by simp [rsLocator, p, rsFactor, eval_prod]
  have hpn : p ≠ 0 := by
    rw [← hp, rsLocator, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr
      (fun j hj => rsFactor_eval_ne_zero hn (Finset.mem_erase.mp hj).1)
  have hder : (rsLocator A).derivative.eval x⁻¹ = x * p := by
    rw [rsLocator_extract hi, derivative_mul]
    have hx : (rsFactor i).eval x⁻¹ = 0 := rsFactor_eval_self i
    simp only [eval_add, eval_mul, hx, hp, zero_mul, add_zero]
    change ((rsFactor i).derivative.eval x⁻¹) * p = rsPoint i * p
    simp [rsFactor, CharTwo.neg_eq]
  have hval : (rsEvaluator A b).eval x⁻¹ = b i * p := by
    rw [rsEvaluator, show eval x⁻¹ (∑ j ∈ A, C (b j) * rsLocator (A.erase j)) =
      ∑ j ∈ A, (C (b j) * rsLocator (A.erase j)).eval x⁻¹ from map_sum (evalRingHom _) _ _,
      ← Finset.sum_erase_add _ _ hi]
    have hz : (∑ j ∈ A.erase i, (C (b j) * rsLocator (A.erase j)).eval x⁻¹) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji : i ∈ A.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩
      rw [rsLocator_extract hji]
      simp [x, rsFactor_eval_self]
    rw [hz, zero_add, eval_mul, eval_C, hp]
  refine ⟨hder, hder ▸ mul_ne_zero (rsPoint_ne_zero i) hpn, ?_⟩
  rw [hder, hval, eq_div_iff (mul_ne_zero (rsPoint_ne_zero i) hpn)]
  ring

structure BoundedRSDecoder {n : ℕ} (padOK : (Fin n → GF64Quot) → Prop) where
  run : (Fin n → GF64Quot) → Finset (Fin n) → (Fin n → GF64Quot) × Bool
  sound : ∀ r S, (run r S).2 = true →
    let out := (run r S).1
    ∃ R : Finset (Fin n), Disjoint R S ∧ rsErrors r out S ⊆ R ∧
      2 * R.card + S.card ≤ n - 22 ∧ IsRSCodeword out ∧ padOK out
  complete : ∀ r S c, IsRSCodeword c → padOK c →
    2 * (rsErrors r c S).card + S.card ≤ n - 22 → (run r S).2 = true

theorem bounded_distance_iff_radius {n : ℕ} (hn : n ≤ 63) {padOK : (Fin n → GF64Quot) → Prop}
    (decoder : BoundedRSDecoder padOK) (r c : Fin n → GF64Quot) (S : Finset (Fin n))
    (hc : IsRSCodeword c) (hp : padOK c) :
    decoder.run r S = (c, true) ↔ 2 * (rsErrors r c S).card + S.card ≤ n - 22 := by
  constructor
  · intro h
    obtain ⟨R, _, hr, hd, _, _⟩ := decoder.sound r S (congrArg Prod.snd h)
    rw [h] at hr
    change rsErrors r c S ⊆ R at hr
    have := Finset.card_le_card hr
    omega
  · intro h
    have hv := decoder.complete r S c hc hp h
    obtain ⟨R, _, hr, hd, hout, _⟩ := decoder.sound r S hv
    have he := rs_locator_unique hn r (decoder.run r S).1 c S R _ hout hc hd h hr (fun _ h => h)
    exact Prod.ext he hv

theorem dual_block_dfr (D : ℝ) : 1 - (1 - D) ^ 2 = D * (2 - D) := by ring


def zmodBit : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

def rsNoiseWord : (Fin 32 → ZMod 2) ≃ BitVec 32 :=
  (Equiv.piCongrRight (fun _ => zmodBit)).trans (wordBitsEquiv 32).symm

def rsRMOutcome (s : Fin 64) (v : Fin 32 → ZMod 2) : Fin 3 :=
  ⟨rmCost (rsNoiseWord v ^^^ rmMask s) s, Nat.lt_succ_of_le (rmCost_le_two _ _)⟩

private theorem rsNoiseWord_bits (v : Fin 32 → ZMod 2) (i : Fin 32) :
    rmBits (rsNoiseWord v) i = decide (v i = 1) := by
  change wordBitsEquiv 32 ((wordBitsEquiv 32).symm (fun i => zmodBit (v i))) i = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem rm_noise_mass (p : ℝ) (v : Fin 32 → ZMod 2) :
    bernProb p v = p ^ rmWeight (rsNoiseWord v) * (1 - p) ^ (32 - rmWeight (rsNoiseWord v)) := by
  rw [bernProb_eq_weight]
  have he : (binarySupport v).card = rmWeight (rsNoiseWord v) := by
    unfold rmWeight binarySupport
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    simp only [rsNoiseWord_bits, decide_eq_true_eq]
  rw [he]

private theorem rm_outcome_mass (p : ℝ) (s : Fin 64) (c : Fin 3) :
    (∑ v : Fin 32 → ZMod 2, if rsRMOutcome s v = c then bernProb p v else 0) =
      rmChannelProb p 0 c.val := by
  rw [← rm_channel_prob_coset p s, ← rsNoiseWord.symm.sum_comp]
  unfold rmChannelProb
  apply Finset.sum_congr rfl
  intro w _
  rw [rm_noise_mass, Equiv.apply_symm_apply]
  have hc : rsRMOutcome s (rsNoiseWord.symm w) = c ↔ rmCost (w ^^^ rmMask s) s = c.val := by
    rw [← Fin.val_inj]
    change rmCost (rsNoiseWord (rsNoiseWord.symm w) ^^^ rmMask s) s = _ ↔ _
    rw [Equiv.apply_symm_apply]
  simp only [hc]

private theorem rm_blocks_law {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (layout : ι × Fin 32 ≃ Fin L) (s : ι → Fin 64) (p : ℝ) (f : (ι → Fin 3) → ℝ) :
    (∑ y : Fin L → ZMod 2, bernProb p y *
      f (fun i => rsRMOutcome (s i) (fun j => y (layout (i,j))))) =
      ∑ o : ι → Fin 3, (∏ i, rmChannelProb p 0 (o i).val) * f o := by
  classical
  let e : (ι → Fin 32 → ZMod 2) ≃ (Fin L → ZMod 2) :=
    (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr layout (Equiv.refl _))
  have he (v : ι → Fin 32 → ZMod 2) (i : ι) (j : Fin 32) :
      e v (layout (i,j)) = v i j := by simp [e]
  have hp (v : ι → Fin 32 → ZMod 2) : bernProb p (e v) = ∏ i, bernProb p (v i) := by
    unfold bernProb
    rw [← layout.prod_comp, Fintype.prod_prod_type]
    simp only [he]
  rw [← e.sum_comp]
  simp only [hp, he]
  rw [finite_product_pushforward]
  simp only [rm_outcome_mass]

/-- Summing over labelled outcomes gives the trinomial tail, with costs 0, 1, and 2. -/
def rsTrinomialTail (n : ℕ) (p : ℝ) : ℝ :=
  ∑ o : Fin n → Fin 3, if n - 22 < ∑ i, (o i).val then
    ∏ i, rmChannelProb p 0 (o i).val else 0

private theorem rm_cost_mass_normalized (p : ℝ) :
    (∑ c : Fin 3, rmChannelProb p 0 c.val) = 1 := by
  simp_rw [← rm_outcome_mass p 0]
  rw [Finset.sum_comm]
  simpa using bernProb_normalized p 32

private theorem rm_block_mass_normalized (n : ℕ) (p : ℝ) :
    (∑ o : Fin n → Fin 3, ∏ i, rmChannelProb p 0 (o i).val) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Fin 3) => rmChannelProb p 0 c.val)]
  simp only [rm_cost_mass_normalized, Finset.prod_const_one]

theorem worst_case_correctness_eq {m L n k : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2)) (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (layout : (Fin n × Fin 32) ≃ Fin L) (s : Fin n → Fin 64) (η : ℝ) :
    let p := (1 - (1 - 2 * η) ^ k) / 2
    (∑ e : Fin m → ZMod 2, if n - 22 <
      ∑ i, (rsRMOutcome (s i) (fun j => V.mulVec e (layout (i,j)))).val
      then bernProb η e else 0) = rsTrinomialTail n p := by
  classical
  dsimp only
  let f : (Fin n → Fin 3) → ℝ := fun o => if n - 22 < ∑ i, (o i).val then 1 else 0
  have he : (∑ e : Fin m → ZMod 2, if n - 22 <
      ∑ i, (rsRMOutcome (s i) (fun j => V.mulVec e (layout (i,j)))).val
      then bernProb η e else 0) = (∑ e : Fin m → ZMod 2, bernProb η e *
      f (fun i => rsRMOutcome (s i) (fun j => V.mulVec e (layout (i,j))))) := by
    apply Finset.sum_congr rfl
    intro e _
    simp [f, mul_ite]
  rw [he, projection_bernoulli_law V hw hd η
    (fun z => f (fun i => rsRMOutcome (s i) (fun j => z (layout (i,j))))),
    rm_blocks_law layout s _ f]
  simp [f, rsTrinomialTail, mul_ite]

theorem rs_fixed_weight_bound {m L n k w : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2)) (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (layout : (Fin n × Fin 32) ≃ Fin L) (s : Fin n → Fin 64)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1) (hwm : w ≤ m) :
    (∑ e ∈ WeightSet m w, if n - 22 <
      ∑ i, (rsRMOutcome (s i) (fun j => V.mulVec e (layout (i,j)))).val then (1 : ℝ) else 0) /
        (m.choose w : ℝ) ≤
      rsTrinomialTail n ((1 - (1 - 2 * η) ^ k) / 2) /
        ((m.choose w : ℝ) * η ^ w * (1 - η) ^ (m - w)) := by
  rw [← worst_case_correctness_eq V hw hd layout s η]
  exact fixed_weight_tilted_dfr_bound _ hwm η hη hη'


/-- The RM decision is the unique radius-seven symbol, if such a symbol exists. -/
def rsHardDecision (r : BitVec 32) : Option (Fin 64) :=
  if h : ∃ s : Fin 64, rmDist r (rmMask s) ≤ 7 then some (Classical.choose h) else none

private theorem rsHardDecision_some (r : BitVec 32) (s : Fin 64) :
    rsHardDecision r = some s ↔ rmDist r (rmMask s) ≤ 7 := by
  unfold rsHardDecision
  split
  · rename_i h
    have hs := Classical.choose_spec h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact hs
    · intro hr
      by_contra hne
      exact rm_balls_disjoint r hne ⟨hs, hr⟩
  · rename_i h
    exact ⟨fun h => by contradiction, fun hs => (h ⟨s, hs⟩).elim⟩

private theorem rmCost_hardDecision (r : BitVec 32) (s : Fin 64) :
    rmCost r s = match rsHardDecision r with
      | none => 1
      | some t => if t = s then 0 else 2 := by
  cases h : rsHardDecision r with
  | none =>
    have hn : ¬ ∃ t, rmDist r (rmMask t) ≤ 7 := by
      rintro ⟨t, ht⟩
      rw [(rsHardDecision_some r t).mpr ht] at h
      contradiction
    simp [rmCost, hn, show ¬ rmDist r (rmMask s) ≤ 7 from fun hs => hn ⟨s, hs⟩]
  | some t =>
    have ht := (rsHardDecision_some r t).mp h
    by_cases he : t = s
    · subst t
      simp [rmCost, ht]
    · have hs : ¬ rmDist r (rmMask s) ≤ 7 := fun hs => rm_balls_disjoint r he ⟨ht, hs⟩
      simp [rmCost, he, hs, show ∃ u, rmDist r (rmMask u) ≤ 7 from ⟨t, ht⟩]

def rsInnerErasures {n : ℕ} (r : Fin n → BitVec 32) : Finset (Fin n) :=
  Finset.univ.filter (fun i => rsHardDecision (r i) = none)

def rsInnerReceived {n : ℕ} (r : Fin n → BitVec 32) (i : Fin n) : GF64Quot :=
  gf64Equiv ((rsHardDecision (r i)).getD 0)

theorem rs_inner_radius {n : ℕ} (r : Fin n → BitVec 32) (s : Fin n → Fin 64) :
    (∑ i, rmCost (r i) (s i)) =
      2 * (rsErrors (rsInnerReceived r) (fun i => gf64Equiv (s i)) (rsInnerErasures r)).card +
        (rsInnerErasures r).card := by
  let E := rsErrors (rsInnerReceived r) (fun i => gf64Equiv (s i)) (rsInnerErasures r)
  let S := rsInnerErasures r
  have h (i : Fin n) : rmCost (r i) (s i) =
      2 * (if i ∈ E then 1 else 0) + (if i ∈ S then 1 else 0) := by
    rw [rmCost_hardDecision]
    cases hd : rsHardDecision (r i) with
    | none => simp [E, S, rsErrors, rsInnerErasures, hd]
    | some t =>
      simp only [E, S, rsErrors, rsInnerErasures, rsInnerReceived, Finset.mem_filter,
        Finset.mem_univ, true_and, hd, reduceCtorEq, not_false_eq_true, Option.getD_some,
        ite_false, add_zero]
      split <;> rename_i hsym
      · subst t
        simp
      · have hne : gf64Equiv t ≠ gf64Equiv (s i) := fun he => hsym (gf64Equiv.injective he)
        simp [hne]
  change _ = 2 * E.card + S.card
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

theorem rs_concatenated_decode_iff {n : ℕ} (hn : n ≤ 63) {padOK : (Fin n → GF64Quot) → Prop}
    (decoder : BoundedRSDecoder padOK) (r : Fin n → BitVec 32) (s : Fin n → Fin 64)
    (hc : IsRSCodeword (fun i => gf64Equiv (s i))) (hp : padOK (fun i => gf64Equiv (s i))) :
    decoder.run (rsInnerReceived r) (rsInnerErasures r) = ((fun i => gf64Equiv (s i)), true) ↔
      (∑ i, rmCost (r i) (s i)) ≤ n - 22 := by
  rw [bounded_distance_iff_radius hn decoder _ _ _ hc hp, rs_inner_radius]

private theorem rs_dual_labelled_tail (n : ℕ) (p : ℝ) :
    (∑ o : Fin 2 × Fin n → Fin 3,
      (∏ i, rmChannelProb p 0 (o i).val) *
        (if ∃ b, n - 22 < ∑ i, (o (b, i)).val then (1 : ℝ) else 0)) =
      rsTrinomialTail n p * (2 - rsTrinomialTail n p) := by
  classical
  let M := fun o : Fin n → Fin 3 => ∏ i, rmChannelProb p 0 (o i).val
  let bad := fun o : Fin n → Fin 3 => n - 22 < ∑ i, (o i).val
  let e : ((Fin n → Fin 3) × (Fin n → Fin 3)) ≃ (Fin 2 × Fin n → Fin 3) :=
    { toFun := fun q i => if i.1 = 0 then q.1 i.2 else q.2 i.2
      invFun := fun o => (fun i => o (0,i), fun i => o (1,i))
      left_inv := by intro q; simp
      right_inv := by
        intro o
        funext ⟨b,i⟩
        fin_cases b <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h (a b : Fin n → Fin 3) :
      (∏ i, rmChannelProb p 0 (e (a,b) i).val) *
        (if ∃ j, n - 22 < ∑ i, (e (a,b) (j, i)).val then (1 : ℝ) else 0) =
      M a * M b - (if bad a then 0 else M a) * (if bad b then 0 else M b) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    change (M a * M b) * _ = _
    have hb : (∃ j, n - 22 < ∑ i, (e (a,b) (j, i)).val) ↔ bad a ∨ bad b := by
      constructor
      · rintro ⟨j,hj⟩
        fin_cases j
        · exact Or.inl hj
        · exact Or.inr hj
      · rintro (ha | hb)
        · exact ⟨0, ha⟩
        · exact ⟨1, hb⟩
    rw [show (if ∃ j, n - 22 < ∑ i, (e (a,b) (j,i)).val then (1 : ℝ) else 0) =
      (if bad a ∨ bad b then 1 else 0) by simp only [hb]]
    by_cases ha : bad a <;> by_cases hb : bad b <;> simp [ha, hb]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hM : ∑ o, M o = 1 := rm_block_mass_normalized n p
  have hG : (∑ o, if bad o then 0 else M o) = 1 - rsTrinomialTail n p := by
    have he (o : Fin n → Fin 3) : (if bad o then 0 else M o) = M o - (if bad o then M o else 0) := by
      split <;> simp
    simp_rw [he, Finset.sum_sub_distrib, hM]
    rfl
  rw [hM, hG]
  simpa [pow_two] using dual_block_dfr (rsTrinomialTail n p)

theorem worst_case_dual_block_eq {m L n k : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2)) (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (layout : ((Fin 2 × Fin n) × Fin 32) ≃ Fin L) (s : Fin 2 × Fin n → Fin 64) (η : ℝ) :
    let D := rsTrinomialTail n ((1 - (1 - 2 * η) ^ k) / 2)
    (∑ e : Fin m → ZMod 2, if ∃ b, n - 22 <
      ∑ i, (rsRMOutcome (s (b,i)) (fun j => V.mulVec e (layout ((b,i),j)))).val
      then bernProb η e else 0) = D * (2 - D) := by
  classical
  dsimp only
  let f : (Fin 2 × Fin n → Fin 3) → ℝ := fun o =>
    if ∃ b, n - 22 < ∑ i, (o (b,i)).val then 1 else 0
  have he : (∑ e : Fin m → ZMod 2, if ∃ b, n - 22 <
      ∑ i, (rsRMOutcome (s (b,i)) (fun j => V.mulVec e (layout ((b,i),j)))).val
      then bernProb η e else 0) = (∑ e : Fin m → ZMod 2, bernProb η e *
      f (fun i => rsRMOutcome (s i) (fun j => V.mulVec e (layout (i,j))))) := by
    apply Finset.sum_congr rfl
    intro e _
    simp [f, mul_ite]
  rw [he, projection_bernoulli_law V hw hd η
    (fun z => f (fun i => rsRMOutcome (s i) (fun j => z (layout (i,j))))),
    rm_blocks_law layout s _ f]
  exact rs_dual_labelled_tail _ _


private theorem rsNoiseWord_add (a b : Fin 32 → ZMod 2) :
    rsNoiseWord (a + b) = rsNoiseWord a ^^^ rsNoiseWord b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 32 := ⟨j, hj⟩
  rw [BitVec.getLsbD_xor]
  change rmBits (rsNoiseWord (a + b)) i =
    (rmBits (rsNoiseWord a) i ^^ rmBits (rsNoiseWord b) i)
  simp only [rsNoiseWord_bits, Pi.add_apply]
  exact (by decide : ∀ a b : ZMod 2,
    decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1))) (a i) (b i)

/-- Mask cancellation and the abstract decoder contract identify actual recovery failure
with the channel tail for every encoded message and masking vector. -/
theorem rs_projected_failure_eq {m L n k d t dmsg : ℕ}
    (hn : n ≤ 63) (V : Matrix (Fin L) (Fin m) (ZMod 2))
    (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (H : Matrix (Fin m) (Fin d) (ZMod 2)) (R1 : Matrix (Fin m) (Fin t) (ZMod 2))
    (P : Matrix (Fin t) (Fin dmsg) (ZMod 2)) (G : Matrix (Fin L) (Fin dmsg) (ZMod 2))
    (hH : V * H = 0) (hG : V * (R1 * P) = G)
    (x : Fin d → ZMod 2) (μ : Fin dmsg → ZMod 2)
    (layout : (Fin n × Fin 32) ≃ Fin L) (s : Fin n → Fin 64)
    (hcode : ∀ i j, G.mulVec μ (layout (i,j)) = rsNoiseWord.symm (rmMask (s i)) j)
    {padOK : (Fin n → GF64Quot) → Prop} (decoder : BoundedRSDecoder padOK)
    (hc : IsRSCodeword (fun i => gf64Equiv (s i))) (hp : padOK (fun i => gf64Equiv (s i)))
    (η : ℝ) :
    let r := fun (e : Fin m → ZMod 2) (i : Fin n) =>
      rsNoiseWord (fun j => V.mulVec (H.mulVec x + (R1 * P).mulVec μ + e) (layout (i,j)))
    (∑ e : Fin m → ZMod 2, open Classical in
      if decoder.run (rsInnerReceived (r e)) (rsInnerErasures (r e)) ≠
          ((fun i => gf64Equiv (s i)), true) then bernProb η e else 0) =
      rsTrinomialTail n ((1 - (1 - 2 * η) ^ k) / 2) := by
  classical
  dsimp only
  rw [← worst_case_correctness_eq V hw hd layout s η]
  apply Finset.sum_congr rfl
  intro e _
  let r : Fin n → BitVec 32 := fun i =>
    rsNoiseWord (fun j => V.mulVec (H.mulVec x + (R1 * P).mulVec μ + e) (layout (i,j)))
  have hr (i : Fin n) : r i =
      rsNoiseWord (fun j => V.mulVec e (layout (i,j))) ^^^ rmMask (s i) := by
    dsimp only [r]
    rw [projection_cancels_mask V H R1 P G hH hG x μ e]
    simp only [Pi.add_apply, hcode]
    rw [show (fun j => rsNoiseWord.symm (rmMask (s i)) j + V.mulVec e (layout (i,j))) =
      (fun j => V.mulVec e (layout (i,j))) + rsNoiseWord.symm (rmMask (s i)) by
      funext j; exact add_comm _ _]
    rw [rsNoiseWord_add, Equiv.apply_symm_apply]
  have he := rs_concatenated_decode_iff hn decoder r s hc hp
  have hcost : (∑ i, rmCost (r i) (s i)) =
      ∑ i, (rsRMOutcome (s i) (fun j => V.mulVec e (layout (i,j)))).val := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hr]
    rfl
  change (if decoder.run (rsInnerReceived r) (rsInnerErasures r) ≠
    ((fun i => gf64Equiv (s i)), true) then bernProb η e else 0) = _
  rw [← hcost]
  simp only [← not_le, ← he]

theorem rs_dual_fixed_weight_bound {m L n k w : ℕ}
    (V : Matrix (Fin L) (Fin m) (ZMod 2)) (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (layout : ((Fin 2 × Fin n) × Fin 32) ≃ Fin L) (s : Fin 2 × Fin n → Fin 64)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1) (hwm : w ≤ m) :
    let D := rsTrinomialTail n ((1 - (1 - 2 * η) ^ k) / 2)
    (∑ e ∈ WeightSet m w, if ∃ b, n - 22 <
      ∑ i, (rsRMOutcome (s (b,i)) (fun j => V.mulVec e (layout ((b,i),j)))).val
      then (1 : ℝ) else 0) / (m.choose w : ℝ) ≤
      D * (2 - D) / ((m.choose w : ℝ) * η ^ w * (1 - η) ^ (m - w)) := by
  dsimp only
  rw [← worst_case_dual_block_eq V hw hd layout s η]
  exact fixed_weight_tilted_dfr_bound _ hwm η hη hη'


private def rsCostExpectation {n : ℕ} (p : ℝ) (f : (Fin n → Fin 3) → ℝ) : ℝ :=
  ∑ o, (∏ i, rmChannelProb p 0 (o i).val) * f o

private theorem rmChannelProb_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 (9 / 32)) (c : ℕ) :
    0 ≤ rmChannelProb p 0 c := by
  unfold rmChannelProb
  apply Finset.sum_nonneg
  intro e _
  split
  · exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (by linarith [hp.2]) _)
  · exact le_rfl

private theorem rsCostExpectation_succ {n : ℕ} (p : ℝ) (f : (Fin (n+1) → Fin 3) → ℝ) :
    rsCostExpectation p f =
      ∑ c : Fin 3, rmChannelProb p 0 c.val * rsCostExpectation p (fun o => f (Fin.cons c o)) := by
  unfold rsCostExpectation
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, Fin.prod_univ_succ, Finset.mul_sum, mul_assoc]

private theorem rsCostExpectation_parameter {n : ℕ} (f : (Fin n → Fin 3) → ℝ) (hf : Monotone f) :
    MonotoneOn (fun p => rsCostExpectation p f) (Set.Icc 0 (9 / 32)) := by
  induction n with
  | zero =>
    intro p _ q _ _
    simp [rsCostExpectation]
  | succ n ih =>
    intro p hp q hq hpq
    change rsCostExpectation p f ≤ rsCostExpectation q f
    rw [rsCostExpectation_succ, rsCostExpectation_succ]
    let F := fun (c : Fin 3) (o : Fin n → Fin 3) => f (Fin.cons c o)
    let A := fun c => rsCostExpectation p (F c)
    have hF (c : Fin 3) : Monotone (F c) := fun a b hab => hf (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hab j)
    have hA : Monotone A := by
      intro c d hcd
      unfold A rsCostExpectation
      apply Finset.sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left
      · apply hf
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hcd
        · simp
      · exact Finset.prod_nonneg (fun i _ => rmChannelProb_nonneg hp (o i).val)
    have hsplit (t : ℝ) : ∑ c : Fin 3, rmChannelProb t 0 c.val * A c =
        A 0 + (rmChannelProb t 0 1 + rmChannelProb t 0 2) * (A 1 - A 0) +
          rmChannelProb t 0 2 * (A 2 - A 1) := by
      have hn := rm_cost_mass_normalized t
      simp only [Fin.sum_univ_three] at hn ⊢
      change rmChannelProb t 0 0 + rmChannelProb t 0 1 + rmChannelProb t 0 2 = 1 at hn
      change rmChannelProb t 0 0 * A 0 + rmChannelProb t 0 1 * A 1 +
        rmChannelProb t 0 2 * A 2 = _
      linear_combination (A 0) * hn
    change (∑ c : Fin 3, rmChannelProb p 0 c.val * A c) ≤
      ∑ c : Fin 3, rmChannelProb q 0 c.val * rsCostExpectation q (F c)
    calc
      _ ≤ ∑ c : Fin 3, rmChannelProb q 0 c.val * A c := by
        rw [hsplit, hsplit]
        obtain ⟨ha, hb⟩ := rm_cost_monotone 0
        exact add_le_add
          (add_le_add_right (mul_le_mul_of_nonneg_right (ha hp hq hpq)
            (sub_nonneg.mpr (hA (by decide : (0 : Fin 3) ≤ 1)))) _)
          (mul_le_mul_of_nonneg_right (hb hp hq hpq)
            (sub_nonneg.mpr (hA (by decide : (1 : Fin 3) ≤ 2))))
      _ ≤ _ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (ih (F c) (hF c) hp hq hpq) (rmChannelProb_nonneg hq c.val)

theorem rsTrinomialTail_monotone (n : ℕ) :
    MonotoneOn (rsTrinomialTail n) (Set.Icc 0 (9 / 32)) := by
  let f : (Fin n → Fin 3) → ℝ := fun o => if n - 22 < ∑ i, (o i).val then 1 else 0
  have hf : Monotone f := by
    intro a b hab
    have h : (∑ i, (a i).val) ≤ ∑ i, (b i).val := Finset.sum_le_sum fun i _ => hab i
    dsimp only [f]
    split <;> split <;> norm_num; omega
  have he (p : ℝ) : rsTrinomialTail n p = rsCostExpectation p f := by
    apply Finset.sum_congr rfl
    intro o _
    simp [f, mul_ite]
  intro p hp q hq hpq
  rw [he, he]
  exact rsCostExpectation_parameter f hf hp hq hpq

theorem rsTrinomialTail_quantized_le (n k : ℕ) {ηq η : ℝ}
    (hq : 0 ≤ ηq) (hqe : ηq ≤ η) (he : η ≤ 1 / 2)
    (hp : (1 - (1 - 2 * η) ^ k) / 2 ≤ 9 / 32) :
    rsTrinomialTail n ((1 - (1 - 2 * ηq) ^ k) / 2) ≤
      rsTrinomialTail n ((1 - (1 - 2 * η) ^ k) / 2) := by
  have h0 : 0 ≤ 1 - 2 * η := by linarith
  have hq0 : 0 ≤ 1 - 2 * ηq := by linarith
  have hpow := pow_le_pow_left₀ h0 (show 1 - 2 * η ≤ 1 - 2 * ηq by linarith) k
  have hqpow := pow_le_pow_left₀ hq0 (show 1 - 2 * ηq ≤ 1 by linarith) k
  rw [one_pow] at hqpow
  apply rsTrinomialTail_monotone n
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, hp⟩
  · linarith


/-- A connection polynomial for a prefix of length `t`, with delay bound `L`.
The first `L` coefficients of its product with the syndrome are unrestricted. -/
def IsConnection (T : GF64Quot[X]) (t : ℕ) (P : GF64Quot[X]) (L : ℕ) : Prop :=
  P.coeff 0 = 1 ∧ P.natDegree ≤ L ∧ ∀ j, L ≤ j → j < t → (P * T).coeff j = 0

/-- The companion already includes its shift and the reciprocal of the last discrepancy.
The Rust implementation stores the two lengths with an added one. -/
structure BMState where
  locator : GF64Quot[X]
  companion : GF64Quot[X]
  length : ℕ
  companionLength : ℕ

def bmStep (T : GF64Quot[X]) (t : ℕ) (s : BMState) : BMState :=
  let d := (s.locator * T).coeff t
  let next := s.locator - C d * s.companion
  if d ≠ 0 ∧ s.length < s.companionLength then
    ⟨next, X * (C d⁻¹ * s.locator), s.companionLength, s.length + 1⟩
  else
    ⟨next, X * s.companion, s.length, s.companionLength + 1⟩

def bmPrefix (T : GF64Quot[X]) : ℕ → BMState
  | 0 => ⟨1, X, 0, 1⟩
  | t + 1 => bmStep T t (bmPrefix T t)

def syndromeSeries {m : ℕ} (a : Fin m → GF64Quot) : GF64Quot[X] :=
  ∑ j, C (a j) * X ^ j.val

def berlekampMassey {m : ℕ} (a : Fin m → GF64Quot) : GF64Quot[X] × ℕ :=
  let s := bmPrefix (syndromeSeries a) m
  (s.locator, s.length)

private theorem bm_coeff_vanish (P W : GF64Quot[X]) (d l j : ℕ)
    (hP : P.natDegree ≤ d) (hj : d + l ≤ j)
    (hW : ∀ k, l ≤ k → k ≤ j → W.coeff k = 0) : (P * W).coeff j = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hab' := Finset.mem_antidiagonal.mp hab
  by_cases hd : ab.1 ≤ d
  · rw [hW ab.2 (by omega) (by omega), mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega)), zero_mul]

private theorem bm_coeff_discrepancy (P W : GF64Quot[X]) (d l j : ℕ)
    (hP : P.natDegree ≤ d) (hP0 : P.coeff 0 = 1) (hj : d + l ≤ j)
    (hW : ∀ k, l ≤ k → k < j → W.coeff k = 0) : (P * W).coeff j = W.coeff j := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single_of_mem (0,j) (Finset.mem_antidiagonal.mpr (zero_add j))]
  · simp [hP0]
  · intro ab hab hne
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases hd : ab.1 ≤ d
    · have hpos : ab.1 ≠ 0 := by
        intro hz
        exact hne (Prod.ext hz (by omega))
      rw [hW ab.2 (by omega) (by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega)), zero_mul]

private theorem bm_length_jump {T P Q : GF64Quot[X]} {t L l : ℕ}
    (hP : IsConnection T t P L) (hQ : IsConnection T (t + 1) Q l)
    (hd : (P * T).coeff t ≠ 0) : t + 1 ≤ L + l := by
  by_contra! hl
  have h₁ := bm_coeff_discrepancy Q (P * T) l L t hQ.2.1 hQ.1 (by omega) hP.2.2
  have h₂ := bm_coeff_vanish P (Q * T) L l t hP.2.1 (by omega)
    (fun k hk hk' => hQ.2.2 k hk (by omega))
  apply hd
  rw [← h₁, ← mul_assoc, mul_comm Q P, mul_assoc, h₂]

private theorem bm_cmul_degree (a : GF64Quot) (P : GF64Quot[X]) :
    (C a * P).natDegree ≤ P.natDegree := natDegree_mul_le.trans (by simp)

private theorem bm_shift_degree (P : GF64Quot[X]) :
    (X * P).natDegree ≤ P.natDegree + 1 := natDegree_mul_le.trans (by simp [Nat.add_comm])

private theorem bm_update_coeff (T P B : GF64Quot[X]) (d : GF64Quot) (j : ℕ) :
    ((P - C d * B) * T).coeff j = (P * T).coeff j - d * (B * T).coeff j := by
  rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul]

private theorem bm_shift_coeff (T B : GF64Quot[X]) (j : ℕ) :
    ((X * B) * T).coeff (j + 1) = (B * T).coeff j := by rw [mul_assoc, coeff_X_mul]

private theorem bmPrefix_inv (T : GF64Quot[X]) (t : ℕ) :
    let s := bmPrefix T t
    IsConnection T t s.locator s.length ∧
    (∀ P L, IsConnection T t P L → s.length ≤ L) ∧
    s.length + s.companionLength = t + 1 ∧ s.length ≤ t ∧
    s.companion.coeff 0 = 0 ∧ s.companion.natDegree ≤ s.companionLength ∧
    (∀ j, s.companionLength ≤ j → j < t → (s.companion * T).coeff j = 0) ∧
    (s.companionLength ≤ t → (s.companion * T).coeff t = 1) := by
  induction t with
  | zero => simp [bmPrefix, IsConnection]
  | succ t ih =>
    dsimp only at ih ⊢
    simp only [bmPrefix]
    generalize hstate : bmPrefix T t = s at ih ⊢
    obtain ⟨hc, hmin, hsum, hl, hb0, hbdeg, hb, hbt⟩ := ih
    let d := (s.locator * T).coeff t
    let P := s.locator - C d * s.companion
    have hp0 : P.coeff 0 = 1 := by simp [P, hc.1, hb0]
    have hpd : P.natDegree ≤ max s.length s.companionLength :=
      (natDegree_sub_le _ _).trans (max_le_max hc.2.1 ((bm_cmul_degree _ _).trans hbdeg))
    have hpz (j : ℕ) (hjL : s.length ≤ j) (hjB : s.companionLength ≤ j)
        (hjt : j < t + 1) : (P * T).coeff j = 0 := by
      rw [show P = s.locator - C d * s.companion from rfl, bm_update_coeff]
      rcases Nat.lt_or_eq_of_le (show j ≤ t by omega) with h | rfl
      · rw [hc.2.2 j hjL h, hb j hjB h, mul_zero, sub_zero]
      · rw [hbt hjB, mul_one, sub_self]
    have hmin' (Q : GF64Quot[X]) (L : ℕ) (hQ : IsConnection T (t + 1) Q L) :
        s.length ≤ L := hmin Q L ⟨hQ.1, hQ.2.1, fun j hj ht => hQ.2.2 j hj (by omega)⟩
    simp only [bmStep]
    split <;> rename_i hs
    · dsimp only
      refine ⟨⟨hp0, hpd.trans (max_eq_right hs.2.le).le,
        fun j hj hjt => hpz j (hs.2.le.trans hj) hj hjt⟩,
        fun Q L hQ => ?_, by omega, by omega, coeff_X_mul_zero _,
        (bm_shift_degree _).trans (Nat.add_le_add_right ((bm_cmul_degree _ _).trans hc.2.1) _), ?_, ?_⟩
      · have hj := bm_length_jump hc hQ hs.1
        omega
      · intro j hj hjt
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [bm_shift_coeff, mul_assoc, coeff_C_mul, hc.2.2 j (by omega) (by omega), mul_zero]
      · intro _
        rw [bm_shift_coeff, mul_assoc, coeff_C_mul]
        exact inv_mul_cancel₀ hs.1
    · dsimp only
      have hn : IsConnection T (t + 1) P s.length := by
        by_cases hd : d = 0
        · have hEq : P = s.locator := by simp [P, hd]
          rw [hEq]
          refine ⟨hc.1, hc.2.1, ?_⟩
          intro j hj hjt
          rcases Nat.lt_or_eq_of_le (show j ≤ t by omega) with h | rfl
          · exact hc.2.2 j hj h
          · exact hd
        · have hle : s.companionLength ≤ s.length := by
            by_contra! h
            exact hs ⟨hd, h⟩
          exact ⟨hp0, hpd.trans (max_eq_left hle).le, fun j hj => hpz j hj (hle.trans hj)⟩
      refine ⟨hn, hmin', by omega, by omega, coeff_X_mul_zero _,
        (bm_shift_degree _).trans (Nat.add_le_add_right hbdeg _), ?_, ?_⟩
      · intro j hj hjt
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [bm_shift_coeff, hb j (by omega) (by omega)]
      · intro ht
        rw [bm_shift_coeff, hbt (by omega)]

theorem berlekampMassey_spec {m : ℕ} (a : Fin m → GF64Quot) (t : ℕ) :
    let s := bmPrefix (syndromeSeries a) t
    IsConnection (syndromeSeries a) t s.locator s.length ∧
      ∀ P L, IsConnection (syndromeSeries a) t P L → s.length ≤ L := by
  exact ⟨(bmPrefix_inv _ _).1, (bmPrefix_inv _ _).2.1⟩

theorem berlekampMassey_length_update (T : GF64Quot[X]) (t : ℕ)
    (hd : ((bmPrefix T t).locator * T).coeff t ≠ 0)
    (hl : 2 * (bmPrefix T t).length ≤ t) :
    (bmPrefix T (t + 1)).length = t + 1 - (bmPrefix T t).length := by
  have h := (bmPrefix_inv T t).2.2.1
  have hs : (bmPrefix T t).length < (bmPrefix T t).companionLength := by omega
  simp only [bmPrefix, bmStep, ite_eq_left (And.intro hd hs)]
  omega


def rsPadOK {n : ℕ} (hn : 22 ≤ n) (c : Fin n → GF64Quot) : Prop :=
  gf64Byte (gf64Equiv.symm (c ⟨21, by omega⟩)) &&& 0x0F = 0

/-- The Rust packing order reads the payload from its most significant bit. -/
def rsPayloadBit (msg : Fin 16 → UInt8) (j : ℕ) : Bool :=
  if h : j < 128 then
    (msg ⟨j / 8, by omega⟩).toBitVec.getLsbD (7 - j % 8)
  else false

def rsPayloadSymbols (msg : Fin 16 → UInt8) (i : Fin 22) : GF64Bits :=
  (BitVec.iunfoldr (fun (j : Fin 6) (_ : Unit) =>
    ((), rsPayloadBit msg (6 * i.val + (5 - j.val)))) ()).2.toFin

private theorem rsPayloadSymbols_pad (msg : Fin 16 → UInt8) :
    gf64Byte (rsPayloadSymbols msg 21) &&& 0x0F = 0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 8 := ⟨j, hj⟩
  rw [UInt8.toBitVec_and, BitVec.getLsbD_and]
  have hmask : (0x0F : UInt8).toBitVec.getLsbD j = decide (j < 4) :=
    (by decide : ∀ i : Fin 8, (0x0F : UInt8).toBitVec.getLsbD i.val = decide (i.val < 4)) i
  rw [hmask]
  change _ = (0#8).getLsbD j
  rw [BitVec.getLsbD_zero]
  by_cases h : j < 4
  · simp only [h, decide_true, Bool.and_true]
    let w := (BitVec.iunfoldr (fun (j : Fin 6) (_ : Unit) =>
      ((), rsPayloadBit msg (6 * (21 : Fin 22).val + (5 - j.val)))) ()).2
    change (BitVec.ofNat 8 w.toNat).getLsbD j = false
    rw [BitVec.getLsbD_ofNat]
    have hbit := BitVec.iunfoldr_getLsbD (fun _ => ()) (⟨j, by omega⟩ : Fin 6)
      (f := fun k (_ : Unit) => ((), rsPayloadBit msg (6 * (21 : Fin 22).val + (5 - k.val))))
      (fun _ => rfl)
    change w.getLsbD j = _ at hbit
    change (decide (j < 8) && w.getLsbD j) = false
    rw [hbit]
    change (decide (j < 8) && rsPayloadBit msg (126 + (5-j))) = false
    have hn : ¬126 + (5-j) < 128 := by omega
    simp [hj, rsPayloadBit, hn]
  · simp [h]

def rsSystematicLayout {n : ℕ} (hn : 22 ≤ n) : (Fin 22 ⊕ Fin (n - 22)) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

def rsParityMatrix {n : ℕ} (hn : 22 ≤ n) : Matrix (Fin (n-22)) (Fin (n-22)) GF64Quot :=
  (Matrix.vandermonde (fun j => rsPoint (rsSystematicLayout hn (.inr j)))).transpose

private theorem rsParityMatrix_det {n : ℕ} (hn : 22 ≤ n) (hn' : n ≤ 63) :
    (rsParityMatrix hn).det ≠ 0 := by
  unfold rsParityMatrix
  rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  exact Sum.inr.inj ((rsSystematicLayout hn).injective (rsPoint_injective hn' hij))

def rsDataSyndrome {n : ℕ} (hn : 22 ≤ n) (msg : Fin 16 → UInt8)
    (j : Fin (n-22)) : GF64Quot :=
  ∑ i : Fin 22, gf64Equiv (rsPayloadSymbols msg i) * rsPoint (rsSystematicLayout hn (.inl i)) ^ j.val

def rsEncodeSystematic {n : ℕ} (hn : 22 ≤ n) (msg : Fin 16 → UInt8) (i : Fin n) : GF64Quot :=
  let parity := (rsParityMatrix hn)⁻¹.mulVec (-rsDataSyndrome hn msg)
  Sum.elim (fun i => gf64Equiv (rsPayloadSymbols msg i)) parity ((rsSystematicLayout hn).symm i)

theorem rsEncodeSystematic_data {n : ℕ} (hn : 22 ≤ n) (msg : Fin 16 → UInt8) (i : Fin 22) :
    rsEncodeSystematic hn msg ⟨i.val, by have := i.isLt; omega⟩ =
      gf64Equiv (rsPayloadSymbols msg i) := by
  have h : rsSystematicLayout hn (.inl i) = ⟨i.val, by have := i.isLt; omega⟩ := rfl
  rw [← h]
  simp [rsEncodeSystematic]

theorem rsEncodeSystematic_isCodeword {n : ℕ} (hn : 22 ≤ n) (hn' : n ≤ 63)
    (msg : Fin 16 → UInt8) : IsRSCodeword (rsEncodeSystematic hn msg) := by
  intro j
  unfold rsSyndrome
  rw [← (rsSystematicLayout hn).sum_comp, Fintype.sum_sum_type]
  simp only [rsEncodeSystematic, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  let A := rsParityMatrix hn
  let f := rsDataSyndrome hn msg
  have h : A.mulVec (A⁻¹.mulVec (-f)) = -f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rsParityMatrix_det hn hn')),
      Matrix.one_mulVec]
  have hj := congrFun h j
  change _ + (∑ i : Fin (n-22), (A⁻¹.mulVec (-f)) i * rsPoint (rsSystematicLayout hn (.inr i)) ^ j.val) = _
  have he : (A.mulVec (A⁻¹.mulVec (-f))) j =
      ∑ i : Fin (n-22), (A⁻¹.mulVec (-f)) i * rsPoint (rsSystematicLayout hn (.inr i)) ^ j.val :=
    by
      change (∑ i : Fin (n-22), rsPoint (rsSystematicLayout hn (.inr i)) ^ j.val *
        (A⁻¹.mulVec (-f)) i) = _
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [← he, hj]
  exact add_neg_cancel _

theorem rsEncodeSystematic_padOK {n : ℕ} (hn : 22 ≤ n) (msg : Fin 16 → UInt8) :
    rsPadOK hn (rsEncodeSystematic hn msg) := by
  unfold rsPadOK
  have h := rsEncodeSystematic_data hn msg (21 : Fin 22)
  change rsEncodeSystematic hn msg ⟨21, by omega⟩ = _ at h
  rw [h, RingEquiv.symm_apply_apply]
  exact rsPayloadSymbols_pad msg


private theorem syndromeSeries_coeff {m : ℕ} (a : Fin m → GF64Quot) (j : Fin m) :
    (syndromeSeries a).coeff j.val = a j := by
  unfold syndromeSeries
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem rsLocator_coeff_zero {n : ℕ} (E : Finset (Fin n)) :
    (rsLocator E).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [rsLocator, eval_prod, rsFactor]

private theorem rsLocator_natDegree {n : ℕ} (E : Finset (Fin n)) :
    (rsLocator E).natDegree = E.card := by
  classical
  have hdeg (i : Fin n) : (rsFactor i).natDegree = 1 := by
    have he := natDegree_C_mul_X _ (rsPoint_ne_zero i)
    unfold rsFactor
    exact (natDegree_sub_eq_right_of_natDegree_lt (show (1 : GF64Quot[X]).natDegree <
      (C (rsPoint i) * X).natDegree by rw [natDegree_one, he]; decide)).trans he
  unfold rsLocator
  rw [natDegree_prod]
  · simp [hdeg]
  · intro i _
    apply ne_zero_of_natDegree_gt (p := rsFactor i) (n := 0)
    rw [hdeg]
    decide

private theorem rsLocator_eval_iff {n : ℕ} (hn : n ≤ 63) (E : Finset (Fin n)) (i : Fin n) :
    (rsLocator E).eval (rsPoint i)⁻¹ = 0 ↔ i ∈ E := by
  classical
  constructor
  · intro h
    by_contra hi
    rw [rsLocator, eval_prod] at h
    apply (Finset.prod_ne_zero_iff.mpr ?_) h
    intro j hj
    exact rsFactor_eval_ne_zero hn (show j ≠ i from fun hji => hi (hji ▸ hj))
  · intro hi
    rw [rsLocator_extract hi, eval_mul, rsFactor_eval_self, zero_mul]

private theorem bm_coeff_exp {n m : ℕ} (a : Fin m → GF64Quot) (E : Finset (Fin n))
    (b : Fin n → GF64Quot) (ha : ∀ j : Fin m, a j = ∑ i ∈ E, b i * rsPoint i ^ j.val)
    (P : GF64Quot[X]) (j : Fin m) (hP : P.natDegree ≤ j.val) :
    (P * syndromeSeries a).coeff j.val =
      ∑ i ∈ E, b i * rsPoint i ^ j.val * P.eval (rsPoint i)⁻¹ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun d k => P.coeff d * (syndromeSeries a).coeff k)]
  have hf (d : ℕ) (hd : d ∈ Finset.range (j.val+1)) :
      (syndromeSeries a).coeff (j.val-d) = ∑ i ∈ E, b i * rsPoint i ^ (j.val-d) :=
    (syndromeSeries_coeff a ⟨j.val-d, (Nat.sub_le _ _).trans_lt j.isLt⟩).trans (ha _)
  calc
    _ = ∑ d ∈ Finset.range (j.val+1), ∑ i ∈ E, P.coeff d * (b i * rsPoint i ^ (j.val-d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hf d hd, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_eq_sum_range' (p := P) (n := j.val+1) (by omega) ((rsPoint i)⁻¹), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hle : d ≤ j.val := by have := Finset.mem_range.mp hd; omega
      have hh : rsPoint i ^ j.val * ((rsPoint i)⁻¹)^d = rsPoint i ^ (j.val-d) := by
        have hj : j.val = j.val-d+d := by omega
        conv_lhs => arg 1; rw [hj, pow_add]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (rsPoint_ne_zero i), one_pow, mul_one]
      calc
        _ = P.coeff d * (b i * (rsPoint i ^ j.val * ((rsPoint i)⁻¹)^d)) := by rw [hh]
        _ = _ := by ring

private theorem rs_exp_vandermonde {n : ℕ} (hn : n ≤ 63) (E : Finset (Fin n))
    (v : Fin n → GF64Quot) (hv : ∀ j : Fin E.card, ∑ i ∈ E, v i * rsPoint i ^ j.val = 0) :
    ∀ i ∈ E, v i = 0 := by
  classical
  let e := E.equivFin.symm
  let x : Fin E.card → GF64Quot := fun i => rsPoint (e i).val
  let u : Fin E.card → GF64Quot := fun i => v (e i).val
  have hd : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact (rsPoint_injective hn).comp (Subtype.val_injective.comp e.injective)
  have hm : (Matrix.vandermonde x).transpose.mulVec u = 0 := by
    funext j
    change (∑ i : Fin E.card, x i ^ j.val * u i) = 0
    calc
      _ = ∑ i ∈ E, v i * rsPoint i ^ j.val := by
        change (∑ i : Fin E.card, rsPoint (e i).val ^ j.val * v (e i).val) = _
        rw [← Finset.sum_attach E]
        simpa [mul_comm] using e.sum_comp (fun i : E => rsPoint i.val ^ j.val * v i.val)
      _ = _ := hv j
  have h := Matrix.eq_zero_of_mulVec_eq_zero hd hm
  intro i hi
  simpa [u] using congrFun h (e.symm ⟨i, hi⟩)

theorem berlekampMassey_exact {n m : ℕ} (hn : n ≤ 63) (a : Fin m → GF64Quot)
    (E : Finset (Fin n)) (b : Fin n → GF64Quot) (hb : ∀ i ∈ E, b i ≠ 0)
    (ha : ∀ j : Fin m, a j = ∑ i ∈ E, b i * rsPoint i ^ j.val) (hm : 2 * E.card ≤ m) :
    berlekampMassey a = (rsLocator E, E.card) := by
  classical
  let P := (berlekampMassey a).1
  let L := (berlekampMassey a).2
  have hC : IsConnection (syndromeSeries a) m P L := (berlekampMassey_spec a m).1
  have hloc : IsConnection (syndromeSeries a) m (rsLocator E) E.card := by
    refine ⟨rsLocator_coeff_zero _, (rsLocator_natDegree _).le, ?_⟩
    intro j hj hjm
    rw [bm_coeff_exp a E b ha _ ⟨j,hjm⟩ ((rsLocator_natDegree _).le.trans hj)]
    exact Finset.sum_eq_zero (fun i hi => by
      rw [(rsLocator_eval_iff hn E i).mpr hi, mul_zero])
  have hL : L ≤ E.card := (berlekampMassey_spec a m).2 _ _ hloc
  have hzero : ∀ i ∈ E, P.eval (rsPoint i)⁻¹ = 0 := by
    let v := fun i => b i * rsPoint i ^ E.card * P.eval (rsPoint i)⁻¹
    have hv (j : Fin E.card) : ∑ i ∈ E, v i * rsPoint i ^ j.val = 0 := by
      let j' : Fin m := ⟨E.card + j.val, by have := j.isLt; omega⟩
      have hdeg : P.natDegree ≤ j'.val := hC.2.1.trans (hL.trans (by simp [j']))
      have h := hC.2.2 j'.val (hL.trans (by simp [j'])) j'.isLt
      rw [bm_coeff_exp a E b ha P j' hdeg] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [v, j', pow_add]
      ring
    intro i hi
    exact (mul_eq_zero.mp (rs_exp_vandermonde hn E v hv i hi)).resolve_left
      (mul_ne_zero (hb i hi) (pow_ne_zero _ (rsPoint_ne_zero i)))
  have hPeq : P = rsLocator E := by
    by_contra he
    let D := P - rsLocator E
    have hD : D ≠ 0 := sub_ne_zero.mpr he
    have hdeg : D.natDegree ≤ E.card :=
      (natDegree_sub_le _ _).trans (max_le (hC.2.1.trans hL) (rsLocator_natDegree _).le)
    let roots := E.image (fun i => (rsPoint i)⁻¹)
    have hcard : roots.card = E.card :=
      Finset.card_image_of_injective _ (fun _ _ h => rsPoint_injective hn (inv_injective h))
    have hnz : 0 ∉ roots := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact (inv_ne_zero (rsPoint_ne_zero i)) hi
    have hsub : insert 0 roots ⊆ D.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hD, IsRoot.def]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [D, ← coeff_zero_eq_eval_zero, hC.1, rsLocator_coeff_zero]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        simp [D, hzero i hi, (rsLocator_eval_iff hn E i).mpr hi]
    have hh := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le D.roots)
    rw [Finset.card_insert_of_notMem hnz, hcard] at hh
    have hroot := card_roots' D
    omega
  have hLeq : L = E.card := by
    have h := hC.2.1
    rw [hPeq, rsLocator_natDegree] at h
    exact hL.antisymm h
  exact Prod.ext hPeq hLeq


def rsEraseFold {n : ℕ} : List (Fin n) → (ℕ → GF64Quot) → ℕ → GF64Quot
  | [], f => f
  | i :: is, f => fun j => rsEraseFold is f (j+1) - rsPoint i * rsEraseFold is f j

def rsModifiedSyndromes {n : ℕ} (r : Fin n → GF64Quot) (S : Finset (Fin n))
    (j : Fin (n - 22 - S.card)) : GF64Quot :=
  rsEraseFold S.toList (rsSyndrome (rsZeroErasures r S)) j.val

private theorem rsEraseFold_congr {n k : ℕ} (is : List (Fin n)) (f g : ℕ → GF64Quot)
    (h : ∀ j < k, f j = g j) (j : ℕ) (hj : j + is.length < k) :
    rsEraseFold is f j = rsEraseFold is g j := by
  induction is generalizing j with
  | nil => exact h j (by simpa using hj)
  | cons i is ih =>
    simp only [rsEraseFold, List.length_cons] at hj ⊢
    rw [ih (j+1) (by omega), ih j (by omega)]

private theorem rsEraseFold_exp {n : ℕ} (is : List (Fin n)) (b : Fin n → GF64Quot) (j : ℕ) :
    rsEraseFold is (rsSyndrome b) j =
      ∑ t, (b t * (is.map (fun s => rsPoint t - rsPoint s)).prod) * rsPoint t ^ j := by
  induction is generalizing j with
  | nil => simp [rsEraseFold, rsSyndrome]
  | cons i is ih =>
    simp only [rsEraseFold]
    rw [ih, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [List.map_cons, List.prod_cons, pow_succ]
    ring

private theorem rsErrors_notMem_erase {n : ℕ} (r c : Fin n → GF64Quot) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∈ rsErrors r c S) : i ∉ S := (Finset.mem_filter.mp hi).2.1

private theorem rsModifiedSyndromes_exp {n : ℕ} (hn : n ≤ 63) (r c : Fin n → GF64Quot)
    (hc : IsRSCodeword c) (S : Finset (Fin n)) :
    let E := rsErrors r c S
    let b := fun t => (rsZeroErasures r S t - c t) *
      (S.toList.map (fun s => rsPoint t - rsPoint s)).prod
    (∀ t ∈ E, b t ≠ 0) ∧
    (∀ j, rsModifiedSyndromes r S j = ∑ t ∈ E, b t * rsPoint t ^ j.val) := by
  classical
  dsimp only
  let b : Fin n → GF64Quot := rsZeroErasures r S - c
  let E := rsErrors r c S
  change (∀ t ∈ E, b t * _ ≠ 0) ∧ (∀ j, rsModifiedSyndromes r S j = _)
  constructor
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    apply mul_ne_zero
    · simpa [b, rsZeroErasures, h.1] using sub_ne_zero.mpr h.2
    · apply List.prod_ne_zero
      intro hu
      obtain ⟨s, hs, he⟩ := List.mem_map.mp hu
      have hts := rsPoint_injective hn (sub_eq_zero.mp he)
      exact h.1 (hts.symm ▸ Finset.mem_toList.mp hs)
  · intro j
    unfold rsModifiedSyndromes
    have hs (k : ℕ) (hk : k < n - 22) :
        rsSyndrome (rsZeroErasures r S) k = rsSyndrome b k := by
      have h := hc ⟨k, hk⟩
      change rsSyndrome c k = 0 at h
      change rsSyndrome _ _ = rsSyndrome (_ - _) _
      simp only [rsSyndrome, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h ⊢
      rw [h, sub_zero]
    have hlen : j.val + S.toList.length < n - 22 := by
      have hj := j.isLt
      rw [Finset.length_toList]
      omega
    rw [rsEraseFold_congr S.toList _ _ hs j.val hlen, rsEraseFold_exp]
    symm
    apply Finset.sum_subset (Finset.subset_univ E)
    intro t _ ht
    by_cases hS : t ∈ S
    · have hz : (rsPoint t - rsPoint t) ∈ S.toList.map (fun s => rsPoint t - rsPoint s) :=
        List.mem_map.mpr ⟨t, Finset.mem_toList.mpr hS, rfl⟩
      have hp : (S.toList.map (fun s => rsPoint t - rsPoint s)).prod = 0 :=
        List.prod_eq_zero (by simpa only [sub_self] using hz)
      rw [hp, mul_zero, zero_mul]
    · have hz : r t = c t := by simpa [E, rsErrors, hS] using ht
      simp [rsZeroErasures, hS, hz]

noncomputable def chienRoots (n : ℕ) (Λ : GF64Quot[X]) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun i => Λ.eval (rsPoint i)⁻¹ = 0)

private theorem chienRoots_locator {n : ℕ} (hn : n ≤ 63) (E : Finset (Fin n)) :
    chienRoots n (rsLocator E) = E := by
  ext i
  simp [chienRoots, rsLocator_eval_iff hn E i]

def rsForneyCorrect {n : ℕ} (r : Fin n → GF64Quot) (S R : Finset (Fin n)) (i : Fin n) :
    GF64Quot :=
  let r0 := rsZeroErasures r S
  let A := S ∪ R
  let P := rsLocator A
  let Ω := (P * rsSyndromePoly r0) %ₘ X ^ (n - 22)
  if i ∈ A then
    r0 i - rsPoint i * Ω.eval (rsPoint i)⁻¹ / P.derivative.eval (rsPoint i)⁻¹
  else r0 i

def rsDecodeConcrete {n : ℕ} (hn : 22 < n) (_hn' : n ≤ 63)
    (r : Fin n → GF64Quot) (S : Finset (Fin n)) : (Fin n → GF64Quot) × Bool :=
  open Classical in
  let dec := berlekampMassey (rsModifiedSyndromes r S)
  let R := chienRoots n dec.1 \ S
  let out := rsForneyCorrect r S R
  (out, decide (S.card ≤ n - 22 ∧ 2 * dec.2 + S.card ≤ n - 22 ∧ R.card = dec.2 ∧
    dec.1.natDegree = dec.2 ∧ IsRSCodeword out ∧ rsPadOK hn.le out))

private theorem rsForneyCorrect_complete {n : ℕ} (hn : n ≤ 63) (r c : Fin n → GF64Quot)
    (hc : IsRSCodeword c) (S E : Finset (Fin n)) (hE : rsErrors r c S ⊆ E)
    (hr : 2 * E.card + S.card ≤ n - 22) : rsForneyCorrect r S E = c := by
  classical
  let A := S ∪ E
  let b : Fin n → GF64Quot := rsZeroErasures r S - c
  have ⟨hdeg, hcard, hkey⟩ := rs_key_equation hc r S E hE hr
  change X ^ (n-22) ∣ rsLocator A * rsSyndromePoly (rsZeroErasures r S) - rsEvaluator A b at hkey
  have hX : (X ^ (n-22) : GF64Quot[X]).Monic := monic_X_pow _
  have hmod : (rsLocator A * rsSyndromePoly (rsZeroErasures r S)) %ₘ X ^ (n-22) = rsEvaluator A b := by
    rw [modByMonic_eq_of_dvd_sub hX hkey]
    apply (modByMonic_eq_self_iff hX).mpr
    rw [degree_X_pow]
    exact hdeg.trans_le (WithBot.coe_le_coe.mpr hcard)
  funext i
  unfold rsForneyCorrect
  change (if i ∈ A then _ else _) = _
  split <;> rename_i hi
  · rw [hmod, ← (forney_formula_char2 hn A b hi).2.2]
    simp [b]
  · have hS : i ∉ S := fun hs => hi (Finset.mem_union_left _ hs)
    have he : r i = c i := by
      by_contra hne
      exact hi (Finset.mem_union_right _ (hE (by simp [rsErrors, hS, hne])))
    simp [rsZeroErasures, hS, he]

theorem rsConcreteDecoder_sound {n : ℕ} (hn : 22 < n) (hn' : n ≤ 63)
    (r : Fin n → GF64Quot) (S : Finset (Fin n)) (hv : (rsDecodeConcrete hn hn' r S).2 = true) :
    let out := (rsDecodeConcrete hn hn' r S).1
    ∃ R : Finset (Fin n), Disjoint R S ∧ rsErrors r out S ⊆ R ∧
      2 * R.card + S.card ≤ n - 22 ∧ IsRSCodeword out ∧ rsPadOK hn.le out := by
  classical
  let dec := berlekampMassey (rsModifiedSyndromes r S)
  let R := chienRoots n dec.1 \ S
  change decide (_ ∧ 2 * dec.2 + S.card ≤ n - 22 ∧ R.card = dec.2 ∧ _ ∧
    IsRSCodeword (rsForneyCorrect r S R) ∧ rsPadOK hn.le (rsForneyCorrect r S R)) = true at hv
  obtain ⟨_, hr, hc, _, ho, hp⟩ := of_decide_eq_true hv
  change ∃ R', Disjoint R' S ∧ rsErrors r (rsForneyCorrect r S R) S ⊆ R' ∧ _
  refine ⟨R, Finset.sdiff_disjoint, ?_, by simpa only [hc] using hr, ho, hp⟩
  intro i hi
  obtain ⟨hnS, hne⟩ := (Finset.mem_filter.mp hi).2
  by_contra hnr
  have hnA : i ∉ S ∪ R := by simp [hnS, hnr]
  exact hne (by simp [rsForneyCorrect, hnA, rsZeroErasures, hnS])

theorem rsConcreteDecoder_complete {n : ℕ} (hn : 22 < n) (hn' : n ≤ 63)
    (r c : Fin n → GF64Quot) (S : Finset (Fin n)) (hc : IsRSCodeword c) (hp : rsPadOK hn.le c)
    (h : 2 * (rsErrors r c S).card + S.card ≤ n - 22) :
    rsDecodeConcrete hn hn' r S = (c, true) := by
  classical
  let E := rsErrors r c S
  have hrad : 2 * E.card + S.card ≤ n - 22 := h
  have ⟨hb, hseq⟩ := rsModifiedSyndromes_exp hn' r c hc S
  have hbm := berlekampMassey_exact hn' (rsModifiedSyndromes r S) E _ hb hseq (by omega)
  have hd : Disjoint E S := Finset.disjoint_left.mpr
    (fun i hi hs => rsErrors_notMem_erase r c S i hi hs)
  have hR : chienRoots n (rsLocator E) \ S = E :=
    (congrArg (· \ S) (chienRoots_locator hn' E)).trans (Finset.sdiff_eq_self_of_disjoint hd)
  have hout : rsForneyCorrect r S E = c := rsForneyCorrect_complete hn' r c hc S E (fun _ h => h) hrad
  unfold rsDecodeConcrete
  dsimp only
  rw [hbm]
  dsimp only
  rw [hR, hout]
  simp [hrad, hc, hp, rsLocator_natDegree, show S.card ≤ n - 22 by omega]

def rsConcreteDecoder {n : ℕ} (hn : 22 < n) (hn' : n ≤ 63) : BoundedRSDecoder (rsPadOK hn.le) where
  run := rsDecodeConcrete hn hn'
  sound := rsConcreteDecoder_sound hn hn'
  complete := fun r S c hc hp hr => congrArg Prod.snd (rsConcreteDecoder_complete hn hn' r c S hc hp hr)

theorem rs_concrete_projected_failure_eq {m L n k d t dmsg : ℕ}
    (hn : 22 < n) (hn' : n ≤ 63) (V : Matrix (Fin L) (Fin m) (ZMod 2))
    (hw : ∀ i, (binarySupport (V i)).card = k)
    (hd : Pairwise (fun i j => Disjoint (binarySupport (V i)) (binarySupport (V j))))
    (H : Matrix (Fin m) (Fin d) (ZMod 2)) (R1 : Matrix (Fin m) (Fin t) (ZMod 2))
    (P : Matrix (Fin t) (Fin dmsg) (ZMod 2)) (G : Matrix (Fin L) (Fin dmsg) (ZMod 2))
    (hH : V * H = 0) (hG : V * (R1 * P) = G)
    (x : Fin d → ZMod 2) (μ : Fin dmsg → ZMod 2) (msg : Fin 16 → UInt8)
    (layout : (Fin n × Fin 32) ≃ Fin L)
    (hcode : ∀ i j, G.mulVec μ (layout (i,j)) =
      rsNoiseWord.symm (rmMask (gf64Equiv.symm (rsEncodeSystematic hn.le msg i))) j) (η : ℝ) :
    let r := fun (e : Fin m → ZMod 2) (i : Fin n) => rsNoiseWord (fun j =>
      V.mulVec (H.mulVec x + (R1 * P).mulVec μ + e) (layout (i,j)))
    (∑ e : Fin m → ZMod 2, open Classical in
      if rsDecodeConcrete hn hn' (rsInnerReceived (r e)) (rsInnerErasures (r e)) ≠
          (rsEncodeSystematic hn.le msg, true) then bernProb η e else 0) =
      rsTrinomialTail n ((1 - (1 - 2 * η) ^ k) / 2) := by
  let enc := rsEncodeSystematic hn.le msg
  let s : Fin n → Fin 64 := fun i => gf64Equiv.symm (enc i)
  have he : (fun i => gf64Equiv (s i)) = enc := by funext i; exact RingEquiv.apply_symm_apply _ _
  have hc : IsRSCodeword (fun i => gf64Equiv (s i)) := he.symm ▸ rsEncodeSystematic_isCodeword hn.le hn' msg
  have hp : rsPadOK hn.le (fun i => gf64Equiv (s i)) := he.symm ▸ rsEncodeSystematic_padOK hn.le msg
  have h := rs_projected_failure_eq hn' V hw hd H R1 P G hH hG x μ layout s hcode
    (rsConcreteDecoder hn hn') hc hp η
  dsimp only at h ⊢
  simp only [he, rsConcreteDecoder] at h
  exact h

end

end Isograph
````

# S9. Constant-Time Fixed-Weight Sampling

This module formalizes the 192-bit multiply-shift range reduction, branchless 6-step barrel-shift `ctBitU64`, backward Floyd $w$-subset uniformity, and end-to-end total variation bound `floyd_mulShift192_tv_le` used in Section 3.3 and Corollary 1.

## `Formal/FixedWeight.lean`

````lean
module

public import Formal.Projection
import all Formal.Projection
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

public section

namespace Isograph

abbrev limbBase : ℕ := 2 ^ 64

def carry (u b c : ℕ) : ℕ := (u * b + c) / limbBase

def joined192 (u0 u1 u2 : UInt64) : ℕ :=
  u0.toNat + limbBase * (u1.toNat + limbBase * u2.toNat)

def mulShift192 (u0 u1 u2 : UInt64) (bound : UInt32) : UInt32 :=
  let b := bound.toNat
  UInt32.ofNat (carry u2.toNat b (carry u1.toNat b (carry u0.toNat b 0)))

private theorem carry_le {u b c : ℕ} (hu : u < limbBase) (hc : c ≤ b) :
    carry u b c ≤ b := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < limbBase)).mpr
  have h := Nat.mul_le_mul_right b (show u + 1 ≤ limbBase by omega)
  rw [Nat.add_mul, one_mul] at h
  have hb : 0 < limbBase := by decide
  calc
    u * b + c ≤ limbBase * b := by omega
    _ < (b + 1) * limbBase := by rw [Nat.add_mul, one_mul, Nat.mul_comm b]; omega

private theorem limb_intermediate_lt {u b c : ℕ}
    (hu : u < limbBase) (hb : b < 2 ^ 32) (hc : c ≤ b) :
    u * b + c < 2 ^ 128 := by
  have h := Nat.mul_le_mul_right b (show u + 1 ≤ limbBase by omega)
  rw [Nat.add_mul, one_mul] at h
  calc
    u * b + c ≤ limbBase * b := by omega
    _ ≤ limbBase * 2 ^ 32 := Nat.mul_le_mul_left _ hb.le
    _ < 2 ^ 128 := by decide

theorem mulShift192_no_overflow (u0 u1 u2 : UInt64) (bound : UInt32) :
    let b := bound.toNat
    let c0 := carry u0.toNat b 0
    let c1 := carry u1.toNat b c0
    u1.toNat * b + c0 < 2 ^ 128 ∧ u2.toNat * b + c1 < 2 ^ 128 := by
  dsimp only
  have h0 := carry_le (b := bound.toNat) u0.toNat_lt (Nat.zero_le _)
  have h1 := carry_le u1.toNat_lt h0
  exact ⟨limb_intermediate_lt u1.toNat_lt bound.toNat_lt h0,
    limb_intermediate_lt u2.toNat_lt bound.toNat_lt h1⟩

theorem joined192_lt (u0 u1 u2 : UInt64) : joined192 u0 u1 u2 < 2 ^ 192 := by
  have h0 := u0.toNat_lt
  have h1 := u1.toNat_lt
  have h2 := u2.toNat_lt
  change u0.toNat < 18446744073709551616 at h0
  change u1.toNat < 18446744073709551616 at h1
  change u2.toNat < 18446744073709551616 at h2
  unfold joined192 limbBase
  omega

private theorem carry_chain (u0 u1 u2 b : ℕ) :
    carry u2 b (carry u1 b (carry u0 b 0)) =
      ((u0 + limbBase * (u1 + limbBase * u2)) * b) / 2 ^ 192 := by
  have hB : 0 < limbBase := by decide
  have hpow : 2 ^ 192 = limbBase * limbBase * limbBase := by decide
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have he : (u0 + limbBase * (u1 + limbBase * u2)) * b =
      u0 * b + (u1 * b + (u2 * b) * limbBase) * limbBase := by ring
  rw [he, Nat.add_mul_div_right _ _ hB]
  rw [← Nat.add_assoc, Nat.add_mul_div_right _ _ hB]
  simp [carry, Nat.add_comm]

theorem mulShift192_eq (u0 u1 u2 : UInt64) (bound : UInt32) :
    (mulShift192 u0 u1 u2 bound).toNat = joined192 u0 u1 u2 * bound.toNat / 2 ^ 192 := by
  simp only [mulShift192]
  rw [carry_chain]
  change (UInt32.ofNat (joined192 u0 u1 u2 * bound.toNat / 2 ^ 192)).toNat = _
  apply UInt32.toNat_ofNat_of_lt'
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 192)).mpr
  calc
    _ ≤ (2 ^ 192) * bound.toNat := Nat.mul_le_mul_right _ (joined192_lt u0 u1 u2).le
    _ < _ := by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right bound.toNat_lt (by decide)

theorem mulShift192_lt (u0 u1 u2 : UInt64) (bound : UInt32) (hb : 0 < bound) :
    mulShift192 u0 u1 u2 bound < bound := by
  rw [UInt32.lt_iff_toNat_lt, mulShift192_eq]
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 192)).mpr
  have h := Nat.mul_lt_mul_of_pos_right (joined192_lt u0 u1 u2)
    (show 0 < bound.toNat from (UInt32.lt_iff_toNat_lt.mp hb))
  simpa [Nat.mul_comm] using h

private def barrelStep (bit : UInt32) (step : Nat) (v : UInt64) : UInt64 :=
  let mask : UInt64 := 0 - ((bit >>> UInt32.ofNat step) &&& 1).toUInt64
  ((v <<< ((1 : UInt64) <<< UInt64.ofNat step)) &&& mask) ||| (v &&& ~~~mask)

def ctBitU64 (bit : UInt32) : UInt64 :=
  barrelStep bit 5 (barrelStep bit 4 (barrelStep bit 3
    (barrelStep bit 2 (barrelStep bit 1 (barrelStep bit 0 1)))))

private theorem barrelStep_mask (bit : UInt32) (step : Nat) (h : step < 6) :
    barrelStep (bit &&& 63) step = barrelStep bit step := by
  have hs : ((bit &&& 63) >>> UInt32.ofNat step) &&& 1 =
      (bit >>> UInt32.ofNat step) &&& 1 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_and]
    change ((bit.toNat.testBit _ && (63 : ℕ).testBit _) && (1 : ℕ).testBit j) =
      (bit.toNat.testBit _ && (1 : ℕ).testBit j)
    cases hj : (1 : ℕ).testBit j
    · simp
    · have hj0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj
      subst j
      have hmask : (63 : ℕ).testBit (step % 32) = true := by
        interval_cases step <;> decide +kernel
      simp [hmask]
  funext v
  unfold barrelStep
  dsimp only
  rw [hs]

theorem ctBitU64_spec (bit : UInt32) :
    ctBitU64 bit = (1 : UInt64) <<< (bit &&& 63).toUInt64 := by
  have hm : ctBitU64 (bit &&& 63) = ctBitU64 bit := by
    unfold ctBitU64
    simp only [barrelStep_mask bit 0 (by decide), barrelStep_mask bit 1 (by decide),
      barrelStep_mask bit 2 (by decide), barrelStep_mask bit 3 (by decide),
      barrelStep_mask bit 4 (by decide), barrelStep_mask bit 5 (by decide)]
  have ht : (bit &&& 63).toNat < 64 := by
    rw [UInt32.toNat_and]
    exact Nat.and_lt_two_pow _ (n := 6) (by decide)
  have h : ∀ i : Fin 64,
      ctBitU64 (UInt32.ofNat i.val) = (1 : UInt64) <<< (UInt32.ofNat i.val).toUInt64 :=
    by decide +kernel
  simpa only [UInt32.ofNat_toNat, hm] using h ⟨(bit &&& 63).toNat, ht⟩


/-- A draw at stage `i` lies in the half-open interval `[i,m)`. -/
@[expose] def FloydDraws (m i : ℕ) : ℕ → Type
  | 0 => Unit
  | w + 1 => {r : Fin m // i ≤ r.val} × FloydDraws m (i + 1) w

instance (m i w : ℕ) : Fintype (FloydDraws m i w) := by
  induction w generalizing i with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ w ih =>
    letI := ih (i + 1)
    exact inferInstanceAs (Fintype ({r : Fin m // i ≤ r.val} × FloydDraws m (i + 1) w))

def floydStep (i r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  insert (if r ∈ S then i else r) S

def floyd {m i : ℕ} {w : ℕ} (draws : FloydDraws m i w) : Finset ℕ :=
  match w, draws with
  | 0, _ => ∅
  | _ + 1, (r, tail) => floydStep i r.val.val (floyd tail)

private theorem floyd_inv {m i w : ℕ} (draws : FloydDraws m i w) :
    (floyd draws).card = w ∧ ∀ a ∈ floyd draws, i ≤ a ∧ a < m := by
  induction w generalizing i with
  | zero => simp [floyd]
  | succ w ih =>
    change {r : Fin m // i ≤ r.val} × FloydDraws m (i + 1) w at draws
    obtain ⟨r, tail⟩ := draws
    obtain ⟨hc, hb⟩ := ih tail
    have hi : i ∉ floyd tail := fun hi => by have := (hb i hi).1; omega
    have hri : i ≤ r.val.val := r.property
    have hrm : r.val.val < m := r.val.isLt
    change (floydStep i r.val.val (floyd tail)).card = w + 1 ∧
      ∀ a ∈ floydStep i r.val.val (floyd tail), i ≤ a ∧ a < m
    unfold floydStep
    split <;> rename_i h
    · rw [Finset.card_insert_of_notMem hi, hc]
      refine ⟨rfl, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · omega
      · have := hb a ha; omega
    · rw [Finset.card_insert_of_notMem h, hc]
      refine ⟨rfl, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨hri, hrm⟩
      · have := hb a ha; omega

theorem floyd_card {m i w : ℕ} (draws : FloydDraws m i w) :
    (floyd draws).card = w := (floyd_inv draws).1

theorem floyd_in_range {m i w : ℕ} (draws : FloydDraws m i w) {a : ℕ}
    (ha : a ∈ floyd draws) : i ≤ a ∧ a < m := (floyd_inv draws).2 a ha

theorem floyd_distinct {m i w : ℕ} (r : {r : Fin m // i ≤ r.val})
    (tail : FloydDraws m (i + 1) w) :
    (if r.val.val ∈ floyd tail then i else r.val.val) ∉ floyd tail := by
  split
  · intro hi
    have := floyd_in_range tail hi
    omega
  · assumption

abbrev FloydFiber (m i w : ℕ) (T : Finset ℕ) :=
  {d : FloydDraws m i w // floyd d = T}

private noncomputable def floydFiberSucc (m i w : ℕ) (T : Finset ℕ)
    (hT : ∀ a ∈ T, i ≤ a ∧ a < m) :
    FloydFiber m i (w + 1) T ≃
      Σ r : T, FloydFiber m (i + 1) w (T.erase (if i ∈ T then i else r.val)) := by
  classical
  have hf (r : {r : Fin m // i ≤ r.val}) (tail : FloydDraws m (i + 1) w)
      (h : floydStep i r.val.val (floyd tail) = T) :
      r.val.val ∈ T ∧ floyd tail = T.erase (if i ∈ T then i else r.val.val) := by
    have hi : i ∉ floyd tail := fun hi => by have := floyd_in_range tail hi; omega
    unfold floydStep at h
    by_cases hr : r.val.val ∈ floyd tail
    · rw [ite_eq_left hr] at h
      subst T
      simp [Finset.erase_insert hi, hr]
    · rw [ite_eq_right hr] at h
      subst T
      by_cases he : i = r.val.val <;> simp [Finset.erase_insert hr, he, hi]
  have hg (r : T) (tail : FloydDraws m (i + 1) w)
      (ht : floyd tail = T.erase (if i ∈ T then i else r.val)) :
      floydStep i r.val (floyd tail) = T := by
    unfold floydStep
    rw [ht]
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]
      by_cases hr : r.val = i
      · simp [hr, Finset.insert_erase hi]
      · simp [hr, r.property, Finset.insert_erase hi]
    · simp [hi, Finset.insert_erase r.property]
  refine
    { toFun := fun d => ?_
      invFun := fun p => ?_
      left_inv := ?_
      right_inv := ?_ }
  · rcases d with ⟨⟨r, tail⟩, hd⟩
    exact ⟨⟨r.val.val, (hf r tail hd).1⟩, ⟨tail, (hf r tail hd).2⟩⟩
  · rcases p with ⟨r, tail, ht⟩
    exact ⟨(⟨⟨r, (hT r r.property).2⟩, (hT r r.property).1⟩, tail), hg r tail ht⟩
  · intro d
    rcases d with ⟨⟨⟨⟨r, hr⟩, hi⟩, tail⟩, hd⟩
    rfl
  · intro p
    rcases p with ⟨⟨r, hr⟩, tail, ht⟩
    rfl

theorem floyd_uniform {m i w : ℕ} (T : Finset ℕ) (hcard : T.card = w)
    (hT : ∀ a ∈ T, i ≤ a ∧ a < m) :
    Fintype.card (FloydFiber m i w T) = w.factorial := by
  classical
  induction w generalizing i T with
  | zero =>
    have he : T = ∅ := Finset.card_eq_zero.mp hcard
    subst T
    have e : FloydFiber m i 0 ∅ ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨(), rfl⟩, fun ⟨⟨⟩, _⟩ => rfl, fun _ => rfl⟩
    simpa using Fintype.card_congr e
  | succ w ih =>
    rw [Fintype.card_congr (floydFiberSucc m i w T hT), Fintype.card_sigma]
    have hcut (r : T) : (if i ∈ T then i else r.val) ∈ T := by
      split <;> first | assumption | exact r.property
    have hc (r : T) : (T.erase (if i ∈ T then i else r.val)).card = w := by
      rw [Finset.card_erase_of_mem (hcut r), hcard]
      omega
    have hb (r : T) (a : ℕ) (ha : a ∈ T.erase (if i ∈ T then i else r.val)) :
        i + 1 ≤ a ∧ a < m := by
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
      have h := hT a hm
      have hai : a ≠ i := by
        intro heq
        subst a
        exact hne (ite_eq_left hm).symm
      omega
    simp_rw [fun r : T => ih _ (hc r) (hb r)]
    simp [hcard, Nat.factorial_succ, Nat.mul_comm]


private theorem card_floyd_step (m i : ℕ) :
    Fintype.card {r : Fin m // i ≤ r.val} = m - i := by
  let e : {r : Fin m // i ≤ r.val} ≃ (Finset.Ico i m : Finset ℕ) :=
    { toFun := fun r => ⟨r.val.val, Finset.mem_Ico.mpr ⟨r.property, r.val.isLt⟩⟩
      invFun := fun r => ⟨⟨r.val, (Finset.mem_Ico.mp r.property).2⟩,
        (Finset.mem_Ico.mp r.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

theorem floyd_draw_count (m i w : ℕ) :
    Fintype.card (FloydDraws m i w) = (m - i).descFactorial w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    change Fintype.card ({r : Fin m // i ≤ r.val} × FloydDraws m (i + 1) w) = _
    rw [Fintype.card_prod, card_floyd_step, ih, ← Nat.sub_sub]
    cases h : m - i with
    | zero => simp
    | succ k => rw [Nat.succ_descFactorial_succ]; simp

theorem floyd_uniform_probability {m w : ℕ} (hw : w ≤ m) (T : Finset ℕ)
    (hcard : T.card = w) (hT : ∀ a ∈ T, a < m) :
    Fintype.card (FloydDraws m 0 w) = m.factorial / (m - w).factorial ∧
      (Fintype.card (FloydFiber m 0 w T) : ℝ) / Fintype.card (FloydDraws m 0 w) =
        1 / (m.choose w : ℝ) := by
  have hdraw : Fintype.card (FloydDraws m 0 w) = m.descFactorial w := by
    simpa using floyd_draw_count m 0 w
  refine ⟨hdraw.trans (Nat.descFactorial_eq_div hw), ?_⟩
  rw [floyd_uniform T hcard (fun a ha => ⟨Nat.zero_le _, hT a ha⟩), hdraw,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (w.factorial : ℝ) ≠ 0 := by exact_mod_cast w.factorial_ne_zero
  have hc : (m.choose w : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hw).ne'
  field_simp


noncomputable section

def finiteTV {A : Type*} [Fintype A] (P Q : A → ℝ) : ℝ :=
  (∑ a, |P a - Q a|) / 2

def finitePushforward {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (P : A → ℝ) (b : B) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = b), P a

def finiteUniform (A : Type*) [Fintype A] (_ : A) : ℝ := 1 / (Fintype.card A : ℝ)

theorem tv_pushforward_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (P Q : A → ℝ) :
    finiteTV (finitePushforward f P) (finitePushforward f Q) ≤ finiteTV P Q := by
  unfold finiteTV finitePushforward
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |P a - Q a| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private theorem uniform_mass_total (A : Type*) [Fintype A] [Nonempty A] :
    (∑ a : A, finiteUniform A a) = 1 := by
  simp [finiteUniform, nsmul_eq_mul, ne_of_gt (Fintype.card_pos (α := A))]

private theorem tv_pair_le {A B : Type*} [Fintype A] [Fintype B]
    (P Q : A → ℝ) (R S : B → ℝ) (hQ : ∀ a, 0 ≤ Q a) (hR : ∀ b, 0 ≤ R b)
    (hQt : ∑ a, Q a = 1) (hRt : ∑ b, R b = 1) :
    finiteTV (fun t : A × B => P t.1 * R t.2) (fun t => Q t.1 * S t.2) ≤
      finiteTV P Q + finiteTV R S := by
  unfold finiteTV
  rw [← add_div, Fintype.sum_prod_type]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ a : A, ∑ b : B, (|P a - Q a| * R b + Q a * |R b - S b|) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      rw [show P a * R b - Q a * S b = (P a - Q a) * R b + Q a * (R b - S b) by ring]
      simpa only [abs_mul, abs_of_nonneg (hQ a), abs_of_nonneg (hR b)] using
        abs_add_le ((P a - Q a) * R b) (Q a * (R b - S b))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hRt, mul_one, ← Finset.sum_mul, hQt, one_mul]

private theorem product_mass_total {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (P : ∀ i, A i → ℝ) (hP : ∀ i, ∑ a, P i a = 1) :
    (∑ a : ∀ i, A i, ∏ i, P i (a i)) = 1 := by
  classical
  rw [← Fintype.prod_sum P]
  simp only [hP, Finset.prod_const_one]

theorem tv_prod_le_sum {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (P Q : ∀ i, A i → ℝ) (hP : ∀ i a, 0 ≤ P i a) (hQ : ∀ i a, 0 ≤ Q i a)
    (hPt : ∀ i, ∑ a, P i a = 1) (hQt : ∀ i, ∑ a, Q i a = 1) :
    finiteTV (fun a : ∀ i, A i => ∏ i, P i (a i)) (fun a => ∏ i, Q i (a i)) ≤
      ∑ i, finiteTV (P i) (Q i) := by
  classical
  induction n with
  | zero => simp [finiteTV]
  | succ n ih =>
    let p := fun a : ∀ i : Fin n, A i.succ => ∏ i, P i.succ (a i)
    let q := fun a : ∀ i : Fin n, A i.succ => ∏ i, Q i.succ (a i)
    have he : finiteTV (fun a : ∀ i, A i => ∏ i, P i (a i)) (fun a => ∏ i, Q i (a i)) =
        finiteTV (fun t : A 0 × (∀ i : Fin n, A i.succ) => P 0 t.1 * p t.2)
          (fun t => Q 0 t.1 * q t.2) := by
      unfold finiteTV
      rw [← (Fin.consEquiv A).sum_comp]
      simp [Fin.prod_univ_succ, Fin.consEquiv, p, q]
    rw [he, Fin.sum_univ_succ]
    exact (tv_pair_le _ _ _ _ (hQ 0)
      (fun a => Finset.prod_nonneg (fun i _ => hP i.succ (a i))) (hQt 0)
      (product_mass_total (fun i : Fin n => P i.succ) (fun i => hPt i.succ))).trans
      (add_le_add_right (ih (fun i => P i.succ) (fun i => Q i.succ)
        (fun i => hP i.succ) (fun i => hQ i.succ) (fun i => hPt i.succ) (fun i => hQt i.succ)) _)

theorem tv_event_le {A : Type*} [Fintype A] (P Q : A → ℝ)
    (ht : (∑ a, P a) = ∑ a, Q a) (event : Finset A) :
    (∑ a ∈ event, P a) - (∑ a ∈ event, Q a) ≤ finiteTV P Q := by
  classical
  let d := fun a => P a - Q a
  have hz : ∑ a, d a = 0 := by simp [d, Finset.sum_sub_distrib, ht]
  have hh : (∑ a ∈ event, d a) + ∑ a ∈ eventᶜ, d a = 0 := by
    rw [Finset.sum_add_sum_compl, hz]
  have h₁ : ∑ a ∈ event, d a ≤ ∑ a ∈ event, |d a| :=
    Finset.sum_le_sum fun _ _ => le_abs_self _
  have h₂ : -(∑ a ∈ eventᶜ, d a) ≤ ∑ a ∈ eventᶜ, |d a| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ => neg_le_abs _
  rw [← Finset.sum_sub_distrib]
  change (∑ a ∈ event, d a) ≤ (∑ a, |d a|) / 2
  rw [← Finset.sum_add_sum_compl event (fun a => |d a|)]
  linarith


@[irreducible] def mulShift192Range : ℕ := 2 ^ 192

/-- The integer model of the Rust multiply-shift draw on a uniformly drawn 192-bit word. -/
private theorem mulShift192Range_pos : 0 < mulShift192Range := by
  unfold mulShift192Range
  decide

def mulShift192On (b : ℕ) (hb : 0 < b) (u : Fin mulShift192Range) : Fin b :=
  ⟨u.val * b / mulShift192Range, (Nat.div_lt_iff_lt_mul mulShift192Range_pos).mpr
    (by simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right u.isLt hb)⟩

theorem mulShift192On_limbs (u : Fin mulShift192Range) {b : ℕ} (hb : 0 < b)
    (h32 : b < 2 ^ 32) :
    (mulShift192On b hb u).val =
      (mulShift192 (UInt64.ofNat (u.val % limbBase))
        (UInt64.ofNat (u.val / limbBase % limbBase))
        (UInt64.ofNat (u.val / (limbBase * limbBase))) (UInt32.ofNat b)).toNat := by
  have hB : 0 < limbBase := by decide
  have htop : u.val / (limbBase * limbBase) < UInt64.size := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    have hu := u.isLt
    unfold mulShift192Range at hu
    exact hu
  rw [mulShift192_eq, UInt32.toNat_ofNat_of_lt' h32]
  unfold joined192
  rw [UInt64.toNat_ofNat_of_lt' (show u.val % limbBase < UInt64.size from Nat.mod_lt _ hB),
    UInt64.toNat_ofNat_of_lt' (show u.val / limbBase % limbBase < UInt64.size from Nat.mod_lt _ hB),
    UInt64.toNat_ofNat_of_lt' htop, ← Nat.div_div_eq_div_mul]
  simp only [Nat.mod_add_div, mulShift192On, mulShift192Range]

def mulShift192Fiber (b : ℕ) (hb : 0 < b) (y : Fin b) : ℕ :=
  (Finset.univ.filter (fun u : Fin mulShift192Range => mulShift192On b hb u = y)).card

private theorem mulShift_fiber_iff (b : ℕ) (hb : 0 < b) (y : Fin b) (u : Fin mulShift192Range) :
    mulShift192On b hb u = y ↔
      y.val * mulShift192Range ⌈/⌉ b ≤ u.val ∧
        u.val < (y.val + 1) * mulShift192Range ⌈/⌉ b := by
  rw [← Fin.val_inj]
  change u.val * b / mulShift192Range = y.val ↔ _
  rw [show (u.val * b / mulShift192Range = y.val) ↔
    y.val ≤ u.val * b / mulShift192Range ∧ u.val * b / mulShift192Range < y.val + 1 by omega]
  rw [Nat.le_div_iff_mul_le mulShift192Range_pos, Nat.div_lt_iff_lt_mul mulShift192Range_pos,
    ceilDiv_le_iff_le_mul hb, show (u.val < (y.val + 1) * mulShift192Range ⌈/⌉ b) ↔
      ¬ (y.val + 1) * mulShift192Range ≤ b * u.val by rw [← ceilDiv_le_iff_le_mul hb, not_le]]
  simp only [not_le, Nat.mul_comm b u.val]

theorem mulShift192_fiber_count (b : ℕ) (hb : 0 < b) (y : Fin b) :
    mulShift192Fiber b hb y =
      ((y.val + 1) * mulShift192Range ⌈/⌉ b) - (y.val * mulShift192Range ⌈/⌉ b) := by
  rw [← Nat.card_Ico]
  unfold mulShift192Fiber
  have hhi : (y.val + 1) * mulShift192Range ⌈/⌉ b ≤ mulShift192Range :=
    (ceilDiv_le_iff_le_mul hb).mpr (Nat.mul_le_mul_right _ y.isLt)
  apply Finset.card_bij (fun u _ => u.val)
  · intro u hu
    exact Finset.mem_Ico.mpr ((mulShift_fiber_iff b hb y u).mp (Finset.mem_filter.mp hu).2)
  · intro u _ v _ h
    exact Fin.ext h
  · intro u hu
    have h := Finset.mem_Ico.mp hu
    let v : Fin mulShift192Range := ⟨u, h.2.trans_le hhi⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mulShift_fiber_iff b hb y v).mpr h⟩, rfl⟩

private theorem nat_ceilDiv_add_mul (a b q : ℕ) (hb : 0 < b) :
    (a + b * q) ⌈/⌉ b = a ⌈/⌉ b + q := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  rw [show a + b * q + b - 1 = (a + b - 1) + q * b by
    rw [Nat.mul_comm q b]; omega]
  exact Nat.add_mul_div_right _ _ hb

theorem mulShift192_fiber_balanced (b : ℕ) (hb : 0 < b) (y : Fin b) :
    mulShift192Fiber b hb y = mulShift192Range / b ∨
      mulShift192Fiber b hb y = mulShift192Range / b + 1 := by
  let N := mulShift192Range
  let r := N % b
  let q := N / b
  have he : b * q + r = N := Nat.div_add_mod N b
  have h (j : ℕ) : j * N ⌈/⌉ b = j * r ⌈/⌉ b + j * q := by
    rw [show j * N = j * r + b * (j * q) by rw [← he]; ring, nat_ceilDiv_add_mul _ _ _ hb]
  have hlo : y.val * r ⌈/⌉ b ≤ (y.val + 1) * r ⌈/⌉ b := by
    apply (ceilDiv_le_iff_le_mul hb).mpr
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (le_smul_ceilDiv hb)
  have hhi : (y.val + 1) * r ⌈/⌉ b ≤ (y.val * r ⌈/⌉ b) + 1 := by
    apply (ceilDiv_le_iff_le_mul hb).mpr
    have hh : y.val * r ≤ b * (y.val * r ⌈/⌉ b) := le_smul_ceilDiv hb
    have hr : r < b := Nat.mod_lt _ hb
    rw [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
    omega
  rw [mulShift192_fiber_count]
  change ((y.val + 1) * N ⌈/⌉ b) - (y.val * N ⌈/⌉ b) = q ∨ _ = q + 1
  rw [h, h, show (y.val + 1) * q = y.val * q + q by rw [Nat.add_mul, one_mul]]
  have hh (a c q k : ℕ) (h₁ : a ≤ c) (h₂ : c ≤ a + 1) :
      c + (k + q) - (a + k) = q ∨ c + (k + q) - (a + k) = q + 1 := by omega
  exact hh _ _ q _ hlo hhi

def mulShift192Mass (b : ℕ) (hb : 0 < b) (y : Fin b) : ℝ :=
  (mulShift192Fiber b hb y : ℝ) / mulShift192Range

theorem mulShift192_mass_eq (b : ℕ) (hb : 0 < b) :
    finitePushforward (mulShift192On b hb) (finiteUniform (Fin mulShift192Range)) =
      mulShift192Mass b hb := by
  funext y
  simp only [finitePushforward, finiteUniform, mulShift192Mass, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul]
  rw [mul_one_div]
  rfl

private theorem mulShift192_fiber_total (b : ℕ) (hb : 0 < b) :
    ∑ y, mulShift192Fiber b hb y = mulShift192Range := by
  simpa only [mulShift192Fiber, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (f := mulShift192On b hb)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

private theorem mulShift192_fiber_high (b : ℕ) (hb : 0 < b) :
    (Finset.univ.filter (fun y : Fin b => mulShift192Fiber b hb y = mulShift192Range / b + 1)).card =
      mulShift192Range % b := by
  let q := mulShift192Range / b
  have hf (y : Fin b) : mulShift192Fiber b hb y =
      q + (if mulShift192Fiber b hb y = q + 1 then 1 else 0) := by
    rcases mulShift192_fiber_balanced b hb y with h | h
    · change _ = q at h
      rw [h, ite_eq_right (by omega), add_zero]
    · change _ = q + 1 at h
      rw [h, ite_eq_left rfl]
  have ht : (∑ y : Fin b, (q + (if mulShift192Fiber b hb y = q + 1 then 1 else 0))) =
      mulShift192Range := (Finset.sum_congr rfl (fun y _ => (hf y).symm)).trans
        (mulShift192_fiber_total b hb)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_boole] at ht
  have hq := Nat.div_add_mod mulShift192Range b
  change b * q + _ = mulShift192Range at hq
  change b * q + (Finset.univ.filter (fun y : Fin b => mulShift192Fiber b hb y = q+1)).card =
    mulShift192Range at ht
  exact Nat.add_left_cancel (ht.trans hq.symm)

theorem mulShift192_tv_le (b : ℕ) (hb : 0 < b) :
    finiteTV (mulShift192Mass b hb) (finiteUniform (Fin b)) =
      ((mulShift192Range % b : ℕ) : ℝ) * ((b : ℝ) - (mulShift192Range % b : ℕ)) /
        ((b : ℝ) * mulShift192Range) ∧
    finiteTV (mulShift192Mass b hb) (finiteUniform (Fin b)) ≤
      (b : ℝ) / (4 * mulShift192Range) := by
  let N : ℕ := mulShift192Range
  let q : ℕ := N / b
  let r : ℕ := N % b
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hN : (0 : ℝ) < N := by exact_mod_cast (mulShift192Range_pos : 0 < N)
  have hr : (r : ℝ) < b := by exact_mod_cast Nat.mod_lt N hb
  have hrs : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hq : (b : ℝ) * q + r = N := by exact_mod_cast Nat.div_add_mod N b
  have hden := mul_pos hB hN
  have hp (y : Fin b) : |mulShift192Mass b hb y - finiteUniform (Fin b) y| =
      if mulShift192Fiber b hb y = q + 1 then ((b : ℝ) - r) / (b * N) else r / (b * N) := by
    have hex : mulShift192Mass b hb y - finiteUniform (Fin b) y =
        ((b : ℝ) * mulShift192Fiber b hb y - N) / (b * N) := by
      simp only [mulShift192Mass, finiteUniform, Fintype.card_fin]
      change _ / (N : ℝ) - _ = _
      field_simp
    rw [hex, abs_div, abs_of_pos hden]
    rcases mulShift192_fiber_balanced b hb y with h | h
    · change _ = q at h
      simp only [h, Nat.ne_of_lt (Nat.lt_succ_self q), ite_false]
      rw [show (b : ℝ) * q - N = -(r : ℝ) by linarith, abs_neg, abs_of_nonneg hrs]
    · change _ = q + 1 at h
      simp only [h, ite_true, Nat.cast_add, Nat.cast_one]
      rw [show (b : ℝ) * ((q : ℝ) + 1) - N = (b : ℝ) - r by linarith,
        abs_of_nonneg (sub_nonneg.mpr hr.le)]
  let s : Finset (Fin b) := Finset.univ.filter (fun y => mulShift192Fiber b hb y = q + 1)
  have hs : s.card = r := mulShift192_fiber_high b hb
  have ht : (Finset.univ.filter (fun y : Fin b => ¬mulShift192Fiber b hb y = q + 1)).card = b - r := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
      (fun y => mulShift192Fiber b hb y = q + 1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change s.card + _ = b at h
    omega
  have he : finiteTV (mulShift192Mass b hb) (finiteUniform (Fin b)) =
      (r : ℝ) * ((b : ℝ) - r) / (b * N) := by
    unfold finiteTV
    simp_rw [hp]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ht]
    change ((s.card : ℝ) * _ + ((b - r : ℕ) : ℝ) * _) / 2 = _
    rw [hs, Nat.cast_sub (by exact_mod_cast hr.le)]
    ring
  refine ⟨he, ?_⟩
  rw [he, show (b : ℝ) / (4 * N) = ((b : ℝ)^2 / 4) / (b * N) by
    field_simp]
  apply div_le_div_of_nonneg_right _ hden.le
  nlinarith [sq_nonneg ((b : ℝ) - 2 * r)]


def floydIntervalEquiv (m i : ℕ) : Fin (m-i) ≃ {r : Fin m // i ≤ r.val} where
  toFun k := ⟨⟨i + k.val, by have := k.isLt; omega⟩, Nat.le_add_right _ _⟩
  invFun r := ⟨r.val.val-i, by have := r.val.isLt; have := r.property; omega⟩
  left_inv k := Fin.ext (Nat.add_sub_cancel_left _ _)
  right_inv r := Subtype.ext (Fin.ext (by
    change i + (r.val.val - i) = r.val.val
    omega))

def floydStepMass {m i : ℕ} (hi : i < m) (r : {r : Fin m // i ≤ r.val}) : ℝ :=
  mulShift192Mass (m-i) (by omega) ((floydIntervalEquiv m i).symm r)

def floydDrawMass {m : ℕ} : (w : ℕ) → {i : ℕ} → i+w ≤ m → FloydDraws m i w → ℝ
  | 0, _, _, _ => 1
  | w+1, i, hw, (r, ds) => floydStepMass (show i < m by omega) r *
    floydDrawMass w (i := i+1) (by omega) ds

def mulShift192RustOn {b : ℕ} (hb : 0 < b) (h32 : b < 2 ^ 32)
    (u : Fin mulShift192Range) : Fin b :=
  ⟨(mulShift192 (UInt64.ofNat (u.val % limbBase))
    (UInt64.ofNat (u.val / limbBase % limbBase))
    (UInt64.ofNat (u.val / (limbBase * limbBase))) (UInt32.ofNat b)).toNat,
    (mulShift192On_limbs u hb h32).symm.trans_lt (mulShift192On b hb u).isLt⟩

/-- Each factor in the Floyd draw law is the Rust limb computation applied to
a uniform word, followed by addition of the stage offset. -/
theorem floydStepMass_rust {m i : ℕ} (hi : i < m) (hm : m < 2 ^ 32) :
    floydStepMass hi = finitePushforward
      (fun u => floydIntervalEquiv m i (mulShift192RustOn (b := m-i) (by omega) (by omega) u))
      (finiteUniform (Fin mulShift192Range)) := by
  classical
  have hb : 0 < m-i := by omega
  have h32 : m-i < 2^32 := by omega
  have hdraw : mulShift192RustOn hb h32 = mulShift192On (m-i) hb := by
    funext u
    exact Fin.ext (mulShift192On_limbs u hb h32).symm
  rw [hdraw]
  funext y
  unfold floydStepMass
  rw [← mulShift192_mass_eq]
  unfold finitePushforward
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro u _
  constructor
  · intro h
    exact (congrArg (floydIntervalEquiv m i) h).trans (Equiv.apply_symm_apply _ _)
  · intro h
    exact (floydIntervalEquiv m i).injective (h.trans (Equiv.apply_symm_apply _ _).symm)

private theorem floydStepMass_total {m i : ℕ} (hi : i < m) :
    (∑ r, floydStepMass hi r) = 1 := by
  unfold floydStepMass
  rw [← (floydIntervalEquiv m i).sum_comp]
  simp only [Equiv.symm_apply_apply, mulShift192Mass, ← Finset.sum_div, ← Nat.cast_sum]
  rw [mulShift192_fiber_total (m-i) (by omega)]
  exact div_self (ne_of_gt (Nat.cast_pos.mpr mulShift192Range_pos))

private theorem floydStepMass_nonneg {m i : ℕ} (hi : i < m) (r : {r : Fin m // i ≤ r.val}) :
    0 ≤ floydStepMass hi r :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem floydStepMass_tv {m i : ℕ} (hi : i < m) :
    finiteTV (floydStepMass hi) (finiteUniform {r : Fin m // i ≤ r.val}) ≤
      ((m-i : ℕ) : ℝ) / (4 * mulShift192Range) := by
  unfold finiteTV
  rw [← (floydIntervalEquiv m i).sum_comp]
  simp only [floydStepMass, finiteUniform, card_floyd_step, Equiv.symm_apply_apply]
  simpa only [finiteTV, finiteUniform, Fintype.card_fin] using (mulShift192_tv_le (m-i) (by omega)).2

private theorem floydDrawMass_nonneg {m i w : ℕ} (hw : i+w ≤ m) (d : FloydDraws m i w) :
    0 ≤ floydDrawMass w hw d := by
  induction w generalizing i with
  | zero => exact zero_le_one
  | succ w ih =>
    obtain ⟨r,ds⟩ := d
    exact mul_nonneg (floydStepMass_nonneg _ r) (ih _ ds)

private theorem floydDrawMass_total {m i w : ℕ} (hw : i+w ≤ m) :
    (∑ d : FloydDraws m i w, floydDrawMass w hw d) = 1 := by
  induction w generalizing i with
  | zero => change (∑ _ : Unit, (1 : ℝ)) = 1; simp
  | succ w ih =>
    change (∑ d : {r : Fin m // i ≤ r.val} × FloydDraws m (i+1) w,
      floydStepMass (show i < m by omega) d.1 * floydDrawMass w (by omega) d.2) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih (show i+1+w ≤ m by omega), mul_one, floydStepMass_total]

private theorem finiteUniform_pair {A B : Type*} [Fintype A] [Fintype B] (ab : A × B) :
    finiteUniform (A × B) ab = finiteUniform A ab.1 * finiteUniform B ab.2 := by
  simp [finiteUniform, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm]

private theorem floydDrawMass_tv {m i w : ℕ} (hw : i+w ≤ m) :
    finiteTV (floydDrawMass w hw) (finiteUniform (FloydDraws m i w)) ≤
      ∑ j : Fin w, ((m - (i + j.val) : ℕ) : ℝ) / (4 * mulShift192Range) := by
  induction w generalizing i with
  | zero => change finiteTV (fun _ : Unit => 1) (finiteUniform Unit) ≤ _; simp [finiteTV, finiteUniform]
  | succ w ih =>
    let A := {r : Fin m // i ≤ r.val}
    let B := FloydDraws m (i+1) w
    have hB : i+1+w ≤ m := by omega
    let P := floydStepMass (m := m) (i := i) (by omega)
    let R : B → ℝ := floydDrawMass w hB
    have hAt : (∑ a : A, finiteUniform A a) = 1 := by
      have hApos : 0 < Fintype.card A := by rw [card_floyd_step]; omega
      have : Nonempty A := Fintype.card_pos_iff.mp hApos
      exact uniform_mass_total A
    change finiteTV (fun d : A × B => P d.1 * R d.2) (finiteUniform (A × B)) ≤ _
    have hp (d : A × B) : finiteUniform (A × B) d = finiteUniform A d.1 * finiteUniform B d.2 :=
      finiteUniform_pair d
    rw [funext hp, Fin.sum_univ_succ]
    refine (tv_pair_le P (finiteUniform A) R (finiteUniform B)
      (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      (floydDrawMass_nonneg hB) hAt (floydDrawMass_total hB)).trans ?_
    apply add_le_add
    · simpa only [Fin.val_zero, Nat.add_zero] using floydStepMass_tv (show i < m by omega)
    · convert ih hB using 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.val_succ]
      rw [show i + (j.val + 1) = i + 1 + j.val by omega]

private def floydWordValue {m w : ℕ} (d : FloydDraws m 0 w) (i : Fin m) : ZMod 2 :=
  if i.val ∈ floyd d then 1 else 0

private theorem floydWordValue_support {m w : ℕ} (d : FloydDraws m 0 w) :
    (binarySupport (floydWordValue d)).image Fin.val = floyd d := by
  ext a
  simp only [Finset.mem_image, binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa [floydWordValue, show (0 : ZMod 2) ≠ 1 by decide] using hi
  · intro ha
    refine ⟨⟨a, (floyd_in_range d ha).2⟩, ?_, rfl⟩
    simp [floydWordValue, ha]

def floydWeightWord {m w : ℕ} (d : FloydDraws m 0 w) : WeightSet m w :=
  ⟨floydWordValue d, (mem_WeightSet _).mpr (by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, floydWordValue_support, floyd_card])⟩

private theorem floydWeightWord_eq_iff {m w : ℕ} (d : FloydDraws m 0 w) (e : WeightSet m w) :
    floydWeightWord d = e ↔ floyd d = (binarySupport e.val).image Fin.val := by
  constructor
  · intro h
    have he := congrArg Subtype.val h
    exact (floydWordValue_support d).symm.trans (congrArg (fun a => (binarySupport a).image Fin.val) he)
  · intro h
    apply Subtype.ext
    funext i
    change floydWordValue d i = e.val i
    unfold floydWordValue
    rw [h]
    have hi : i.val ∈ (binarySupport e.val).image Fin.val ↔ e.val i = 1 := by
      simp [binarySupport, Fin.val_inj]
    rw [show (if i.val ∈ (binarySupport e.val).image Fin.val then (1 : ZMod 2) else 0) =
        (if e.val i = 1 then 1 else 0) by simp only [hi]]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e.val i) with hz | ho
    · simp [hz, show (0 : ZMod 2) ≠ 1 by decide]
    · simp [ho]

private theorem floyd_uniform_pushforward {m w : ℕ} (hw : w ≤ m) :
    finitePushforward (@floydWeightWord m w) (finiteUniform (FloydDraws m 0 w)) =
      finiteUniform (WeightSet m w) := by
  classical
  funext e
  let T := (binarySupport e.val).image Fin.val
  have hcard : T.card = w := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    exact (mem_WeightSet _).mp e.property
  have hlt (a : ℕ) (ha : a ∈ T) : a < m := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact i.isLt
  have he : (Finset.univ.filter (fun d : FloydDraws m 0 w => floydWeightWord d = e)).card =
      Fintype.card (FloydFiber m 0 w T) := by
    rw [Fintype.card_subtype]
    congr 1
    apply Finset.filter_congr
    intro d _
    exact floydWeightWord_eq_iff d e
  simp only [finitePushforward, Finset.sum_const, nsmul_eq_mul, finiteUniform,
    mul_one_div, he, Fintype.card_coe, card_WeightSet]
  exact (floyd_uniform_probability hw T hcard hlt).2

def floydMulShift192Mass {m w : ℕ} (hw : w ≤ m) (e : WeightSet m w) : ℝ :=
  finitePushforward (@floydWeightWord m w) (floydDrawMass w (show 0+w ≤ m by omega)) e

theorem floyd_mulShift192_tv_le {m w : ℕ} (hw : w ≤ m) (_hm : m < 2 ^ 32) :
    finiteTV (floydMulShift192Mass hw) (finiteUniform (WeightSet m w)) ≤
      (∑ i : Fin w, ((m - i.val : ℕ) : ℝ) / (4 * mulShift192Range)) ∧
    (∑ i : Fin w, ((m - i.val : ℕ) : ℝ) / (4 * mulShift192Range)) ≤
      (w : ℝ) * m / (4 * mulShift192Range) := by
  classical
  constructor
  · rw [← floyd_uniform_pushforward hw]
    exact (tv_pushforward_le floydWeightWord _ _).trans (by
      simpa only [Nat.zero_add] using floydDrawMass_tv (show 0+w ≤ m by omega))
  · rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ _ : Fin w, (m : ℝ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast Nat.sub_le m i.val)
      _ = _ := by simp [nsmul_eq_mul]

theorem floyd_mulShift192_event_bound {m w : ℕ} (hw : w ≤ m) (hm : m < 2 ^ 32)
    (Fail : WeightSet m w → Prop) [DecidablePred Fail] :
    (∑ e ∈ Finset.univ.filter Fail, floydMulShift192Mass hw e) -
      (∑ e ∈ Finset.univ.filter Fail, finiteUniform (WeightSet m w) e) ≤
        (w : ℝ) * m / (4 * mulShift192Range) := by
  classical
  have ht : (∑ e, floydMulShift192Mass hw e) = ∑ e, finiteUniform (WeightSet m w) e := by
    rw [← floyd_uniform_pushforward hw]
    simp only [floydMulShift192Mass, finitePushforward, Finset.sum_fiberwise]
    have hpos : 0 < Fintype.card (FloydDraws m 0 w) := by
      rw [floyd_draw_count, Nat.sub_zero]
      exact Nat.descFactorial_pos.mpr hw
    have : Nonempty (FloydDraws m 0 w) := Fintype.card_pos_iff.mp hpos
    rw [uniform_mass_total]
    exact floydDrawMass_total _
  have h := floyd_mulShift192_tv_le hw hm
  exact (tv_event_le _ _ ht _).trans (h.1.trans h.2)

end

end Isograph
````

# S10. `hax` Rust-to-Lean Extraction and Verification Suite (`IsographCore`)

Cryspen `hax` mechanically extracts 18 pure Rust functions (plus supporting loop
definitions and constants) from `rust/src/` into `IsographCore/Extraction/`.
To keep the supplement PDF compact while preserving full machine-checked proof
listings, the table below records the extraction manifest and line counts, followed
by the extracted top-level symbol summary and the complete listings of all 10
`IsographCore/Verification/*.lean` proof modules.

| Extracted / Assumption File | Lines |
| :--- | ---: |
| `IsographCore/Extraction.lean` | 5 |
| `IsographCore/Extraction/Types.lean` | 28 |
| `IsographCore/Extraction/TypesExternal.lean` | 3 |
| `IsographCore/Extraction/Funs.lean` | 759 |
| `IsographCore/Extraction/FunsExternal.lean` | 3 |
| `IsographCore/Assumptions/TypesExternal.lean` | 26 |
| `IsographCore/Assumptions/FunsExternal.lean` | 32 |

**Extracted top-level Rust symbols (`IsographCore/Extraction/Funs.lean`):** `codec.rm_masks`, `codec.RM_MASKS`, `codec.fwht32`, `codec.ct_mask_u8`, `codec.gf_mul_ct`, `codec.gf_inv_ct`, `codec.ct_is_zero_u8`, `codec.select_u8`, `codec.ct_lt_bit`, `codec.select_usize`, `codec.rm_decode`, `kem.ct_equal_ct`, `pke.ct_eq_u32_mask`, `pke.ct_eq_u32_mask_u32`, `pke.select_u32`, `pke.mul_shift_192`, `pke.ct_bit_u64`, `wire.binom3`, `wire.binom2`, `wire.lex_rank`, `wire.search_binomial`, `wire.largest_at_most`, `wire.lex_unrank`.

## `IsographCore/Extraction.lean`

````lean
-- Imports the extraction modules. Rewritten by hax on every extraction.
module

public import IsographCore.Extraction.Types
public import IsographCore.Extraction.Funs
````

## `IsographCore/Verification/ProofObligations.lean`

````lean
module

public import IsographCore.Verification.Scalars
public import IsographCore.Verification.Wire
public import IsographCore.Verification.Sampling
public import IsographCore.Verification.SliceEquality
public import IsographCore.Verification.RMInput
public import IsographCore.Verification.RMMasks
````

## `IsographCore/Verification/Scalars.lean`

````lean
module

public import IsographCore.Extraction
public import Formal.FieldCT
import all Formal.FieldCT

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace IsographVerification

def byte (x : U8) : UInt8 := ⟨x.bv⟩
def rustByte (x : UInt8) : U8 := ⟨x.toBitVec⟩

theorem black_box_identity {α : Type} (x : α) :
    core.hint.black_box x = ok x := rfl

private theorem shiftLeftByte (x : U8) : (x <<< 1#i32) = ok ⟨x.bv.shiftLeft 1⟩ := rfl
private theorem shiftRightByteOne (x : U8) : (x >>> 1#i32) = ok ⟨x.bv.ushiftRight 1⟩ := rfl
private theorem shiftRightByteFive (x : U8) : (x >>> 5#i32) = ok ⟨x.bv.ushiftRight 5⟩ := rfl
private theorem shiftRightWord (x : U32) : (x >>> 31#i32) = ok ⟨x.bv.ushiftRight 31⟩ := rfl
private theorem shiftRightDoubleWord (x : U64) : (x >>> 63#i32) = ok ⟨x.bv.ushiftRight 63⟩ := rfl

theorem ct_mask_u8_equiv (x : U8) :
    isograph.codec.ct_mask_u8 x = ok (rustByte (Isograph.ctMaskU8 (byte x))) := by
  simp only [isograph.codec.ct_mask_u8, lift, Aeneas.Std.bind_ok, bind_tc_ok, core.num.U8.wrapping_sub,
    rust_primitives.arithmetic.wrapping_sub_u8, black_box_identity]
  rfl

theorem ct_is_zero_u8_equiv (x : U8) :
    isograph.codec.ct_is_zero_u8 x = ok (rustByte (Isograph.ctIsZeroU8 (byte x))) := by
  simp only [isograph.codec.ct_is_zero_u8, core.U32.Insts.CoreConvertFromU8.from,
    core.num.U32.wrapping_neg, rust_primitives.arithmetic.wrapping_sub_u32,
    lift, Aeneas.Std.bind_ok, bind_tc_ok, shiftRightWord]
  rfl

theorem select_u8_equiv (m a b : U8) :
    isograph.codec.select_u8 m a b = ok (rustByte (Isograph.selectU8 (byte m) (byte a) (byte b))) := by
  simp only [isograph.codec.select_u8, black_box_identity, lift, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

theorem select_u32_equiv (m a b : U32) :
    isograph.pke.select_u32 m a b = ok ⟨(a.bv &&& m.bv) ||| (b.bv &&& ~~~m.bv)⟩ := by
  simp only [isograph.pke.select_u32, lift, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

theorem select_usize_equiv (bit : U8) (yes no : Usize) :
    let mask : BitVec System.Platform.numBits := 0 - (bit.bv &&& 1).setWidth _
    isograph.codec.select_usize bit yes no =
      ok ⟨(yes.bv &&& mask) ||| (no.bv &&& ~~~mask)⟩ := by
  simp only [isograph.codec.select_usize, lift, Aeneas.Std.bind_ok, bind_tc_ok, core.Usize.Insts.CoreConvertFromU8.from,
    core.num.Usize.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_usize, black_box_identity]
  rfl

set_option maxRecDepth 4096 in
theorem gf_mul_ct_equiv (x y : U8) :
    isograph.codec.gf_mul_ct x y = ok (rustByte (Isograph.gfMulCt (byte x) (byte y))) := by
  simp only [isograph.codec.gf_mul_ct, ct_mask_u8_equiv, lift,
    Aeneas.Std.bind_ok, bind_tc_ok, shiftLeftByte, shiftRightByteOne, shiftRightByteFive]
  rfl

theorem gf_mul_ct_range (x y : U8) (hx : byte x < 64) :
    ∃ r : U8, isograph.codec.gf_mul_ct x y = ok r ∧ byte r < 64 := by
  exact ⟨_, gf_mul_ct_equiv x y, Isograph.gfMulCt_lt _ _ hx⟩

theorem gf_inv_ct_equiv (x : U8) :
    isograph.codec.gf_inv_ct x = ok (rustByte (Isograph.gfInvCt (byte x))) := by
  simp only [isograph.codec.gf_inv_ct, gf_mul_ct_equiv, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

theorem gf_inv_ct_zero : isograph.codec.gf_inv_ct 0#u8 = ok 0#u8 := by
  rw [gf_inv_ct_equiv]
  rfl

theorem gf_inv_ct_range (x : U8) (hx : byte x < 64) :
    ∃ r : U8, isograph.codec.gf_inv_ct x = ok r ∧ byte r < 64 := by
  refine ⟨_, gf_inv_ct_equiv x, ?_⟩
  change Isograph.gfInvCt (byte x) < 64
  unfold Isograph.gfInvCt
  repeat' first | apply Isograph.gfMulCt_lt | exact hx

theorem gf_inv_ct_inverse (x : U8) (hx : byte x < 64) :
    (do let y ← isograph.codec.gf_inv_ct x; isograph.codec.gf_mul_ct x y) =
      ok (if x = 0#u8 then 0#u8 else 1#u8) := by
  simp only [gf_inv_ct_equiv, Aeneas.Std.bind_ok, bind_tc_ok, gf_mul_ct_equiv]
  change ok (rustByte (Isograph.gfMulCt (byte x) (Isograph.gfInvCt (byte x)))) = _
  rw [Isograph.gfInvCt_spec _ hx]
  by_cases h : x = 0#u8
  · subst x; rfl
  · have hb : byte x ≠ 0 := fun hz => h (UScalar.eq_equiv_bv_eq _ _ |>.mpr (congrArg UInt8.toBitVec hz))
    simp [hb, h]
    rfl

/-- Values outside the field-byte representation still execute, but preserve high bits in some cases. -/
theorem gf_inv_ct_sixty_five : isograph.codec.gf_inv_ct 65#u8 = ok 65#u8 := by
  rw [gf_inv_ct_equiv]
  rfl

theorem ct_eq_u32_mask_u32_bits (left right : U32) :
    let d := left.bv ^^^ right.bv
    let mask : BitVec 32 := (d ||| (0 - d)).ushiftRight 31 - 1
    isograph.pke.ct_eq_u32_mask_u32 left right = ok ⟨mask⟩ := by
  simp only [isograph.pke.ct_eq_u32_mask_u32, core.num.U32.wrapping_neg,
    core.num.U32.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u32,
    black_box_identity, lift, Aeneas.Std.bind_ok, bind_tc_ok, shiftRightWord]
  rfl

theorem ct_eq_u32_mask_bits (left right : U32) :
    let d : BitVec 64 := (left.bv ^^^ right.bv).setWidth 64
    let mask : BitVec 64 := (d ||| (0 - d)).ushiftRight 63 - 1
    isograph.pke.ct_eq_u32_mask left right = ok ⟨mask⟩ := by
  simp only [isograph.pke.ct_eq_u32_mask, core.U64.Insts.CoreConvertFromU32.from,
    core.num.U64.wrapping_neg, core.num.U64.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u64,
    black_box_identity, lift, Aeneas.Std.bind_ok, bind_tc_ok, shiftRightDoubleWord]
  rfl


private theorem nonzero_shift {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x ||| (0-x)).ushiftRight (w-1) = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst x; simp
  rw [ite_eq_right hx]
  have hpos : 0 < x.toNat := by
    by_contra! h
    exact hx (BitVec.eq_of_toNat_eq (by simpa using Nat.eq_zero_of_le_zero h))
  have hlt := x.isLt
  have hp : 2 ^ w = 2 ^ (w - 1) * 2 := by
    conv_lhs => rw [show w = w-1+1 by omega, pow_succ]
  have hneg : ((0 : BitVec w) - x).toNat = 2 ^ w - x.toNat := by
    rw [BitVec.toNat_sub]
    change (2 ^ w - x.toNat + 0) % 2 ^ w = _
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (x ||| (0-x)).msb = true := by
    rw [BitVec.msb_or, BitVec.msb_eq_decide, BitVec.msb_eq_decide, hneg]
    by_cases h : 2 ^ (w-1) ≤ x.toNat
    · simp [h]
    · have hn : 2 ^ (w-1) ≤ 2 ^ w - x.toNat := by omega
      simp [hn]
  have hhi := (x ||| (0-x)).isLt
  have hlow := BitVec.msb_eq_decide (x ||| (0-x))
  rw [hmsb] at hlow
  have hlo : 2 ^ (w-1) ≤ (x ||| (0-x)).toNat := of_decide_eq_true hlow.symm
  apply BitVec.eq_of_toNat_eq
  have hpow : 0 < 2 ^ (w-1) := by positivity
  have hdiv := (Nat.div_lt_iff_lt_mul hpow).mpr (show (x ||| (0-x)).toNat < 2 * 2^(w-1) by
    rw [Nat.mul_comm, ← hp]; exact hhi)
  have hdivlo : 1 ≤ (x ||| (0-x)).toNat / 2^(w-1) := (Nat.le_div_iff_mul_le hpow).mpr (by simpa only [Nat.one_mul] using hlo)
  change ((x ||| (0-x)) >>> (w-1)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (1 : BitVec w).toNat = 1 by
    change 1 % (2 ^ w) = 1
    exact Nat.mod_eq_of_lt (by omega)]
  omega

theorem ct_eq_u32_mask_u32_equiv (left right : U32) :
    isograph.pke.ct_eq_u32_mask_u32 left right =
      ok (if left = right then 4294967295#u32 else 0#u32) := by
  rw [ct_eq_u32_mask_u32_bits]
  let d : BitVec 32 := left.bv ^^^ right.bv
  let word (v : BitVec 32) : U32 := ⟨v - (1 : BitVec 32)⟩
  change ok (word ((d ||| (0-d)).ushiftRight 31)) = _
  rw [nonzero_shift (w := 32) (by decide)]
  by_cases h : left = right
  · subst right
    simp only [d, BitVec.xor_self, ite_eq_left rfl]
    rfl
  · have hd : d ≠ 0 := by
      intro hd
      exact h (U32.bv_eq_imp_eq _ _ (BitVec.xor_eq_zero_iff.mp hd))
    rw [ite_eq_right hd, ite_eq_right h]
    rfl

theorem ct_eq_u32_mask_equiv (left right : U32) :
    isograph.pke.ct_eq_u32_mask left right =
      ok (if left = right then 18446744073709551615#u64 else 0#u64) := by
  rw [ct_eq_u32_mask_bits]
  let d : BitVec 64 := (left.bv ^^^ right.bv).setWidth 64
  let word (v : BitVec 64) : U64 := ⟨v - (1 : BitVec 64)⟩
  change ok (word ((d ||| (0-d)).ushiftRight 63)) = _
  rw [nonzero_shift (w := 64) (by decide)]
  by_cases h : left = right
  · subst right
    simp only [d, BitVec.xor_self, BitVec.setWidth_zero, ite_eq_left rfl]
    rfl
  · have hd : d ≠ 0 := by
      intro hd0
      have hx := congrArg BitVec.toNat hd0
      unfold d at hx
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ((left.bv ^^^ right.bv).isLt.trans (by decide))] at hx
      have hz : left.bv ^^^ right.bv = 0 := BitVec.eq_of_toNat_eq hx
      exact h (UScalar.eq_equiv_bv_eq _ _ |>.mpr (BitVec.xor_eq_zero_iff.mp hz))
    rw [ite_eq_right hd, ite_eq_right h]
    rfl

theorem ct_lt_bit_bits (left right : Usize) :
    isograph.codec.ct_lt_bit left right =
      ok ⟨((left.bv - right.bv).ushiftRight (UScalarTy.Usize.numBits - 1)).setWidth 8⟩ := by
  let width := System.Platform.numBits
  have hwidth : core.num.Usize.BITS = (⟨BitVec.ofNat 32 width⟩ : U32) := by
    apply UScalar.eq_of_val_eq
    change (UScalar.ofNatCore width _ : U32).val = width % 2^32
    rw [UScalar.ofNatCore_val_eq]
    exact (Nat.mod_eq_of_lt (by
      rcases System.Platform.numBits_eq with h | h <;> simp [width, h])).symm
  have hsub : (core.num.Usize.BITS - 1#u32) =
      ok (⟨BitVec.ofNat 32 (width - 1)⟩ : U32) := by
    change UScalar.sub core.num.Usize.BITS 1#u32 = _
    rw [hwidth]
    rcases System.Platform.numBits_eq with h | h
    · change width = 32 at h
      rw [h]; rfl
    · change width = 64 at h
      rw [h]; rfl
  have hshift (x : Usize) : (x >>> (⟨BitVec.ofNat 32 (width - 1)⟩ : U32)) =
      ok (⟨x.bv.ushiftRight (width - 1)⟩ : Usize) := by
    change UScalar.shiftRight_UScalar _ _ = _
    unfold UScalar.shiftRight_UScalar
    have hval : (⟨BitVec.ofNat 32 (width - 1)⟩ : U32).val = width - 1 := by
      change (width - 1) % 2^32 = _
      rcases System.Platform.numBits_eq with h | h
      · change width = 32 at h
        rw [h]
      · change width = 64 at h
        rw [h]
    rw [hval, UScalar.shiftRight]
    have hpos : width - 1 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [width, h]
    rw [ite_eq_left hpos]
  simp only [isograph.codec.ct_lt_bit, hsub, hshift, core.num.Usize.wrapping_sub,
    rust_primitives.arithmetic.wrapping_sub_usize, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

/-- The sign of the wrapping difference compares two values in the lower half of the word. -/
theorem ct_lt_bit_bounded (left right : Usize)
    (hl : left.val < 2 ^ (UScalarTy.Usize.numBits - 1))
    (hr : right.val < 2 ^ (UScalarTy.Usize.numBits - 1)) :
    isograph.codec.ct_lt_bit left right = ok (if left.val < right.val then 1#u8 else 0#u8) := by
  rw [ct_lt_bit_bits]
  let w := System.Platform.numBits
  let half := 2 ^ (w - 1)
  have hp : 2 ^ w = 2 * half := by
    have hw : 0 < w := by
      rcases System.Platform.numBits_eq with h | h <;> simp [w, UScalarTy.numBits, h]
    conv_lhs => rw [show w = w - 1 + 1 by omega, pow_succ, Nat.mul_comm]
  change left.val < half at hl
  change right.val < half at hr
  have hhalf : 0 < half := Nat.two_pow_pos _
  have hd : (left.bv - right.bv).toNat = (2 * half + left.val - right.val) % (2 * half) := by
    rw [BitVec.toNat_sub]
    change (2 ^ w - right.val + left.val) % (2 ^ w) = _
    rw [hp]
    have he : 2 * half - right.val + left.val = 2 * half + left.val - right.val := by omega
    exact congrArg (· % (2 * half)) he
  have hv : ((left.bv - right.bv).ushiftRight (w - 1)).toNat =
      (left.bv - right.bv).toNat / half := by
    change ((left.bv - right.bv) >>> (w - 1)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : left.val < right.val
  · have hm : (left.bv - right.bv).toNat = 2 * half + left.val - right.val := by
      rw [hd, Nat.mod_eq_of_lt (by omega)]
    have hd' : (left.bv - right.bv).toNat / half = 1 := by
      apply Nat.eq_of_le_of_lt_succ
      · exact (Nat.le_div_iff_mul_le hhalf).mpr (by omega)
      · exact (Nat.div_lt_iff_lt_mul hhalf).mpr (by omega)
    rw [ite_eq_left h]
    congr 1
    apply UScalar.eq_of_val_eq
    change (((left.bv - right.bv).ushiftRight (w - 1)).setWidth 8).toNat = 1
    rw [BitVec.toNat_setWidth, hv, hd']
  · have hm : (left.bv - right.bv).toNat = left.val - right.val := by
      have he : 2 * half + left.val - right.val = (left.val - right.val) + 1 * (2 * half) := by omega
      rw [hd, he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd' : (left.bv - right.bv).toNat / half = 0 := Nat.div_eq_of_lt (by omega)
    rw [ite_eq_right h]
    congr 1
    apply UScalar.eq_of_val_eq
    change (((left.bv - right.bv).ushiftRight (w - 1)).setWidth 8).toNat = 0
    rw [BitVec.toNat_setWidth, hv, hd']

theorem ct_lt_bit_berlekamp (step nsym eraseCount : Nat) (left right : Usize)
    (hleft : left.val = step) (hright : right.val = nsym - eraseCount)
    (hl : left.val < 2 ^ (UScalarTy.Usize.numBits - 1))
    (hr : right.val < 2 ^ (UScalarTy.Usize.numBits - 1)) :
    isograph.codec.ct_lt_bit left right =
      ok (if step + eraseCount < nsym then 1#u8 else 0#u8) := by
  rw [ct_lt_bit_bounded left right hl hr, hleft, hright]
  simp only [Isograph.berlekamp_guard_equiv]

end IsographVerification

````

## `IsographCore/Verification/Sampling.lean`

````lean
module

public import IsographCore.Extraction
public import Formal.FixedWeight
import all Formal.FixedWeight
import all Aeneas.Std.Scalar.OverflowingOps.Add
import Mathlib.Tactic

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

def leanU64 (x : U64) : UInt64 := ⟨x.bv⟩
def leanU32 (x : U32) : UInt32 := ⟨x.bv⟩

private theorem u64_to_u128 (x : U64) :
    (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact x.bv.isLt.trans (by decide)

private theorem u32_to_u128 (x : U32) :
    (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact x.bv.isLt.trans (by decide)

@[step] private theorem shr128_64 (x : U128) :
    (x >>> 64#i32) ⦃ y => y.val = x.val / (2^64) ⦄ := by
  change WP.spec (ok (⟨x.bv.ushiftRight 64⟩ : U128)) _
  simp only [WP.spec_ok, UScalar.val]
  change (x.bv >>> (64 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem limb_product_bound (u : U64) (b : U32) :
    u.val * b.val ≤ U128.max := by
  have h := Nat.mul_le_mul u.bv.isLt.le b.bv.isLt.le
  exact h.trans (by rw [U128.max_eq]; decide)

theorem mul_shift_192_equiv (u0 u1 u2 : U64) (b : U32) :
    isograph.pke.mul_shift_192 u0 u1 u2 b ⦃ out =>
      out.val = Isograph.joined192 (leanU64 u0) (leanU64 u1) (leanU64 u2) * b.val / 2^192 ⦄ := by
  have h₀ := limb_product_bound u0 b
  have h₁ := limb_product_bound u1 b
  have h₂ := limb_product_bound u2 b
  have ha := Isograph.mulShift192_no_overflow (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)
  change u1.val * b.val + Isograph.carry u0.val b.val 0 < 2^128 ∧
    u2.val * b.val + Isograph.carry u1.val b.val (Isograph.carry u0.val b.val 0) < 2^128 at ha
  unfold isograph.pke.mul_shift_192
  simp only [core.U128.Insts.CoreConvertFromU32.from, core.U128.Insts.CoreConvertFromU64.from,
    Aeneas.Std.bind_ok]
  step as ⟨m0, hm0⟩
  step with shr128_64 as ⟨c0,hc0⟩
  step as ⟨m1, hm1⟩
  step as ⟨s1,hs1⟩
  step with shr128_64 as ⟨c1,hc1⟩
  step as ⟨m2, hm2⟩
  step as ⟨s2,hs2⟩
  step with shr128_64 as ⟨out,hout⟩
  simp only [WP.spec_ok, UScalar.cast_val_eq]
  have hchain := Isograph.mulShift192_eq (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)
  change (Isograph.mulShift192 (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)).toNat =
    Isograph.joined192 (leanU64 u0) (leanU64 u1) (leanU64 u2) * b.val / 2^192 at hchain
  rw [← hchain]
  simp only [Isograph.mulShift192, UInt32.toNat_ofNat, Isograph.carry, Nat.add_zero]
  simp_all only [u64_to_u128, u32_to_u128]
  all_goals rfl

theorem mul_shift_192_lt (u0 u1 u2 : U64) (b : U32) (hb : 0 < b.val) :
    isograph.pke.mul_shift_192 u0 u1 u2 b ⦃ out => out.val < b.val ⦄ := by
  apply WP.spec_mono (mul_shift_192_equiv u0 u1 u2 b)
  intro y hy
  rw [hy]
  change Isograph.joined192 (leanU64 u0) (leanU64 u1) (leanU64 u2) * (leanU32 b).toNat / 2^192 <
    (leanU32 b).toNat
  rw [← Isograph.mulShift192_eq (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)]
  exact UInt32.lt_iff_toNat_lt.mp
    (Isograph.mulShift192_lt (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)
      (UInt32.lt_iff_toNat_lt.mpr hb))


private def barrelRound (bit : U32) (k : Nat) (v : U64) : U64 :=
  let flag : BitVec 64 := ((bit.bv.ushiftRight k) &&& 1).setWidth 64
  let mask : BitVec 64 := 0 - flag
  ⟨(v.bv.shiftLeft (2^k) &&& mask) ||| (v.bv &&& ~~~mask)⟩

private theorem one_usize_to_u32 :
    core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 1#usize =
      ok (.Ok 1#u32) := by
  unfold core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  have hlo : ¬1#usize < UScalar.cast .Usize core.num.U32.MIN := by
    change ¬ (1 : Nat) < _
    rw [UScalar.cast_val_eq]
    change ¬ (1 : Nat) < 0 % _
    simp
  have hhi : ¬1#usize > UScalar.cast .Usize core.num.U32.MAX := by
    change ¬ (1 : Nat) > _
    rw [UScalar.cast_val_eq]
    change ¬ (1 : Nat) > 4294967295 % (2 ^ System.Platform.numBits)
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [lift, Aeneas.Std.bind_ok, ite_eq_right hhi, ite_eq_right hlo]
  have hcast : UScalar.cast .U32 1#usize = 1#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simp
  rw [hcast]

private theorem next_u32_in_range (lo hi : U32) (h : lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.U32.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
      ok (core.option.Option.Some lo, ⟨(UScalar.overflowing_add lo 1#u32).1, hi⟩) := by
  have hc : compare lo.val hi.val = .lt := Nat.compare_eq_lt.mpr h
  have ho := UScalar.overflowing_add_eq lo 1#u32
  rw [ite_eq_right (show ¬lo.val + (1#u32 : U32).val > UScalar.max .U32 by
    have hb := hi.hBounds
    scalar_tac)] at ho
  simp only [core.IteratorRange.next, core.U32.Insts.CoreIterRangeStep,
    core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, hc, Aeneas.Std.bind_ok,
    core.U32.Insts.CoreCloneClone, core.U32.Insts.CoreCloneClone.clone,
    core.U32.Insts.CoreIterRangeStep.forward_checked, one_usize_to_u32,
    core.num.U32.checked_add, core.num.U32.overflowing_add, rust_primitives.arithmetic.overflowing_add_u32,
    ho.2, Bool.false_eq_true, ite_false, ite_true, Aeneas.Std.uncurry]
  all_goals rfl

private theorem next_u32_at_end (lo hi : U32) (h : ¬lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.U32.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
      ok (core.option.Option.None, ⟨lo, hi⟩) := by
  simp only [core.IteratorRange.next, core.U32.Insts.CoreIterRangeStep,
    core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, Aeneas.Std.bind_ok,
    Nat.compare_eq_ite_lt, ite_eq_right h]
  by_cases hb : hi.val < lo.val <;> simp [hb] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem barrel_body (k : Nat) (hk : k < 6) (bit : U32) (v : U64) :
    isograph.pke.ct_bit_u64_loop.body bit ⟨⟨BitVec.ofNat 32 k⟩, 6#u32⟩ v =
      ok (cont (⟨⟨BitVec.ofNat 32 (k+1)⟩, 6#u32⟩, barrelRound bit k v)) := by
  let pos : U32 := ⟨BitVec.ofNat 32 k⟩
  have hpos : pos.val = k := Nat.mod_eq_of_lt (by omega)
  have hn := next_u32_in_range pos 6#u32 (by change pos.val < 6; omega)
  let shift : U32 := ⟨BitVec.ofNat 32 (2^k)⟩
  have hpow : (2 : Nat)^k ≤ 32 := Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)
  have hshift : shift.val = 2^k := Nat.mod_eq_of_lt (by omega)
  have hs : (1#u32 <<< pos) = ok shift := by
    change UScalar.shiftLeft (1#u32 : U32) pos.val = _
    rw [hpos, UScalar.shiftLeft, ite_eq_left (show k < UScalarTy.U32.numBits by change k < 32; omega)]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    change ((1 : BitVec 32) <<< k).toNat = shift.val
    rw [BitVec.toNat_shiftLeft, hshift]
    change ((1 : Nat) <<< k) % 2^32 = 2^k
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hr : (bit >>> pos) = ok (⟨bit.bv.ushiftRight k⟩ : U32) := by
    change UScalar.shiftRight bit pos.val = _
    rw [hpos, UScalar.shiftRight, ite_eq_left (show k < UScalarTy.U32.numBits by change k < 32; omega)]
  have hl : (v <<< shift) = ok (⟨v.bv.shiftLeft (2^k)⟩ : U64) := by
    change UScalar.shiftLeft v shift.val = _
    rw [hshift, UScalar.shiftLeft, ite_eq_left (show 2^k < UScalarTy.U64.numBits by change 2^k < 64; omega)]
  have hi : (UScalar.overflowing_add pos 1#u32).1 = (⟨BitVec.ofNat 32 (k+1)⟩ : U32) := by
    have ho := UScalar.overflowing_add_eq pos 1#u32
    rw [ite_eq_right (show ¬pos.val + (1#u32 : U32).val > UScalar.max .U32 by scalar_tac)] at ho
    apply UScalar.eq_of_val_eq
    change (UScalar.overflowing_add pos 1#u32).1.val = (k+1) % 2^32
    rw [ho.1, hpos, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold isograph.pke.ct_bit_u64_loop.body
  rw [hn, Aeneas.Std.bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  simp only [hs, hr, hl, hi, core.U64.Insts.CoreConvertFromU32.from, core.num.U64.wrapping_sub,
    rust_primitives.arithmetic.wrapping_sub_u64, core.hint.black_box, lift, Aeneas.Std.bind_ok]
  rfl

private theorem barrel_done (bit : U32) (v : U64) :
    isograph.pke.ct_bit_u64_loop.body bit ⟨⟨BitVec.ofNat 32 (5+1)⟩, 6#u32⟩ v = ok (done v) := by
  have hn := next_u32_at_end (⟨BitVec.ofNat 32 (5+1)⟩ : U32) 6#u32 (by decide)
  simp only [isograph.pke.ct_bit_u64_loop.body, hn, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]

theorem ct_bit_u64_equiv (bit : U32) :
    isograph.pke.ct_bit_u64 bit = ok ⟨(Isograph.ctBitU64 (leanU32 bit)).toBitVec⟩ := by
  unfold isograph.pke.ct_bit_u64 isograph.pke.ct_bit_u64_loop
  change loop (fun x => isograph.pke.ct_bit_u64_loop.body bit x.1 x.2)
    (⟨⟨BitVec.ofNat 32 0⟩, 6#u32⟩, 1#u64) = _
  rw [loop.eq_1]; dsimp only; rw [barrel_body 0 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 1 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 2 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 3 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 4 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 5 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_done, Aeneas.Std.bind_ok]
  rfl

theorem ct_bit_u64_spec (bit : U32) :
    isograph.pke.ct_bit_u64 bit =
      ok ⟨((1 : UInt64) <<< (leanU32 bit &&& 63).toUInt64).toBitVec⟩ := by
  rw [ct_bit_u64_equiv, Isograph.ctBitU64_spec]

end IsographVerification

````

## `IsographCore/Verification/Wire.lean`

````lean
module

public import IsographCore.Extraction
public import Formal.WireCodec
import all Formal.WireCodec
import Mathlib.Tactic

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP

namespace IsographVerification

private theorem binom2_product_bound (x : ℕ) (hx : x ≤ 2000000) :
    x * (x-1) ≤ U64.max := by
  have h := Nat.mul_le_mul hx (show x-1 ≤ 2000000 by omega)
  exact h.trans (by rw [U64.max_eq]; decide)

private theorem binom3_product_bound (x : ℕ) (hx : x ≤ 2000000) :
    x * (x-1) * (x-2) ≤ U64.max := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul hx (show x-1 ≤ 2000000 by omega))
    (show x-2 ≤ 2000000 by omega)
  exact h.trans (by rw [U64.max_eq]; decide)

@[step] theorem binom2_equiv (x : U64) (hx : x.val ≤ 2000000) :
    isograph.wire.binom2 x ⦃ y => y.val = x.val.choose 2 ⦄ := by
  unfold isograph.wire.binom2
  split
  · simp only [WP.spec_ok]
    rw [Nat.choose_eq_zero_of_lt (show x.val < 2 by scalar_tac)]
    rfl
  · have h := binom2_product_bound x.val hx
    rw [← Isograph.binom2_eq_choose]
    step*

@[step] theorem binom3_equiv (x : U64) (hx : x.val ≤ 2000000) :
    isograph.wire.binom3 x ⦃ y => y.val = x.val.choose 3 ⦄ := by
  unfold isograph.wire.binom3
  split
  · simp only [WP.spec_ok]
    rw [Nat.choose_eq_zero_of_lt (show x.val < 3 by scalar_tac)]
    rfl
  · have h₁ := binom2_product_bound x.val hx
    have h₂ := binom3_product_bound x.val hx
    rw [← Isograph.binom3_eq_choose]
    step*

def chooseSearch (cubic : Bool) (x : ℕ) : ℕ := if cubic then x.choose 3 else x.choose 2

@[step] theorem search_binomial_equiv (x : U64) (cubic : Bool) (hx : x.val ≤ 2000000) :
    isograph.wire.search_binomial x cubic ⦃ y => y.val = chooseSearch cubic x.val ⦄ := by
  cases cubic
  · exact binom2_equiv x hx
  · exact binom3_equiv x hx

@[step] private theorem div_ceil_two (x : U64) (hx : x.val ≤ 2000000) :
    core.num.U64.div_ceil x 2#u64 ⦃ y => y.val = (x.val + 1) / 2 ⦄ := by
  unfold core.num.U64.div_ceil
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  split
  · step as ⟨z, hz⟩
    scalar_tac
  · rw [WP.spec_ok]
    scalar_tac

private theorem largest_loop_equiv (lo hi target : U64) (cubic : Bool)
    (hl : lo.val ≤ hi.val) (hh : hi.val ≤ 2000000) :
    isograph.wire.largest_at_most_loop lo hi target cubic ⦃ y =>
      y.val = Isograph.largestAtMost (chooseSearch cubic) target.val lo.val hi.val ⦄ := by
  let search := fun a b => Isograph.largestAtMost (chooseSearch cubic) target.val a b
  let invariant := fun s : U64 × U64 =>
    s.1.val ≤ s.2.val ∧ s.2.val ≤ 2000000 ∧ search s.1.val s.2.val = search lo.val hi.val
  unfold isograph.wire.largest_at_most_loop
  apply loop.spec_decr_nat (fun (s : U64 × U64) => s.2.val - s.1.val) invariant _ _ _
  · rintro ⟨a,b⟩ ⟨hab, hb, he⟩
    dsimp [invariant] at hab hb he
    dsimp only
    unfold isograph.wire.largest_at_most_loop.body
    split
    · rename_i hlt
      have hlt' : a.val < b.val := by scalar_tac
      step as ⟨diff, hdiff⟩
      step with div_ceil_two as ⟨half, hhalf⟩
      step as ⟨mid, hmid⟩
      have hm : mid.val = a.val + (b.val-a.val+1)/2 := by scalar_tac
      have hmidlo : a.val < mid.val := by omega
      have hmidhi : mid.val ≤ b.val := by omega
      step with search_binomial_equiv as ⟨z,hz⟩
      split
      · rename_i hf
        have hf' : chooseSearch cubic mid.val ≤ target.val := by scalar_tac
        simp only [WP.spec_ok, invariant]
        refine ⟨⟨hmidhi, hb, ?_⟩, by omega⟩
        rw [← he]
        change search mid.val b.val = search a.val b.val
        conv_rhs => unfold search; rw [Isograph.largestAtMost, ite_eq_left hlt', ← hm, ite_eq_left hf']
      · rename_i hf
        have hf' : ¬chooseSearch cubic mid.val ≤ target.val := by scalar_tac
        step as ⟨hi', hhi'⟩
        have hhi'' : hi'.val = mid.val - 1 := by scalar_tac
        simp only [WP.spec_ok, invariant]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rw [← he]
        change search a.val hi'.val = search a.val b.val
        conv_rhs => unfold search; rw [Isograph.largestAtMost, ite_eq_left hlt', ← hm, ite_eq_right hf']
        rw [hhi'']
    · rename_i hlt
      have hlt' : ¬a.val < b.val := by scalar_tac
      simp only [WP.spec_ok]
      change a.val = search lo.val hi.val
      rw [← he]
      change a.val = Isograph.largestAtMost _ _ _ _
      rw [Isograph.largestAtMost, ite_eq_right hlt']
  · exact ⟨hl, hh, rfl⟩

@[step] private theorem largest_at_most_equiv (lo hi target : U64) (cubic : Bool)
    (hl : lo.val ≤ hi.val) (hh : hi.val ≤ 2000000)
    (hf : chooseSearch cubic lo.val ≤ target.val) :
    isograph.wire.largest_at_most lo hi target cubic ⦃ y =>
      y.val = Isograph.largestAtMost (chooseSearch cubic) target.val lo.val hi.val ⦄ := by
  unfold isograph.wire.largest_at_most
  step
  step with search_binomial_equiv
  step
  exact largest_loop_equiv lo hi target cubic hl hh


theorem largest_at_most_spec (lo hi target : U64) (cubic : Bool)
    (hl : lo.val ≤ hi.val) (hh : hi.val ≤ 2000000)
    (hf : chooseSearch cubic lo.val ≤ target.val) :
    isograph.wire.largest_at_most lo hi target cubic ⦃ y =>
      lo.val ≤ y.val ∧ y.val ≤ hi.val ∧ chooseSearch cubic y.val ≤ target.val ∧
      ∀ j, y.val < j → j ≤ hi.val → target.val < chooseSearch cubic j ⦄ := by
  apply spec_mono (largest_at_most_equiv lo hi target cubic hl hh hf)
  intro y hy
  rw [hy]
  apply Isograph.largestAtMost_spec _ _ _ _ _ hl hf
  cases cubic <;> exact Nat.choose_mono _

private theorem cast_columns (n : Usize) (hn : n.val ≤ 2000000) :
    (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]

private theorem choose3_u64 (n : ℕ) (hn : n ≤ 2000000) : n.choose 3 ≤ U64.max := by
  rw [← Isograph.binom3_eq_choose]
  exact (Nat.div_le_self _ _).trans (binom3_product_bound n hn)

def tripleArray {n : ℕ} (t : Isograph.StrictTriple n) : Array U32 3#usize :=
  Array.make 3#usize [⟨BitVec.ofNat 32 t.val.1.val⟩, ⟨BitVec.ofNat 32 t.val.2.1.val⟩,
    ⟨BitVec.ofNat 32 t.val.2.2.val⟩]

@[step] theorem lex_rank_equiv (n : Usize) (t : Isograph.StrictTriple n.val)
    (hn : n.val ≤ 2000000) :
    isograph.wire.lex_rank n (tripleArray t) ⦃ r =>
      r.val = Isograph.lexRank n.val t ∧ r.val < n.val.choose 3 ⦄ := by
  let a := t.val.1.val
  let b := t.val.2.1.val
  let c := t.val.2.2.val
  have hab : a < b := t.property.1
  have hbc : b < c := t.property.2
  have hcn : c < n.val := t.val.2.2.isLt
  have ha : a < 2^32 := by omega
  have hb : b < 2^32 := by omega
  have hc : c < 2^32 := by omega
  have hfit := choose3_u64 n.val hn
  have hdual := Isograph.dual_lt_universe t
  change (n.val-1-a).choose 3 + (n.val-1-b).choose 2 + (n.val-1-c) < n.val.choose 3 at hdual
  have hn' : n ≤ isograph.wire.MAX_COLUMNS := by
    unfold isograph.wire.MAX_COLUMNS
    scalar_tac
  have hi0 : Array.index_usize (tripleArray t) 0#usize = ok (⟨BitVec.ofNat 32 a⟩ : U32) := rfl
  have hi1 : Array.index_usize (tripleArray t) 1#usize = ok (⟨BitVec.ofNat 32 b⟩ : U32) := rfl
  have hi2 : Array.index_usize (tripleArray t) 2#usize = ok (⟨BitVec.ofNat 32 c⟩ : U32) := rfl
  unfold isograph.wire.lex_rank
  simp only [massert, hn', ite_eq_left, Aeneas.Std.bind_ok, bind_tc_ok, lift, hi0, hi1, hi2,
    core.U64.Insts.CoreConvertFromU32.from]
  have h0 : (UScalar.cast .U64 (⟨BitVec.ofNat 32 a⟩ : U32)).val = a := by
    rw [UScalar.cast_val_eq]
    change (a % 2^32) % 2^64 = a
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]
  have h1 : (UScalar.cast .U64 (⟨BitVec.ofNat 32 b⟩ : U32)).val = b := by
    rw [UScalar.cast_val_eq]
    change (b % 2^32) % 2^64 = b
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
  have h2 : (UScalar.cast .U64 (⟨BitVec.ofNat 32 c⟩ : U32)).val = c := by
    rw [UScalar.cast_val_eq]
    change (c % 2^32) % 2^64 = c
    rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  have hn0 := cast_columns n hn
  have hab' : UScalar.cast .U64 (⟨BitVec.ofNat 32 a⟩ : U32) <
      UScalar.cast .U64 (⟨BitVec.ofNat 32 b⟩ : U32) := by
    change (UScalar.cast .U64 (⟨BitVec.ofNat 32 a⟩ : U32)).val <
      (UScalar.cast .U64 (⟨BitVec.ofNat 32 b⟩ : U32)).val
    rwa [h0, h1]
  have hbc' : UScalar.cast .U64 (⟨BitVec.ofNat 32 b⟩ : U32) <
      UScalar.cast .U64 (⟨BitVec.ofNat 32 c⟩ : U32) := by
    change (UScalar.cast .U64 (⟨BitVec.ofNat 32 b⟩ : U32)).val <
      (UScalar.cast .U64 (⟨BitVec.ofNat 32 c⟩ : U32)).val
    rwa [h1, h2]
  have hcn' : UScalar.cast .U64 (⟨BitVec.ofNat 32 c⟩ : U32) < UScalar.cast .U64 n := by
    change (UScalar.cast .U64 (⟨BitVec.ofNat 32 c⟩ : U32)).val < (UScalar.cast .U64 n).val
    rwa [h2, hn0]
  simp only [ite_eq_left hab', ite_eq_left hbc', ite_eq_left hcn', Aeneas.Std.bind_ok]
  have hr := Isograph.lexRank_lt t
  change n.val.choose 3 - 1 - ((n.val-1-a).choose 3 + (n.val-1-b).choose 2 + (n.val-1-c)) <
    n.val.choose 3 at hr
  change _ ⦃ (r : U64) => r.val = n.val.choose 3 - 1 -
    ((n.val-1-a).choose 3 + (n.val-1-b).choose 2 + (n.val-1-c)) ∧
    r.val < n.val.choose 3 ⦄
  step* <;> scalar_tac

private theorem returns_iff {α : Type} (m : RustM α) (v : α) :
    (m ⦃ y => y = v ⦄) ↔ m = ok v := by
  refine RustM.cases m ?_ ?_ ?_
  · intro y
    simp
  · intro e k
    simp
  · simp

theorem lex_unrank_equiv (n : Usize) (r : U64) (hn : n.val ≤ 2000000)
    (hr : r.val < n.val.choose 3) :
    isograph.wire.lex_unrank n r =
      ok (tripleArray (Isograph.lexUnrank n.val ⟨r.val, hr⟩)) := by
  apply (returns_iff _ _).mp
  let N := n.val
  let d := N.choose 3 - 1 - r.val
  let a := Isograph.largestAtMost (·.choose 3) d 2 (N-1)
  let rem := d - a.choose 3
  let b := Isograph.largestAtMost (·.choose 2) rem 1 (a-1)
  let c := rem - b.choose 2
  change r.val < N.choose 3 at hr
  have hn3 : 3 ≤ N := by
    by_contra! h
    have hz := Nat.choose_eq_zero_of_lt h
    omega
  have hd : d < N.choose 3 := by dsimp [d]; omega
  have ⟨ha2,haN,ha,hmax⟩ := Isograph.largestAtMost_spec (·.choose 3) (Nat.choose_mono 3)
    d 2 (N-1) (by omega) (by simp)
  change 2 ≤ a at ha2
  change a ≤ N-1 at haN
  change a.choose 3 ≤ d at ha
  have ha' : d < (a+1).choose 3 := by
    by_cases h : a+1 ≤ N-1
    · exact hmax _ (by change a < a+1; omega) h
    · rwa [show a+1 = N by omega]
  have hrem : rem < a.choose 2 := by rw [Isograph.choose3_succ] at ha'; dsimp [rem]; omega
  have ⟨hb1,hba,hb,hbmax⟩ := Isograph.largestAtMost_spec (·.choose 2) (Nat.choose_mono 2)
    rem 1 (a-1) (by omega) (by simp)
  change 1 ≤ b at hb1
  change b ≤ a-1 at hba
  change b.choose 2 ≤ rem at hb
  have hb' : rem < (b+1).choose 2 := by
    by_cases h : b+1 ≤ a-1
    · exact hbmax _ (by change b < b+1; omega) h
    · rwa [show b+1 = a by omega]
  have hcb : c < b := by rw [Isograph.choose2_succ] at hb'; dsimp [c]; omega
  have hn0 := cast_columns n hn
  have hfit := choose3_u64 N hn
  have hcols : n ≤ isograph.wire.MAX_COLUMNS := by
    unfold isograph.wire.MAX_COLUMNS
    scalar_tac
  unfold isograph.wire.lex_unrank
  rw [show massert (n ≤ isograph.wire.MAX_COLUMNS) = ok () by simp [massert, hcols]]
  simp only [lift, Aeneas.Std.bind_ok, bind_tc_ok]
  step with binom3_equiv as ⟨total, hu⟩
  have hrt : r < total := by scalar_tac
  rw [show massert (r < total) = ok () by simp [massert, hrt], Aeneas.Std.bind_ok]
  step as ⟨j, hj⟩ <;> try scalar_tac
  step as ⟨dual, hdual⟩ <;> try scalar_tac
  step as ⟨top, htop⟩ <;> try scalar_tac
  have htop' : top.val = N - 1 := by scalar_tac
  have hdual' : dual.val = d := by dsimp [d, N]; scalar_tac
  apply WP.spec_bind (largest_at_most_equiv 2#u64 top dual true
    (by change 2 ≤ top.val; omega) (by omega) (by simp [chooseSearch]))
  intro a' ha'val
  have ha'val' : a'.val = a := by
    change a'.val = Isograph.largestAtMost (·.choose 3) dual.val 2 top.val at ha'val
    simpa only [a, htop', hdual'] using ha'val
  step as ⟨c0, hc0⟩ <;> try scalar_tac
  step with binom3_equiv as ⟨a3, ha3⟩
  step as ⟨rem', hrem'⟩ <;> try scalar_tac
  step as ⟨aPred, haPred⟩ <;> try scalar_tac
  have haPred' : aPred.val = a - 1 := by scalar_tac
  have hrem'' : rem'.val = rem := by dsimp [rem]; scalar_tac
  apply WP.spec_bind (largest_at_most_equiv 1#u64 aPred rem' false
    (by change 1 ≤ aPred.val; omega) (by omega) (by simp [chooseSearch]))
  intro b' hb'val
  have hb'val' : b'.val = b := by
    change b'.val = Isograph.largestAtMost (·.choose 2) rem'.val 1 aPred.val at hb'val
    simpa only [b, haPred', hrem''] using hb'val
  step as ⟨c1, hc1⟩ <;> try scalar_tac
  step with binom2_equiv as ⟨b2, hb2⟩
  step as ⟨c', hc'⟩ <;> try scalar_tac
  have hcval : c'.val = c := by dsimp [c]; scalar_tac
  step as ⟨c2, hc2⟩ <;> try scalar_tac
  have castCoordinate (x : U64) (p : Nat) (hp : x.val = p) :
      UScalar.cast .U32 x = (⟨BitVec.ofNat 32 p⟩ : U32) := by
    apply UScalar.eq_of_val_eq
    change x.val % 2^32 = p % 2^32
    rw [hp]
  rw [castCoordinate c0 (N-1-a) (by scalar_tac), castCoordinate c1 (N-1-b) (by scalar_tac),
    castCoordinate c2 (N-1-c) (by scalar_tac)]
  rfl

theorem lex_rank_unrank (n : Usize) (r : U64) (hn : n.val ≤ 2000000)
    (hr : r.val < n.val.choose 3) :
    (do let row ← isograph.wire.lex_unrank n r; isograph.wire.lex_rank n row) = ok r := by
  rw [lex_unrank_equiv n r hn hr, Aeneas.Std.bind_ok]
  apply (returns_iff _ _).mp
  apply WP.spec_mono (lex_rank_equiv n _ hn)
  intro x hx
  apply UScalar.eq_of_val_eq
  rw [hx.1, Isograph.lexRank_lexUnrank]

theorem lex_unrank_rank (n : Usize) (t : Isograph.StrictTriple n.val)
    (hn : n.val ≤ 2000000) :
    (do let r ← isograph.wire.lex_rank n (tripleArray t); isograph.wire.lex_unrank n r) =
      ok (tripleArray t) := by
  apply (returns_iff _ _).mp
  apply WP.spec_bind (lex_rank_equiv n t hn)
  intro r hr
  rw [lex_unrank_equiv n r hn hr.2, WP.spec_ok]
  apply congrArg tripleArray
  have he : (⟨r.val, hr.2⟩ : Fin (n.val.choose 3)) = (Isograph.lexRankEquiv n.val) t :=
    Fin.ext hr.1
  rw [he]
  exact (Isograph.lexRankEquiv n.val).left_inv t

end IsographVerification
````

## `IsographCore/Verification/SliceEquality.lean`

````lean
module

public import IsographCore.Extraction
import all IsographCore.Verification.Scalars
import Mathlib.Tactic

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow

namespace IsographVerification

set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq

private def xorOr (acc : U8) (a b : U8) : U8 := acc ||| (a ^^^ b)

private def equalFold (xs ys : List U8) (acc : U8) : U8 :=
  match xs, ys with
  | x :: xs, y :: ys => equalFold xs ys (xorOr acc x y)
  | _, _ => acc

private theorem xorOr_zero (a x y : U8) :
    xorOr a x y = 0#u8 ↔ a = 0#u8 ∧ x = y := by
  simp only [xorOr, UScalar.eq_equiv_bv_eq]
  change (a.bv ||| (x.bv ^^^ y.bv)) = 0#8 ↔ a.bv = 0#8 ∧ x.bv = y.bv
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

private theorem equalFold_zero (xs ys : List U8) (acc : U8) :
    equalFold xs ys acc = 0#u8 ↔ acc = 0#u8 ∧ (xs.zip ys).all (fun (x,y) => x == y) = true := by
  induction xs generalizing ys acc with
  | nil => simp [equalFold]
  | cons x xs ih =>
    cases ys with
    | nil => simp [equalFold]
    | cons y ys =>
      simp only [equalFold, ih, xorOr_zero, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        beq_iff_eq, and_assoc]

private theorem zip_all_eq (xs ys : List U8) (h : xs.length = ys.length) :
    (xs.zip ys).all (fun (x,y) => x == y) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [ih ys h]

private theorem slice_next_empty (s : Slice U8) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s =
      ok (core.option.Option.None, s) := by
  have hz : Slice.len s = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len_val, Slice.length, hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, hz]

private theorem slice_next_cons (s : Slice U8) (x : U8) (xs : List U8) (hs : s.val = x :: xs)
    (hb : xs.length ≤ Usize.max) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s =
      ok (core.option.Option.Some x, Slice.from xs hb) := by
  have hz : Slice.len s ≠ 0#usize := by
    intro h
    have h' := congrArg UScalar.val h
    simp [Slice.len_val, Slice.length, hs] at h'
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hz, hs]

private theorem equal_loop_eq (xs ys : List U8) (left right : Slice U8) (acc : U8)
    (hl : left.val = xs) (hr : right.val = ys) :
    isograph.kem.ct_equal_ct_loop ⟨left, right⟩ acc = ok (equalFold xs ys acc) := by
  induction xs generalizing ys left right acc with
  | nil =>
    unfold isograph.kem.ct_equal_ct_loop
    rw [loop.eq_1]
    simp only [isograph.kem.ct_equal_ct_loop.body, equalFold,
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      slice_next_empty left hl, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
    all_goals rfl
  | cons x xs ih =>
    have hleft : xs.length ≤ Usize.max := by
      have h := left.property
      rw [hl, List.length_cons] at h
      omega
    have hn := slice_next_cons left x xs hl hleft
    cases ys with
    | nil =>
      unfold isograph.kem.ct_equal_ct_loop
      rw [loop.eq_1]
      simp only [isograph.kem.ct_equal_ct_loop.body, equalFold,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        hn, slice_next_empty right hr, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      all_goals rfl
    | cons y ys =>
      have hright : ys.length ≤ Usize.max := by
        have h := right.property
        rw [hr, List.length_cons] at h
        omega
      have hn' := slice_next_cons right y ys hr hright
      have hxor : core.Shared1U8.Insts.CoreOpsBitBitXorShared0U8U8.bitxor x y = ok (x ^^^ y) := rfl
      have hbody : isograph.kem.ct_equal_ct_loop.body ⟨left, right⟩ acc =
          ok (cont (⟨Slice.from xs hleft, Slice.from ys hright⟩, xorOr acc x y)) := by
        simp only [isograph.kem.ct_equal_ct_loop.body, xorOr,
          core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
          hn, hn', Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hxor, lift]
      unfold isograph.kem.ct_equal_ct_loop
      rw [loop.eq_1]
      dsimp only
      rw [hbody, Aeneas.Std.bind_ok]
      exact ih ys _ _ _ (Slice.from_val _ _) (Slice.from_val _ _)

private theorem initial_acc (left right : Slice U8) :
    core.U8.Insts.CoreConvertFromBool.from (Slice.len left != Slice.len right) =
      ok (if left.val.length = right.val.length then 0#u8 else 1#u8) := by
  have he : Slice.len left = Slice.len right ↔ left.val.length = right.val.length := by
    constructor
    · intro h
      simpa only [Slice.len_val] using congrArg UScalar.val h
    · intro h
      apply UScalar.eq_of_val_eq
      simpa only [Slice.len_val] using h
  by_cases h : left.val.length = right.val.length
  · have hb : (Slice.len left != Slice.len right) = false := by
      rw [he.mpr h]
      simp
    rw [hb, ite_eq_left h]
    rfl
  · have hn : Slice.len left ≠ Slice.len right := fun heq => h (he.mp heq)
    have hb : (Slice.len left != Slice.len right) = true := bne_iff_ne.mpr hn
    rw [hb, ite_eq_right h]
    rfl

private theorem folded_equality (xs ys : List U8) :
    equalFold xs ys (if xs.length = ys.length then 0#u8 else 1#u8) = 0#u8 ↔ xs = ys := by
  rw [equalFold_zero]
  by_cases h : xs.length = ys.length
  · simp [h, zip_all_eq xs ys h]
  · have hn : xs ≠ ys := fun he => h (congrArg List.length he)
    simp [h, hn]

theorem ct_equal_ct_equiv (left right : Slice U8) :
    isograph.kem.ct_equal_ct left right = ok (if left = right then 255#u8 else 0#u8) := by
  have hlen (s : Slice U8) : core.slice.Slice.len s = ok (Slice.len s) := rfl
  have hi (s : Slice U8) : core.slice.Slice.iter s = ok s := by
    exact Aeneas.Std.bind_ok s ok
  have hz :
      core.iter.traits.iterator.Iterator.zip.default
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8)
        (core.iter.traits.collect.IntoIterator.Blanket
          (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8)) left right =
          ok ⟨left,right⟩ := by
    simp only [core.iter.traits.iterator.Iterator.zip.default,
      core.iter.traits.collect.IntoIterator.Blanket, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      core.iter.adapters.zip.Zip.new, Aeneas.Std.bind_ok, bind_tc_ok]
  unfold isograph.kem.ct_equal_ct
  simp only [hlen, Aeneas.Std.bind_ok, bind_tc_ok, initial_acc, hi, hz,
    equal_loop_eq left.val right.val _ _ _ rfl rfl, core.U32.Insts.CoreConvertFromU8.from,
    core.num.U32.wrapping_neg, rust_primitives.arithmetic.wrapping_sub_u32, shiftRightWord,
    core.num.U8.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u8, lift, black_box_identity]
  let folded := equalFold left.val right.val (if left.val.length = right.val.length then 0#u8 else 1#u8)
  let w := folded.bv.setWidth 32
  let finish (v : BitVec 32) : U8 :=
    let narrowed : BitVec 8 := v.setWidth 8 - 1
    ⟨narrowed⟩
  change ok (finish ((w ||| (0-w)).ushiftRight 31)) = _
  have he : w = 0 ↔ left = right := by
    have hb : w = 0 ↔ folded = 0#u8 := by
      constructor
      · intro hz
        have hv := congrArg BitVec.toNat hz
        unfold w at hv
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (folded.bv.isLt.trans (by decide))] at hv
        exact U8.bv_eq_imp_eq _ _ (BitVec.eq_of_toNat_eq hv)
      · intro h
        simp [w, h]
    rw [hb]
    exact (folded_equality _ _).trans (Slice.eq_iff left right).symm
  rw [nonzero_shift (w := 32) (by decide)]
  by_cases h : left = right
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun hz => h (he.mp hz)), ite_eq_right h]; rfl

end IsographVerification
````

## `IsographCore/Verification/RMInput.lean`

````lean
module

public import IsographCore.Extraction
import all IsographCore.Verification.SliceEquality

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq

private abbrev RMInputState :=
  core.iter.adapters.enumerate.Enumerate (Slice U8) × Array I32 32#usize × U32

private def rmInputFits (state : RMInputState) : Prop :=
  state.1.count.val + state.1.iter.val.length ≤ 32

abbrev RMScoreArray := Array I32 32#usize

def rmScore (scores : RMScoreArray) (i : Nat) : Int := scores.val[i]!.val

def rmByteScore (x : U8) : Int :=
  if x &&& 1#u8 = 0#u8 then 1 else -1

theorem rmScore_set (scores : RMScoreArray) (k : Usize) (x : I32) (i : Nat) (hi : i < 32) :
    rmScore (scores.set k x) i = if i = k.val then x.val else rmScore scores i := by
  unfold rmScore
  have hs : i < scores.val.length := by simpa [Array.property] using hi
  have ht : i < (scores.set k x).val.length := by simpa [Array.property] using hi
  rw [getElem!_pos (scores.set k x).val i ht, getElem!_pos scores.val i hs]
  simp only [Array.set_val_eq, List.getElem_set]
  by_cases hk : i = k.val
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- The input pass accepts up to 32 bytes, masking each input down to its low bit. -/
theorem rm_decode_input_pass (input : Slice U8) (scores : Array I32 32#usize)
    (received : U32) (count : Usize) (h : count.val + input.val.length ≤ 32) :
    isograph.codec.rm_decode_loop0 ⟨input, count⟩ scores received ⦃ _ => True ⦄ := by
  unfold isograph.codec.rm_decode_loop0
  apply loop.spec_decr_nat (fun s : RMInputState => s.1.iter.val.length) rmInputFits _ _ _
  · rintro ⟨⟨input, count⟩, scores, received⟩ hfits
    change count.val + input.val.length ≤ 32 at hfits
    dsimp only
    unfold isograph.codec.rm_decode_loop0.body
    cases he : input.val with
    | nil =>
      simp [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        Aeneas.Std.uncurry, slice_next_empty input he]
    | cons x xs =>
      have htail : xs.length ≤ Usize.max := by
        have hb := input.property
        rw [he, List.length_cons] at hb
        omega
      have hn := slice_next_cons input x xs he htail
      rw [he, List.length_cons] at hfits
      simp only [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        hn, Aeneas.Std.uncurry, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      step as ⟨next, hnext⟩
      have hcount : count.val < 32 := by omega
      have hbit : x &&& 1#u8 = 0#u8 ∨ x &&& 1#u8 = 1#u8 := by
        have hb : ∀ b : BitVec 8, b &&& 1 = 0 ∨ b &&& 1 = 1 := by decide +kernel
        exact (hb x.bv).imp (U8.bv_eq_imp_eq _ _) (U8.bv_eq_imp_eq _ _)
      rcases hbit with hb | hb <;>
        simp only [lift, hb, Aeneas.Std.bind_ok, core.I32.Insts.CoreConvertFromU8.from,
          core.U32.Insts.CoreConvertFromU8.from]
      all_goals
        step* <;> simp_all [rmInputFits, Slice.from_val] <;> scalar_tac
  · exact h

/-- The input pass writes the bipolar value of each byte's low bit into the score array. -/
theorem rm_decode_input_scores (input : Slice U8) (scores : RMScoreArray)
    (received : U32) (hlen : input.val.length = 32) :
    isograph.codec.rm_decode_loop0 ⟨input, 0#usize⟩ scores received ⦃ result =>
      ∀ i : Fin 32, rmScore result.1 i.val = rmByteScore input.val[i.val]! ⦄ := by
  let original := input.val
  let inv (s : RMInputState) :=
    s.1.count.val + s.1.iter.val.length = 32 ∧
      s.1.iter.val = original.drop s.1.count.val ∧
      ∀ i : Nat, i < s.1.count.val →
        rmScore s.2.1 i = rmByteScore original[i]!
  unfold isograph.codec.rm_decode_loop0
  apply loop.spec_decr_nat (fun s : RMInputState => s.1.iter.val.length) inv _ _ _
  · rintro ⟨⟨input', count⟩, scores', received'⟩ ⟨hsize, hdrop, hvalues⟩
    dsimp only at hsize hdrop hvalues ⊢
    unfold isograph.codec.rm_decode_loop0.body
    cases he : input'.val with
    | nil =>
      have hc : count.val = 32 := by simpa [he] using hsize
      simp only [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        Aeneas.Std.uncurry, slice_next_empty input' he, Aeneas.Std.bind_ok, WP.spec_ok]
      intro i
      exact hvalues i.val (hc.symm ▸ i.isLt)
    | cons x xs =>
      have htail : xs.length ≤ Usize.max := by
        have hb := input'.property
        rw [he, List.length_cons] at hb
        omega
      have hn := slice_next_cons input' x xs he htail
      rw [he, List.length_cons] at hsize
      have hcount : count.val < 32 := by omega
      have hx : original[count.val]! = x := by
        have hh := congrArg (fun l : List U8 => l[0]!) hdrop
        simpa [he, List.getElem!_drop] using hh.symm
      have hxs : xs = original.drop (count.val+1) := by
        have ht := congrArg List.tail hdrop
        simpa [he, List.drop_drop, Nat.add_comm] using ht
      simp only [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        hn, Aeneas.Std.uncurry, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      step as ⟨next, hnext⟩
      have hstep : next.val = count.val + 1 := by scalar_tac
      have hbit : x &&& 1#u8 = 0#u8 ∨ x &&& 1#u8 = 1#u8 := by
        have hb : ∀ b : BitVec 8, b &&& 1 = 0 ∨ b &&& 1 = 1 := by decide +kernel
        exact (hb x.bv).imp (U8.bv_eq_imp_eq _ _) (U8.bv_eq_imp_eq _ _)
      rcases hbit with hb | hb <;>
        simp only [lift, hb, Aeneas.Std.bind_ok, core.I32.Insts.CoreConvertFromU8.from,
          core.U32.Insts.CoreConvertFromU8.from]
      all_goals
        step*
        simp only [inv, Slice.from_val, he, List.length_cons, hstep]
        refine ⟨⟨by omega, hxs, ?_⟩, by omega⟩
        intro i hi
        rw [a_post, rmScore_set _ _ _ _ (by omega)]
        by_cases h : i = count.val
        · subst i
          rw [ite_eq_left rfl, hx]
          simp [rmByteScore, hb]
          rw [i2_post, i1_post]
          decide
        · rw [ite_eq_right h]
          exact hvalues i (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · simpa using hlen
    · rfl
    · intro i hi
      change i < 0 at hi
      omega

end IsographVerification
````

## `IsographCore/Verification/RMMasks.lean`

````lean
module

public import IsographCore.Extraction
import IsographCore.Verification.ArrayRepeat
import all IsographCore.Verification.Sampling

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

@[step] private theorem count_ones_safe (x : U32) :
    core.num.U32.count_ones x ⦃ _ => True ⦄ := by
  let inv (s : core.ops.range.Range U32 × U32) :=
    s.1.«end» = 32#u32 ∧ s.2.val ≤ s.1.start.val
  unfold core.num.U32.count_ones core.num.U32.count_ones_loop
  apply loop.spec_decr_nat (fun s => 32 - s.1.start.val) inv _ _ _
  · rintro ⟨⟨lo, hi⟩, n⟩ ⟨he, hn⟩
    dsimp at he hn
    subst hi
    dsimp only
    unfold core.num.U32.count_ones_loop.body
    by_cases h : lo.val < 32
    · have hnext := next_u32_in_range lo 32#u32 h
      have ho := UScalar.overflowing_add_eq lo 1#u32
      rw [ite_eq_right (show ¬lo.val + (1#u32 : U32).val > UScalar.max .U32 by scalar_tac)] at ho
      simp only [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      step as ⟨q, hq⟩
      simp only [lift, Aeneas.Std.bind_ok]
      split
      · step as ⟨n', hn'⟩
        simp only [inv, ho.1, true_and]
        scalar_tac
      · simp only [WP.spec_ok, inv, ho.1, true_and]
        scalar_tac
    · have hnext := next_u32_at_end lo 32#u32 h
      simp only [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, WP.spec_ok]
  · exact ⟨rfl, Nat.le_refl _⟩

@[step] private theorem rm_mask_loop_safe (symbol mask point : U32) :
    isograph.codec.rm_masks_loop0_loop0 symbol mask point ⦃ _ => True ⦄ := by
  unfold isograph.codec.rm_masks_loop0_loop0
  apply loop.spec_decr_nat (fun s : U32 × U32 => 32 - s.2.val) (fun _ => True) _ _ _
  · rintro ⟨m,p⟩ _
    dsimp only
    unfold isograph.codec.rm_masks_loop0_loop0.body
    split
    · simp only [lift, Aeneas.Std.bind_ok]
      apply WP.spec_bind (count_ones_safe _)
      intro _ _
      step*
    · simp
  · trivial

@[step] theorem rm_masks_loop_safe (masks : Array U32 64#usize) (symbol : U32) :
    isograph.codec.rm_masks_loop0 masks symbol ⦃ _ => True ⦄ := by
  unfold isograph.codec.rm_masks_loop0
  apply loop.spec_decr_nat
    (fun s : Array U32 64#usize × U32 => 64 - s.2.val) (fun _ => True) _ _ _
  · rintro ⟨m,s⟩ _
    dsimp only
    unfold isograph.codec.rm_masks_loop0.body
    split
    · apply WP.spec_bind (rm_mask_loop_safe _ _ _)
      intro mask _
      simp only [lift, Aeneas.Std.bind_ok]
      step*
    · simp
  · trivial

/-- Construction of the complete lookup table returns without panicking. -/
@[step] theorem rm_masks_safe : isograph.codec.RM_MASKS ⦃ _ => True ⦄ := by
  rw [isograph.codec.RM_MASKS, isograph.codec.rm_masks,
    array_repeat_equiv core.U32.Insts.CoreCloneClone 0#u32 rfl, Aeneas.Std.bind_ok]
  exact rm_masks_loop_safe _ _

end IsographVerification
````

## `IsographCore/Verification/RMRange.lean`

````lean
module

public import IsographCore.Extraction

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace IsographVerification

theorem usize_range_increment (lo hi : Usize) (h : lo.val < hi.val) :
    (UScalar.overflowing_add lo 1#usize).1.val = lo.val + 1 ∧
      (UScalar.overflowing_add lo 1#usize).2 = false := by
  have hh := hi.hBounds
  have hb : ¬lo.val + (1#usize : Usize).val > UScalar.max .Usize := by scalar_tac
  have hc := UScalar.overflowing_add_eq lo 1#usize
  rw [ite_eq_right hb] at hc
  simpa using hc

theorem usize_range_next (lo hi : Usize) (h : lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
    ok (core.option.Option.Some lo, ⟨(UScalar.overflowing_add lo 1#usize).1, hi⟩) := by
  have hc : compare lo.val hi.val = .lt := Nat.compare_eq_lt.mpr h
  simp only [core.IteratorRange.next, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hc, Aeneas.Std.bind_ok,
    core.Usize.Insts.CoreCloneClone.clone, core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from, core.convert.From.Blanket.from,
    core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, (usize_range_increment lo hi h).2,
    Bool.false_eq_true, ite_false, ite_true, Aeneas.Std.uncurry]

theorem usize_range_done (lo hi : Usize) (h : ¬lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
    ok (core.option.Option.None, ⟨lo, hi⟩) := by
  simp only [core.IteratorRange.next, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Aeneas.Std.bind_ok,
    Nat.compare_eq_ite_lt, ite_eq_right h]
  by_cases hb : hi.val < lo.val <;> simp [hb]

end IsographVerification
````

## `IsographCore/Verification/RMWalsh.lean`

````lean
module

public import IsographCore.Verification.RMInput
public import IsographCore.Verification.RMRange
public import Formal.RMCodec
import Mathlib.Tactic

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

private def rmWidth (round : Fin 5) : Nat := 2 ^ round.val
private def rmLow (round : Fin 5) (j : Nat) : Nat :=
  (j / rmWidth round) * (2 * rmWidth round) + j % rmWidth round
private def rmHigh (round : Fin 5) (j : Nat) : Nat := rmLow round j + rmWidth round
private def rmPair (round : Fin 5) (i : Nat) : Nat :=
  i / (2 * rmWidth round) * rmWidth round + i % rmWidth round

private theorem pair_indices (round : Fin 5) {j : Nat} (hj : j < 16) :
    rmLow round j < rmHigh round j ∧ rmHigh round j < 32 := by
  fin_cases round <;> simp [rmLow, rmHigh, rmWidth] <;> omega

private theorem pair_separate (round : Fin 5) {i j : Nat} (h : i ≠ j) :
    rmLow round i ≠ rmLow round j ∧ rmLow round i ≠ rmHigh round j ∧
    rmHigh round i ≠ rmLow round j ∧ rmHigh round i ≠ rmHigh round j := by
  fin_cases round <;> simp [rmLow, rmHigh, rmWidth] <;> omega

private theorem pair_at (round : Fin 5) (block offset : Nat) (h : offset < rmWidth round) :
    rmLow round (block * rmWidth round + offset) = block * (2 * rmWidth round) + offset := by
  fin_cases round <;> simp [rmLow, rmWidth] at * <;> omega

private theorem pair_fin (round : Fin 5) (i : Fin 32) :
    let j := rmPair round i.val
    j < 16 ∧
    (if i.val &&& rmWidth round = 0 then rmLow round j else rmHigh round j) = i.val ∧
    rmLow round j = i.val &&& (31 ^^^ rmWidth round) ∧ rmHigh round j = i.val ||| rmWidth round := by
  revert round i
  decide +kernel

private def stagePrefix (round : Fin 5) (a : RMScoreArray) (done : Nat)
    (v : RMScoreArray) : Prop :=
  ∀ j : Nat, j < 16 →
    let l := rmLow round j
    let r := rmHigh round j
    rmScore v l = (if j < done then rmScore a l + rmScore a r else rmScore a l) ∧
    rmScore v r = (if j < done then rmScore a l - rmScore a r else rmScore a r)

private theorem stage_init (round : Fin 5) (a : RMScoreArray) : stagePrefix round a 0 a := by
  simp [stagePrefix]

def rmScoreBounded (a : RMScoreArray) (b : Int) : Prop :=
  ∀ i : Nat, i < 32 → -b ≤ rmScore a i ∧ rmScore a i ≤ b

private theorem score_index (scores : RMScoreArray) (i : Usize) (v : I32)
    (h : ∃ p : i.val < scores.val.length, v = scores.val[i.val]'p) :
    v.val = rmScore scores i.val := by
  obtain ⟨p, rfl⟩ := h
  simp [rmScore, getElem!_pos _ _ p]

private theorem stage_update (round : Fin 5) (a v : RMScoreArray)
    (k : Nat) (hk : k < 16) (s : stagePrefix round a k v)
    (l r : Usize) (hl : l.val = rmLow round k) (hr : r.val = rmHigh round k)
    (add sub : I32)
    (hadd : add.val = rmScore a l.val + rmScore a r.val)
    (hsub : sub.val = rmScore a l.val - rmScore a r.val) :
    stagePrefix round a (k + 1) ((v.set l add).set r sub) := by
  intro j hj
  dsimp only
  have ⟨hjlr, hjr⟩ := pair_indices round hj
  have hjl := hjlr.trans hjr
  have hvl := rmScore_set (v.set l add) r sub (rmLow round j) hjl
  have hvr := rmScore_set (v.set l add) r sub (rmHigh round j) hjr
  rw [hvl, hvr, rmScore_set v l add _ hjl, rmScore_set v l add _ hjr, hl, hr]
  by_cases he : j = k
  · subst j
    simp [ne_of_lt hjlr, show k < k+1 by omega, hadd, hsub, hl, hr]
  · have ⟨h₀,h₁,h₂,h₃⟩ := pair_separate round he
    have he' : j < k + 1 ↔ j < k := by omega
    simpa only [ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, he'] using s j hj

private theorem walsh_offsets (round : Fin 5) (a v : RMScoreArray) (bound : Int)
    (hbound : rmScoreBounded a bound) (hb : 0 ≤ bound) (hmax : bound ≤ 16)
    (width base start : Usize) (block : Nat)
    (hw : width.val = rmWidth round) (hbase : base.val = block * (2 * rmWidth round))
    (hblock : (block+1) * rmWidth round ≤ 16)
    (hs : start.val ≤ width.val) (hv : stagePrefix round a (block * rmWidth round + start.val) v) :
    isograph.codec.fwht32_loop0_loop0_loop0 ⟨start,width⟩ v width base ⦃ out =>
      stagePrefix round a ((block+1) * rmWidth round) out ⦄ := by
  let inv (s : core.ops.range.Range Usize × RMScoreArray) :=
    s.1.«end» = width ∧ s.1.start.val ≤ width.val ∧
      stagePrefix round a (block * rmWidth round + s.1.start.val) s.2
  unfold isograph.codec.fwht32_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun s => width.val - s.1.start.val) inv _ _ _
  · rintro ⟨⟨offset,last⟩, values⟩ ⟨hend, hle, hvalues⟩
    dsimp only at hend hle hvalues ⊢
    subst last
    unfold isograph.codec.fwht32_loop0_loop0_loop0.body
    by_cases ho : offset.val < width.val
    · have hn := usize_range_next offset width ho
      have hinc := (usize_range_increment offset width ho).1
      simp only [hn, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      let k := block * rmWidth round + offset.val
      have hk : k < 16 := by
        dsimp [k]
        rw [Nat.add_mul, Nat.one_mul] at hblock
        omega
      have ⟨hlr, hr⟩ := pair_indices round hk
      have hl := hlr.trans hr
      have hp : rmLow round k = base.val + offset.val := by
        rw [hbase, pair_at round _ _ (hw ▸ ho)]
      have hpr : rmHigh round k = base.val + width.val + offset.val := by
        simp only [rmHigh, hp, hw]
        omega
      obtain ⟨hevL,hevR⟩ := hvalues k hk
      simp only [lt_irrefl, ite_false] at hevL hevR
      step as ⟨li, hli⟩
      have hli' : li.val = rmLow round k := by scalar_tac
      step as ⟨left, hleft⟩
      have hleft' : left.val = rmScore a (rmLow round k) := by
        rw [score_index values li left hleft, hli', hevL]
      step as ⟨b, hbo⟩
      step as ⟨ri, hri⟩
      have hri' : ri.val = rmHigh round k := by scalar_tac
      step as ⟨right, hright⟩
      have hright' : right.val = rmScore a (rmHigh round k) := by
        rw [score_index values ri right hright, hri', hevR]
      have hbl := hbound _ hl
      have hbr := hbound _ hr
      step as ⟨add, hadd⟩
      step as ⟨v', hv'⟩
      step as ⟨sub, hsub⟩
      step as ⟨ri', hri''⟩
      have heq : ri' = ri := UScalar.eq_of_val_eq (by scalar_tac)
      subst ri'
      step as ⟨out, hout⟩
      simp only [inv, hinc, true_and]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [show block * rmWidth round + (offset.val + 1) = k + 1 by simp [k, Nat.add_assoc]]
      rw [hout, hv']
      exact stage_update round a values k hk hvalues li ri hli' hri' add sub
        (by scalar_tac) (by scalar_tac)
    · have hn := usize_range_done offset width ho
      simp only [hn, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, WP.spec_ok]
      rw [show (block + 1) * rmWidth round = block * rmWidth round + offset.val by
        rw [Nat.add_mul, Nat.one_mul]; omega]
      exact hvalues
  · exact ⟨rfl, hs, hv⟩

end IsographVerification
````

## `IsographCore/Verification/ArrayRepeat.lean`

````lean
module

public import IsographCore.Extraction

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace IsographVerification

set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq

set_option allowUnsafeReducibility true in
attribute [local reducible] core.array.repeat.closure

private theorem repeat_clone_list {α : Type} (clone : core.clone.Clone α) (x : α)
    (hx : clone.clone x = ok x) (k : Nat) :
    ((List.replicate k x).mapM clone.clone : RustM (List α)) = ok (List.replicate k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, hx, ih, pure_tc_eq, bind_tc_ok]

private theorem repeat_worker {α : Type} (clone : core.clone.Clone α) (N : Usize) (x : α)
    (k rest : Nat) (input : Slice α) (hi : input.val = List.replicate (k + rest) x)
    (hrest : rest ≤ Usize.max) :
    rust_primitives.slice.array_from_fn_go
      (core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT N clone) input k =
        ok (List.replicate k x, Slice.from (List.replicate rest x) (by simpa using hrest)) := by
  induction k generalizing rest input with
  | zero =>
    simp only [rust_primitives.slice.array_from_fn_go, List.replicate_zero]
    have he : input = Slice.from (List.replicate rest x) (by simpa using hrest) := by
      apply Slice.ext
      simpa using hi
    rw [he]
  | succ k ih =>
    have hb : rest + 1 ≤ Usize.max := by
      have hp := input.property
      rw [hi, List.length_replicate] at hp
      omega
    have hi' : input.val = List.replicate (k + (rest+1)) x := by
      rwa [show k + (rest+1) = k+1+rest by omega]
    have hworker := ih (rest+1) input hi' hb
    rw [rust_primitives.slice.array_from_fn_go, hworker, Aeneas.Std.bind_ok]
    simp [core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
      rust_primitives.sequence.seq_remove, List.replicate_succ, Aeneas.Std.uncurry]
    rw [← List.replicate_one, ← List.replicate_add, List.replicate_succ]

/-- Array repetition is total when the element clone returns the original value. -/
theorem array_repeat_equiv {α : Type} (clone : core.clone.Clone α) (x : α)
    (hx : clone.clone x = ok x) (N : Usize) :
    core.array.repeat N clone x = ok (Array.repeat N x) := by
  have hN : N.val ≤ Usize.max := by scalar_tac
  have hcreate : rust_primitives.sequence.seq_create clone x N =
      ok (Slice.from (List.replicate N.val x) (by simpa using hN)) := by
    unfold rust_primitives.sequence.seq_create
    split
    · rename_i hz
      simp only [hz, List.replicate_zero]
      apply congrArg ok
      apply Slice.ext
      simp
    · rename_i hn
      rw [repeat_clone_list clone x hx]
      simp only [RustM.match.ok]
      have hsize : N.val - 1 + 1 = N.val := by omega
      have he : List.replicate (N.val-1) x ++ [x] = List.replicate N.val x := by
        rw [← List.replicate_one, ← List.replicate_add, hsize]
      simp [he, hN]
  unfold core.array.repeat rust_primitives.slice.array_from_fn
  rw [hcreate, Aeneas.Std.bind_ok]
  rw [repeat_worker clone N x N.val 0 _ (by simp) (by omega), Aeneas.Std.bind_ok]
  simp [Array.repeat]

end IsographVerification
````

# S11. Programmatic Axiom Audits (`Formal` & `IsographCore`)

Both audit scripts and their verbatim offline outputs verify zero `sorry`, zero `native_decide`, and dependencies restricted strictly to `[propext, Classical.choice, Quot.sound]` across all 627 `Formal` theorems/lemmas (8 modules) and all 443 `IsographCore` verification theorems (600 declarations across 15 modules).

## `CheckAxioms.lean`

````lean
module

import Formal
import all Formal.GraphKernel
import all Formal.Projection
import all Formal.ScalingWall
import all Formal.WireCodec
import all Formal.FieldCT
import all Formal.RMCodec
import all Formal.RSDecoder
import all Formal.FixedWeight
import Lean.Elab.Print

open Lean Elab Command

/- Print the axiom report for the eight modules, including their private lemmas.
    Reject unexpected assumptions and axiom declarations. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := #[`Formal.GraphKernel, `Formal.Projection, `Formal.ScalingWall,
    `Formal.WireCodec, `Formal.FieldCT, `Formal.RMCodec, `Formal.RSDecoder, `Formal.FixedWeight]
  let modules := moduleNames.filterMap env.getModuleIdx?
  unless modules.size == moduleNames.size do
    throwError "The axiom audit requires all eight formalization modules"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut theorems := #[]
  let mut declarations := #[]
  for (name, info) in env.constants do
    if (env.getModuleIdxFor? name).any modules.contains then
      declarations := declarations.push name
      match info with
      | .axiomInfo _ => throwError "Unexpected axiom declaration: {name}"
      | .thmInfo _ => theorems := theorems.push name
      | _ => pure ()
  for name in declarations do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
  for name in ((theorems ++ #[`Isograph.lexRankEquiv, `Isograph.gf64Equiv, `Isograph.rsConcreteDecoder]).qsort Name.lt) do
    let id := mkCIdent name
    elabCommand (← `(#print axioms $id))
  logInfo m!"Audited {theorems.size} theorems and lemmas across {modules.size} modules."
````

## `AxiomReport.txt`

````text
'Isograph.berlekampMassey_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.berlekampMassey_length_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.berlekampMassey_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.berlekamp_guard_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernProb_eq_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernProb_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernoulli_parity_character_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bernoulli_xor_piling_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.binom2_eq_choose' depends on axioms: [propext]
'Isograph.binom3_eq_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bipartite_has_nonzero_real_left_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bounded_distance_iff_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.card_WeightSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.connected_f2_left_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.connected_f2_left_kernel_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.connected_nonbipartite_real_left_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.constant_weight_vr1_even_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.ctBitU64_spec' depends on axioms: [propext, Quot.sound]
'Isograph.ctIsZeroU8_spec' depends on axioms: [propext, Quot.sound]
'Isograph.ctMaskU8_spec' depends on axioms: [propext, Quot.sound]
'Isograph.dual_block_dfr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.efPos_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.eliasFano_injective' depends on axioms: [propext, Quot.sound]
'Isograph.finite_product_pushforward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.fixed_weight_tilted_dfr_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floydStepMass_rust' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_draw_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_in_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_mulShift192_event_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_mulShift192_tv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floyd_uniform_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.forney_formula_char2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.fwht32_hamming_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.fwht32_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64Equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64Equiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64_add_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gf64_mul_ct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gfInvCt_agrees_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.gfInvCt_spec' depends on axioms: [propext, Quot.sound]
'Isograph.gfInvCt_zero' depends on axioms: [propext, Quot.sound]
'Isograph.gfMulCt_agrees_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFactIrreduciblePolynomialZModOfNatNatPrimPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.joined192_lt' depends on axioms: [propext, Quot.sound]
'Isograph.lexRankEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRank_lexUnrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.lexRank_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mem_WeightSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192On_limbs' depends on axioms: [propext, Quot.sound]
'Isograph.mulShift192_eq' depends on axioms: [propext, Quot.sound]
'Isograph.mulShift192_fiber_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192_fiber_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192_lt' depends on axioms: [propext, Quot.sound]
'Isograph.mulShift192_mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192_no_overflow' depends on axioms: [propext, Quot.sound]
'Isograph.mulShift192_tv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.primPoly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.primPoly_span_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.projection_bernoulli_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.projection_cancels_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmCost_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmDist_eq_weight_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmMask_getLsbD' depends on axioms: [propext, Quot.sound]
'Isograph.rmMask_min_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmMask_pair_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmMask_rust_bit' depends on axioms: [propext, Quot.sound]
'Isograph.rmMask_weight_enumerator' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmMask_xor' depends on axioms: [propext, Quot.sound]
'Isograph.rmSignedSymbol_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_balls_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_channel_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_channel_prob_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_cost_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_cost_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_decode_exact_on_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_error_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rm_weight_term_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsConcreteDecoder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsConcreteDecoder_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsConcreteDecoder_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEncodeSystematic_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEncodeSystematic_isCodeword' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEncodeSystematic_padOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsPoint_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsTheta_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsTheta_pow_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsTrinomialTail_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsTrinomialTail_quantized_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_codeword_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_concatenated_decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_concrete_projected_failure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_dual_fixed_weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_erase_syndrome_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_fixed_weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_inner_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_key_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_locator_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_min_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rs_projected_failure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.selectU8_ctMaskU8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.selectU8_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.single_projection_quadratic_wall_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.single_projection_quadratic_wall_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.spreadness_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.spreadness_fixed_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.tv_event_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.tv_prod_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.tv_pushforward_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.worst_case_correctness_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.worst_case_dual_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.card_floyd_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.carry_chain' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.carry_le' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.finiteUniform_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWeightWord_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWordValue_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_uniform_pushforward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.limb_intermediate_lt' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192Range_pos' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_fiber_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_fiber_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift_fiber_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.nat_ceilDiv_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.product_mass_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.tv_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.uniform_mass_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.incidence_vecMul_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.parityChar_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.parityChar_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.parity_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.projection_bernoulli_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.sum_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.bitExpectation_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.bitExpectation_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.bitWeight_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.butterfly_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.fin64_toBitVec_xor' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.fin64_xor_cancel' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.fwht32_delta' depends on axioms: [propext]
'_private.Formal.RMCodec.0.Isograph.rmCost_zero_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmDist_xor_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmLift_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmLift_frequency' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_zero' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmSign' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_non_success_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_wrong_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_cmul_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_length_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_shift_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_shift_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_update_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.chienRoots_locator' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.encodeByte_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rmChannelProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rmCost_hardDecision' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rm_block_mass_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rm_blocks_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rm_cost_mass_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rm_noise_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rm_outcome_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsCostExpectation_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsCostExpectation_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsEraseFold_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsEraseFold_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsErrors_notMem_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsEvaluator_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsFactor_eval_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsFactor_eval_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsForneyCorrect_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsHardDecision_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsLocator_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsLocator_eval_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsLocator_extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsLocator_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsModifiedSyndromes_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsNoiseWord_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsNoiseWord_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsParityMatrix_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPayloadSymbols_pad' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsSyndromePoly_codeword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsSyndromePoly_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_dual_labelled_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_exp_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.syndromeSeries_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.thetaBytePow_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.choose2_succ' depends on axioms: [propext]
'_private.Formal.WireCodec.0.Isograph.choose3_succ' does not depend on any axioms
'_private.Formal.WireCodec.0.Isograph.dual_lt_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.dual_lt_universe' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost_spec' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.reflected_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdjoinRoot.powerBasis'.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Equiv.curry.eq_1' depends on axioms: [Quot.sound]
'Equiv.prodCongr.eq_1' depends on axioms: [propext, Quot.sound]
'Equiv.sumArrowEquivProdArrow.eq_1' depends on axioms: [Quot.sound]
'Fin.consEquiv.eq_1' depends on axioms: [propext, Quot.sound]
'Isograph.BoundedRSDecoder.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BoundedRSDecoder.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.IsConnection.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.Walk.brecOn' does not depend on any axioms
'Isograph.bipolar.eq_1' depends on axioms: [propext]
'Isograph.bmPrefix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bmPrefix.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.bmStep.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.butterfly._proof_1' depends on axioms: [propext]
'Isograph.chienRoots.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floydDrawMass.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floydStepMass.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.floydStepMass_rust._proof_2' depends on axioms: [propext, Quot.sound]
'Isograph.floydStepMass_rust._proof_4' depends on axioms: [propext, Quot.sound]
'Isograph.fwht32.eq_1' depends on axioms: [propext]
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
'Isograph.instFintypeBitVec_formal._proof_1' depends on axioms: [propext]
'Isograph.instFintypeBitVec_formal._proof_2' does not depend on any axioms
'Isograph.instFintypeFloydDraws._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instFintypeFloydDraws._proof_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.instLinearOrderStrictTriple._proof_1' depends on axioms: [Quot.sound]
'Isograph.mem_WeightSet._simp_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192Fiber.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192Mass.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.mulShift192On.congr_simp' depends on axioms: [propext]
'Isograph.primPoly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmBit.eq_1' depends on axioms: [propext, Quot.sound]
'Isograph.rmBits.eq_1' depends on axioms: [propext]
'Isograph.rmCost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmDist.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rmLift._proof_3' depends on axioms: [propext, Quot.sound]
'Isograph.rmSignedSymbol.eq_1' depends on axioms: [propext, Quot.sound]
'Isograph.rmWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsConcreteDecoder._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsConcreteDecoder.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsDataSyndrome.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsDecodeConcrete._proof_1' does not depend on any axioms
'Isograph.rsDecodeConcrete.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEncodeSystematic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEncodeSystematic_data._proof_2' depends on axioms: [propext, Quot.sound]
'Isograph.rsEraseFold.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEraseFold.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsErrors.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsEvaluator.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsFactor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsForneyCorrect.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsInnerErasures.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsInnerReceived.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsLocator.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsPadOK._proof_2' depends on axioms: [propext, Quot.sound]
'Isograph.rsPadOK.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsParityMatrix.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsPayloadBit._proof_2' depends on axioms: [propext, Quot.sound]
'Isograph.rsPayloadBit.eq_1' depends on axioms: [propext, Quot.sound]
'Isograph.rsRMOutcome._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsSyndrome.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsSyndromePoly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsSystematicLayout._proof_2' depends on axioms: [propext, Quot.sound]
'Isograph.rsSystematicLayout.congr_simp' depends on axioms: [propext, Quot.sound]
'Isograph.rsTrinomialTail._proof_1' depends on axioms: [propext]
'Isograph.rsTrinomialTail.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.rsZeroErasures.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.selectU8.eq_1' depends on axioms: [propext, Quot.sound]
'Isograph.tripleKey.eq_1' depends on axioms: [Quot.sound]
'Isograph.wordBitsEquiv._proof_1' depends on axioms: [propext, Quot.sound]
'Isograph.wordBitsEquiv._proof_2' depends on axioms: [propext, Quot.sound]
'Isograph.zmodBit._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.zmodBit._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'_private.Formal.FieldCT.0.Isograph.ofByte.congr_simp' depends on axioms: [propext]
'_private.Formal.FieldCT.0.Isograph.ofCoeff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.primPoly_irreducible._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FieldCT.0.Isograph.quotientBasis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FieldCT.0.Isograph.xtime_bits._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask._proof_1_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask._proof_1_2' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask._proof_1_3' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask._proof_1_4' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask._proof_1_5' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.barrelStep_mask._proof_1_6' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.binarySupport.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.carry.eq_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.carry_le._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.carry_le._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.carry_le._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.ctBitU64_spec._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.finitePushforward.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.finiteTV._proof_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.finiteTV.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.finiteUniform.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass._proof_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass._proof_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_total._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_total._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_total._simp_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_tv._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_tv._proof_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_tv._proof_1_5' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydDrawMass_tv._proof_1_7' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydFiberSucc._proof_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_10' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_11' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_5' does not depend on any axioms
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_6' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_7' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_8' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydIntervalEquiv._proof_9' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydMulShift192Mass._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydMulShift192Mass._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydMulShift192Mass.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_rust._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_rust._proof_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_total._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydStepMass_total._simp_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWeightWord._proof_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWeightWord_eq_iff._simp_1_2' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.floydWordValue.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWordValue_support._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWordValue_support._simp_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floydWordValue_support._simp_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_distinct._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_inv._proof_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_inv._proof_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_inv._proof_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_uniform._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.floyd_uniform._proof_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.joined192_lt._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.limb_intermediate_lt._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.limb_intermediate_lt._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192.eq_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192Fiber.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192Mass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192On._proof_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192On.eq_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192Range.eq_1' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192RustOn._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_fiber_balanced._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_fiber_balanced._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_fiber_high._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._proof_1_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_10' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_4' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_5' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_6' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_7' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_8' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.mulShift192_tv_le._simp_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift_fiber_iff._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.mulShift_fiber_iff._simp_1_2' depends on axioms: [propext]
'_private.Formal.FixedWeight.0.Isograph.nat_ceilDiv_add_mul._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.tv_pair_le._simp_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.tv_pair_le._simp_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.FixedWeight.0.Isograph.tv_pushforward_le._simp_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.alternates' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.values_eq' does not depend on any axioms
'_private.Formal.GraphKernel.0.Isograph.connected_nonbipartite_real_left_kernel_zero._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.WeightSet._proof_1' depends on axioms: [propext]
'_private.Formal.Projection.0.Isograph.WeightSet.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.bernProb.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.bernWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.bernoulli_parity_character_sum._simp_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.Formal.Projection.0.Isograph.binarySupport.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.finite_product_pushforward._simp_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.Projection.0.Isograph.parityChar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.Projection.0.Isograph.projection_bernoulli_layout._simp_1_5' depends on axioms: [propext, Quot.sound]
'_private.Formal.Projection.0.Isograph.projection_bernoulli_layout._simp_1_6' depends on axioms: [propext, Quot.sound]
'_private.Formal.Projection.0.Isograph.spreadness_fixed_weight._simp_1_1' depends on axioms: [propext]
'_private.Formal.RMCodec.0.Isograph.bitExpectation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.bitWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.delta.eq_1' does not depend on any axioms
'_private.Formal.RMCodec.0.Isograph.fwht32_delta._proof_1_1' depends on axioms: [propext]
'_private.Formal.RMCodec.0.Isograph.fwht32_hamming_identity._simp_1_1' does not depend on any axioms
'_private.Formal.RMCodec.0.Isograph.fwht32_hamming_identity._simp_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmLift._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmLift._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_rust_bit._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_weight._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_weight._simp_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_weight_enumerator._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmMask_zero._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rmSign._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_balls_disjoint._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_cost_monotone._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_cost_monotone._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_cost_monotone._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_decode_exact_on_ball._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_decode_exact_on_ball._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_decode_exact_on_ball._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_decode_exact_on_ball._proof_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_decode_exact_on_ball._proof_1_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_non_success_tail._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_weight_term_monotone._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_weight_term_monotone._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_weight_term_monotone._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_wrong_weight._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RMCodec.0.Isograph.rm_wrong_weight._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.berlekampMassey_exact._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.berlekampMassey_exact._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.berlekampMassey_exact._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.berlekampMassey_length_update._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.berlekampMassey_length_update._proof_1_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bmPrefix_inv._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_discrepancy._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_discrepancy._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_discrepancy._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_discrepancy._proof_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_exp._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_exp._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_exp._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_vanish._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_vanish._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_coeff_vanish._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_length_jump._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_length_jump._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bm_length_jump._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.bounded_distance_iff_radius._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsConcreteDecoder_complete._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsConcreteDecoder_complete._proof_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsCostExpectation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsEncodeSystematic_data._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsEraseFold_congr._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsEraseFold_congr._proof_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsFactor_eval_ne_zero._simp_1_2' depends on axioms: [propext]
'_private.Formal.RSDecoder.0.Isograph.rsFactor_eval_self._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsGeom.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsModifiedSyndromes_exp._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPadOK._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPayloadBit._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPayloadSymbols_pad._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPayloadSymbols_pad._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPoint_injective._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsPoint_injective._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsSystematicLayout._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsTheta_order._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsTheta_order._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsTheta_order._proof_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsTheta_order._proof_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsTheta_order._proof_1_5' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rsTrinomialTail_monotone._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_dual_labelled_tail._simp_1_3' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_dual_labelled_tail._simp_1_4' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_inner_radius._simp_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_inner_radius._simp_1_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_inner_radius._simp_1_6' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_key_equation._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_locator_unique._proof_1_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_locator_unique._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_locator_unique._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_locator_unique._simp_1_3' depends on axioms: [propext]
'_private.Formal.RSDecoder.0.Isograph.rs_locator_unique._simp_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_locator_unique._simp_1_5' depends on axioms: [propext]
'_private.Formal.RSDecoder.0.Isograph.rs_min_dist._proof_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.rs_projected_failure_eq._simp_1_1' depends on axioms: [propext]
'_private.Formal.RSDecoder.0.Isograph.syndromeSeries_coeff._simp_1_1' depends on axioms: [propext]
'_private.Formal.RSDecoder.0.Isograph.syndromeSeries_coeff._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.thetaBytePow.eq_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.RSDecoder.0.Isograph.thetaBytePow.eq_2' depends on axioms: [propext, Quot.sound]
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
'Isograph.BMState.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BMState.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BMState.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BoundedRSDecoder.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BoundedRSDecoder.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BoundedRSDecoder.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Isograph.BoundedRSDecoder.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.alternates._proof_1_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.GraphKernel.0.Isograph.Walk.alternates._proof_1_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost._unary._proof_1' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost._unary._proof_2' depends on axioms: [propext, Quot.sound]
'_private.Formal.WireCodec.0.Isograph.largestAtMost._unary.eq_def' depends on axioms: [propext, Quot.sound]
Audited 627 theorems and lemmas across 8 modules.
````

## `CheckIsographCoreAxioms.lean`

````lean
module

import IsographCore
import all IsographCore.Extraction.Funs
import all IsographCore.Extraction.Types
import all IsographCore.Assumptions.FunsExternal
import all IsographCore.Assumptions.TypesExternal
import all IsographCore.Verification.Scalars
import all IsographCore.Verification.Sampling
import all IsographCore.Verification.Wire
import all IsographCore.Verification.SliceEquality
import all IsographCore.Verification.RMInput
import all IsographCore.Verification.RMMasks
import all IsographCore.Verification.ArrayRepeat
import Lean.Elab.Print

open Lean Elab Command

set_option Aeneas.customDoElab false

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let verification := `IsographCore.Verification
  let scopes := #[verification, `IsographCore.Extraction, `IsographCore.Assumptions]
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let modules := env.allImportedModuleNames.filter (fun m => scopes.any (·.isPrefixOf m))
  let indices := modules.filterMap env.getModuleIdx?
  let proofs := (modules.filter (verification.isPrefixOf ·)).filterMap env.getModuleIdx?
  let mut declarations : Nat := 0
  let mut theorems : Array Name := #[]
  for entry in env.constants do
    let declName := entry.1
    let declInfo := entry.2
    if let some i := env.getModuleIdxFor? declName then
      if indices.contains i then
        declarations := declarations + 1
        if let .axiomInfo _ := declInfo then
          throwError "Unexpected axiom declaration {declName}"
        for ax in ← collectAxioms declName do
          unless allowed.contains ax do
            throwError "{declName} depends on unexpected axiom {ax}"
        if proofs.contains i then
          if let .thmInfo _ := declInfo then
            theorems := theorems.push declName
  if theorems.isEmpty then
    throwError "No verification theorems were loaded"
  for theoremName in theorems.qsort Name.lt do
    let id := mkCIdent theoremName
    elabCommand (← `(#print axioms $id))
  logInfo m!"Audited {theorems.size} verification theorems and {declarations} declarations across {modules.size} modules."
````

## `IsographCoreAxiomReport.txt`

````text
'IsographVerification.array_repeat_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.binom2_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.binom3_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.black_box_identity' depends on axioms: [propext, Quot.sound]
'IsographVerification.ct_bit_u64_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_bit_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_eq_u32_mask_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_eq_u32_mask_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_eq_u32_mask_u32_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_eq_u32_mask_u32_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_equal_ct_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_is_zero_u8_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_lt_bit_berlekamp' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_lt_bit_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_lt_bit_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_mask_u8_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_inv_ct_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_inv_ct_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_inv_ct_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_inv_ct_sixty_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_inv_ct_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_mul_ct_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.gf_mul_ct_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.largest_at_most_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.lex_rank_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.lex_rank_unrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.lex_unrank_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.lex_unrank_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.mul_shift_192_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.mul_shift_192_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rmScore_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rm_decode_input_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rm_decode_input_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rm_masks_loop_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rm_masks_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.search_binomial_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.select_u32_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.select_u8_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.select_usize_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.repeat_clone_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.repeat_worker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.limb_product_bound' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.next_u32_at_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.next_u32_in_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.one_usize_to_u32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.shr128_64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.u32_to_u128' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.u64_to_u128' depends on axioms: [propext]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.nonzero_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.shiftLeftByte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.shiftRightByteFive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.shiftRightByteOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.shiftRightDoubleWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.shiftRightWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equal_loop_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.folded_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.initial_acc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.slice_next_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.slice_next_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.xorOr_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.zip_all_eq' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_product_bound' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_product_bound' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.cast_columns' depends on axioms: [propext, Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.choose3_u64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.returns_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'IsographVerification.RMScoreArray._proof_1' depends on axioms: [propext]
'IsographVerification.binom2_equiv.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.binom3_equiv.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.ct_eq_u32_mask_equiv._proof_1' depends on axioms: [propext]
'IsographVerification.ct_eq_u32_mask_equiv._proof_2' depends on axioms: [propext]
'IsographVerification.ct_eq_u32_mask_u32_equiv._proof_1' depends on axioms: [propext]
'IsographVerification.ct_eq_u32_mask_u32_equiv._proof_2' depends on axioms: [propext]
'IsographVerification.ct_equal_ct_equiv._proof_1' depends on axioms: [propext]
'IsographVerification.ct_equal_ct_equiv._proof_2' depends on axioms: [propext]
'IsographVerification.gf_inv_ct_inverse._proof_1' depends on axioms: [propext]
'IsographVerification.gf_inv_ct_sixty_five._proof_1' depends on axioms: [propext]
'IsographVerification.gf_inv_ct_zero._proof_1' depends on axioms: [propext]
'IsographVerification.lex_rank_equiv.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rm_decode_input_scores._proof_1' depends on axioms: [propext]
'IsographVerification.rm_masks_loop_safe._proof_1' depends on axioms: [propext]
'IsographVerification.rm_masks_loop_safe.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.rm_masks_safe.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.search_binomial_equiv.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsographVerification.tripleArray._proof_1' depends on axioms: [propext]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.array_repeat_equiv._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.array_repeat_equiv._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.array_repeat_equiv._proof_1_3' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.repeat_worker._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.ArrayRepeat.0.IsographVerification.repeat_worker._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.RMInputState._proof_1' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rmByteScore._proof_1' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rmByteScore._proof_2' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rmByteScore.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rmInputFits.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_13' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_14' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_27' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_5' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._proof_1_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._simp_1_10' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._simp_1_11' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._simp_1_12' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._simp_1_8' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_pass._simp_1_9' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_16' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_29' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_34' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_6' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_7' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_10' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_11' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_12' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_13' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_14' depends on axioms: [propext]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.IsographVerification.rm_decode_input_scores._simp_1_9' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._proof_1_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._proof_1_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._proof_1_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_8' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe._simp_1_9' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.count_ones_safe.mvcgen_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._simp_1_2' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._simp_1_3' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_mask_loop_safe.mvcgen_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._simp_1_3' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.RMMasks.0.IsographVerification.rm_masks_loop_safe._simp_1_8' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.Isograph.carry.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.Isograph.mulShift192.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_3' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_4' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_5' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_6' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_7' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.barrel_body._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_2' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_3' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.mul_shift_192_equiv._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.next_u32_in_range._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.shr128_64._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Sampling.0.IsographVerification.shr128_64.mvcgen_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_berlekamp._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_3' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_4' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_5' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_6' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_7' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.ct_lt_bit_bounded._proof_1_8' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.nonzero_shift._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.nonzero_shift._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.nonzero_shift._proof_1_3' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.nonzero_shift._proof_1_4' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Scalars.0.IsographVerification.nonzero_shift._proof_1_5' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold.eq_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold.eq_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold.eq_def' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold_zero._simp_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold_zero._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold_zero._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equal_loop_eq._proof_1_7' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equal_loop_eq._proof_1_8' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.xorOr.eq_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.xorOr_zero._simp_1_2' depends on axioms: [propext]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.zip_all_eq._simp_1_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.Isograph.largestAtMost.eq_1' depends on axioms: [propext, Quot.sound]
'_private.IsographCore.Verification.Wire.0.Isograph.largestAtMost.eq_def' depends on axioms: [propext, Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_8' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_equiv._simp_1_9' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom2_product_bound._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._proof_1_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._proof_1_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._proof_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._proof_1_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_8' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_equiv._simp_1_9' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_product_bound._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.binom3_product_bound._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.cast_columns._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.chooseSearch.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._proof_1_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._simp_1_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._simp_1_2' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._simp_1_3' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.div_ceil_two.mvcgen_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._proof_1_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._simp_1_2' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._simp_1_3' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_at_most_equiv.mvcgen_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_11' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_12' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_13' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_15' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_17' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_19' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_21' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_22' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_23' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_24' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_25' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_3' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_4' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_5' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_6' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_7' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.largest_loop_equiv._simp_1_8' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_27' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_29' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_3' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_5' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_6' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_7' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._proof_1_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._simp_1_13' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._simp_1_14' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._simp_1_15' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._simp_1_16' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._simp_1_17' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_rank_equiv._simp_1_18' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_1' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_11' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_12' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_13' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_14' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_2' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_27' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_29' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_30' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_34' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_36' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_37' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_38' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_39' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_41' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_45' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_46' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_47' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_5' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_6' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_7' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._proof_1_8' depends on axioms: [propext,
 Quot.sound]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._simp_1_17' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._simp_1_18' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._simp_1_19' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._simp_1_20' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._simp_1_21' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.lex_unrank_equiv._simp_1_22' depends on axioms: [propext]
'_private.IsographCore.Verification.Wire.0.IsographVerification.tripleArray._proof_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'isograph.codec.ct_is_zero_u8.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.ct_lt_bit.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.ct_mask_u8.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.gf_inv_ct.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.gf_mul_ct.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.rm_masks.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.select_u8.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.codec.select_usize.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.pke.ct_eq_u32_mask.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.pke.ct_eq_u32_mask_u32.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'isograph.pke.select_u32.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold._sparseCasesOn_1.else_eq' depends on axioms: [propext]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold.match_1.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.SliceEquality.0.IsographVerification.equalFold.match_1.eq_2' depends on axioms: [propext]
'CoreModels.core.hint.black_box.eq_1' depends on axioms: [propext, Quot.sound]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_1.eq_3' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_3.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_3.eq_2' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_6.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.mkUPartialOrd.match_6.eq_2' depends on axioms: [propext]
'_private.IsographCore.Verification.SliceEquality.0.Aeneas.Std.loop.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.SliceEquality.0.Aeneas.Std.loop.match_1.eq_2' does not depend on any axioms
'CoreModels.core.num.U32.wrapping_neg.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreModels.core.num.U32.wrapping_sub.eq_1' depends on axioms: [propext, Quot.sound]
'CoreModels.core.num.U64.wrapping_neg.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreModels.core.num.U64.wrapping_sub.eq_1' depends on axioms: [propext, Quot.sound]
'CoreModels.core.num.U8.wrapping_sub.eq_1' depends on axioms: [propext, Quot.sound]
'CoreModels.core.num.Usize.wrapping_sub.eq_1' depends on axioms: [propext, Quot.sound]
'_private.IsographCore.Verification.RMInput.0.Aeneas.Std.loop.spec.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.RMInput.0.Aeneas.Std.loop.spec.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.RMInput.0.isograph.codec.rm_decode_loop0.body.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.RMInput.0.isograph.codec.rm_decode_loop0.body.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.RMMasks.0.Aeneas.Std.loop.spec.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.RMMasks.0.Aeneas.Std.loop.spec.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.IteratorRange.next.match_1.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.IteratorRange.next.match_1.eq_2' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.IteratorRange.next.match_4.eq_1' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.IteratorRange.next.match_4.eq_2' depends on axioms: [propext]
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.IteratorRange.next.match_8.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.IteratorRange.next.match_8.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.isograph.pke.ct_bit_u64_loop.body.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.isograph.pke.ct_bit_u64_loop.body.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.SliceEquality.0.isograph.kem.ct_equal_ct_loop.body.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.SliceEquality.0.isograph.kem.ct_equal_ct_loop.body.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.Wire.0.Aeneas.Std.loop.spec.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.Wire.0.Aeneas.Std.loop.spec.match_1.eq_2' does not depend on any axioms
'CoreModels.core.iter.adapters.zip.Zip.new.eq_1' depends on axioms: [propext, Quot.sound]
'_private.IsographCore.Verification.RMMasks.0.CoreModels.core.num.U8.count_ones_loop.body.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.RMMasks.0.CoreModels.core.num.U8.count_ones_loop.body.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.I32.Insts.CoreIterRangeStep.forward_checked.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.Sampling.0.CoreModels.core.I32.Insts.CoreIterRangeStep.forward_checked.match_1.eq_2' does not depend on any axioms
'CoreModels.core.iter.traits.collect.IntoIterator.Blanket.into_iter.eq_1' depends on axioms: [propext, Quot.sound]
'CoreModels.core.iter.traits.iterator.Iterator.zip.default.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CoreModels.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.IsographCore.Verification.RMInput.0.CoreModels.core.iter.traits.iterator.iter_fold_loop.body.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.RMInput.0.CoreModels.core.iter.traits.iterator.iter_fold_loop.body.match_1.eq_2' does not depend on any axioms
'_private.IsographCore.Verification.SliceEquality.0.CoreModels.core.iter.traits.iterator.iter_fold_loop.body.match_1.eq_1' does not depend on any axioms
'_private.IsographCore.Verification.SliceEquality.0.CoreModels.core.iter.traits.iterator.iter_fold_loop.body.match_1.eq_2' does not depend on any axioms
'CoreModels.core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CoreModels.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Audited 443 verification theorems and 600 declarations across 15 modules.
````

