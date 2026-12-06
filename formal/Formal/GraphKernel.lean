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

