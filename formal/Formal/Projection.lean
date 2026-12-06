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

