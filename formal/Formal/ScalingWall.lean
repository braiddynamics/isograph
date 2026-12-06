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
