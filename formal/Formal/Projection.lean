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
