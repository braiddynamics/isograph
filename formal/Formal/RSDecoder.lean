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
