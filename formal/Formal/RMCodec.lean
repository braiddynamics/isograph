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
