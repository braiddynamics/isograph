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
