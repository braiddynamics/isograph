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
