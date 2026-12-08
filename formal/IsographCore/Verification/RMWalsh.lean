module

public import IsographCore.Verification.RMInput
import all IsographCore.Verification.RMInput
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
  unfold rmScore
  rw [getElem!_pos scores.val i.val p]

private theorem stage_update (round : Fin 5) (a v : RMScoreArray)
    (k : Nat) (_hk : k < 16) (s : stagePrefix round a k v)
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
    (hbound : rmScoreBounded a bound) (_hb : 0 ≤ bound) (hmax : bound ≤ 16)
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
      simp only [k, lt_irrefl, ite_false] at hevL hevR
      step as ⟨li, hli⟩
      have hli' : li.val = rmLow round k := by scalar_tac
      step as ⟨left, hleft, hleft_eq⟩
      have hleft' : left.val = rmScore a (rmLow round k) := by
        rw [score_index values li left ⟨hleft, hleft_eq⟩, hli', hevL]
      step as ⟨b, hbo⟩
      step as ⟨ri, hri⟩
      have hri' : ri.val = rmHigh round k := by scalar_tac
      step as ⟨right, hright, hright_eq⟩
      have hright' : right.val = rmScore a (rmHigh round k) := by
        rw [score_index values ri right ⟨hright, hright_eq⟩, hri', hevR]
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

private theorem stage_butterfly (round : Fin 5) (a out : RMScoreArray)
    (h : stagePrefix round a 16 out) (u : Fin 32) :
    rmScore out u.val =
      Isograph.butterfly (rmWidth round) (fun x : Fin 32 => rmScore a x.val) u := by
  have ⟨hj, hcond, hlo, hhi⟩ := pair_fin round u
  have ⟨hlr, hr⟩ := pair_indices round hj
  have hl := hlr.trans hr
  have ⟨hL, hR⟩ := h (rmPair round u.val) hj
  simp only [hj, ite_true] at hL hR
  unfold Isograph.butterfly
  dsimp only
  have hloFin : (Fin.ofNat 32 (u.val &&& (31 ^^^ rmWidth round))).val = rmLow round (rmPair round u.val) := by
    rw [← hlo]
    exact Nat.mod_eq_of_lt hl
  have hhiFin : (Fin.ofNat 32 (u.val ||| rmWidth round)).val = rmHigh round (rmPair round u.val) := by
    rw [← hhi]
    exact Nat.mod_eq_of_lt hr
  rw [hloFin, hhiFin]
  by_cases hc : u.val &&& rmWidth round = 0
  · rw [ite_eq_left hc] at hcond ⊢
    rw [← hL, hcond]
  · rw [ite_eq_right hc] at hcond ⊢
    rw [← hR, hcond]

private theorem stage_bounded (round : Fin 5) (a out : RMScoreArray) (bound : Int)
    (hbound : rmScoreBounded a bound) (h : stagePrefix round a 16 out) :
    rmScoreBounded out (2 * bound) := by
  intro i hi
  have hbf := stage_butterfly round a out h ⟨i, hi⟩
  change rmScore out i = Isograph.butterfly (rmWidth round) (fun x : Fin 32 => rmScore a x.val) ⟨i, hi⟩ at hbf
  rw [hbf]
  unfold Isograph.butterfly
  dsimp only
  have hbl := hbound (Fin.ofNat 32 (i &&& (31 ^^^ rmWidth round))).val (Fin.isLt _)
  have hbr := hbound (Fin.ofNat 32 (i ||| rmWidth round)).val (Fin.isLt _)
  split <;> omega

private theorem block_step_bound (round : Fin 5) (block : Nat)
    (h : block * (2 * rmWidth round) < 32) :
    (block + 1) * rmWidth round ≤ 16 := by
  fin_cases round <;> simp [rmWidth] at h ⊢ <;> omega

private theorem walsh_blocks (round : Fin 5) (a : RMScoreArray) (bound : Int)
    (hbound : rmScoreBounded a bound) (hb : 0 ≤ bound) (hmax : bound ≤ 16)
    (width : Usize) (hw : width.val = rmWidth round) :
    isograph.codec.fwht32_loop0_loop0 a width 0#usize ⦃ out =>
      stagePrefix round a 16 out ⦄ := by
  let inv (s : RMScoreArray × Usize) :=
    ∃ block : Nat,
      s.2.val = block * (2 * rmWidth round) ∧
      block * rmWidth round ≤ 16 ∧
      stagePrefix round a (block * rmWidth round) s.1
  unfold isograph.codec.fwht32_loop0_loop0
  apply loop.spec_decr_nat (fun s => 32 - s.2.val) inv _ _ _
  · rintro ⟨values, base⟩ ⟨block, hbase, hble, hvalues⟩
    dsimp only at hbase hble hvalues ⊢
    unfold isograph.codec.fwht32_loop0_loop0.body
    simp only [isograph.codec.RM_BITS]
    split
    · rename_i hlt
      have hlt' : base.val < 32 := by scalar_tac
      have hblock : (block + 1) * rmWidth round ≤ 16 := block_step_bound round block (hbase ▸ hlt')
      have hwpos : 0 < rmWidth round := by fin_cases round <;> simp [rmWidth]
      have hwle : width.val ≤ 16 := by
        rw [hw]
        fin_cases round <;> simp [rmWidth]
      apply WP.spec_bind
        (walsh_offsets round a values bound hbound hb hmax width base 0#usize block hw hbase hblock
          (by scalar_tac) (by simpa using hvalues))
      intro values1 hvalues1
      step as ⟨stepW, hstepW⟩
      step as ⟨base1, hbase1⟩
      simp only [inv]
      refine ⟨⟨block + 1, ?_, hblock, hvalues1⟩, ?_⟩
      · rw [hbase1, hstepW, hbase, hw]
        ring
      · omega
    · rename_i hge
      have hge' : 32 ≤ base.val := by scalar_tac
      have hmul : block * (2 * rmWidth round) = 2 * (block * rmWidth round) := by ring
      have hdone : block * rmWidth round = 16 := by omega
      simp only [WP.spec_ok]
      rwa [hdone] at hvalues
  · exact ⟨0, by simp, by simp, by simpa using stage_init round a⟩

private def fwhtRound : Nat → (Fin 32 → ℤ) → (Fin 32 → ℤ)
  | 0, f => f
  | r + 1, f => Isograph.butterfly (2 ^ r) (fwhtRound r f)

private theorem fwhtRound_five (f : Fin 32 → ℤ) : fwhtRound 5 f = Isograph.fwht32 f := rfl

private theorem pow2_le_16 {r : Nat} (hr : r < 5) : (2 ^ r : Int) ≤ 16 := by
  interval_cases r <;> decide

private theorem fwht32_rounds (a : RMScoreArray) (hbound : rmScoreBounded a 1) :
    isograph.codec.fwht32_loop0 a 1#usize ⦃ out =>
      ∀ i : Fin 32, rmScore out i.val = Isograph.fwht32 (fun x : Fin 32 => rmScore a x.val) i ⦄ := by
  let inv (s : RMScoreArray × Usize) :=
    ∃ r : Nat,
      r ≤ 5 ∧
      s.2.val = 2 ^ r ∧
      rmScoreBounded s.1 (2 ^ r : Int) ∧
      ∀ i : Fin 32, rmScore s.1 i.val = fwhtRound r (fun x : Fin 32 => rmScore a x.val) i
  unfold isograph.codec.fwht32_loop0
  apply loop.spec_decr_nat (fun s => 32 - s.2.val) inv _ _ _
  · rintro ⟨values, width⟩ ⟨r, hrle, hwidth, hvb, hval⟩
    dsimp only at hrle hwidth hvb hval ⊢
    unfold isograph.codec.fwht32_loop0.body
    simp only [isograph.codec.RM_BITS]
    split
    · rename_i hlt
      have hlt' : width.val < 32 := by scalar_tac
      have hr : r < 5 := by
        by_contra hge
        have hr5 : r = 5 := by omega
        subst hr5
        omega
      let round : Fin 5 := ⟨r, hr⟩
      have hw : width.val = rmWidth round := by simpa [round, rmWidth] using hwidth
      apply WP.spec_bind
        (walsh_blocks round values (2 ^ r : Int) hvb (by positivity) (pow2_le_16 hr) width hw)
      intro values1 hvalues1
      step as ⟨width1, hwidth1⟩
      simp only [inv]
      refine ⟨⟨r + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
      · rw [hwidth1, hwidth, pow_succ]
      · have hb1 := stage_bounded round values values1 (2 ^ r : Int) hvb hvalues1
        simpa [pow_succ, mul_comm] using hb1
      · intro i
        rw [stage_butterfly round values values1 hvalues1 i]
        change Isograph.butterfly (2 ^ r) (fun x : Fin 32 => rmScore values x.val) i =
          Isograph.butterfly (2 ^ r) (fwhtRound r (fun x : Fin 32 => rmScore a x.val)) i
        congr 1
        funext x
        exact hval x
      · have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
        omega
    · rename_i hge
      have hge' : 32 ≤ width.val := by scalar_tac
      have hr5 : r = 5 := by
        interval_cases r <;> simp at hwidth <;> omega
      subst hr5
      simp only [WP.spec_ok]
      intro i
      rw [hval i, fwhtRound_five]
  · refine ⟨0, by omega, by simp, ?_, ?_⟩
    · simpa using hbound
    · intro i; rfl

/-- End-to-end functional equivalence of the hax-extracted Rust `fwht32` against the formal
    `Isograph.fwht32` specification on all score arrays bounded in `[-1, 1]`. -/
theorem fwht32_equiv (a : RMScoreArray) (hbound : rmScoreBounded a 1) :
    isograph.codec.fwht32 a ⦃ out =>
      ∀ i : Fin 32, rmScore out i.val = Isograph.fwht32 (fun x : Fin 32 => rmScore a x.val) i ⦄ :=
  fwht32_rounds a hbound

/-- End-to-end functional equivalence of the hax-extracted Rust `fwht32` on bipolar codeword
    inputs against `Isograph.fwht32 (Isograph.bipolar r)`. -/
theorem fwht32_bipolar_equiv (r : BitVec 32) (a : RMScoreArray)
    (ha : ∀ i : Fin 32, rmScore a i.val = Isograph.bipolar r i) :
    isograph.codec.fwht32 a ⦃ out =>
      ∀ i : Fin 32, rmScore out i.val = Isograph.fwht32 (Isograph.bipolar r) i ⦄ := by
  have hbound : rmScoreBounded a 1 := by
    intro i hi
    rw [ha ⟨i, hi⟩]
    unfold Isograph.bipolar
    split <;> omega
  have hspec := fwht32_equiv a hbound
  have hfun : (fun x : Fin 32 => rmScore a x.val) = Isograph.bipolar r := funext ha
  simpa only [hfun] using hspec

end IsographVerification
