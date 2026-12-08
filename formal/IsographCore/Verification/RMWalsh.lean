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
