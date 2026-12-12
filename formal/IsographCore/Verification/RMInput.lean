module

public import IsographCore.Extraction
import all IsographCore.Verification.SliceEquality

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq

private abbrev RMInputState :=
  core.iter.adapters.enumerate.Enumerate (Slice U8) × Array I32 32#usize × U32

private def rmInputFits (state : RMInputState) : Prop :=
  state.1.count.val + state.1.iter.val.length ≤ 32

abbrev RMScoreArray := Array I32 32#usize

def rmScore (scores : RMScoreArray) (i : Nat) : Int := scores.val[i]!.val

def rmByteScore (x : U8) : Int :=
  if x &&& 1#u8 = 0#u8 then 1 else -1

theorem rmScore_set (scores : RMScoreArray) (k : Usize) (x : I32) (i : Nat) (hi : i < 32) :
    rmScore (scores.set k x) i = if i = k.val then x.val else rmScore scores i := by
  unfold rmScore
  have hs : i < scores.val.length := by simpa [Array.property] using hi
  have ht : i < (scores.set k x).val.length := by simpa [Array.property] using hi
  rw [getElem!_pos (scores.set k x).val i ht, getElem!_pos scores.val i hs]
  simp only [Array.set_val_eq, List.getElem_set]
  by_cases hk : i = k.val
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- The input pass accepts up to 32 bytes, masking each input down to its low bit. -/
theorem rm_decode_input_pass (input : Slice U8) (scores : Array I32 32#usize)
    (received : U32) (count : Usize) (h : count.val + input.val.length ≤ 32) :
    isograph.codec.rm_decode_loop0 ⟨input, count⟩ scores received ⦃ _ => True ⦄ := by
  unfold isograph.codec.rm_decode_loop0
  apply loop.spec_decr_nat (fun s : RMInputState => s.1.iter.val.length) rmInputFits _ _ _
  · rintro ⟨⟨input, count⟩, scores, received⟩ hfits
    change count.val + input.val.length ≤ 32 at hfits
    dsimp only
    unfold isograph.codec.rm_decode_loop0.body
    cases he : input.val with
    | nil =>
      simp [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        Aeneas.Std.uncurry, slice_next_empty input he]
    | cons x xs =>
      have htail : xs.length ≤ Usize.max := by
        have hb := input.property
        rw [he, List.length_cons] at hb
        omega
      have hn := slice_next_cons input x xs he htail
      rw [he, List.length_cons] at hfits
      simp only [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        hn, Aeneas.Std.uncurry, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      step as ⟨next, hnext⟩
      have hcount : count.val < 32 := by omega
      have hbit : x &&& 1#u8 = 0#u8 ∨ x &&& 1#u8 = 1#u8 := by
        have hb : ∀ b : BitVec 8, b &&& 1 = 0 ∨ b &&& 1 = 1 := by decide +kernel
        exact (hb x.bv).imp (U8.bv_eq_imp_eq _ _) (U8.bv_eq_imp_eq _ _)
      rcases hbit with hb | hb <;>
        simp only [lift, hb, Aeneas.Std.bind_ok, core.I32.Insts.CoreConvertFromU8.from,
          core.U32.Insts.CoreConvertFromU8.from]
      all_goals
        step* <;> simp_all [rmInputFits, Slice.from_val] <;> scalar_tac
  · exact h

/-- The input pass writes the bipolar value of each byte's low bit into the score array. -/
theorem rm_decode_input_scores (input : Slice U8) (scores : RMScoreArray)
    (received : U32) (hlen : input.val.length = 32) :
    isograph.codec.rm_decode_loop0 ⟨input, 0#usize⟩ scores received ⦃ result =>
      ∀ i : Fin 32, rmScore result.1 i.val = rmByteScore input.val[i.val]! ⦄ := by
  let original := input.val
  let inv (s : RMInputState) :=
    s.1.count.val + s.1.iter.val.length = 32 ∧
      s.1.iter.val = original.drop s.1.count.val ∧
      ∀ i : Nat, i < s.1.count.val →
        rmScore s.2.1 i = rmByteScore original[i]!
  unfold isograph.codec.rm_decode_loop0
  apply loop.spec_decr_nat (fun s : RMInputState => s.1.iter.val.length) inv _ _ _
  · rintro ⟨⟨input', count⟩, scores', received'⟩ ⟨hsize, hdrop, hvalues⟩
    dsimp only at hsize hdrop hvalues ⊢
    unfold isograph.codec.rm_decode_loop0.body
    cases he : input'.val with
    | nil =>
      have hc : count.val = 32 := by simpa [he] using hsize
      simp only [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        Aeneas.Std.uncurry, slice_next_empty input' he, Aeneas.Std.bind_ok, WP.spec_ok]
      intro i
      exact hvalues i.val (hc.symm ▸ i.isLt)
    | cons x xs =>
      have htail : xs.length ≤ Usize.max := by
        have hb := input'.property
        rw [he, List.length_cons] at hb
        omega
      have hn := slice_next_cons input' x xs he htail
      rw [he, List.length_cons] at hsize
      have hcount : count.val < 32 := by omega
      have hx : original[count.val]! = x := by
        have hh := congrArg (fun l : List U8 => l[0]!) hdrop
        simpa [he, List.getElem!_drop] using hh.symm
      have hxs : xs = original.drop (count.val+1) := by
        have ht := congrArg List.tail hdrop
        simpa [he, List.drop_drop, Nat.add_comm] using ht
      simp only [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        hn, Aeneas.Std.uncurry, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      step as ⟨next, hnext⟩
      have hstep : next.val = count.val + 1 := by scalar_tac
      have hbit : x &&& 1#u8 = 0#u8 ∨ x &&& 1#u8 = 1#u8 := by
        have hb : ∀ b : BitVec 8, b &&& 1 = 0 ∨ b &&& 1 = 1 := by decide +kernel
        exact (hb x.bv).imp (U8.bv_eq_imp_eq _ _) (U8.bv_eq_imp_eq _ _)
      rcases hbit with hb | hb <;>
        simp only [lift, hb, Aeneas.Std.bind_ok, core.I32.Insts.CoreConvertFromU8.from,
          core.U32.Insts.CoreConvertFromU8.from]
      all_goals
        step*
        simp only [inv, Slice.from_val, he, List.length_cons, hstep]
        refine ⟨⟨by omega, hxs, ?_⟩, by omega⟩
        intro i hi
        rw [a_post, rmScore_set _ _ _ _ (by omega)]
        by_cases h : i = count.val
        · subst i
          rw [ite_eq_left rfl, hx]
          simp [rmByteScore, hb]
          rw [i2_post, i1_post]
          decide
        · rw [ite_eq_right h]
          exact hvalues i (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · simpa using hlen
    · rfl
    · intro i hi
      change i < 0 at hi
      omega

/-- For any scan outcome, clearing the 32 scores preserves the result
    and leaves every modeled score zero. -/
theorem rm_finish_spec (scores : RMScoreArray) (symbol : U8) (distance : Usize) :
    (isograph.codec.rm_finish scores symbol distance).1 = (symbol, distance) ∧
    (isograph.codec.rm_finish scores symbol distance).2.val = List.replicate 32 (0#i32 : I32) := by
  constructor <;> rfl

end IsographVerification
