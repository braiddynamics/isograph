module

public import IsographCore.Extraction
import all IsographCore.Verification.Scalars
import Mathlib.Tactic

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow

namespace IsographVerification

set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq

private def xorOr (acc : U8) (a b : U8) : U8 := acc ||| (a ^^^ b)

private def equalFold (xs ys : List U8) (acc : U8) : U8 :=
  match xs, ys with
  | x :: xs, y :: ys => equalFold xs ys (xorOr acc x y)
  | _, _ => acc

private theorem xorOr_zero (a x y : U8) :
    xorOr a x y = 0#u8 ↔ a = 0#u8 ∧ x = y := by
  simp only [xorOr, UScalar.eq_equiv_bv_eq]
  change (a.bv ||| (x.bv ^^^ y.bv)) = 0#8 ↔ a.bv = 0#8 ∧ x.bv = y.bv
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

private theorem equalFold_zero (xs ys : List U8) (acc : U8) :
    equalFold xs ys acc = 0#u8 ↔ acc = 0#u8 ∧ (xs.zip ys).all (fun (x,y) => x == y) = true := by
  induction xs generalizing ys acc with
  | nil => simp [equalFold]
  | cons x xs ih =>
    cases ys with
    | nil => simp [equalFold]
    | cons y ys =>
      simp only [equalFold, ih, xorOr_zero, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        beq_iff_eq, and_assoc]

private theorem zip_all_eq (xs ys : List U8) (h : xs.length = ys.length) :
    (xs.zip ys).all (fun (x,y) => x == y) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [ih ys h]

private theorem slice_next_empty (s : Slice U8) (hs : s.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s =
      ok (core.option.Option.None, s) := by
  have hz : Slice.len s = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len_val, Slice.length, hs]
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, hz]

private theorem slice_next_cons (s : Slice U8) (x : U8) (xs : List U8) (hs : s.val = x :: xs)
    (hb : xs.length ≤ Usize.max) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s =
      ok (core.option.Option.Some x, Slice.from xs hb) := by
  have hz : Slice.len s ≠ 0#usize := by
    intro h
    have h' := congrArg UScalar.val h
    simp [Slice.len_val, Slice.length, hs] at h'
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, hz, hs]

private theorem equal_loop_eq (xs ys : List U8) (left right : Slice U8) (acc : U8)
    (hl : left.val = xs) (hr : right.val = ys) :
    isograph.kem.ct_equal_ct_loop ⟨left, right⟩ acc = ok (equalFold xs ys acc) := by
  induction xs generalizing ys left right acc with
  | nil =>
    unfold isograph.kem.ct_equal_ct_loop
    rw [loop.eq_1]
    simp only [isograph.kem.ct_equal_ct_loop.body, equalFold,
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      slice_next_empty left hl, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
    all_goals rfl
  | cons x xs ih =>
    have hleft : xs.length ≤ Usize.max := by
      have h := left.property
      rw [hl, List.length_cons] at h
      omega
    have hn := slice_next_cons left x xs hl hleft
    cases ys with
    | nil =>
      unfold isograph.kem.ct_equal_ct_loop
      rw [loop.eq_1]
      simp only [isograph.kem.ct_equal_ct_loop.body, equalFold,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        hn, slice_next_empty right hr, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      all_goals rfl
    | cons y ys =>
      have hright : ys.length ≤ Usize.max := by
        have h := right.property
        rw [hr, List.length_cons] at h
        omega
      have hn' := slice_next_cons right y ys hr hright
      have hxor : core.Shared1U8.Insts.CoreOpsBitBitXorShared0U8U8.bitxor x y = ok (x ^^^ y) := rfl
      have hbody : isograph.kem.ct_equal_ct_loop.body ⟨left, right⟩ acc =
          ok (cont (⟨Slice.from xs hleft, Slice.from ys hright⟩, xorOr acc x y)) := by
        simp only [isograph.kem.ct_equal_ct_loop.body, xorOr,
          core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
          hn, hn', Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hxor, lift]
      unfold isograph.kem.ct_equal_ct_loop
      rw [loop.eq_1]
      dsimp only
      rw [hbody, Aeneas.Std.bind_ok]
      exact ih ys _ _ _ (Slice.from_val _ _) (Slice.from_val _ _)

private theorem initial_acc (left right : Slice U8) :
    core.U8.Insts.CoreConvertFromBool.from (Slice.len left != Slice.len right) =
      ok (if left.val.length = right.val.length then 0#u8 else 1#u8) := by
  have he : Slice.len left = Slice.len right ↔ left.val.length = right.val.length := by
    constructor
    · intro h
      simpa only [Slice.len_val] using congrArg UScalar.val h
    · intro h
      apply UScalar.eq_of_val_eq
      simpa only [Slice.len_val] using h
  by_cases h : left.val.length = right.val.length
  · have hb : (Slice.len left != Slice.len right) = false := by
      rw [he.mpr h]
      simp
    rw [hb, ite_eq_left h]
    rfl
  · have hn : Slice.len left ≠ Slice.len right := fun heq => h (he.mp heq)
    have hb : (Slice.len left != Slice.len right) = true := bne_iff_ne.mpr hn
    rw [hb, ite_eq_right h]
    rfl

private theorem folded_equality (xs ys : List U8) :
    equalFold xs ys (if xs.length = ys.length then 0#u8 else 1#u8) = 0#u8 ↔ xs = ys := by
  rw [equalFold_zero]
  by_cases h : xs.length = ys.length
  · simp [h, zip_all_eq xs ys h]
  · have hn : xs ≠ ys := fun he => h (congrArg List.length he)
    simp [h, hn]

theorem ct_equal_ct_equiv (left right : Slice U8) :
    isograph.kem.ct_equal_ct left right = ok (if left = right then 255#u8 else 0#u8) := by
  have hlen (s : Slice U8) : core.slice.Slice.len s = ok (Slice.len s) := rfl
  have hi (s : Slice U8) : core.slice.Slice.iter s = ok s := by
    exact Aeneas.Std.bind_ok s ok
  have hz :
      core.iter.traits.iterator.Iterator.zip.default
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8)
        (core.iter.traits.collect.IntoIterator.Blanket
          (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8)) left right =
          ok ⟨left,right⟩ := by
    simp only [core.iter.traits.iterator.Iterator.zip.default,
      core.iter.traits.collect.IntoIterator.Blanket, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      core.iter.adapters.zip.Zip.new, Aeneas.Std.bind_ok, bind_tc_ok]
  unfold isograph.kem.ct_equal_ct
  simp only [hlen, Aeneas.Std.bind_ok, bind_tc_ok, initial_acc, hi, hz,
    equal_loop_eq left.val right.val _ _ _ rfl rfl, core.U32.Insts.CoreConvertFromU8.from,
    core.num.U32.wrapping_neg, rust_primitives.arithmetic.wrapping_sub_u32, shiftRightWord,
    core.num.U8.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u8, lift, black_box_identity]
  let folded := equalFold left.val right.val (if left.val.length = right.val.length then 0#u8 else 1#u8)
  let w := folded.bv.setWidth 32
  let finish (v : BitVec 32) : U8 :=
    let narrowed : BitVec 8 := v.setWidth 8 - 1
    ⟨narrowed⟩
  change ok (finish ((w ||| (0-w)).ushiftRight 31)) = _
  have he : w = 0 ↔ left = right := by
    have hb : w = 0 ↔ folded = 0#u8 := by
      constructor
      · intro hz
        have hv := congrArg BitVec.toNat hz
        unfold w at hv
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (folded.bv.isLt.trans (by decide))] at hv
        exact U8.bv_eq_imp_eq _ _ (BitVec.eq_of_toNat_eq hv)
      · intro h
        simp [w, h]
    rw [hb]
    exact (folded_equality _ _).trans (Slice.eq_iff left right).symm
  rw [nonzero_shift (w := 32) (by decide)]
  by_cases h : left = right
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun hz => h (he.mp hz)), ite_eq_right h]; rfl

end IsographVerification
