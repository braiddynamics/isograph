module

public import IsographCore.Extraction

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace IsographVerification

theorem usize_range_increment (lo hi : Usize) (h : lo.val < hi.val) :
    (UScalar.overflowing_add lo 1#usize).1.val = lo.val + 1 ∧
      (UScalar.overflowing_add lo 1#usize).2 = false := by
  have hh := hi.hBounds
  have hb : ¬lo.val + (1#usize : Usize).val > UScalar.max .Usize := by scalar_tac
  have hc := UScalar.overflowing_add_eq lo 1#usize
  rw [ite_eq_right hb] at hc
  simpa using hc

theorem usize_range_next (lo hi : Usize) (h : lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
    ok (core.option.Option.Some lo, ⟨(UScalar.overflowing_add lo 1#usize).1, hi⟩) := by
  have hc : compare lo.val hi.val = .lt := Nat.compare_eq_lt.mpr h
  simp only [core.IteratorRange.next, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hc, Aeneas.Std.bind_ok,
    core.Usize.Insts.CoreCloneClone.clone, core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from, core.convert.From.Blanket.from,
    core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, (usize_range_increment lo hi h).2,
    Bool.false_eq_true, ite_false, ite_true, Aeneas.Std.uncurry]

theorem usize_range_done (lo hi : Usize) (h : ¬lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
    ok (core.option.Option.None, ⟨lo, hi⟩) := by
  simp only [core.IteratorRange.next, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, Aeneas.Std.bind_ok,
    Nat.compare_eq_ite_lt, ite_eq_right h]
  by_cases hb : hi.val < lo.val <;> simp [hb]

end IsographVerification
