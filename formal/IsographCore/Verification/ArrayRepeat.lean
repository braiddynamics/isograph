module

public import IsographCore.Extraction

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace IsographVerification

set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq

set_option allowUnsafeReducibility true in
attribute [local reducible] core.array.repeat.closure

private theorem repeat_clone_list {α : Type} (clone : core.clone.Clone α) (x : α)
    (hx : clone.clone x = ok x) (k : Nat) :
    ((List.replicate k x).mapM clone.clone : RustM (List α)) = ok (List.replicate k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, hx, ih, pure_tc_eq, bind_tc_ok]

private theorem repeat_worker {α : Type} (clone : core.clone.Clone α) (N : Usize) (x : α)
    (k rest : Nat) (input : Slice α) (hi : input.val = List.replicate (k + rest) x)
    (hrest : rest ≤ Usize.max) :
    rust_primitives.slice.array_from_fn_go
      (core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT N clone) input k =
        ok (List.replicate k x, Slice.from (List.replicate rest x) (by simpa using hrest)) := by
  induction k generalizing rest input with
  | zero =>
    simp only [rust_primitives.slice.array_from_fn_go, List.replicate_zero]
    have he : input = Slice.from (List.replicate rest x) (by simpa using hrest) := by
      apply Slice.ext
      simpa using hi
    rw [he]
  | succ k ih =>
    have hb : rest + 1 ≤ Usize.max := by
      have hp := input.property
      rw [hi, List.length_replicate] at hp
      omega
    have hi' : input.val = List.replicate (k + (rest+1)) x := by
      rwa [show k + (rest+1) = k+1+rest by omega]
    have hworker := ih (rest+1) input hi' hb
    rw [rust_primitives.slice.array_from_fn_go, hworker, Aeneas.Std.bind_ok]
    simp [core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
      rust_primitives.sequence.seq_remove, List.replicate_succ, Aeneas.Std.uncurry]
    rw [← List.replicate_one, ← List.replicate_add, List.replicate_succ]

/-- Array repetition is total when the element clone returns the original value. -/
theorem array_repeat_equiv {α : Type} (clone : core.clone.Clone α) (x : α)
    (hx : clone.clone x = ok x) (N : Usize) :
    core.array.repeat N clone x = ok (Array.repeat N x) := by
  have hN : N.val ≤ Usize.max := by scalar_tac
  have hcreate : rust_primitives.sequence.seq_create clone x N =
      ok (Slice.from (List.replicate N.val x) (by simpa using hN)) := by
    unfold rust_primitives.sequence.seq_create
    split
    · rename_i hz
      simp only [hz, List.replicate_zero]
      apply congrArg ok
      apply Slice.ext
      simp
    · rename_i hn
      rw [repeat_clone_list clone x hx]
      simp only [RustM.match.ok]
      have hsize : N.val - 1 + 1 = N.val := by omega
      have he : List.replicate (N.val-1) x ++ [x] = List.replicate N.val x := by
        rw [← List.replicate_one, ← List.replicate_add, hsize]
      simp [he, hN]
  unfold core.array.repeat rust_primitives.slice.array_from_fn
  rw [hcreate, Aeneas.Std.bind_ok]
  rw [repeat_worker clone N x N.val 0 _ (by simp) (by omega), Aeneas.Std.bind_ok]
  simp [Array.repeat]

end IsographVerification
