module

public import IsographCore.Extraction
import IsographCore.Verification.ArrayRepeat
import all IsographCore.Verification.Sampling

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

@[step] private theorem count_ones_safe (x : U32) :
    core.num.U32.count_ones x ⦃ _ => True ⦄ := by
  let inv (s : core.ops.range.Range U32 × U32) :=
    s.1.«end» = 32#u32 ∧ s.2.val ≤ s.1.start.val
  unfold core.num.U32.count_ones core.num.U32.count_ones_loop
  apply loop.spec_decr_nat (fun s => 32 - s.1.start.val) inv _ _ _
  · rintro ⟨⟨lo, hi⟩, n⟩ ⟨he, hn⟩
    dsimp at he hn
    subst hi
    dsimp only
    unfold core.num.U32.count_ones_loop.body
    by_cases h : lo.val < 32
    · have hnext := next_u32_in_range lo 32#u32 h
      have ho := UScalar.overflowing_add_eq lo 1#u32
      rw [ite_eq_right (show ¬lo.val + (1#u32 : U32).val > UScalar.max .U32 by scalar_tac)] at ho
      simp only [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      step as ⟨q, hq⟩
      simp only [lift, Aeneas.Std.bind_ok]
      split
      · step as ⟨n', hn'⟩
        simp only [inv, ho.1, true_and]
        scalar_tac
      · simp only [WP.spec_ok, inv, ho.1, true_and]
        scalar_tac
    · have hnext := next_u32_at_end lo 32#u32 h
      simp only [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, WP.spec_ok]
  · exact ⟨rfl, Nat.le_refl _⟩

@[step] private theorem rm_mask_loop_safe (symbol mask point : U32) :
    isograph.codec.rm_masks_loop0_loop0 symbol mask point ⦃ _ => True ⦄ := by
  unfold isograph.codec.rm_masks_loop0_loop0
  apply loop.spec_decr_nat (fun s : U32 × U32 => 32 - s.2.val) (fun _ => True) _ _ _
  · rintro ⟨m,p⟩ _
    dsimp only
    unfold isograph.codec.rm_masks_loop0_loop0.body
    split
    · simp only [lift, Aeneas.Std.bind_ok]
      apply WP.spec_bind (count_ones_safe _)
      intro _ _
      step*
    · simp
  · trivial

@[step] theorem rm_masks_loop_safe (masks : Array U32 64#usize) (symbol : U32) :
    isograph.codec.rm_masks_loop0 masks symbol ⦃ _ => True ⦄ := by
  unfold isograph.codec.rm_masks_loop0
  apply loop.spec_decr_nat
    (fun s : Array U32 64#usize × U32 => 64 - s.2.val) (fun _ => True) _ _ _
  · rintro ⟨m,s⟩ _
    dsimp only
    unfold isograph.codec.rm_masks_loop0.body
    split
    · apply WP.spec_bind (rm_mask_loop_safe _ _ _)
      intro mask _
      simp only [lift, Aeneas.Std.bind_ok]
      step*
    · simp
  · trivial

/-- Construction of the complete lookup table returns without panicking. -/
@[step] theorem rm_masks_safe : isograph.codec.RM_MASKS ⦃ _ => True ⦄ := by
  rw [isograph.codec.RM_MASKS, isograph.codec.rm_masks,
    array_repeat_equiv core.U32.Insts.CoreCloneClone 0#u32 rfl, Aeneas.Std.bind_ok]
  exact rm_masks_loop_safe _ _

end IsographVerification
