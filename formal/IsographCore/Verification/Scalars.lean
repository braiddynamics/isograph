module

public import IsographCore.Extraction
public import Formal.FieldCT
import all Formal.FieldCT

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace IsographVerification

def byte (x : U8) : UInt8 := ⟨x.bv⟩
def rustByte (x : UInt8) : U8 := ⟨x.toBitVec⟩

theorem black_box_identity {α : Type} (x : α) :
    core.hint.black_box x = ok x := rfl

private theorem shiftLeftByte (x : U8) : (x <<< 1#i32) = ok ⟨x.bv.shiftLeft 1⟩ := rfl
private theorem shiftRightByteOne (x : U8) : (x >>> 1#i32) = ok ⟨x.bv.ushiftRight 1⟩ := rfl
private theorem shiftRightByteFive (x : U8) : (x >>> 5#i32) = ok ⟨x.bv.ushiftRight 5⟩ := rfl
private theorem shiftRightWord (x : U32) : (x >>> 31#i32) = ok ⟨x.bv.ushiftRight 31⟩ := rfl
private theorem shiftRightDoubleWord (x : U64) : (x >>> 63#i32) = ok ⟨x.bv.ushiftRight 63⟩ := rfl

theorem ct_mask_u8_equiv (x : U8) :
    isograph.codec.ct_mask_u8 x = ok (rustByte (Isograph.ctMaskU8 (byte x))) := by
  simp only [isograph.codec.ct_mask_u8, lift, Aeneas.Std.bind_ok, bind_tc_ok, core.num.U8.wrapping_sub,
    rust_primitives.arithmetic.wrapping_sub_u8, black_box_identity]
  rfl

theorem ct_is_zero_u8_equiv (x : U8) :
    isograph.codec.ct_is_zero_u8 x = ok (rustByte (Isograph.ctIsZeroU8 (byte x))) := by
  simp only [isograph.codec.ct_is_zero_u8, core.U32.Insts.CoreConvertFromU8.from,
    core.num.U32.wrapping_neg, rust_primitives.arithmetic.wrapping_sub_u32,
    lift, Aeneas.Std.bind_ok, bind_tc_ok, shiftRightWord, black_box_identity]
  rfl

theorem select_u8_equiv (m a b : U8) :
    isograph.codec.select_u8 m a b = ok (rustByte (Isograph.selectU8 (byte m) (byte a) (byte b))) := by
  simp only [isograph.codec.select_u8, black_box_identity, lift, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

theorem select_u32_equiv (m a b : U32) :
    isograph.pke.select_u32 m a b = ok ⟨(a.bv &&& m.bv) ||| (b.bv &&& ~~~m.bv)⟩ := by
  simp only [isograph.pke.select_u32, lift, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

theorem select_usize_equiv (bit : U8) (yes no : Usize) :
    let mask : BitVec System.Platform.numBits := 0 - (bit.bv &&& 1).setWidth _
    isograph.codec.select_usize bit yes no =
      ok ⟨(yes.bv &&& mask) ||| (no.bv &&& ~~~mask)⟩ := by
  simp only [isograph.codec.select_usize, lift, Aeneas.Std.bind_ok, bind_tc_ok, core.Usize.Insts.CoreConvertFromU8.from,
    core.num.Usize.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_usize, black_box_identity]
  rfl

set_option maxRecDepth 4096 in
theorem gf_mul_ct_equiv (x y : U8) :
    isograph.codec.gf_mul_ct x y = ok (rustByte (Isograph.gfMulCt (byte x) (byte y))) := by
  simp only [isograph.codec.gf_mul_ct, ct_mask_u8_equiv, lift,
    Aeneas.Std.bind_ok, bind_tc_ok, shiftLeftByte, shiftRightByteOne, shiftRightByteFive]
  rfl

theorem gf_mul_ct_range (x y : U8) (hx : byte x < 64) :
    ∃ r : U8, isograph.codec.gf_mul_ct x y = ok r ∧ byte r < 64 := by
  exact ⟨_, gf_mul_ct_equiv x y, Isograph.gfMulCt_lt _ _ hx⟩

theorem gf_inv_ct_equiv (x : U8) :
    isograph.codec.gf_inv_ct x = ok (rustByte (Isograph.gfInvCt (byte x))) := by
  simp only [isograph.codec.gf_inv_ct, gf_mul_ct_equiv, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

theorem gf_inv_ct_zero : isograph.codec.gf_inv_ct 0#u8 = ok 0#u8 := by
  rw [gf_inv_ct_equiv]
  rfl

theorem gf_inv_ct_range (x : U8) (hx : byte x < 64) :
    ∃ r : U8, isograph.codec.gf_inv_ct x = ok r ∧ byte r < 64 := by
  refine ⟨_, gf_inv_ct_equiv x, ?_⟩
  change Isograph.gfInvCt (byte x) < 64
  unfold Isograph.gfInvCt
  repeat' first | apply Isograph.gfMulCt_lt | exact hx

theorem gf_inv_ct_inverse (x : U8) (hx : byte x < 64) :
    (do let y ← isograph.codec.gf_inv_ct x; isograph.codec.gf_mul_ct x y) =
      ok (if x = 0#u8 then 0#u8 else 1#u8) := by
  simp only [gf_inv_ct_equiv, Aeneas.Std.bind_ok, bind_tc_ok, gf_mul_ct_equiv]
  change ok (rustByte (Isograph.gfMulCt (byte x) (Isograph.gfInvCt (byte x)))) = _
  rw [Isograph.gfInvCt_spec _ hx]
  by_cases h : x = 0#u8
  · subst x; rfl
  · have hb : byte x ≠ 0 := fun hz => h (UScalar.eq_equiv_bv_eq _ _ |>.mpr (congrArg UInt8.toBitVec hz))
    simp [hb, h]
    rfl

/-- Values outside the field-byte representation still execute, but preserve high bits in some cases. -/
theorem gf_inv_ct_sixty_five : isograph.codec.gf_inv_ct 65#u8 = ok 65#u8 := by
  rw [gf_inv_ct_equiv]
  rfl

theorem ct_eq_u32_mask_u32_bits (left right : U32) :
    let d := left.bv ^^^ right.bv
    let mask : BitVec 32 := (d ||| (0 - d)).ushiftRight 31 - 1
    isograph.pke.ct_eq_u32_mask_u32 left right = ok ⟨mask⟩ := by
  simp only [isograph.pke.ct_eq_u32_mask_u32, core.num.U32.wrapping_neg,
    core.num.U32.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u32,
    black_box_identity, lift, Aeneas.Std.bind_ok, bind_tc_ok, shiftRightWord]
  rfl

theorem ct_eq_u32_mask_bits (left right : U32) :
    let d : BitVec 64 := (left.bv ^^^ right.bv).setWidth 64
    let mask : BitVec 64 := (d ||| (0 - d)).ushiftRight 63 - 1
    isograph.pke.ct_eq_u32_mask left right = ok ⟨mask⟩ := by
  simp only [isograph.pke.ct_eq_u32_mask, core.U64.Insts.CoreConvertFromU32.from,
    core.num.U64.wrapping_neg, core.num.U64.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u64,
    black_box_identity, lift, Aeneas.Std.bind_ok, bind_tc_ok, shiftRightDoubleWord]
  rfl


private theorem nonzero_shift {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x ||| (0-x)).ushiftRight (w-1) = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst x; simp
  rw [ite_eq_right hx]
  have hpos : 0 < x.toNat := by
    by_contra! h
    exact hx (BitVec.eq_of_toNat_eq (by simpa using Nat.eq_zero_of_le_zero h))
  have hlt := x.isLt
  have hp : 2 ^ w = 2 ^ (w - 1) * 2 := by
    conv_lhs => rw [show w = w-1+1 by omega, pow_succ]
  have hneg : ((0 : BitVec w) - x).toNat = 2 ^ w - x.toNat := by
    rw [BitVec.toNat_sub]
    change (2 ^ w - x.toNat + 0) % 2 ^ w = _
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (x ||| (0-x)).msb = true := by
    rw [BitVec.msb_or, BitVec.msb_eq_decide, BitVec.msb_eq_decide, hneg]
    by_cases h : 2 ^ (w-1) ≤ x.toNat
    · simp [h]
    · have hn : 2 ^ (w-1) ≤ 2 ^ w - x.toNat := by omega
      simp [hn]
  have hhi := (x ||| (0-x)).isLt
  have hlow := BitVec.msb_eq_decide (x ||| (0-x))
  rw [hmsb] at hlow
  have hlo : 2 ^ (w-1) ≤ (x ||| (0-x)).toNat := of_decide_eq_true hlow.symm
  apply BitVec.eq_of_toNat_eq
  have hpow : 0 < 2 ^ (w-1) := by positivity
  have hdiv := (Nat.div_lt_iff_lt_mul hpow).mpr (show (x ||| (0-x)).toNat < 2 * 2^(w-1) by
    rw [Nat.mul_comm, ← hp]; exact hhi)
  have hdivlo : 1 ≤ (x ||| (0-x)).toNat / 2^(w-1) := (Nat.le_div_iff_mul_le hpow).mpr (by simpa only [Nat.one_mul] using hlo)
  change ((x ||| (0-x)) >>> (w-1)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (1 : BitVec w).toNat = 1 by
    change 1 % (2 ^ w) = 1
    exact Nat.mod_eq_of_lt (by omega)]
  omega

theorem ct_eq_u32_mask_u32_equiv (left right : U32) :
    isograph.pke.ct_eq_u32_mask_u32 left right =
      ok (if left = right then 4294967295#u32 else 0#u32) := by
  rw [ct_eq_u32_mask_u32_bits]
  let d : BitVec 32 := left.bv ^^^ right.bv
  let word (v : BitVec 32) : U32 := ⟨v - (1 : BitVec 32)⟩
  change ok (word ((d ||| (0-d)).ushiftRight 31)) = _
  rw [nonzero_shift (w := 32) (by decide)]
  by_cases h : left = right
  · subst right
    simp only [d, BitVec.xor_self, ite_eq_left rfl]
    rfl
  · have hd : d ≠ 0 := by
      intro hd
      exact h (U32.bv_eq_imp_eq _ _ (BitVec.xor_eq_zero_iff.mp hd))
    rw [ite_eq_right hd, ite_eq_right h]
    rfl

theorem ct_eq_u32_mask_equiv (left right : U32) :
    isograph.pke.ct_eq_u32_mask left right =
      ok (if left = right then 18446744073709551615#u64 else 0#u64) := by
  rw [ct_eq_u32_mask_bits]
  let d : BitVec 64 := (left.bv ^^^ right.bv).setWidth 64
  let word (v : BitVec 64) : U64 := ⟨v - (1 : BitVec 64)⟩
  change ok (word ((d ||| (0-d)).ushiftRight 63)) = _
  rw [nonzero_shift (w := 64) (by decide)]
  by_cases h : left = right
  · subst right
    simp only [d, BitVec.xor_self, BitVec.setWidth_zero, ite_eq_left rfl]
    rfl
  · have hd : d ≠ 0 := by
      intro hd0
      have hx := congrArg BitVec.toNat hd0
      unfold d at hx
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ((left.bv ^^^ right.bv).isLt.trans (by decide))] at hx
      have hz : left.bv ^^^ right.bv = 0 := BitVec.eq_of_toNat_eq hx
      exact h (UScalar.eq_equiv_bv_eq _ _ |>.mpr (BitVec.xor_eq_zero_iff.mp hz))
    rw [ite_eq_right hd, ite_eq_right h]
    rfl

theorem ct_lt_bit_bits (left right : Usize) :
    isograph.codec.ct_lt_bit left right =
      ok ⟨((left.bv - right.bv).ushiftRight (UScalarTy.Usize.numBits - 1)).setWidth 8⟩ := by
  let width := System.Platform.numBits
  have hwidth : core.num.Usize.BITS = (⟨BitVec.ofNat 32 width⟩ : U32) := by
    apply UScalar.eq_of_val_eq
    change (UScalar.ofNatCore width _ : U32).val = width % 2^32
    rw [UScalar.ofNatCore_val_eq]
    exact (Nat.mod_eq_of_lt (by
      rcases System.Platform.numBits_eq with h | h <;> simp [width, h])).symm
  have hsub : (core.num.Usize.BITS - 1#u32) =
      ok (⟨BitVec.ofNat 32 (width - 1)⟩ : U32) := by
    change UScalar.sub core.num.Usize.BITS 1#u32 = _
    rw [hwidth]
    rcases System.Platform.numBits_eq with h | h
    · change width = 32 at h
      rw [h]; rfl
    · change width = 64 at h
      rw [h]; rfl
  have hshift (x : Usize) : (x >>> (⟨BitVec.ofNat 32 (width - 1)⟩ : U32)) =
      ok (⟨x.bv.ushiftRight (width - 1)⟩ : Usize) := by
    change UScalar.shiftRight_UScalar _ _ = _
    unfold UScalar.shiftRight_UScalar
    have hval : (⟨BitVec.ofNat 32 (width - 1)⟩ : U32).val = width - 1 := by
      change (width - 1) % 2^32 = _
      rcases System.Platform.numBits_eq with h | h
      · change width = 32 at h
        rw [h]
      · change width = 64 at h
        rw [h]
    rw [hval, UScalar.shiftRight]
    have hpos : width - 1 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [width, h]
    rw [ite_eq_left hpos]
  simp only [isograph.codec.ct_lt_bit, hsub, hshift, core.num.Usize.wrapping_sub,
    rust_primitives.arithmetic.wrapping_sub_usize, Aeneas.Std.bind_ok, bind_tc_ok]
  rfl

/-- The sign of the wrapping difference compares two values in the lower half of the word. -/
theorem ct_lt_bit_bounded (left right : Usize)
    (hl : left.val < 2 ^ (UScalarTy.Usize.numBits - 1))
    (hr : right.val < 2 ^ (UScalarTy.Usize.numBits - 1)) :
    isograph.codec.ct_lt_bit left right = ok (if left.val < right.val then 1#u8 else 0#u8) := by
  rw [ct_lt_bit_bits]
  let w := System.Platform.numBits
  let half := 2 ^ (w - 1)
  have hp : 2 ^ w = 2 * half := by
    have hw : 0 < w := by
      rcases System.Platform.numBits_eq with h | h <;> simp [w, UScalarTy.numBits, h]
    conv_lhs => rw [show w = w - 1 + 1 by omega, pow_succ, Nat.mul_comm]
  change left.val < half at hl
  change right.val < half at hr
  have hhalf : 0 < half := Nat.two_pow_pos _
  have hd : (left.bv - right.bv).toNat = (2 * half + left.val - right.val) % (2 * half) := by
    rw [BitVec.toNat_sub]
    change (2 ^ w - right.val + left.val) % (2 ^ w) = _
    rw [hp]
    have he : 2 * half - right.val + left.val = 2 * half + left.val - right.val := by omega
    exact congrArg (· % (2 * half)) he
  have hv : ((left.bv - right.bv).ushiftRight (w - 1)).toNat =
      (left.bv - right.bv).toNat / half := by
    change ((left.bv - right.bv) >>> (w - 1)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : left.val < right.val
  · have hm : (left.bv - right.bv).toNat = 2 * half + left.val - right.val := by
      rw [hd, Nat.mod_eq_of_lt (by omega)]
    have hd' : (left.bv - right.bv).toNat / half = 1 := by
      apply Nat.eq_of_le_of_lt_succ
      · exact (Nat.le_div_iff_mul_le hhalf).mpr (by omega)
      · exact (Nat.div_lt_iff_lt_mul hhalf).mpr (by omega)
    rw [ite_eq_left h]
    congr 1
    apply UScalar.eq_of_val_eq
    change (((left.bv - right.bv).ushiftRight (w - 1)).setWidth 8).toNat = 1
    rw [BitVec.toNat_setWidth, hv, hd']
  · have hm : (left.bv - right.bv).toNat = left.val - right.val := by
      have he : 2 * half + left.val - right.val = (left.val - right.val) + 1 * (2 * half) := by omega
      rw [hd, he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd' : (left.bv - right.bv).toNat / half = 0 := Nat.div_eq_of_lt (by omega)
    rw [ite_eq_right h]
    congr 1
    apply UScalar.eq_of_val_eq
    change (((left.bv - right.bv).ushiftRight (w - 1)).setWidth 8).toNat = 0
    rw [BitVec.toNat_setWidth, hv, hd']

theorem ct_lt_bit_berlekamp (step nsym eraseCount : Nat) (left right : Usize)
    (hleft : left.val = step) (hright : right.val = nsym - eraseCount)
    (hl : left.val < 2 ^ (UScalarTy.Usize.numBits - 1))
    (hr : right.val < 2 ^ (UScalarTy.Usize.numBits - 1)) :
    isograph.codec.ct_lt_bit left right =
      ok (if step + eraseCount < nsym then 1#u8 else 0#u8) := by
  rw [ct_lt_bit_bounded left right hl hr, hleft, hright]
  simp only [Isograph.berlekamp_guard_equiv]

end IsographVerification

