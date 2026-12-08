module

public import IsographCore.Extraction
public import Formal.FixedWeight
import all Formal.FixedWeight
import all Aeneas.Std.Scalar.OverflowingOps.Add
import Mathlib.Tactic

public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM WP ControlFlow

namespace IsographVerification

def leanU64 (x : U64) : UInt64 := ⟨x.bv⟩
def leanU32 (x : U32) : UInt32 := ⟨x.bv⟩

private theorem u64_to_u128 (x : U64) :
    (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact x.bv.isLt.trans (by decide)

private theorem u32_to_u128 (x : U32) :
    (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact x.bv.isLt.trans (by decide)

@[step] private theorem shr128_64 (x : U128) :
    (x >>> 64#i32) ⦃ y => y.val = x.val / (2^64) ⦄ := by
  change WP.spec (ok (⟨x.bv.ushiftRight 64⟩ : U128)) _
  simp only [WP.spec_ok, UScalar.val]
  change (x.bv >>> (64 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem limb_product_bound (u : U64) (b : U32) :
    u.val * b.val ≤ U128.max := by
  have h := Nat.mul_le_mul u.bv.isLt.le b.bv.isLt.le
  exact h.trans (by rw [U128.max_eq]; decide)

theorem mul_shift_192_equiv (u0 u1 u2 : U64) (b : U32) :
    isograph.pke.mul_shift_192 u0 u1 u2 b ⦃ out =>
      out.val = Isograph.joined192 (leanU64 u0) (leanU64 u1) (leanU64 u2) * b.val / 2^192 ⦄ := by
  have h₀ := limb_product_bound u0 b
  have h₁ := limb_product_bound u1 b
  have h₂ := limb_product_bound u2 b
  have ha := Isograph.mulShift192_no_overflow (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)
  change u1.val * b.val + Isograph.carry u0.val b.val 0 < 2^128 ∧
    u2.val * b.val + Isograph.carry u1.val b.val (Isograph.carry u0.val b.val 0) < 2^128 at ha
  unfold isograph.pke.mul_shift_192
  simp only [core.U128.Insts.CoreConvertFromU32.from, core.U128.Insts.CoreConvertFromU64.from,
    Aeneas.Std.bind_ok]
  step as ⟨m0, hm0⟩
  step with shr128_64 as ⟨c0,hc0⟩
  step as ⟨m1, hm1⟩
  step as ⟨s1,hs1⟩
  step with shr128_64 as ⟨c1,hc1⟩
  step as ⟨m2, hm2⟩
  step as ⟨s2,hs2⟩
  step with shr128_64 as ⟨out,hout⟩
  simp only [WP.spec_ok, UScalar.cast_val_eq]
  have hchain := Isograph.mulShift192_eq (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)
  change (Isograph.mulShift192 (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)).toNat =
    Isograph.joined192 (leanU64 u0) (leanU64 u1) (leanU64 u2) * b.val / 2^192 at hchain
  rw [← hchain]
  simp only [Isograph.mulShift192, UInt32.toNat_ofNat, Isograph.carry, Nat.add_zero]
  simp_all only [u64_to_u128, u32_to_u128]
  all_goals rfl

theorem mul_shift_192_lt (u0 u1 u2 : U64) (b : U32) (hb : 0 < b.val) :
    isograph.pke.mul_shift_192 u0 u1 u2 b ⦃ out => out.val < b.val ⦄ := by
  apply WP.spec_mono (mul_shift_192_equiv u0 u1 u2 b)
  intro y hy
  rw [hy]
  change Isograph.joined192 (leanU64 u0) (leanU64 u1) (leanU64 u2) * (leanU32 b).toNat / 2^192 <
    (leanU32 b).toNat
  rw [← Isograph.mulShift192_eq (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)]
  exact UInt32.lt_iff_toNat_lt.mp
    (Isograph.mulShift192_lt (leanU64 u0) (leanU64 u1) (leanU64 u2) (leanU32 b)
      (UInt32.lt_iff_toNat_lt.mpr hb))


private def barrelRound (bit : U32) (k : Nat) (v : U64) : U64 :=
  let flag : BitVec 64 := ((bit.bv.ushiftRight k) &&& 1).setWidth 64
  let mask : BitVec 64 := 0 - flag
  ⟨(v.bv.shiftLeft (2^k) &&& mask) ||| (v.bv &&& ~~~mask)⟩

private theorem one_usize_to_u32 :
    core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 1#usize =
      ok (.Ok 1#u32) := by
  unfold core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  have hlo : ¬1#usize < UScalar.cast .Usize core.num.U32.MIN := by
    change ¬ (1 : Nat) < _
    rw [UScalar.cast_val_eq]
    change ¬ (1 : Nat) < 0 % _
    simp
  have hhi : ¬1#usize > UScalar.cast .Usize core.num.U32.MAX := by
    change ¬ (1 : Nat) > _
    rw [UScalar.cast_val_eq]
    change ¬ (1 : Nat) > 4294967295 % (2 ^ System.Platform.numBits)
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [lift, Aeneas.Std.bind_ok, ite_eq_right hhi, ite_eq_right hlo]
  have hcast : UScalar.cast .U32 1#usize = 1#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simp
  rw [hcast]

private theorem next_u32_in_range (lo hi : U32) (h : lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.U32.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
      ok (core.option.Option.Some lo, ⟨(UScalar.overflowing_add lo 1#u32).1, hi⟩) := by
  have hc : compare lo.val hi.val = .lt := Nat.compare_eq_lt.mpr h
  have ho := UScalar.overflowing_add_eq lo 1#u32
  rw [ite_eq_right (show ¬lo.val + (1#u32 : U32).val > UScalar.max .U32 by
    have hb := hi.hBounds
    scalar_tac)] at ho
  simp only [core.IteratorRange.next, core.U32.Insts.CoreIterRangeStep,
    core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, hc, Aeneas.Std.bind_ok,
    core.U32.Insts.CoreCloneClone, core.U32.Insts.CoreCloneClone.clone,
    core.U32.Insts.CoreIterRangeStep.forward_checked, one_usize_to_u32,
    core.num.U32.checked_add, core.num.U32.overflowing_add, rust_primitives.arithmetic.overflowing_add_u32,
    ho.2, Bool.false_eq_true, ite_false, ite_true, Aeneas.Std.uncurry]
  all_goals rfl

private theorem next_u32_at_end (lo hi : U32) (h : ¬lo.val < hi.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.U32.Insts.CoreIterRangeStep ⟨lo, hi⟩ =
      ok (core.option.Option.None, ⟨lo, hi⟩) := by
  simp only [core.IteratorRange.next, core.U32.Insts.CoreIterRangeStep,
    core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, Aeneas.Std.bind_ok,
    Nat.compare_eq_ite_lt, ite_eq_right h]
  by_cases hb : hi.val < lo.val <;> simp [hb] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem barrel_body (k : Nat) (hk : k < 6) (bit : U32) (v : U64) :
    isograph.pke.ct_bit_u64_loop.body bit ⟨⟨BitVec.ofNat 32 k⟩, 6#u32⟩ v =
      ok (cont (⟨⟨BitVec.ofNat 32 (k+1)⟩, 6#u32⟩, barrelRound bit k v)) := by
  let pos : U32 := ⟨BitVec.ofNat 32 k⟩
  have hpos : pos.val = k := Nat.mod_eq_of_lt (by omega)
  have hn := next_u32_in_range pos 6#u32 (by change pos.val < 6; omega)
  let shift : U32 := ⟨BitVec.ofNat 32 (2^k)⟩
  have hpow : (2 : Nat)^k ≤ 32 := Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)
  have hshift : shift.val = 2^k := Nat.mod_eq_of_lt (by omega)
  have hs : (1#u32 <<< pos) = ok shift := by
    change UScalar.shiftLeft (1#u32 : U32) pos.val = _
    rw [hpos, UScalar.shiftLeft, ite_eq_left (show k < UScalarTy.U32.numBits by change k < 32; omega)]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    change ((1 : BitVec 32) <<< k).toNat = shift.val
    rw [BitVec.toNat_shiftLeft, hshift]
    change ((1 : Nat) <<< k) % 2^32 = 2^k
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hr : (bit >>> pos) = ok (⟨bit.bv.ushiftRight k⟩ : U32) := by
    change UScalar.shiftRight bit pos.val = _
    rw [hpos, UScalar.shiftRight, ite_eq_left (show k < UScalarTy.U32.numBits by change k < 32; omega)]
  have hl : (v <<< shift) = ok (⟨v.bv.shiftLeft (2^k)⟩ : U64) := by
    change UScalar.shiftLeft v shift.val = _
    rw [hshift, UScalar.shiftLeft, ite_eq_left (show 2^k < UScalarTy.U64.numBits by change 2^k < 64; omega)]
  have hi : (UScalar.overflowing_add pos 1#u32).1 = (⟨BitVec.ofNat 32 (k+1)⟩ : U32) := by
    have ho := UScalar.overflowing_add_eq pos 1#u32
    rw [ite_eq_right (show ¬pos.val + (1#u32 : U32).val > UScalar.max .U32 by scalar_tac)] at ho
    apply UScalar.eq_of_val_eq
    change (UScalar.overflowing_add pos 1#u32).1.val = (k+1) % 2^32
    rw [ho.1, hpos, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold isograph.pke.ct_bit_u64_loop.body
  rw [hn, Aeneas.Std.bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  simp only [hs, hr, hl, hi, core.U64.Insts.CoreConvertFromU32.from, core.num.U64.wrapping_sub,
    rust_primitives.arithmetic.wrapping_sub_u64, core.hint.black_box, lift, Aeneas.Std.bind_ok]
  rfl

private theorem barrel_done (bit : U32) (v : U64) :
    isograph.pke.ct_bit_u64_loop.body bit ⟨⟨BitVec.ofNat 32 (5+1)⟩, 6#u32⟩ v = ok (done v) := by
  have hn := next_u32_at_end (⟨BitVec.ofNat 32 (5+1)⟩ : U32) 6#u32 (by decide)
  simp only [isograph.pke.ct_bit_u64_loop.body, hn, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]

theorem ct_bit_u64_equiv (bit : U32) :
    isograph.pke.ct_bit_u64 bit = ok ⟨(Isograph.ctBitU64 (leanU32 bit)).toBitVec⟩ := by
  unfold isograph.pke.ct_bit_u64 isograph.pke.ct_bit_u64_loop
  change loop (fun x => isograph.pke.ct_bit_u64_loop.body bit x.1 x.2)
    (⟨⟨BitVec.ofNat 32 0⟩, 6#u32⟩, 1#u64) = _
  rw [loop.eq_1]; dsimp only; rw [barrel_body 0 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 1 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 2 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 3 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 4 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_body 5 (by decide), Aeneas.Std.bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [barrel_done, Aeneas.Std.bind_ok]
  rfl

theorem ct_bit_u64_spec (bit : U32) :
    isograph.pke.ct_bit_u64 bit =
      ok ⟨((1 : UInt64) <<< (leanU32 bit &&& 63).toUInt64).toBitVec⟩ := by
  rw [ct_bit_u64_equiv, Isograph.ctBitU64_spec]

end IsographVerification

