module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

public section

open Polynomial Module
open scoped BigOperators

namespace Isograph

@[expose] def ctMaskU8 (bit : UInt8) : UInt8 := 0 - (bit &&& 1)

@[expose] def ctIsZeroU8 (value : UInt8) : UInt8 :=
  let v := value.toUInt32
  (((v ||| (0 - v)) >>> 31).toUInt8) ^^^ 1

@[expose] def selectU8 (mask yes no : UInt8) : UInt8 :=
  (yes &&& mask) ||| (no &&& ~~~mask)

private def xtime (x : UInt8) : UInt8 :=
  ((x <<< 1) ^^^ ((0x43 : UInt8) &&& ctMaskU8 (x >>> 5))) &&& 0x3F

/-- The six Rust accumulator rounds, with the final shift omitted. -/
def gfMulCt (x y : UInt8) : UInt8 :=
  let acc := (0 : UInt8) ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  let acc := acc ^^^ (x &&& ctMaskU8 y)
  let x := xtime x
  let y := y >>> 1
  acc ^^^ (x &&& ctMaskU8 y)

def gfInvCt (x : UInt8) : UInt8 :=
  let x2 := gfMulCt x x
  let x4 := gfMulCt x2 x2
  let x8 := gfMulCt x4 x4
  let x16 := gfMulCt x8 x8
  let x32 := gfMulCt x16 x16
  gfMulCt (gfMulCt (gfMulCt (gfMulCt x2 x4) x8) x16) x32

-- Evaluate closed finite propositions in the kernel.
private theorem allBytes (P : UInt8 → Prop)
    (h : ∀ i : Fin 256, P (UInt8.ofNat i.val)) (x : UInt8) : P x := by
  simpa using h ⟨x.toNat, x.toNat_lt⟩

set_option maxRecDepth 4096 in
theorem ctMaskU8_spec (bit : UInt8) :
    ctMaskU8 bit = if bit &&& 1 = 0 then 0 else 255 :=
  allBytes (fun a => ctMaskU8 a = if a &&& 1 = 0 then 0 else 255) (by decide +kernel) bit

set_option maxRecDepth 4096 in
theorem ctIsZeroU8_spec (value : UInt8) :
    ctIsZeroU8 value = if value = 0 then 1 else 0 :=
  allBytes (fun a => ctIsZeroU8 a = if a = 0 then 1 else 0) (by decide +kernel) value

theorem selectU8_spec (mask yes no : UInt8) (i : Fin 8) :
    (selectU8 mask yes no).toBitVec.getLsbD i.val =
      if mask.toBitVec.getLsbD i.val then yes.toBitVec.getLsbD i.val
      else no.toBitVec.getLsbD i.val := by
  simp only [selectU8, UInt8.toBitVec_or, UInt8.toBitVec_and, UInt8.toBitVec_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt]
  cases mask.toBitVec.getLsbD i.val <;> simp

theorem selectU8_ctMaskU8 (bit yes no : UInt8) :
    selectU8 (ctMaskU8 bit) yes no = if bit &&& 1 = 0 then no else yes := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [selectU8_spec (i := ⟨i, hi⟩)]
  have h₀ : ∀ j : Fin 8, (0 : UInt8).toBitVec.getLsbD j.val = false := by decide
  have h₁ : ∀ j : Fin 8, (255 : UInt8).toBitVec.getLsbD j.val = true := by decide
  by_cases h : bit &&& 1 = 0
  · simp only [ctMaskU8_spec, ite_eq_left h, h₀ ⟨i, hi⟩, Bool.false_eq_true, ite_false]
  · simp only [ctMaskU8_spec, ite_eq_right h, h₁ ⟨i, hi⟩, ite_true]

theorem berlekamp_guard_equiv (step nsym erase_count : ℕ) :
    step + erase_count < nsym ↔ step < nsym - erase_count := by omega

@[expose] noncomputable def primPoly : Polynomial (ZMod 2) := X ^ 6 + X + 1

private theorem primPoly_degree : primPoly.natDegree = 6 := by
  unfold primPoly
  compute_degree; norm_num

private theorem primPoly_monic : primPoly.Monic := by
  show primPoly.leadingCoeff = 1
  rw [leadingCoeff, primPoly_degree]
  simp [primPoly, coeff_X_pow, coeff_X, coeff_one]

private theorem small_frobenius_coprime (d : ℕ) (hd : 0 < d) (hd' : d ≤ 3) :
    IsCoprime primPoly (X ^ Nat.card (ZMod 2) ^ d - X) := by
  have hc : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
  have htwo : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  rw [hc, sub_eq_add_neg, CharTwo.neg_eq]
  interval_cases d
  · refine ⟨1, X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    unfold primPoly
    ring_nf
    simp [htwo]
  · refine ⟨X ^ 3 + X ^ 2 + 1, X ^ 5 + X ^ 4 + X + 1, ?_⟩
    unfold primPoly
    ring_nf
    simp [htwo]
  · refine ⟨X ^ 6 + X ^ 4 + X ^ 3 + X + 1, X ^ 4 + X ^ 2 + X, ?_⟩
    unfold primPoly
    ring_nf
    simp [htwo]

theorem primPoly_irreducible : Irreducible primPoly := by
  have hu : ¬ IsUnit primPoly :=
    Polynomial.not_isUnit_of_natDegree_pos _ (by rw [primPoly_degree]; decide)
  apply (Polynomial.irreducible_iff_lt_natDegree_lt primPoly_monic.ne_zero hu).mpr
  · intro q _ hq hdvd
    simp only [Finset.mem_Ioc, primPoly_degree] at hq
    obtain ⟨f, hf, hfq⟩ := Polynomial.exists_irreducible_of_natDegree_pos hq.1
    have hfd : f.natDegree ≤ 3 :=
      (Polynomial.natDegree_le_of_dvd hfq (Polynomial.ne_zero_of_natDegree_gt hq.1)).trans hq.2
    have hpow := (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl f.natDegree)
    exact hf.not_isUnit
      ((small_frobenius_coprime f.natDegree hf.natDegree_pos hfd).isUnit_of_dvd' (hfq.trans hdvd) hpow)

abbrev GF64Quot := AdjoinRoot primPoly

instance : Fact (Irreducible primPoly) := ⟨primPoly_irreducible⟩

theorem primPoly_span_maximal :
    (Ideal.span {primPoly} : Ideal (Polynomial (ZMod 2))).IsMaximal := inferInstance

noncomputable instance : Field GF64Quot := inferInstanceAs (Field (AdjoinRoot primPoly))

private noncomputable def θ : GF64Quot := AdjoinRoot.root primPoly

private theorem theta_six : θ ^ 6 = θ + 1 := by
  have h : θ ^ 6 + θ + 1 = 0 := by
    change AdjoinRoot.mk primPoly X ^ 6 + AdjoinRoot.mk primPoly X + 1 = 0
    rw [← map_pow, ← map_add, ← map_one (AdjoinRoot.mk primPoly), ← map_add]
    exact AdjoinRoot.mk_self
  have hh : θ ^ 6 + (θ + 1) = 0 := by rwa [← add_assoc]
  let : CharP GF64Quot 2 := charP_of_injective_ringHom (AdjoinRoot.of primPoly).injective 2
  exact (eq_neg_of_add_eq_zero_left hh).trans (CharTwo.neg_eq _)

private def bitFlag (x i : UInt8) : Bool := x.toBitVec.getLsbD i.toNat

private def boolCoeff (b : Bool) : ZMod 2 := if b then 1 else 0

private def bitCoeff (x i : UInt8) : ZMod 2 := boolCoeff (bitFlag x i)

private theorem bitFlag_xor (x y i : UInt8) :
    bitFlag (x ^^^ y) i = xor (bitFlag x i) (bitFlag y i) := by
  simp [bitFlag, UInt8.toBitVec_xor, BitVec.getLsbD_xor]

private theorem coeff_xor (x y i : UInt8) :
    bitCoeff (x ^^^ y) i = bitCoeff x i + bitCoeff y i := by
  unfold bitCoeff
  rw [bitFlag_xor]
  cases bitFlag x i <;> cases bitFlag y i <;> decide

private noncomputable def ofCoeff : ZMod 2 →+* GF64Quot := AdjoinRoot.of primPoly

noncomputable def encodeByte (x : UInt8) : GF64Quot :=
  ofCoeff (bitCoeff x 0) + ofCoeff (bitCoeff x 1) * θ + ofCoeff (bitCoeff x 2) * θ ^ 2 +
    ofCoeff (bitCoeff x 3) * θ ^ 3 + ofCoeff (bitCoeff x 4) * θ ^ 4 +
    ofCoeff (bitCoeff x 5) * θ ^ 5

private theorem encodeByte_xor (x y : UInt8) :
    encodeByte (x ^^^ y) = encodeByte x + encodeByte y := by
  simp only [encodeByte, coeff_xor, map_add]
  ring

private theorem encodeByte_zero : encodeByte 0 = 0 := by
  simp [encodeByte, bitCoeff, bitFlag, boolCoeff]

private theorem encodeByte_one : encodeByte 1 = 1 := by
  simp [encodeByte, bitCoeff, bitFlag, boolCoeff]

set_option maxRecDepth 4096 in
private theorem mask_zero_iff (y : UInt8) : y &&& 1 = 0 ↔ bitFlag y 0 = false :=
  allBytes (fun a => a &&& 1 = 0 ↔ bitFlag a 0 = false) (by decide +kernel) y

private theorem encodeByte_mask (x y : UInt8) :
    encodeByte (x &&& ctMaskU8 y) = encodeByte x * ofCoeff (bitCoeff y 0) := by
  have h := selectU8_ctMaskU8 y x 0
  have hs : selectU8 (ctMaskU8 y) x 0 = x &&& ctMaskU8 y := by
    apply UInt8.toBitVec_inj.mp
    simp [selectU8]
  rw [hs] at h
  simp only [mask_zero_iff] at h
  rw [h]
  cases hb : bitFlag y 0 <;> simp [hb, bitCoeff, boolCoeff, encodeByte_zero]

set_option maxRecDepth 4096 in
private theorem bitCoeff_shift (x : UInt8) :
    bitCoeff (x >>> 1) 0 = bitCoeff x 1 ∧ bitCoeff (x >>> 1) 1 = bitCoeff x 2 ∧
    bitCoeff (x >>> 1) 2 = bitCoeff x 3 ∧ bitCoeff (x >>> 1) 3 = bitCoeff x 4 ∧
    bitCoeff (x >>> 1) 4 = bitCoeff x 5 :=
  allBytes (fun x =>
    bitCoeff (x >>> 1) 0 = bitCoeff x 1 ∧ bitCoeff (x >>> 1) 1 = bitCoeff x 2 ∧
    bitCoeff (x >>> 1) 2 = bitCoeff x 3 ∧ bitCoeff (x >>> 1) 3 = bitCoeff x 4 ∧
    bitCoeff (x >>> 1) 4 = bitCoeff x 5) (by decide +kernel) x

set_option maxRecDepth 4096 in
private theorem xtime_bits (x : UInt8) :
    bitFlag (xtime x) 0 = bitFlag x 5 ∧
    bitFlag (xtime x) 1 = xor (bitFlag x 0) (bitFlag x 5) ∧
    bitFlag (xtime x) 2 = bitFlag x 1 ∧
    bitFlag (xtime x) 3 = bitFlag x 2 ∧
    bitFlag (xtime x) 4 = bitFlag x 3 ∧
    bitFlag (xtime x) 5 = bitFlag x 4 :=
  allBytes (fun x =>
    bitFlag (xtime x) 0 = bitFlag x 5 ∧
    bitFlag (xtime x) 1 = xor (bitFlag x 0) (bitFlag x 5) ∧
    bitFlag (xtime x) 2 = bitFlag x 1 ∧
    bitFlag (xtime x) 3 = bitFlag x 2 ∧
    bitFlag (xtime x) 4 = bitFlag x 3 ∧
    bitFlag (xtime x) 5 = bitFlag x 4) (by decide +kernel) x

private theorem encodeByte_xtime (x : UInt8) : encodeByte (xtime x) = encodeByte x * θ := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := xtime_bits x
  have h (a b : Bool) : boolCoeff (xor a b) = boolCoeff a + boolCoeff b := by
    cases a <;> cases b <;> decide
  simp only [encodeByte, bitCoeff, h₀, h₁, h₂, h₃, h₄, h₅, h, map_add]
  calc
    _ = ofCoeff (boolCoeff (bitFlag x 0)) * θ + ofCoeff (boolCoeff (bitFlag x 1)) * θ ^ 2 +
        ofCoeff (boolCoeff (bitFlag x 2)) * θ ^ 3 + ofCoeff (boolCoeff (bitFlag x 3)) * θ ^ 4 +
        ofCoeff (boolCoeff (bitFlag x 4)) * θ ^ 5 +
        ofCoeff (boolCoeff (bitFlag x 5)) * (θ + 1) := by ring
    _ = _ := by rw [← theta_six]; ring

private theorem encodeByte_mul_ct (x y : UInt8) :
    encodeByte (gfMulCt x y) = encodeByte x * encodeByte y := by
  simp only [gfMulCt, encodeByte_xor, encodeByte_zero, zero_add, encodeByte_mask,
    encodeByte_xtime]
  simp only [(bitCoeff_shift _).1, (bitCoeff_shift _).2.1, (bitCoeff_shift _).2.2.1,
    (bitCoeff_shift _).2.2.2.1, (bitCoeff_shift _).2.2.2.2]
  conv_rhs => arg 2; rw [encodeByte]
  ring

@[expose] def GF64Bits := Fin 64

@[expose] def gf64Byte (x : GF64Bits) : UInt8 := UInt8.ofNat (show Fin 64 from x).val

private theorem byte_lt (x : GF64Bits) : gf64Byte x < 64 := by
  change UInt8.ofNat (show Fin 64 from x).val < UInt8.ofNat 64
  exact (UInt8.lt_ofNat_iff (by decide)).mpr (by
    rw [UInt8.toNat_ofNat_of_lt' ((show Fin 64 from x).isLt.trans (by decide))]
    exact (show Fin 64 from x).isLt)

private theorem byte_injective : Function.Injective gf64Byte := by
  intro x y h
  apply Fin.ext
  have h' := congrArg UInt8.toNat h
  change (UInt8.ofNat (show Fin 64 from x).val).toNat =
    (UInt8.ofNat (show Fin 64 from y).val).toNat at h'
  rwa [UInt8.toNat_ofNat_of_lt' ((show Fin 64 from x).isLt.trans (by decide)),
    UInt8.toNat_ofNat_of_lt' ((show Fin 64 from y).isLt.trans (by decide))] at h'

private def coeffs (x : Fin 64) (i : Fin 6) : ZMod 2 := bitCoeff (gf64Byte x) (UInt8.ofNat i.val)

set_option maxRecDepth 4096 in
private theorem high_bits_zero (x : UInt8) (hx : x < 64) :
    x.toBitVec.getLsbD 6 = false ∧ x.toBitVec.getLsbD 7 = false :=
  allBytes (fun a => a < 64 → a.toBitVec.getLsbD 6 = false ∧ a.toBitVec.getLsbD 7 = false)
    (by decide +kernel) x hx

private theorem coeffs_injective : Function.Injective coeffs := by
  intro x y h
  apply byte_injective
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hsmall : i < 6
  · have hinj : Function.Injective boolCoeff := by decide
    have hbit := hinj (congrFun h ⟨i, hsmall⟩)
    simpa [bitFlag, UInt8.toNat_ofNat_of_lt' (hsmall.trans (by decide : 6 < UInt8.size))]
      using hbit
  · obtain ⟨hx₆, hx₇⟩ := high_bits_zero _ (byte_lt x)
    obtain ⟨hy₆, hy₇⟩ := high_bits_zero _ (byte_lt y)
    have hlast : i = 6 ∨ i = 7 := by omega
    rcases hlast with rfl | rfl
    · exact hx₆.trans hy₆.symm
    · exact hx₇.trans hy₇.symm

private noncomputable def coeffEquiv : Fin 64 ≃ (Fin 6 → ZMod 2) :=
  Equiv.ofBijective coeffs ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨coeffs_injective, by simp⟩)

private noncomputable def quotientBasis : Basis (Fin 6) (ZMod 2) GF64Quot :=
  (AdjoinRoot.powerBasis' primPoly_monic).basis.reindex (finCongr primPoly_degree)

private theorem quotientBasis_apply (i : Fin 6) : quotientBasis i = θ ^ i.val := by
  simp only [quotientBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

noncomputable def byteEquiv : GF64Bits ≃ GF64Quot :=
  coeffEquiv.trans quotientBasis.equivFun.symm.toEquiv

private theorem byteEquiv_apply (x : GF64Bits) : byteEquiv x = encodeByte (gf64Byte x) := by
  change quotientBasis.equivFun.symm (coeffs x) = _
  rw [Basis.equivFun_symm_apply]
  simp only [quotientBasis_apply, Algebra.smul_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ofCoeff (bitCoeff (gf64Byte x) 0) * θ ^ 0 + _ = _
  simp [coeffs, encodeByte, ofCoeff, AdjoinRoot.algebraMap_eq]
  ring

noncomputable instance : Field GF64Bits := byteEquiv.field

noncomputable def gf64Equiv : GF64Bits ≃+* GF64Quot := byteEquiv.ringEquiv

private def ofByte (b : UInt8) (h : b < 64) : GF64Bits :=
  ⟨b.toNat, (UInt8.lt_ofNat_iff (by decide)).mp h⟩

private theorem byte_ofByte (b : UInt8) (h : b < 64) : gf64Byte (ofByte b h) = b :=
  UInt8.ofNat_toNat

private theorem xor_lt (x y : UInt8) (hx : x < 64) (hy : y < 64) : x ^^^ y < 64 := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_xor]
  exact Nat.xor_lt_two_pow (n := 6) hx hy

private theorem mask_lt (x y : UInt8) (hx : x < 64) : x &&& y < 64 := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_left hx

private theorem xtime_lt (x : UInt8) : xtime x < 64 := by
  unfold xtime
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_and]
  exact Nat.and_lt_two_pow _ (n := 6) (by decide)

private theorem gfMulCt_lt (x y : UInt8) (hx : x < 64) : gfMulCt x y < 64 := by
  unfold gfMulCt
  dsimp only
  repeat' first
    | exact xtime_lt _
    | apply xor_lt
    | apply mask_lt
    | exact hx
    | decide

theorem gf64_add_xor (x y : GF64Bits) : gf64Byte (x + y) = gf64Byte x ^^^ gf64Byte y := by
  let z := ofByte (gf64Byte x ^^^ gf64Byte y) (xor_lt _ _ (byte_lt x) (byte_lt y))
  have hz : gf64Byte z = gf64Byte x ^^^ gf64Byte y := byte_ofByte _ _
  suffices x + y = z by rw [this, hz]
  apply gf64Equiv.injective
  rw [map_add]
  change byteEquiv x + byteEquiv y = byteEquiv z
  simp only [byteEquiv_apply, hz, encodeByte_xor]

theorem gf64_mul_ct (x y : GF64Bits) : gf64Byte (x * y) = gfMulCt (gf64Byte x) (gf64Byte y) := by
  let z := ofByte (gfMulCt (gf64Byte x) (gf64Byte y)) (gfMulCt_lt _ _ (byte_lt x))
  have hz : gf64Byte z = gfMulCt (gf64Byte x) (gf64Byte y) := byte_ofByte _ _
  suffices x * y = z by rw [this, hz]
  apply gf64Equiv.injective
  rw [map_mul]
  change byteEquiv x * byteEquiv y = byteEquiv z
  simp only [byteEquiv_apply, hz, encodeByte_mul_ct]

theorem gf64Equiv_apply (x : GF64Bits) : gf64Equiv x = encodeByte (gf64Byte x) :=
  byteEquiv_apply x

theorem gfMulCt_agrees_quotient (x y : UInt8) :
    encodeByte (gfMulCt x y) = encodeByte x * encodeByte y := encodeByte_mul_ct x y

theorem gfInvCt_zero : gfInvCt 0 = 0 := by decide

theorem gfInvCt_spec (x : UInt8) (hx : x < 64) :
    gfMulCt x (gfInvCt x) = if x = 0 then 0 else 1 := by
  have h : ∀ i : Fin 64,
      gfMulCt (UInt8.ofNat i.val) (gfInvCt (UInt8.ofNat i.val)) =
        if UInt8.ofNat i.val = 0 then 0 else 1 := by decide +kernel
  simpa using h ⟨x.toNat, (UInt8.lt_ofNat_iff (by decide)).mp hx⟩

theorem gfInvCt_agrees_quotient (x : UInt8) (hx : x < 64) :
    encodeByte (gfInvCt x) = (encodeByte x)⁻¹ := by
  by_cases hz : x = 0
  · simp [hz, gfInvCt_zero, encodeByte_zero]
  · apply eq_inv_of_mul_eq_one_right
    rw [← gfMulCt_agrees_quotient, gfInvCt_spec x hx, ite_eq_right hz, encodeByte_one]

end Isograph


