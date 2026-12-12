-- Aeneas-style RustM definitions in the hax Lean workspace.
-- Manually reconciled with Rust 9f58526e20e28666259e0b7ed05e37248116e9f9.
-- Preserve the score-clearing model below when refreshing generated code.
-- [isograph]: function definitions
module
public import Aeneas
public import CoreModels
public import IsographCore.Extraction.Types
public import IsographCore.Extraction.FunsExternal
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/- You can remove the following line by using the CLI option `-all-computable`: -/
noncomputable section

namespace isograph

/-- [isograph::codec::RM_BITS]
    Source: 'src/codec.rs', lines 10:0-10:26 -/
@[global_simps, irreducible] def codec.RM_BITS : Std.Usize := 32#usize

/-- [isograph::codec::rm_masks]: loop body 1:
    Source: 'src/codec.rs', lines 116:8-120:9 -/
@[rust_loop_body]
def codec.rm_masks_loop0_loop0.body
  (symbol : Std.U32) (mask : Std.U32) (point : Std.U32) :
  RustM (ControlFlow (Std.U32 × Std.U32) Std.U32)
  := do
  if point < 32#u32
  then
    let i ← lift (symbol &&& point)
    let i1 ← core.num.U32.count_ones i
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← symbol >>> 5#i32
    let bit ← lift (i2 ^^^ i3)
    let i4 ← bit <<< point
    let mask1 ← lift (mask ||| i4)
    let point1 ← point + 1#u32
    ok (cont (mask1, point1))
  else ok (done mask)

/-- [isograph::codec::rm_masks]: loop 1:
    Source: 'src/codec.rs', lines 116:8-120:9 -/
@[rust_loop]
def codec.rm_masks_loop0_loop0
  (symbol : Std.U32) (mask : Std.U32) (point : Std.U32) : RustM Std.U32 := do
  loop
    (fun (mask1, point1) => codec.rm_masks_loop0_loop0.body symbol mask1
      point1)
    (mask, point)

/-- [isograph::codec::rm_masks]: loop body 0:
    Source: 'src/codec.rs', lines 113:4-123:5 -/
@[rust_loop_body]
def codec.rm_masks_loop0.body
  (masks : Array Std.U32 64#usize) (symbol : Std.U32) :
  RustM (ControlFlow ((Array Std.U32 64#usize) × Std.U32) (Array Std.U32
    64#usize))
  := do
  if symbol < 64#u32
  then
    let mask ← codec.rm_masks_loop0_loop0 symbol 0#u32 0#u32
    let i ← lift (UScalar.cast .Usize symbol)
    let a ← Array.update masks i mask
    let symbol1 ← symbol + 1#u32
    ok (cont (a, symbol1))
  else ok (done masks)

/-- [isograph::codec::rm_masks]: loop 0:
    Source: 'src/codec.rs', lines 113:4-123:5 -/
@[rust_loop]
def codec.rm_masks_loop0
  (masks : Array Std.U32 64#usize) (symbol : Std.U32) :
  RustM (Array Std.U32 64#usize)
  := do
  loop
    (fun (masks1, symbol1) => codec.rm_masks_loop0.body masks1 symbol1)
    (masks, symbol)

/-- [isograph::codec::rm_masks]:
    Source: 'src/codec.rs', lines 110:0-125:1 -/
def codec.rm_masks : RustM (Array Std.U32 64#usize) := do
  let masks ← core.array.repeat 64#usize core.U32.Insts.CoreCloneClone 0#u32
  codec.rm_masks_loop0 masks 0#u32

/-- [isograph::codec::RM_MASKS]
    Source: 'src/codec.rs', lines 127:0-127:39 -/
@[global_simps, irreducible]
def codec.RM_MASKS : RustM (Array Std.U32 64#usize) := codec.rm_masks

/-- [isograph::codec::fwht32]: loop body 2:
    Source: 'src/codec.rs', lines 175:12-180:13 -/
@[rust_loop_body]
def codec.fwht32_loop0_loop0_loop0.body
  (width : Std.Usize) (base : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : Array Std.I32 32#usize) :
  RustM (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    32#usize)) (Array Std.I32 32#usize))
  := do
  let (o, iter1) ←
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter
  match o with
  | core.option.Option.None => ok (done values)
  | core.option.Option.Some offset =>
    let i ← base + offset
    let left ← Array.index_usize values i
    let i1 ← base + width
    let i2 ← i1 + offset
    let right ← Array.index_usize values i2
    let i3 ← left + right
    let values1 ← Array.update values i i3
    let i4 ← left - right
    let i5 ← i1 + offset
    let a ← Array.update values1 i5 i4
    ok (cont (iter1, a))

/-- [isograph::codec::fwht32]: loop 2:
    Source: 'src/codec.rs', lines 175:12-180:13 -/
@[rust_loop]
def codec.fwht32_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Array Std.I32 32#usize)
  (width : Std.Usize) (base : Std.Usize) :
  RustM (Array Std.I32 32#usize)
  := do
  loop
    (fun (iter1, values1) => codec.fwht32_loop0_loop0_loop0.body width base
      iter1 values1)
    (iter, values)

/-- [isograph::codec::fwht32]: loop body 1:
    Source: 'src/codec.rs', lines 174:8-182:9 -/
@[rust_loop_body]
def codec.fwht32_loop0_loop0.body
  (width : Std.Usize) (values : Array Std.I32 32#usize) (base : Std.Usize) :
  RustM (ControlFlow ((Array Std.I32 32#usize) × Std.Usize) (Array Std.I32
    32#usize))
  := do
  if base < codec.RM_BITS
  then
    let values1 ←
      codec.fwht32_loop0_loop0_loop0 { start := 0#usize, «end» := width }
        values width base
    let i ← width * 2#usize
    let base1 ← base + i
    ok (cont (values1, base1))
  else ok (done values)

/-- [isograph::codec::fwht32]: loop 1:
    Source: 'src/codec.rs', lines 174:8-182:9 -/
@[rust_loop]
def codec.fwht32_loop0_loop0
  (values : Array Std.I32 32#usize) (width : Std.Usize) (base : Std.Usize) :
  RustM (Array Std.I32 32#usize)
  := do
  loop
    (fun (values1, base1) => codec.fwht32_loop0_loop0.body width values1 base1)
    (values, base)

/-- [isograph::codec::fwht32]: loop body 0:
    Source: 'src/codec.rs', lines 172:4-184:5 -/
@[rust_loop_body]
def codec.fwht32_loop0.body
  (values : Array Std.I32 32#usize) (width : Std.Usize) :
  RustM (ControlFlow ((Array Std.I32 32#usize) × Std.Usize) (Array Std.I32
    32#usize))
  := do
  if width < codec.RM_BITS
  then
    let values1 ← codec.fwht32_loop0_loop0 values width 0#usize
    let width1 ← width * 2#usize
    ok (cont (values1, width1))
  else ok (done values)

/-- [isograph::codec::fwht32]: loop 0:
    Source: 'src/codec.rs', lines 172:4-184:5 -/
@[rust_loop]
def codec.fwht32_loop0
  (values : Array Std.I32 32#usize) (width : Std.Usize) :
  RustM (Array Std.I32 32#usize)
  := do
  loop
    (fun (values1, width1) => codec.fwht32_loop0.body values1 width1)
    (values, width)

/-- [isograph::codec::fwht32]:
    Source: 'src/codec.rs', lines 170:0-185:1 -/
@[reducible]
def codec.fwht32
  (values : Array Std.I32 32#usize) : RustM (Array Std.I32 32#usize) := do
  codec.fwht32_loop0 values 1#usize

/-- [isograph::codec::ct_mask_u8]:
    Source: 'src/decode_ct.rs', lines 60:0-62:1 -/
def codec.ct_mask_u8 (bit : Std.U8) : RustM Std.U8 := do
  let i ← lift (bit &&& 1#u8)
  let i1 ← core.num.U8.wrapping_sub 0#u8 i
  core.hint.black_box i1

/-- [isograph::codec::gf_mul_ct]:
    Source: 'src/decode_ct.rs', lines 14:0-44:1 -/
def codec.gf_mul_ct (x : Std.U8) (y : Std.U8) : RustM Std.U8 := do
  let mask ← codec.ct_mask_u8 y
  let i ← lift (x &&& mask)
  let acc ← lift (0#u8 ^^^ i)
  let i1 ← x >>> 5#i32
  let hi ← codec.ct_mask_u8 i1
  let i2 ← x <<< 1#i32
  let i3 ← lift (67#u8 &&& hi)
  let i4 ← lift (i2 ^^^ i3)
  let x1 ← lift (i4 &&& 63#u8)
  let y1 ← y >>> 1#i32
  let mask1 ← codec.ct_mask_u8 y1
  let i5 ← lift (x1 &&& mask1)
  let acc1 ← lift (acc ^^^ i5)
  let i6 ← x1 >>> 5#i32
  let hi1 ← codec.ct_mask_u8 i6
  let i7 ← x1 <<< 1#i32
  let i8 ← lift (67#u8 &&& hi1)
  let i9 ← lift (i7 ^^^ i8)
  let x2 ← lift (i9 &&& 63#u8)
  let y2 ← y1 >>> 1#i32
  let mask2 ← codec.ct_mask_u8 y2
  let i10 ← lift (x2 &&& mask2)
  let acc2 ← lift (acc1 ^^^ i10)
  let i11 ← x2 >>> 5#i32
  let hi2 ← codec.ct_mask_u8 i11
  let i12 ← x2 <<< 1#i32
  let i13 ← lift (67#u8 &&& hi2)
  let i14 ← lift (i12 ^^^ i13)
  let x3 ← lift (i14 &&& 63#u8)
  let y3 ← y2 >>> 1#i32
  let mask3 ← codec.ct_mask_u8 y3
  let i15 ← lift (x3 &&& mask3)
  let acc3 ← lift (acc2 ^^^ i15)
  let i16 ← x3 >>> 5#i32
  let hi3 ← codec.ct_mask_u8 i16
  let i17 ← x3 <<< 1#i32
  let i18 ← lift (67#u8 &&& hi3)
  let i19 ← lift (i17 ^^^ i18)
  let x4 ← lift (i19 &&& 63#u8)
  let y4 ← y3 >>> 1#i32
  let mask4 ← codec.ct_mask_u8 y4
  let i20 ← lift (x4 &&& mask4)
  let acc4 ← lift (acc3 ^^^ i20)
  let i21 ← x4 >>> 5#i32
  let hi4 ← codec.ct_mask_u8 i21
  let i22 ← x4 <<< 1#i32
  let i23 ← lift (67#u8 &&& hi4)
  let i24 ← lift (i22 ^^^ i23)
  let x5 ← lift (i24 &&& 63#u8)
  let y5 ← y4 >>> 1#i32
  let mask5 ← codec.ct_mask_u8 y5
  let i25 ← lift (x5 &&& mask5)
  ok (acc4 ^^^ i25)

/-- [isograph::codec::gf_inv_ct]:
    Source: 'src/decode_ct.rs', lines 46:0-53:1 -/
def codec.gf_inv_ct (x : Std.U8) : RustM Std.U8 := do
  let x2 ← codec.gf_mul_ct x x
  let x4 ← codec.gf_mul_ct x2 x2
  let x8 ← codec.gf_mul_ct x4 x4
  let x16 ← codec.gf_mul_ct x8 x8
  let x32 ← codec.gf_mul_ct x16 x16
  let i ← codec.gf_mul_ct x2 x4
  let i1 ← codec.gf_mul_ct i x8
  let i2 ← codec.gf_mul_ct i1 x16
  codec.gf_mul_ct i2 x32

/-- [isograph::codec::ct_is_zero_u8]:
    Source: 'src/decode_ct.rs', lines 64:0-67:1 -/
def codec.ct_is_zero_u8 (value : Std.U8) : RustM Std.U8 := do
  let value1 ← core.U32.Insts.CoreConvertFromU8.from value
  let i ← core.num.U32.wrapping_neg value1
  let i1 ← lift (value1 ||| i)
  let i2 ← i1 >>> 31#i32
  let i3 ← lift (UScalar.cast .U8 i2)
  let i4 ← lift (i3 ^^^ 1#u8)
  core.hint.black_box i4

/-- [isograph::codec::select_u8]:
    Source: 'src/decode_ct.rs', lines 74:0-77:1 -/
def codec.select_u8
  (mask : Std.U8) (yes : Std.U8) (no : Std.U8) : RustM Std.U8 := do
  let mask1 ← core.hint.black_box mask
  let i ← lift (yes &&& mask1)
  let i1 ← lift (~~~ mask1)
  let i2 ← lift (no &&& i1)
  ok (i ||| i2)

/-- [isograph::codec::ct_lt_bit]:
    Source: 'src/decode_ct.rs', lines 79:0-81:1 -/
def codec.ct_lt_bit (left : Std.Usize) (right : Std.Usize) : RustM Std.U8 := do
  let i ← core.num.Usize.wrapping_sub left right
  let i1 ← core.num.Usize.BITS - 1#u32
  let i2 ← i >>> i1
  ok (UScalar.cast .U8 i2)

/-- [isograph::codec::select_usize]:
    Source: 'src/decode_ct.rs', lines 89:0-92:1 -/
def codec.select_usize
  (bit : Std.U8) (yes : Std.Usize) (no : Std.Usize) : RustM Std.Usize := do
  let i ← lift (bit &&& 1#u8)
  let i1 ← core.Usize.Insts.CoreConvertFromU8.from i
  let i2 ← core.num.Usize.wrapping_sub 0#usize i1
  let mask ← core.hint.black_box i2
  let i3 ← lift (yes &&& mask)
  let i4 ← lift (~~~ mask)
  let i5 ← lift (no &&& i4)
  ok (i3 ||| i5)

/-- [isograph::codec::rm_decode]: loop body 0:
    Source: 'src/decode_ct.rs', lines 127:4-131:5 -/
@[rust_loop_body]
def codec.rm_decode_loop0.body
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U8))
  (scores : Array Std.I32 32#usize) (received : Std.U32) :
  RustM (ControlFlow ((core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.Iter Std.U8)) × (Array Std.I32 32#usize) × Std.U32)
    ((Array Std.I32 32#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U8) iter
  match o with
  | core.option.Option.None => ok (done (scores, received))
  | core.option.Option.Some p =>
    let (point, bit) := p
    let bit1 ← lift (bit &&& 1#u8)
    let i ← core.I32.Insts.CoreConvertFromU8.from bit1
    let i1 ← 2#i32 * i
    let i2 ← 1#i32 - i1
    let a ← Array.update scores point i2
    let i3 ← core.U32.Insts.CoreConvertFromU8.from bit1
    let i4 ← i3 <<< point
    let received1 ← lift (received ||| i4)
    ok (cont (iter1, a, received1))

/-- [isograph::codec::rm_decode]: loop 0:
    Source: 'src/decode_ct.rs', lines 127:4-131:5 -/
@[rust_loop]
def codec.rm_decode_loop0
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U8))
  (scores : Array Std.I32 32#usize) (received : Std.U32) :
  RustM ((Array Std.I32 32#usize) × Std.U32)
  := do
  loop
    (fun (iter1, scores1, received1) => codec.rm_decode_loop0.body iter1
      scores1 received1)
    (iter, scores, received)

/-- [isograph::codec::rm_decode]: loop body 1:
    Source: 'src/decode_ct.rs', lines 136:4-155:5 -/
@[rust_loop_body]
def codec.rm_decode_loop1.body
  (scores : Array Std.I32 32#usize) (received : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (best_mag : Std.I32)
  (best_error : Std.U32) (best_symbol : Std.U8) :
  RustM (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.U32 ×
    Std.U8) (Std.I32 × Std.U8))
  := do
  let (o, iter1) ←
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter
  match o with
  | core.option.Option.None => ok (done (best_mag, best_symbol))
  | core.option.Option.Some point =>
    let score ← Array.index_usize scores point
    let i ← score >>> 31#i32
    let neg ← core.hint.black_box i
    let i1 ← lift (score ^^^ neg)
    let magnitude ← i1 - neg
    let i2 ← lift (UScalar.cast .U8 point)
    let i3 ← lift (IScalar.hcast .U8 neg)
    let i4 ← lift (i3 &&& 32#u8)
    let symbol ← lift (i2 ||| i4)
    let a ← codec.RM_MASKS
    let i5 ← Array.index_usize a point
    let i6 ← lift (IScalar.hcast .U32 neg)
    let mask ← lift (i5 ^^^ i6)
    let error ← lift (received ^^^ mask)
    let i7 ← lift (IScalar.cast .I64 best_mag)
    let i8 ← lift (IScalar.cast .I64 magnitude)
    let i9 ← core.num.I64.wrapping_sub i7 i8
    let i10 ← i9 >>> 63#i32
    let greater ← lift (IScalar.hcast .U32 i10)
    let i11 ← lift (IScalar.hcast .U32 magnitude)
    let i12 ← lift (IScalar.hcast .U32 best_mag)
    let diff ← lift (i11 ^^^ i12)
    let i13 ← core.U64.Insts.CoreConvertFromU32.from diff
    let i14 ← core.num.U64.wrapping_neg i13
    let i15 ← lift (i13 ||| i14)
    let i16 ← i15 >>> 63#i32
    let nonzero ← lift (UScalar.cast .U32 i16)
    let i17 ← lift (nonzero ^^^ 1#u32)
    let equal ← core.num.U32.wrapping_sub 0#u32 i17
    let i18 ← lift (UScalar.cast .U64 error)
    let i19 ← lift (UScalar.cast .U64 best_error)
    let diff1 ← core.num.U64.wrapping_sub i18 i19
    let i20 ← diff1 >>> 63#i32
    let i21 ← lift (UScalar.cast .U32 i20)
    let smaller_error ← core.num.U32.wrapping_sub 0#u32 i21
    let i22 ← lift (equal &&& smaller_error)
    let i23 ← lift (greater ||| i22)
    let update ← core.hint.black_box i23
    let i24 ← lift (IScalar.hcast .U32 magnitude)
    let i25 ← lift (i24 &&& update)
    let i26 ← lift (IScalar.hcast .U32 best_mag)
    let i27 ← lift (~~~ update)
    let i28 ← lift (i26 &&& i27)
    let i29 ← lift (i25 ||| i28)
    let best_mag1 ← lift (UScalar.hcast .I32 i29)
    let i30 ← lift (error &&& update)
    let i31 ← lift (~~~ update)
    let i32 ← lift (best_error &&& i31)
    let best_error1 ← lift (i30 ||| i32)
    let i33 ← lift (UScalar.cast .U8 update)
    let best_symbol1 ← codec.select_u8 i33 symbol best_symbol
    ok (cont (iter1, best_mag1, best_error1, best_symbol1))

/-- [isograph::codec::rm_decode]: loop 1:
    Source: 'src/decode_ct.rs', lines 136:4-155:5 -/
@[rust_loop]
def codec.rm_decode_loop1
  (iter : core.ops.range.Range Std.Usize) (scores : Array Std.I32 32#usize)
  (received : Std.U32) (best_mag : Std.I32) (best_error : Std.U32)
  (best_symbol : Std.U8) :
  RustM (Std.I32 × Std.U8)
  := do
  loop
    (fun (iter1, best_mag1, best_error1, best_symbol1) =>
      codec.rm_decode_loop1.body scores received iter1 best_mag1 best_error1
      best_symbol1)
    (iter, best_mag, best_error, best_symbol)

/-- Functional post-state of the local score buffer at src/decode_ct.rs:157.
    The entire fixed-size array is overwritten. Volatile stores, compiler
    barriers and physical memory erasure are outside this value model. -/
def codec.rm_finish (_scores : Array Std.I32 32#usize)
    (symbol : Std.U8) (distance : Std.Usize) :
    (Std.U8 × Std.Usize) × Array Std.I32 32#usize :=
  ((symbol, distance), Array.repeat 32#usize 0#i32)

/-- [isograph::codec::rm_decode]:
    Source: 'src/decode_ct.rs', lines 124:0-159:1 -/
def codec.rm_decode (bits : Slice Std.U8) : RustM (Std.U8 × Std.Usize) := do
  let scores ← core.array.repeat 32#usize core.I32.Insts.CoreCloneClone 0#i32
  let i ← core.slice.Slice.iter bits
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U8) i
  let (scores1, received) ← codec.rm_decode_loop0 iter scores 0#u32
  let scores2 ← codec.fwht32 scores1
  let (best_mag, best_symbol) ←
    codec.rm_decode_loop1 { start := 0#usize, «end» := codec.RM_BITS }
      scores2 received (-1)#i32 core.num.U32.MAX 0#u8
  let i1 ← lift (UScalar.hcast .I32 codec.RM_BITS)
  let i2 ← i1 - best_mag
  let i3 ← i2 / 2#i32
  let distance ← lift (IScalar.hcast .Usize i3)
  let (result, _cleared) := codec.rm_finish scores2 best_symbol distance
  ok result

/-- [isograph::kem::ct_equal_ct]: loop body 0:
    Source: 'src/kem.rs', lines 327:4-329:5
    Visibility: public -/
@[rust_loop_body]
def kem.ct_equal_ct_loop.body
  (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U8)
  (core.slice.iter.Iter Std.U8)) (acc : Std.U8) :
  RustM (ControlFlow ((core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U8)
    (core.slice.iter.Iter Std.U8)) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U8)
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U8) iter
  match o with
  | core.option.Option.None => ok (done acc)
  | core.option.Option.Some p =>
    let (lhs, rhs) := p
    let i ← core.Shared1U8.Insts.CoreOpsBitBitXorShared0U8U8.bitxor lhs rhs
    let acc1 ← lift (acc ||| i)
    ok (cont (iter1, acc1))

/-- [isograph::kem::ct_equal_ct]: loop 0:
    Source: 'src/kem.rs', lines 327:4-329:5
    Visibility: public -/
@[rust_loop]
def kem.ct_equal_ct_loop
  (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U8)
  (core.slice.iter.Iter Std.U8)) (acc : Std.U8) :
  RustM Std.U8
  := do
  loop
    (fun (iter1, acc1) => kem.ct_equal_ct_loop.body iter1 acc1)
    (iter, acc)

/-- [isograph::kem::ct_equal_ct]:
    Source: 'src/kem.rs', lines 325:0-333:1
    Visibility: public -/
def kem.ct_equal_ct
  (left : Slice Std.U8) (right : Slice Std.U8) : RustM Std.U8 := do
  let i ← core.slice.Slice.len left
  let i1 ← core.slice.Slice.len right
  let acc ← core.U8.Insts.CoreConvertFromBool.from (i != i1)
  let i2 ← core.slice.Slice.iter left
  let i3 ← core.slice.Slice.iter right
  let iter ←
    core.iter.traits.iterator.Iterator.zip.default
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U8) (core.iter.traits.collect.IntoIterator.Blanket
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U8)) i2 i3
  let acc1 ← kem.ct_equal_ct_loop iter acc
  let acc2 ← core.U32.Insts.CoreConvertFromU8.from acc1
  let i4 ← core.num.U32.wrapping_neg acc2
  let i5 ← lift (acc2 ||| i4)
  let nonzero ← i5 >>> 31#i32
  let i6 ← lift (UScalar.cast .U8 nonzero)
  let i7 ← core.num.U8.wrapping_sub i6 1#u8
  core.hint.black_box i7

/-- [isograph::pke::ct_eq_u32_mask]:
    Source: 'src/pke.rs', lines 531:0-535:1 -/
def pke.ct_eq_u32_mask (left : Std.U32) (right : Std.U32) : RustM Std.U64 := do
  let i ← lift (left ^^^ right)
  let diff ← core.U64.Insts.CoreConvertFromU32.from i
  let i1 ← core.num.U64.wrapping_neg diff
  let i2 ← lift (diff ||| i1)
  let nonzero ← i2 >>> 63#i32
  let i3 ← core.num.U64.wrapping_sub nonzero 1#u64
  core.hint.black_box i3

/-- [isograph::pke::ct_eq_u32_mask_u32]:
    Source: 'src/pke.rs', lines 537:0-541:1 -/
def pke.ct_eq_u32_mask_u32
  (left : Std.U32) (right : Std.U32) : RustM Std.U32 := do
  let diff ← lift (left ^^^ right)
  let i ← core.num.U32.wrapping_neg diff
  let i1 ← lift (diff ||| i)
  let nonzero ← i1 >>> 31#i32
  let i2 ← core.num.U32.wrapping_sub nonzero 1#u32
  core.hint.black_box i2

/-- [isograph::pke::select_u32]:
    Source: 'src/pke.rs', lines 543:0-545:1 -/
def pke.select_u32
  (mask : Std.U32) (if_true : Std.U32) (if_false : Std.U32) :
  RustM Std.U32
  := do
  let i ← lift (if_true &&& mask)
  let i1 ← lift (~~~ mask)
  let i2 ← lift (if_false &&& i1)
  ok (i ||| i2)

/-- [isograph::pke::mul_shift_192]:
    Source: 'src/pke.rs', lines 548:0-553:1 -/
def pke.mul_shift_192
  (u0 : Std.U64) (u1 : Std.U64) (u2 : Std.U64) (bound : Std.U32) :
  RustM Std.U32
  := do
  let b ← core.U128.Insts.CoreConvertFromU32.from bound
  let i ← core.U128.Insts.CoreConvertFromU64.from u0
  let i1 ← i * b
  let c0 ← i1 >>> 64#i32
  let i2 ← core.U128.Insts.CoreConvertFromU64.from u1
  let i3 ← i2 * b
  let i4 ← i3 + c0
  let c1 ← i4 >>> 64#i32
  let i5 ← core.U128.Insts.CoreConvertFromU64.from u2
  let i6 ← i5 * b
  let i7 ← i6 + c1
  let i8 ← i7 >>> 64#i32
  ok (UScalar.cast .U32 i8)

/-- [isograph::pke::ct_bit_u64]: loop body 0:
    Source: 'src/pke.rs', lines 566:4-572:5 -/
@[rust_loop_body]
def pke.ct_bit_u64_loop.body
  (bit : Std.U32) (iter : core.ops.range.Range Std.U32) (v : Std.U64) :
  RustM (ControlFlow ((core.ops.range.Range Std.U32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.U32.Insts.CoreIterRangeStep iter
  match o with
  | core.option.Option.None => ok (done v)
  | core.option.Option.Some step =>
    let shift ← 1#u32 <<< step
    let i ← bit >>> step
    let i1 ← lift (i &&& 1#u32)
    let flag ← core.U64.Insts.CoreConvertFromU32.from i1
    let i2 ← core.num.U64.wrapping_sub 0#u64 flag
    let mask ← core.hint.black_box i2
    let shifted ← v <<< shift
    let i3 ← lift (shifted &&& mask)
    let i4 ← lift (~~~ mask)
    let i5 ← lift (v &&& i4)
    let v1 ← lift (i3 ||| i5)
    ok (cont (iter1, v1))

/-- [isograph::pke::ct_bit_u64]: loop 0:
    Source: 'src/pke.rs', lines 566:4-572:5 -/
@[rust_loop]
def pke.ct_bit_u64_loop
  (iter : core.ops.range.Range Std.U32) (bit : Std.U32) (v : Std.U64) :
  RustM Std.U64
  := do
  loop
    (fun (iter1, v1) => pke.ct_bit_u64_loop.body bit iter1 v1)
    (iter, v)

/-- [isograph::pke::ct_bit_u64]:
    Source: 'src/pke.rs', lines 564:0-574:1 -/
@[reducible]
def pke.ct_bit_u64 (bit : Std.U32) : RustM Std.U64 := do
  pke.ct_bit_u64_loop { start := 0#u32, «end» := 6#u32 } bit 1#u64

/-- [isograph::wire::MAX_COLUMNS]
    Source: 'src/wire.rs', lines 7:0-7:41
    Visibility: public -/
@[global_simps, irreducible] def wire.MAX_COLUMNS : Std.Usize := 2000000#usize

/-- [isograph::wire::binom3]:
    Source: 'src/wire.rs', lines 54:0-60:1
    Visibility: public -/
def wire.binom3 (x : Std.U64) : RustM Std.U64 := do
  if x < 3#u64
  then ok 0#u64
  else
    let i ← x - 1#u64
    let i1 ← x * i
    let i2 ← x - 2#u64
    let i3 ← i1 * i2
    i3 / 6#u64

/-- [isograph::wire::binom2]:
    Source: 'src/wire.rs', lines 63:0-69:1
    Visibility: public -/
def wire.binom2 (x : Std.U64) : RustM Std.U64 := do
  if x < 2#u64
  then ok 0#u64
  else let i ← x - 1#u64
       let i1 ← x * i
       i1 / 2#u64

/-- [isograph::wire::lex_rank]:
    Source: 'src/wire.rs', lines 72:0-84:1
    Visibility: public -/
def wire.lex_rank
  (n : Std.Usize) (row : Array Std.U32 3#usize) : RustM Std.U64 := do
  massert (n <= wire.MAX_COLUMNS)
  let n1 ← lift (UScalar.cast .U64 n)
  let i ← Array.index_usize row 0#usize
  let c0 ← core.U64.Insts.CoreConvertFromU32.from i
  let i1 ← Array.index_usize row 1#usize
  let c1 ← core.U64.Insts.CoreConvertFromU32.from i1
  let i2 ← Array.index_usize row 2#usize
  let c2 ← core.U64.Insts.CoreConvertFromU32.from i2
  massert (c0 < c1)
  massert (c1 < c2)
  massert (c2 < n1)
  let i3 ← n1 - 1#u64
  let i4 ← i3 - c0
  let i5 ← wire.binom3 i4
  let i6 ← i3 - c1
  let i7 ← wire.binom2 i6
  let i8 ← i5 + i7
  let i9 ← i3 - c2
  let dual ← i8 + i9
  let i10 ← wire.binom3 n1
  let i11 ← i10 - 1#u64
  i11 - dual

/-- [isograph::wire::search_binomial]:
    Source: 'src/wire.rs', lines 104:0-110:1 -/
def wire.search_binomial (x : Std.U64) (cubic : Bool) : RustM Std.U64 := do
  if cubic
  then wire.binom3 x
  else wire.binom2 x

/-- [isograph::wire::largest_at_most]: loop body 0:
    Source: 'src/wire.rs', lines 114:4-121:5 -/
@[rust_loop_body]
def wire.largest_at_most_loop.body
  (target : Std.U64) (cubic : Bool) (lo : Std.U64) (hi : Std.U64) :
  RustM (ControlFlow (Std.U64 × Std.U64) Std.U64)
  := do
  if lo < hi
  then
    let i ← hi - lo
    let i1 ← core.num.U64.div_ceil i 2#u64
    let mid ← lo + i1
    let i2 ← wire.search_binomial mid cubic
    if i2 <= target
    then ok (cont (mid, hi))
    else let hi1 ← mid - 1#u64
         ok (cont (lo, hi1))
  else ok (done lo)

/-- [isograph::wire::largest_at_most]: loop 0:
    Source: 'src/wire.rs', lines 114:4-121:5 -/
@[rust_loop]
def wire.largest_at_most_loop
  (lo : Std.U64) (hi : Std.U64) (target : Std.U64) (cubic : Bool) :
  RustM Std.U64
  := do
  loop
    (fun (lo1, hi1) => wire.largest_at_most_loop.body target cubic lo1 hi1)
    (lo, hi)

/-- [isograph::wire::largest_at_most]:
    Source: 'src/wire.rs', lines 112:0-123:1 -/
def wire.largest_at_most
  (lo : Std.U64) (hi : Std.U64) (target : Std.U64) (cubic : Bool) :
  RustM Std.U64
  := do
  massert (lo <= hi)
  let i ← wire.search_binomial lo cubic
  massert (i <= target)
  wire.largest_at_most_loop lo hi target cubic

/-- [isograph::wire::lex_unrank]:
    Source: 'src/wire.rs', lines 87:0-101:1
    Visibility: public -/
def wire.lex_unrank
  (n : Std.Usize) (rank : Std.U64) : RustM (Array Std.U32 3#usize) := do
  massert (n <= wire.MAX_COLUMNS)
  let n1 ← lift (UScalar.cast .U64 n)
  let «universe» ← wire.binom3 n1
  massert (rank < «universe»)
  let i ← «universe» - 1#u64
  let dual ← i - rank
  let i1 ← n1 - 1#u64
  let a ← wire.largest_at_most 2#u64 i1 dual true
  let c0 ← i1 - a
  let i2 ← wire.binom3 a
  let rem1 ← dual - i2
  let i3 ← a - 1#u64
  let b ← wire.largest_at_most 1#u64 i3 rem1 false
  let c1 ← i1 - b
  let i4 ← wire.binom2 b
  let rem2 ← rem1 - i4
  let c2 ← i1 - rem2
  let i5 ← lift (UScalar.cast .U32 c0)
  let i6 ← lift (UScalar.cast .U32 c1)
  let i7 ← lift (UScalar.cast .U32 c2)
  ok (Array.make 3#usize [ i5, i6, i7 ])

end isograph
