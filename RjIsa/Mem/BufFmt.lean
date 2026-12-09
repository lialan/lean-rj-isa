-- SPDX-License-Identifier: MIT
import RjArith.Float.Host
import RjArith.Float.Half

/-!
# Buffer formats

The typed buffer formats of MUBUF `*_FORMAT_*` and MTBUF accesses, as rocjitsu implements them
(`vm/amdgpu/buffer_format.{h,cpp}`, `buffer_format_detail.h`): decoding a format id into channel
widths and a number format, validity, the load conversion from memory bytes to register words,
the store conversion from register words to memory bytes, and the D16 variants. docs/buffmt.md
has the format table, the semantics summary and the interface for the request model (U-ADDR) and
the memory system (U-MEMSYS).

cdna4 (gfx950) uses the GFX9 numbering (`dfmt | nfmt << 4`, `Encoding.gfx9`) and has SRAM ECC
(`cdna4SramEcc`), so a D16 load zeroes the other half of a partially written word. The RDNA
numberings and the GFX11 policies (integer saturation, truncating FP16 stores, the untyped store
routing) are ported too, because the conversion functions take the numbering as a parameter;
the image paths (`image_store`, sRGB, block compression, sampling) are not (no image
instructions on cdna4).

Conversions do not read MODE, the semantics mode or `packed_denorm_mode`: they are integer code,
`util` FP16 helpers, and host `float`/`double` operations in the default environment (round to
nearest even, denormals kept), which `RjArith.Float.Host` models.
-/

namespace RjIsa.Mem.BufFmt

open RjArith RjArith.Float

/-! ## Vocabulary -/

/-- `BufferFormatEncoding`, the numbering of a format id, in declaration order (`ctorIdx` is the
C++ value).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:18 @ e74d2436 -/
inductive Encoding where
  | gfx9 | rdna1 | rdna2 | gfx11
  deriving DecidableEq, Repr, Inhabited

/-- The C++ enum value. -/
def Encoding.value (e : Encoding) : Nat := e.ctorIdx

/-- The encoding with a C++ enum value. -/
def Encoding.ofValue? : Nat → Option Encoding
  | 0 => some .gfx9 | 1 => some .rdna1 | 2 => some .rdna2 | 3 => some .gfx11 | _ => none

/-- `BufferNumberFormat`, in declaration order (`ctorIdx` is the C++ value).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:25 @ e74d2436 -/
inductive Number where
  | unorm | snorm | uscaled | sscaled | uint | sint | float
  deriving DecidableEq, Repr, Inhabited

/-- The C++ enum value. -/
def Number.value (n : Number) : Nat := n.ctorIdx

/-- `static_cast<BufferNumberFormat>(n)` for the declared values `0..6`. -/
def Number.ofValue? : Nat → Option Number
  | 0 => some .unorm | 1 => some .snorm | 2 => some .uscaled | 3 => some .sscaled
  | 4 => some .uint | 5 => some .sint | 6 => some .float | _ => none

/-- `buffer_format_is_integer`: UINT and SINT.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:22-24 @ e74d2436 -/
def Number.isInteger (n : Number) : Bool := n == .uint || n == .sint

/-- `BufferStoreMissingChannel`: what an untyped store writes for a selected channel the shader
did not supply.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:23 @ e74d2436 -/
inductive Missing where
  | zero | replicateFirst
  deriving DecidableEq, Repr, Inhabited

/-- `BufferFormat`: four channel widths, R first (low bits), 0 for an absent channel, and the
number format. The default is the empty UINT format of `dfmt = 0`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:28-47 @ e74d2436 -/
structure Format where
  widths : List Nat := [0, 0, 0, 0]
  number : Number := .uint
  deriving DecidableEq, Repr, Inhabited

namespace Format

/-- Width of channel `i` (0 past the fourth). -/
def widthAt (f : Format) (i : Nat) : Nat := f.widths.getD i 0

/-- Sum of the channel widths (texel bits).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:33-39 @ e74d2436 -/
def bits (f : Format) : Nat := f.widths.foldl (· + ·) 0

/-- `byte_size()`: texel bits / 8.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:33-39 @ e74d2436 -/
def byteSize (f : Format) : Nat := f.bits / 8

/-- `component_count()`: channels of nonzero width.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:40-46 @ e74d2436 -/
def componentCount (f : Format) : Nat := (f.widths.filter (· != 0)).length

/-- Bit offset of channel `i` (sum of the widths before it). -/
def offsetOf (f : Format) (i : Nat) : Nat := (f.widths.take i).foldl (· + ·) 0

end Format

/-- `buffer_format_mask(bits)`, for `bits ≤ 32`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:21 @ e74d2436 -/
def mask (bits : Nat) : Nat := 2 ^ bits - 1

/-! ## Decoding -/

/-- The GFX9 DATA_FORMAT widths, indexed by `dfmt` (0 is the empty format, 15 is invalid).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:39-53 @ e74d2436 -/
def gfx9Widths : List (List Nat) :=
  [[0, 0, 0, 0], [8, 0, 0, 0], [16, 0, 0, 0], [8, 8, 0, 0], [32, 0, 0, 0], [16, 16, 0, 0],
   [11, 11, 10, 0], [10, 11, 11, 0], [2, 10, 10, 10], [10, 10, 10, 2], [8, 8, 8, 8],
   [32, 32, 0, 0], [16, 16, 16, 16], [32, 32, 32, 0], [32, 32, 32, 32]]

/-- `group(n, bits, count)`: `count` channels of `bits`, number format `n`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:33-37 @ e74d2436 -/
def group (n bits count : Nat) : Option Format := do
  let number ← Number.ofValue? n
  pure { widths := List.replicate count bits ++ List.replicate (4 - count) 0, number }

/-- A format with explicit widths and number format value `n`. -/
def withWidths (widths : List Nat) (n : Nat) : Option Format := do
  pure { widths, number := ← Number.ofValue? n }

/-- The GFX11 (unified) FORMAT table, also the tail of the RDNA1/2 tables.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:88-133 @ e74d2436 -/
def decodeUnified (id : Nat) : Option Format :=
  if id = 0 then some {}
  else if id ≤ 6 then group (id - 1) 8 1
  else if id ≤ 13 then group (id - 7) 16 1
  else if id ≤ 19 then group (id - 14) 8 2
  else if id ≤ 22 then group (id - 20 + 4) 32 1
  else if id ≤ 29 then group (id - 23) 16 2
  else if id = 30 then some { widths := [11, 11, 10, 0], number := .float }
  else if id = 31 then some { widths := [10, 11, 11, 0], number := .float }
  else if id ≤ 35 then withWidths [2, 10, 10, 10] (id - 32 + if id ≥ 34 then 2 else 0)
  else if id ≤ 41 then withWidths [10, 10, 10, 2] (id - 36)
  else if id ≤ 47 then group (id - 42) 8 4
  else if id ≤ 50 then group (id - 48 + 4) 32 2
  else if id ≤ 57 then group (id - 51) 16 4
  else if id ≤ 60 then group (id - 58 + 4) 32 3
  else if id ≤ 63 then group (id - 61 + 4) 32 4
  else none

/-- `decode` for the GFX9 numbering: `dfmt = id & 15`, `nfmt = id >> 4`. `dfmt = 0` is the empty
UINT format for every `nfmt`; otherwise `dfmt = 15`, `nfmt > 7` and `nfmt = 6` are invalid, as
is FLOAT (`nfmt = 7`) with a channel width other than 10, 11, 16 or 32.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:38-68 @ e74d2436 -/
def decodeGfx9 (id : Nat) : Option Format :=
  let dfmt := id % 16
  let nfmt := id / 16
  if dfmt = 0 then some {}
  else if dfmt ≥ 15 ∨ nfmt > 7 ∨ nfmt = 6 then none
  else
    let number : Number := if nfmt = 7 then .float else (Number.ofValue? nfmt).getD .uint
    let f : Format := { widths := gfx9Widths.getD dfmt [], number }
    if number = .float ∧ f.widths.any (fun w => w != 0 && w != 10 && w != 11 && w != 16 && w != 32)
    then none else some f

/-- `decode` for the RDNA1/RDNA2 numberings: ids above 77 (and RDNA2's removed ids) are invalid;
30-49 are the packed 11/10 and 2/10 formats; 50-77 are the GFX11 ids 36-63.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:69-87 @ e74d2436 -/
def decodeRdna (rdna2 : Bool) (id : Nat) : Option Format :=
  if id > 77 ∨ (rdna2 ∧ ((30 ≤ id ∧ id ≤ 35) ∨ (37 ≤ id ∧ id ≤ 42) ∨ id = 46 ∨ id = 47)) then none
  else if 30 ≤ id ∧ id ≤ 36 then withWidths [11, 11, 10, 0] (id - 30)
  else if 37 ≤ id ∧ id ≤ 43 then withWidths [10, 11, 11, 0] (id - 37)
  else if 44 ≤ id ∧ id ≤ 49 then withWidths [2, 10, 10, 10] (id - 44)
  else decodeUnified (if id ≥ 50 then id - 14 else id)

/-- `decode_buffer_format` (`decode`): the format of an id in a numbering; `none` is the C++
failure (an invalid or reserved format).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:30-134,198-200 @ e74d2436 -/
def decode (id : Nat) (enc : Encoding) : Option Format :=
  match enc with
  | .gfx9 => decodeGfx9 id
  | .rdna1 => decodeRdna false id
  | .rdna2 => decodeRdna true id
  | .gfx11 => decodeUnified id

/-- `buffer_format_bytes`: the texel size of a valid format.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:202-208 @ e74d2436 -/
def formatBytes (id : Nat) (enc : Encoding) : Option Nat := (decode id enc).map Format.byteSize

/-! ## FP32 helpers (host `float` operations) -/

/-- `static_cast<float>(n)` of an unsigned integer: nearest even. -/
def f32OfNat (n : Nat) : BitVec 32 := RjArith.Float.Convert.fromInteger .f32 {} false n

/-- `static_cast<float>(i)` of a signed integer: nearest even; zero is `+0`. -/
def f32OfInt (i : Int) : BitVec 32 := RjArith.Float.Convert.fromInteger .f32 {} (decide (i < 0)) i.natAbs

/-- `-1.0f`. -/
def f32MinusOne : BitVec 32 := 0xbf800000

/-- `1.0f`. -/
def f32One : BitVec 32 := 0x3f800000

/-- `util::f16_to_f32`: exact FP16 → FP32 widening, NaN sign and payload kept (not quieted). It is
the same integer code as rj-arith's `f16_to_float`, so this is `Half.f16ToF32`.
Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:18-41 @ e74d2436 -/
def f16ToF32 (h : BitVec 16) : BitVec 32 := Half.f16ToF32 h

/-- `util::f32_to_f16`: nearest-even FP32 → FP16 without flushing, overflow to infinity, a NaN keeps
its sign and top 10 payload bits (at least 1, not quieted). The same integer code as rj-arith's
`float_to_f16`, so this is `Half.floatToF16`.
Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:45-90 @ e74d2436 -/
def f32ToF16 (x : BitVec 32) : BitVec 16 := Half.floatToF16 x

/-- `util::f32_to_f16_rtz`: FP32 → FP16 truncating toward zero (overflow to the largest finite
value of the sign), with `f32_to_f16`'s NaN policy.
Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:93-122 @ e74d2436 -/
def f32ToF16Rtz (x : BitVec 32) : BitVec 16 :=
  let f := x.toNat
  let sign := (f >>> 16) &&& 0x8000
  let fExp := (f >>> 23) &&& 0xff
  let fMant := f &&& 0x7fffff
  BitVec.ofNat 16 <|
    if fExp = 0xff then
      if fMant ≠ 0 then
        let payload := fMant >>> 13
        sign ||| 0x7c00 ||| (if payload ≠ 0 then payload else 1)
      else sign ||| 0x7c00
    -- `exp = fExp - 112` (signed): `exp ≤ 0` is an FP16 subnormal, or zero below `-10`.
    else if fExp ≤ 112 then
      if fExp < 102 then sign
      else sign ||| ((fMant ||| 0x800000) >>> (14 + (112 - fExp)))
    else if fExp - 112 ≥ 31 then sign ||| 0x7bff
    else sign ||| ((fExp - 112) <<< 10) ||| (fMant >>> 13)

/-! ## Exact `double` helpers

The store path evaluates `double` expressions of an FP32 input: products of a value in `[-1, 1]`
and an integer below `2^32` (rounded to 53 bits, nearest even), clamps, `buffer_format_round_even`,
`std::round`, `std::trunc`. These are exact `Exact` computations; every intermediate is a normal
`double` or zero. -/

/-- The value of an integer. -/
def exactOfInt (i : Int) : Exact := ⟨decide (i < 0), i.natAbs, 0⟩

/-- The double product `x * y` (`roundPrec 53`, nearest even; no overflow or underflow here). -/
def dmul (x y : Exact) : Exact := (Exact.roundPrec .nearestEven 53 (x.mul y)).1

/-- Round to an integer in a direction (the magnitude's multiple of `2^0`), signed. -/
def roundInt (mode : RoundingMode) (x : Exact) : Int :=
  let m := (roundMag mode x.neg x.sig x.exp 0).1
  if x.neg then -(m : Int) else m

/-- `buffer_format_round_even`: round half to even, independent of the host rounding mode
(`floor`, the exact fraction, `fmod(lo, 2)`).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:27-31 @ e74d2436 -/
def roundEven (x : Exact) : Int := roundInt .nearestEven x

/-- `std::round`: half away from zero. -/
def roundHalfAway (x : Exact) : Int :=
  let s := x.exp
  if 0 ≤ s then (if x.neg then -((x.sig <<< s.toNat : Nat) : Int) else (x.sig <<< s.toNat : Nat))
  else
    let k := (-s).toNat
    let m := x.sig >>> k + (if x.sig % 2 ^ k ≥ 2 ^ (k - 1) then 1 else 0)
    if x.neg then -(m : Int) else m

/-- `std::trunc`. -/
def truncInt (x : Exact) : Int := roundInt .towardZero x

/-- `std::clamp(v, lo, hi)` (`v < lo ? lo : hi < v ? hi : v`) of a decoded value; NaN never reaches
it (the caller maps NaN to 0), infinities clamp to the bound of their sign. -/
def clampValue (v : Value) (lo hi : Exact) : Exact :=
  match v with
  | .inf neg => if neg then lo else hi
  | .nan .. => Exact.zero
  | .finite x => if x.cmp lo == .lt then lo else if hi.cmp x == .lt then hi else x

/-- `static_cast<uint32_t>(static_cast<int64_t>(n)) & buffer_format_mask(width)`. -/
def lowBits (n : Int) (width : Nat) : Nat := (BitVec.ofInt 32 n).toNat &&& mask width

/-! ## Load conversion -/

/-- `read_buffer_format_bits`: `width` bits at bit `offset` of a little-endian texel (bytes past
the end read as 0; a caller's texel always covers its format).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:33-40 @ e74d2436 -/
def readBits (bytes : Array UInt8) (offset width : Nat) : Nat :=
  let lo := offset / 8
  let hi := (offset + width + 7) / 8
  let value := (List.range (hi - lo)).foldl
    (fun acc k => acc ||| ((bytes.getD (lo + k) 0).toNat <<< (k * 8))) 0
  ((value >>> (offset % 8)) % 2 ^ 32) &&& mask width

/-- The sign extension `int32_t(value << (32 - width)) >> (32 - width)`, `1 ≤ width ≤ 32`. -/
def signExtend (value width : Nat) : Int :=
  ((BitVec.ofNat 32 value <<< (32 - width)).sshiftRight (32 - width)).toInt

/-- The unsigned 10/11-bit floats (five exponent bits, bias 15, no sign) widened to FP32: an
all-ones exponent is an infinity or a NaN keeping its payload in the top fraction bits, other
values are exact (`ldexp` of the integer significand).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:68-79 @ e74d2436 -/
def smallFloatToF32 (value width : Nat) : BitVec 32 :=
  let mb := width - 5
  let exponent := value >>> mb
  let mantissa := value &&& mask mb
  if exponent = 31 then BitVec.ofNat 32 (0x7f800000 ||| (mantissa <<< (23 - mb)))
  else
    Host.ldexp .f32 (f32OfNat (mantissa + if exponent ≠ 0 then 2 ^ mb else 0))
      ((if exponent ≠ 0 then (exponent : Int) - 15 else -14) - mb)

/-- `unpack_buffer_component`: one channel's register value. UINT and FLOAT32 pass the bits, SINT
sign-extends; UNORM is `float(v) / float(mask(w))`, SNORM `max(-1, float(s) / float(mask(w-1)))`,
USCALED/SSCALED `float(v)`/`float(s)`, all FP32 nearest even; FLOAT16 widens exactly; 10/11-bit
floats as `smallFloatToF32`. `width` is the channel's (nonzero) width.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:42-85 @ e74d2436 -/
def unpackComponent (value width : Nat) (n : Number) : BitVec 32 :=
  let s := signExtend value width
  match n with
  | .uint => BitVec.ofNat 32 value
  | .sint => BitVec.ofInt 32 s
  | .unorm => Host.div .f32 (f32OfNat value) (f32OfNat (mask width))
  | .snorm =>
    let r : BitVec 32 := Host.div .f32 (f32OfInt s) (f32OfNat (mask (width - 1)))
    if Host.lt .f32 f32MinusOne r then r else f32MinusOne
  | .uscaled => f32OfNat value
  | .sscaled => f32OfInt s
  | .float =>
    if width = 32 then BitVec.ofNat 32 value
    else if width = 16 then f16ToF32 (BitVec.ofNat 16 value)
    else smallFloatToF32 value width

/-- The constant a selector of 1 reads: integer 1, or `1.0f`. -/
def selectorOne (n : Number) : BitVec 32 := if n.isInteger then 1 else f32One

/-- `unpack_format`: the four register values of a texel through the destination selectors
(`(selectors >> 3i) & 7`: 4-7 read channel 0-3, 1 is `selectorOne`, others 0). An empty texel (a
lane without returned data) reads every channel as 0.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:87-105 @ e74d2436 -/
def unpackFormat (f : Format) (selectors : Nat) (bytes : Array UInt8) : List (BitVec 32) :=
  let channels := (List.range 4).map fun i =>
    let w := f.widthAt i
    if w ≠ 0 ∧ bytes.size ≠ 0 then unpackComponent (readBits bytes (f.offsetOf i) w) w f.number
    else 0
  (List.range 4).map fun i =>
    let sel := (selectors >>> (3 * i)) &&& 7
    if sel ≥ 4 then channels.getD (sel - 4) 0 else if sel = 1 then selectorOne f.number else 0

/-- `unpack_buffer_format`: decode, then `unpackFormat`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:380-388 @ e74d2436 -/
def unpackBufferFormat (id selectors : Nat) (bytes : Array UInt8) (enc : Encoding) :
    Option (List (BitVec 32)) :=
  (decode id enc).map fun f => unpackFormat f selectors bytes

/-! ## Store conversion -/

/-- `hwfloat::supports_unorm_width`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/hwfloat/unorm.h:11-13 @ e74d2436 -/
def supportsUnormWidth (w : Nat) : Bool := w == 2 || w == 8 || w == 10 || w == 16

/-- `hwfloat::unorm_from_f32`: clamp an FP32 encoding to `[0, 1]` and quantize to a `width`-bit
UNORM with nearest even, in integer arithmetic (NaN and negative values give 0).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/hwfloat/unorm.h:18-40 @ e74d2436 -/
def unormFromF32 (x : BitVec 32) (width : Nat) : Nat :=
  let b := x.toNat
  let maximum := mask width
  let magnitude := b &&& 0x7fffffff
  if b >>> 31 ≠ 0 ∨ magnitude > 0x7f800000 then 0
  else if magnitude ≥ 0x3f800000 then maximum
  else
    let exponent := magnitude >>> 23
    if exponent + width < 126 then 0
    else
      let product := ((magnitude &&& 0x7fffff) ||| 0x800000) * maximum
      let shift := 150 - exponent
      let quotient := (product >>> shift) % 2 ^ 32
      let remainder := product &&& (2 ^ shift - 1)
      let halfway := 2 ^ (shift - 1)
      (quotient + if remainder > halfway ∨ (remainder = halfway ∧ quotient % 2 = 1) then 1 else 0)
        % 2 ^ 32

/-- The FP32 → unsigned 10/11-bit float store conversion: NaN is the quiet NaN
`(31 << m) | (1 << (m-1))`, values `≤ 0` (and `-∞`) are 0, `+∞` is `31 << m`, values at or above
the largest finite value saturate to it, others round to nearest even with gradual underflow
(the exponent clamps at `-14`).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:158-177 @ e74d2436 -/
def packSmallFloat (x : BitVec 32) (width : Nat) : Nat :=
  let mb := width - 5
  match Format.f32.decode x with
  | .nan .. => (31 <<< mb) ||| (1 <<< (mb - 1))
  | .inf neg => if neg then 0 else 31 <<< mb
  | .finite v =>
    if v.neg ∨ v.sig = 0 then 0
    else
      -- `ldexp(2 - 2^-m, 15)`, the largest finite value.
      let maximum : Exact := ⟨false, 2 ^ (mb + 1) - 1, (15 : Int) - mb⟩
      if v.cmp maximum != .lt then (31 <<< mb) - 1
      else
        -- `frexp` exponent minus one is `floor(log2 v) = top - 1`.
        let exponent : Int := max (v.top - 1) (-14)
        let significand := roundEven (v.scale ((mb : Int) - exponent))
        ((exponent + 14).toNat <<< mb) + significand.toNat

/-- `pack`: one channel's memory bits from a register value. GFX11 saturates integers narrower
than 32 bits; integers and FLOAT32 keep the low `width` bits; UNORM of width 2/8/10/16 is
`unormFromF32`; FLOAT16 is `f32ToF16` (GFX11: `f32ToF16Rtz`); 10/11-bit floats `packSmallFloat`;
the rest is `double` arithmetic on the FP32 input (NaN → 0): UNORM
`round_even(clamp(x, 0, 1) * mask(w))`, SNORM `round_even(clamp(x, -1, 1) * mask(w-1))` (GFX11
width 2: `std::round`), USCALED `trunc(clamp(x, 0, mask(w)))`, SSCALED
`trunc(clamp(x, -2^(w-1), mask(w-1)))`, then the low `width` bits.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:136-195 @ e74d2436 -/
def pack (value : BitVec 32) (width : Nat) (n : Number) (enc : Encoding) : Nat :=
  if enc = .gfx11 ∧ n.isInteger ∧ width < 32 then
    if n = .uint then min value.toNat (mask width)
    else
      let maximum : Int := mask (width - 1)
      lowBits (max (-maximum - 1) (min value.toInt maximum)) width
  else if n.isInteger ∨ (n = .float ∧ width = 32) then value.toNat &&& mask width
  else if n = .unorm ∧ supportsUnormWidth width then unormFromF32 value width
  else if n = .float then
    if width = 16 then (if enc = .gfx11 then f32ToF16Rtz value else f32ToF16 value).toNat
    else packSmallFloat value width
  else
    let v := match Format.f32.decode value with
      | .nan .. => Value.finite Exact.zero
      | other => other
    let one : Exact := ⟨false, 1, 0⟩
    let number : Int :=
      match n with
      | .unorm => roundEven (dmul (clampValue v Exact.zero one) (exactOfInt (mask width)))
      | .snorm =>
        let p := dmul (clampValue v one.negate one) (exactOfInt (mask (width - 1)))
        if enc = .gfx11 ∧ width = 2 then roundHalfAway p else roundEven p
      | .uscaled => truncInt (clampValue v Exact.zero (exactOfInt (mask width)))
      | _ => truncInt (clampValue v (exactOfInt (-((2 ^ (width - 1) : Nat) : Int)))
          (exactOfInt (mask (width - 1))))
    lowBits number width

/-- `has_defined_store_selectors`: no selector of 2 or 3.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:211-218 @ e74d2436 -/
def hasDefinedStoreSelectors (selectors : Nat) : Bool :=
  (List.range 4).all fun i => let s := (selectors >>> (3 * i)) &&& 7; s != 2 && s != 3

/-- The identity selectors XYZW. -/
def identitySelectors : Nat := 4 ||| (5 <<< 3) ||| (6 <<< 6) ||| (7 <<< 9)

/-- `resolve_store_selectors` (buffer stores, `image_store = false`): the descriptor selectors an
untyped store accepts, `none` to reject (`unsupportedOperandValue`). GFX11: any selectors
without 2 or 3. Others: the measured allowlist (4 channels: XYZW, WZYX, ZYXW, XYZ0, XYZ1; one
channel: XYZW, WZYX, A8 `4 << 9`; otherwise each present channel selects itself and absent ones
0 or 1). A single FLOAT32 channel with selectors 0 resolves to A8 in every numbering.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:224-264 @ e74d2436 -/
def resolveStoreSelectors (f : Format) (selectors : Nat) (enc : Encoding) : Option Nat :=
  let channels := f.componentCount
  let a8Float32 := channels = 1 ∧ f.widthAt 0 = 32 ∧ f.number = .float ∧ selectors = 0
  if channels = 0 then none
  else if enc = .gfx11 then
    if !hasDefinedStoreSelectors selectors then none
    else if a8Float32 then some (4 <<< 9)
    else some selectors
  else
    let reversed := 7 ||| (6 <<< 3) ||| (5 <<< 6) ||| (4 <<< 9)
    if channels = 4 then
      let rgb := 4 ||| (5 <<< 3) ||| (6 <<< 6)
      let bgra := 6 ||| (5 <<< 3) ||| (4 <<< 6) ||| (7 <<< 9)
      if selectors = identitySelectors ∨ selectors = reversed ∨ selectors = bgra ∨ selectors = rgb ∨
          selectors = rgb ||| (1 <<< 9) then some selectors
      else none
    else if a8Float32 then some (4 <<< 9)
    else if channels = 1 ∧
        (selectors = identitySelectors ∨ selectors = reversed ∨ selectors = 4 <<< 9) then
      some selectors
    else if (List.range 4).all (fun ch =>
        let s := (selectors >>> (3 * ch)) &&& 7
        if ch < channels then s == ch + 4 else s ≤ 1) then some selectors
    else none

/-- `gfx11_buffer_store_component`: the shader value a GFX11 untyped buffer store writes to
memory channel `channel` (the measured gfx1201 routing). `components.getD` reads only supplied
slots (`componentMask`).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:266-301 @ e74d2436 -/
def gfx11StoreComponent (f : Format) (channels selectors channel : Nat)
    (components : List (BitVec 32)) (componentMask : Nat) (missing : Missing) : BitVec 32 :=
  let readShader (slot : Nat) : BitVec 32 :=
    if componentMask &&& (1 <<< slot) ≠ 0 then components.getD slot 0
    else if missing = .replicateFirst ∧ componentMask &&& 1 ≠ 0 then components.getD 0 0
    else 0
  let evalSel (sel : Nat) (reverse : Bool) : BitVec 32 :=
    if sel = 0 then 0
    else if sel = 1 then selectorOne f.number
    else readShader (if reverse then 7 - sel else sel - 4)
  let s0 := selectors &&& 7
  let s1 := (selectors >>> 3) &&& 7
  let s2 := (selectors >>> 6) &&& 7
  if channels = 1 then readShader (if s0 = 4 then 0 else 3)
  else if channels = 2 then
    if s2 ≥ 4 then readShader (if (channel = 0) = (s0 = 4) then 0 else 3)
    else if s1 ≥ 4 then readShader (if (channel = 0) = (s0 = 4) then 0 else 1)
    else readShader (if channel = 0 then 0 else 3)
  else if channels = 3 then evalSel ((selectors >>> (3 * channel)) &&& 7) false
  else if s1 = 5 then evalSel ((selectors >>> (3 * channel)) &&& 7) false
  else evalSel ((selectors >>> (3 * (3 - channel))) &&& 7) true

/-- OR `bits` (a channel's field, below `2^32`) into a texel at bit `offset`. -/
def orBits (bytes : Array UInt8) (offset width bits : Nat) : Array UInt8 :=
  let lo := offset / 8
  let hi := (offset + width + 7) / 8
  let shifted := bits <<< (offset % 8)
  (List.range (hi - lo)).foldl (fun acc k =>
    let b := lo + k
    acc.setIfInBounds b (acc.getD b 0 ||| ((shifted >>> (k * 8)) % 256).toUInt8)) bytes

/-- The shader value a non-GFX11 buffer store writes to memory channel `i`: alpha with selector
W = 1 is the constant, otherwise the first shader slot whose selector reads channel `i`
(`componentMask` gives the supplied slots; `replicateFirst` substitutes slot 0), else 0.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:325-342 @ e74d2436 -/
def qualifiedStoreComponent (f : Format) (selectors i : Nat) (components : List (BitVec 32))
    (componentMask : Nat) (missing : Missing) : BitVec 32 :=
  if i = 3 ∧ (selectors >>> 9) &&& 7 = 1 then selectorOne f.number
  else
    match (List.range 4).find? (fun shader => (selectors >>> (3 * shader)) &&& 7 == i + 4) with
    | none => 0
    | some shader =>
      if componentMask &&& (1 <<< shader) ≠ 0 then components.getD shader 0
      else if missing = .replicateFirst ∧ componentMask &&& 1 ≠ 0 then components.getD 0 0
      else 0

/-- `pack_format` (`image_store = false`): the `size`-byte texel of a store. GFX11 stores encode
USCALED as UNORM and SSCALED as SNORM. `raw` keeps the low bits of each value instead of `pack`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:303-351 @ e74d2436 -/
def packFormat (f : Format) (selectors : Nat) (components : List (BitVec 32)) (missing : Missing)
    (enc : Encoding) (componentMask size : Nat) (raw : Bool := false) : Array UInt8 :=
  let number : Number :=
    if enc != .gfx11 then f.number
    else if f.number = .uscaled then .unorm
    else if f.number = .sscaled then .snorm
    else f.number
  let channels := f.componentCount
  (List.range 4).foldl (fun bytes i =>
    let width := f.widthAt i
    if width = 0 then bytes
    else
      let component :=
        if enc = .gfx11 then
          gfx11StoreComponent f channels selectors i components componentMask missing
        else qualifiedStoreComponent f selectors i components componentMask missing
      let bits := if raw then component.toNat &&& mask width else pack component width number enc
      orBits bytes (f.offsetOf i) width bits) (Array.replicate size 0)

/-- `pack_buffer_format`: decode, check 1-4 components, resolve the selectors, pack a `size`-byte
texel (`componentMask` = the supplied components). `none` is the C++ failure.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:390-405 @ e74d2436 -/
def packBufferFormat (id selectors : Nat) (components : List (BitVec 32)) (size : Nat)
    (enc : Encoding) (missing : Missing) : Option (Array UInt8) := do
  let f ← decode id enc
  if components.isEmpty ∨ components.length > 4 then none
  let sel ← resolveStoreSelectors f selectors enc
  pure (packFormat f sel components missing enc (2 ^ components.length - 1) size)

/-! ## The request: preparation (U-ADDR) -/

/-- cdna4's format numbering: `arch_is_cdna_4_or_lower` selects GFX9.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:492-495 @ e74d2436 -/
def cdna4Encoding : Encoding := .gfx9

/-- cdna4 (gfx950) has SRAM ECC, so D16 loads do not preserve the other half.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/isa.h:38 @ e74d2436 -/
def cdna4SramEcc : Bool := true

/-- cdna4 untyped stores zero-fill a selected channel the shader did not supply (only RDNA4
replicates X).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:556-558 @ e74d2436 -/
def cdna4Missing : Missing := .zero

/-- The outcome of `prepare_buffer_format`: failure (the body reports
`unsupportedOperandValue` and publishes no request), `false` (no address calculation, no
access), `true`. -/
inductive Prepared where
  | failure | skipped | ready
  deriving DecidableEq, Repr, Inhabited

/-- The `VectorMemState` members `prepare_buffer_format` writes (others are the body's or the
address calculation's). Fields it does not reach keep their member initializers (`mem_state.h`):
`buffer_format` 0, `buffer_format_encoding` GFX11, `buffer_selectors` 0, `decoded_buffer_format`
empty UINT; `elem_size` and `num_elems` are 1 from its first statement on.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:309-312,364-369 @ e74d2436 -/
structure Prep where
  result : Prepared := .skipped
  wfSize : Nat := 64
  execMask : BitVec 64 := 0
  elemSize : Nat := 1
  numElems : Nat := 1
  components : Nat := 0
  bufferFormat : Nat := 0
  encoding : Encoding := .gfx11
  selectors : Nat := 0
  decoded : Format := {}
  deriving DecidableEq, Repr, Inhabited

/-- The inputs of `prepare_buffer_format` besides the request.
* `backed`: `buffer_resource_range_is_backed(wf, resource)` (the V# SGPRs exist);
* `word3`: V# word 3 (`read_scalar_selector(wf, resource + 3)`);
* `format`: `none` for the descriptor's format (MUBUF, C++ `-1`), `some (dfmt | nfmt << 4)` for
  MTBUF;
* `rdnaFormat`: `rdna_buffer_resource_format(arch, word3)`, read only for non-GFX9 numberings;
* `typeRejects`: RDNA3/3.5/4 and CDNA5 with V# TYPE (`word3 >> 30`) nonzero. -/
structure PrepIn where
  enc : Encoding := cdna4Encoding
  backed : Bool := true
  word3 : BitVec 32
  format : Option Nat
  components : Nat
  isLoad : Bool
  wfSize : Nat := 64
  exec : BitVec 64
  rdnaFormat : Nat := 0
  typeRejects : Bool := false
  deriving DecidableEq, Repr

/-- `prepare_buffer_format_state`: decode the request's format; an empty format (`dfmt = 0`) is
`false`, otherwise the element size is the texel size.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:407-422 @ e74d2436 -/
def prepareState (p : Prep) : Prep :=
  match decode p.bufferFormat p.encoding with
  | none => { p with result := .failure }
  | some f =>
    if f.bits = 0 then { p with decoded := f, result := .skipped }
    else { p with decoded := f, elemSize := f.bits / 8, result := .ready }

/-- The selectors of a typed store: shader channel `i` to memory channel `i`.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:532-541 @ e74d2436 -/
def typedStoreSelectors (f : Format) : Nat :=
  (List.range f.componentCount).foldl (fun s i => s ||| ((i + 4) <<< (3 * i))) 0

/-- GFX11 untyped loads wrap each channel selector to the memory format's channel count.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:513-531 @ e74d2436 -/
def wrapLoadSelectors (f : Format) (selectors : Nat) : Nat :=
  let channels := f.componentCount
  if channels = 0 then selectors
  else (List.range 4).foldl (fun s i =>
    let sel := (selectors >>> (3 * i)) &&& 7
    let sel := if sel ≥ 4 then 4 + (sel - 4) % channels else sel
    s ||| (sel <<< (3 * i))) 0

/-- `prepare_buffer_format`: the request's format fields and the outcome. The descriptor's
DATA_FORMAT 0 (INVALID) gives `false` before the format is decoded, also for MTBUF's explicit
format; an invalid format is a failure; an empty explicit format (`dfmt = 0`) is `false`;
untyped stores resolve their selectors (`resolveStoreSelectors`), typed stores use
`typedStoreSelectors`, typed loads `identitySelectors`, untyped loads the descriptor's DST_SEL
(GFX11: wrapped).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:475-551 @ e74d2436 -/
def prepare (i : PrepIn) : Prep :=
  let w3 := i.word3.toNat
  let base : Prep := { components := i.components, wfSize := i.wfSize, execMask := i.exec }
  if !i.backed then base
  else if i.typeRejects then { base with execMask := 0 }
  else
    let gfx9 := i.enc = .gfx9
    let bufferFormat := match i.format with
      | some f => f
      | none => if gfx9 then ((w3 >>> 15) &&& 15) ||| (((w3 >>> 12) &&& 7) <<< 4) else i.rdnaFormat
    let selectors := match i.format with
      | some _ => identitySelectors
      | none => w3 &&& 0xfff
    let p : Prep := { base with encoding := i.enc, bufferFormat, selectors }
    let resourceFormat := if gfx9 then (w3 >>> 15) &&& 15 else i.rdnaFormat
    if resourceFormat = 0 then p
    else
      let p := prepareState p
      if p.result != .ready then p
      else
        let p := if i.isLoad ∧ i.format.isNone ∧ i.enc = .gfx11 then
            { p with selectors := wrapLoadSelectors p.decoded p.selectors } else p
        let p := if !i.isLoad ∧ i.format.isSome then
            { p with selectors := typedStoreSelectors p.decoded } else p
        if !i.isLoad ∧ i.format.isNone then
          match resolveStoreSelectors p.decoded p.selectors p.encoding with
          | none => { p with result := .failure }
          | some s => { p with selectors := s }
        else p

/-! ## Completion: loads (U-MEMSYS) -/

/-- The request fields the conversions read: `prepare`'s, and the body's `buffer_d16`/`d16_hi`. -/
structure Req where
  prep : Prep
  d16 : Bool := false
  d16Hi : Bool := false
  deriving DecidableEq, Repr

/-- Destination registers of a formatted access: one per component, D16 two halves per word.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:109 @ e74d2436 -/
def registerCount (components : Nat) (d16 : Bool) : Nat :=
  if d16 then (components + 1) / 2 else components

/-- The 16-bit value a D16 load writes for a channel value: GFX11 saturates integers; other
integers keep the low half; FLOAT32 formats truncate (`f32ToF16Rtz`), other non-integer formats
round to nearest even (`f32ToF16`).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:126-141 @ e74d2436 -/
def d16LoadHalf (enc : Encoding) (f : Format) (v : BitVec 32) : BitVec 16 :=
  if f.number.isInteger then
    if enc = .gfx11 then
      if f.number = .uint then BitVec.ofNat 16 (min v.toNat 0xffff)
      else BitVec.ofInt 16 (max (-32768) (min v.toInt 32767))
    else v.setWidth 16
  else if f.number = .float ∧ f.widthAt 0 = 32 then f32ToF16Rtz v
  else f32ToF16 v

/-- `write_format_load_lane`'s words for one lane: `values` (`unpackFormat`), and for a D16 word
the halves at bit 0/16 (`d16Hi`: both at 16); a partial D16 word keeps the other half of
`old r` (the destination register's storage) unless `sramEcc` or the destination is LDS (`lds`),
where it is 0.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format_detail.h:107-157 @ e74d2436 -/
def loadLaneWords (r : Req) (sramEcc lds : Bool) (values : List (BitVec 32))
    (old : Nat → BitVec 32) : List (BitVec 32) :=
  let comps := r.prep.components
  (List.range (registerCount comps r.d16)).map fun reg =>
    if !r.d16 then values.getD reg 0
    else
      let (packed, writeMask) := (List.range' (reg * 2) (min (reg * 2 + 2) comps - reg * 2)).foldl
        (fun (acc : Nat × Nat) i =>
          let shift := if r.d16Hi then 16 else (i % 2) * 16
          let half := d16LoadHalf r.prep.encoding r.prep.decoded (values.getD i 0)
          (acc.1 ||| (half.toNat <<< shift), acc.2 ||| (0xffff <<< shift))) (0, 0)
      let packed := packed % 2 ^ 32
      let writeMask := writeMask % 2 ^ 32
      if writeMask ≠ 0xffffffff ∧ !sramEcc ∧ !lds then
        BitVec.ofNat 32 (packed ||| ((old reg).toNat &&& (0xffffffff - writeMask)))
      else BitVec.ofNat 32 packed

/-- The response bytes of a lane: its `elem_size` bytes of `response_data` when it is in
`lane_mask`, else none (an empty texel).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:902-904 @ e74d2436 -/
def laneBytes (elemSize : Nat) (laneMask : BitVec 64) (response : Array UInt8) (lane : Nat) :
    Array UInt8 :=
  if laneMask.getLsbD lane then response.extract (lane * elemSize) (lane * elemSize + elemSize)
  else #[]

/-- `complete_buffer_format_load` for a VGPR destination (no image state): the destination words
of every lane in `execMask` (the request's final `exec_mask`; `(lane, words)`, ascending lanes),
nothing when the wave does not own the destination range (`owned`). `old lane r` is register
`dst + r`'s storage word.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:881-910 @ e74d2436 -/
def completeLoad (r : Req) (sramEcc owned : Bool) (execMask laneMask : BitVec 64)
    (response : Array UInt8) (old : Nat → Nat → BitVec 32) : List (Nat × List (BitVec 32)) :=
  if !owned then []
  else (List.range r.prep.wfSize).filterMap fun lane =>
    if !execMask.getLsbD lane then none
    else
      let values := unpackFormat r.prep.decoded r.prep.selectors
        (laneBytes r.prep.elemSize laneMask response lane)
      some (lane, loadLaneWords r sramEcc false values (old lane))

/-! ## Capture: stores (U-ADDR) -/

/-- The shader components of one lane's store from its data words (`word r` is data register
`r`): one word per component, or D16 halves (`d16Hi`: the high half) widened by the format's
number kind (SINT sign-extends, UINT zero-extends, others `f16ToF32`).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:601-619 @ e74d2436 -/
def storeComponents (components : Nat) (d16 d16Hi : Bool) (n : Number) (word : Nat → BitVec 32) :
    List (BitVec 32) :=
  (List.range components).map fun i =>
    if !d16 then word i
    else
      let shift := if d16Hi then 16 else (i % 2) * 16
      let half : BitVec 16 := (word (i / 2) >>> shift).setWidth 16
      if n.isInteger then (if n = .sint then half.signExtend 32 else half.setWidth 32)
      else f16ToF32 half

/-- `capture_buffer_format_store` (buffer, no image): `store_data`, `wf_size * elem_size` bytes,
each lane of `lane_mask` packing its components (`packFormat`, all components supplied), 0 for
the other lanes. `word lane r` is data register `r` of the lane as read: the caller supplies 0
for every word when the data tuple crosses the wave's VGPR block (`read_vgpr_region`).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:553-647 @ e74d2436 -/
def captureStore (r : Req) (missing : Missing) (laneMask : BitVec 64)
    (word : Nat → Nat → BitVec 32) (raw : Bool := false) : Array UInt8 :=
  let p := r.prep
  (List.range p.wfSize).foldl (fun acc lane =>
    if !laneMask.getLsbD lane then acc ++ Array.replicate p.elemSize 0
    else
      let comps := storeComponents p.components r.d16 r.d16Hi p.decoded.number (word lane)
      acc ++ packFormat p.decoded p.selectors comps missing p.encoding (2 ^ p.components - 1)
        p.elemSize raw) #[]

end RjIsa.Mem.BufFmt
