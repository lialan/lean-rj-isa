-- SPDX-License-Identifier: MIT

/-!
# Byte-image readers for the launch loader

Total little-endian readers over a `ByteArray`: a byte outside the image reads as 0. The loader
checks every range before it reads (`fitsInBounds`, as rocjitsu does), so the default never
decides a result; it only keeps the readers total.
-/

namespace RjIsa.Launch

/-- One byte, 0 outside the image. -/
def byteAt (b : ByteArray) (o : Nat) : Nat := (b[o]?.getD 0).toNat

/-- The `n`-byte little-endian value at `o`. -/
def readLE (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + byteAt b (o + i)) 0

def u8 (b : ByteArray) (o : Nat) : Nat := byteAt b o
def u16 (b : ByteArray) (o : Nat) : Nat := readLE b o 2
def u32 (b : ByteArray) (o : Nat) : Nat := readLE b o 4
def u64 (b : ByteArray) (o : Nat) : Nat := readLE b o 8

/-- The `n`-byte big-endian value at `o` (msgpack). -/
def readBE (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc * 256 + byteAt b (o + i)) 0

/-- `detail::fits_in_bounds`: `[offset, offset + size)` lies in `[0, limit)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/file_io.cpp:16-18 @ e74d2436 -/
def fitsInBounds (offset size limit : Nat) : Bool := offset ≤ limit && size ≤ limit - offset

/-- `[o, o + n)` of the image (clipped to the image). -/
def slice (b : ByteArray) (o n : Nat) : ByteArray := b.extract o (o + n)

/-- Length of the NUL-terminated string at `o`, at most `max` bytes (`strnlen`). -/
def strnlenAux (b : ByteArray) (o acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 => if byteAt b (o + acc) == 0 then acc else strnlenAux b o (acc + 1) fuel

def strnlen (b : ByteArray) (o max : Nat) : Nat := strnlenAux b o 0 max

/-- Bytes as a string, one character per byte (Latin-1): injective, so names compare as the byte
strings rocjitsu compares. -/
def latin1 (b : ByteArray) : String := String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

/-- The NUL-terminated string at `o` of at most `max` bytes, as `std::string(p, strnlen(p, max))`. -/
def cstr (b : ByteArray) (o max : Nat) : String := latin1 (slice b o (strnlen b o max))

/-- A string's bytes (inverse of `latin1` on Latin-1 strings). -/
def latin1Bytes (s : String) : ByteArray := ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩

/-- `n` little-endian bytes of `v`. -/
def leBytesOf (v n : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => (v >>> (8 * i)).toUInt8⟩

/-- Round `x` up to a multiple of `g` (`g > 0`). -/
def alignUp (x g : Nat) : Nat := (x + g - 1) / g * g

/-- `util::ceil_div_or_one`: `⌈a / b⌉`, and 1 for a zero divisor.

Upstream: emulation/rocjitsu/lib/util/include/util/bit.h:263-277 @ e74d2436 -/
def ceilDivOrOne (a b : Nat) : Nat := if b == 0 then 1 else (a + b - 1) / b

/-- Bits `[lo, lo + w)` of `x`. -/
def bits (x lo w : Nat) : Nat := (x >>> lo) % 2 ^ w

/-- Lower-case hex of `v`, at least `digits` digits, `0x` prefix. -/
def hexN (v digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  "0x" ++ String.ofList (List.replicate (digits - s.length) '0') ++ s

/-- Lower-case hex of bytes, two digits each, no prefix. -/
def hexBytes (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length < 2 then "0" ++ s else s)

end RjIsa.Launch
