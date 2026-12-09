-- SPDX-License-Identifier: MIT

/-!
# Little-endian byte codec

The FFI wire formats (`docs/ffi.md`) are little-endian byte strings. `Reader` decodes them with
explicit bounds checks (every failure names the byte offset; a multi-byte field is read at once
when it is all there, byte by byte otherwise); the `put*` functions append to a `ByteArray`.
-/

namespace RjIsaFfi

/-- A decoding position in a byte string. -/
structure Reader where
  data : ByteArray
  pos : Nat := 0

/-- Decoding monad: a failure carries a diagnostic. -/
abbrev ReadM := StateT Reader (Except String)

namespace Reader

def fail {α : Type} (msg : String) : ReadM α := do
  let r ← get
  throw s!"byte {r.pos}: {msg}"

def u8 : ReadM UInt8 := do
  let r ← get
  if h : r.pos < r.data.size then
    set { r with pos := r.pos + 1 }
    return r.data[r.pos]
  else
    fail "truncated"

/-- Byte `p` of `d` widened (0 past the end; the readers check the bounds first). -/
@[inline] def byteAt (d : ByteArray) (p : Nat) : UInt32 := d[p]!.toUInt32

/-- The little-endian 32-bit word at byte `p` of `d`. -/
@[inline] def le32 (d : ByteArray) (p : Nat) : UInt32 :=
  byteAt d p ||| (byteAt d (p + 1) <<< 8) ||| (byteAt d (p + 2) <<< 16) |||
    (byteAt d (p + 3) <<< 24)

/-- `u16` byte by byte: a failure names the first missing byte. -/
def u16Bytes : ReadM UInt16 := do
  let a ← u8
  let b ← u8
  return a.toUInt16 ||| (b.toUInt16 <<< 8)

/-- Two bytes, read at once when both are there (the same value and position as `u16Bytes`). -/
def u16 : ReadM UInt16 := do
  let r ← get
  if r.pos + 2 ≤ r.data.size then
    set { r with pos := r.pos + 2 }
    return (byteAt r.data r.pos ||| (byteAt r.data (r.pos + 1) <<< 8)).toUInt16
  else
    u16Bytes

/-- Four bytes, read at once when all are there; otherwise two `u16`, so a failure names the
first missing byte. -/
def u32 : ReadM UInt32 := do
  let r ← get
  if r.pos + 4 ≤ r.data.size then
    set { r with pos := r.pos + 4 }
    return le32 r.data r.pos
  else
    let a ← u16
    let b ← u16
    return a.toUInt32 ||| (b.toUInt32 <<< 16)

/-- Eight bytes, read at once when all are there; otherwise two `u32`. -/
def u64 : ReadM UInt64 := do
  let r ← get
  if r.pos + 8 ≤ r.data.size then
    set { r with pos := r.pos + 8 }
    return (le32 r.data r.pos).toUInt64 ||| ((le32 r.data (r.pos + 4)).toUInt64 <<< 32)
  else
    let a ← u32
    let b ← u32
    return a.toUInt64 ||| (b.toUInt64 <<< 32)

/-- `n` raw bytes. -/
def bytes (n : Nat) : ReadM ByteArray := do
  let r ← get
  if r.pos + n ≤ r.data.size then
    set { r with pos := r.pos + n }
    return r.data.extract r.pos (r.pos + n)
  else
    fail s!"truncated: {n} bytes requested, {r.data.size - r.pos} left"

/-- `n` little-endian 32-bit words. -/
def words (n : Nat) : ReadM (Array UInt32) := do
  let r ← get
  if r.pos + 4 * n ≤ r.data.size then
    let mut out := Array.mkEmpty n
    for i in [0:n] do
      out := out.push (le32 r.data (r.pos + 4 * i))
    set { r with pos := r.pos + 4 * n }
    return out
  else
    fail s!"truncated: {n} words requested, {r.data.size - r.pos} bytes left"

/-- The remaining byte count. -/
def remaining : ReadM Nat := do
  let r ← get
  return r.data.size - r.pos

/-- Fail unless every byte was consumed. -/
def expectEnd : ReadM Unit := do
  let n ← remaining
  unless n == 0 do fail s!"{n} trailing bytes"

/-- Run a decoder on a whole byte string. -/
def run {α : Type} (d : ReadM α) (data : ByteArray) : Except String α :=
  (d.run { data }).map (·.1)

end Reader

def putU8 (b : ByteArray) (x : UInt8) : ByteArray := b.push x

def putU16 (b : ByteArray) (x : UInt16) : ByteArray :=
  (b.push x.toUInt8).push (x >>> 8).toUInt8

def putU32 (b : ByteArray) (x : UInt32) : ByteArray :=
  putU16 (putU16 b x.toUInt16) (x >>> 16).toUInt16

def putU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  putU32 (putU32 b x.toUInt32) (x >>> 32).toUInt32

def putBytes (b : ByteArray) (x : ByteArray) : ByteArray := b ++ x

def putWords (b : ByteArray) (xs : Array UInt32) : ByteArray :=
  xs.foldl putU32 b

/-- A UTF-8 string with a 32-bit byte-length prefix. -/
def putText32 (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  putBytes (putU32 b u.size.toUInt32) u

/-- FNV-1a, 64-bit, over the UTF-8 bytes of `names` each followed by a 0 byte: the digest that
ties a generated Lean table to the C++ table generated from the same list. -/
def fnv1a64 (names : Array String) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for s in names do
    for c in s.toUTF8 do
      h := (h ^^^ c.toUInt64) * 0x100000001b3
    h := (h ^^^ 0) * 0x100000001b3
  return h

end RjIsaFfi
