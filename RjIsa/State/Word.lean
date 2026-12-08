-- SPDX-License-Identifier: MIT
import RjIsa.Arch

/-!
# Word helpers

64-bit register pairs as two 32-bit words, in the bit-mask form rocjitsu uses for its pair
updates (`(exec_ & 0xffffffff00000000ULL) | val`), and total vector reads. Lemmas are in
`RjIsa.Verify.State`.
-/

namespace RjIsa

/-- The low-word mask `0x00000000ffffffff`. -/
def loMask64 : BitVec 64 := (BitVec.allOnes 32).setWidth 64

/-- Low 32 bits of a pair. -/
def lo32 (x : BitVec 64) : BitVec 32 := x.extractLsb' 0 32

/-- High 32 bits of a pair. -/
def hi32 (x : BitVec 64) : BitVec 32 := x.extractLsb' 32 32

/-- `(uint64_t{hi} << 32) | lo`. -/
def pack (hi lo : BitVec 32) : BitVec 64 := (hi.setWidth 64 <<< 32) ||| lo.setWidth 64

/-- Replace the low word: `(x & 0xffffffff00000000) | v`. -/
def setLo (x : BitVec 64) (v : BitVec 32) : BitVec 64 := (x &&& ~~~loMask64) ||| v.setWidth 64

/-- Replace the high word: `(x & 0xffffffff) | (uint64_t{v} << 32)`. -/
def setHi (x : BitVec 64) (v : BitVec 32) : BitVec 64 := (x &&& loMask64) ||| (v.setWidth 64 <<< 32)

/-- `(old & ~mask) | (val & mask)`: the masked update of `set_exec`, `set_vcc` and friends. -/
def maskedUpdate (old val mask : BitVec 64) : BitVec 64 := (old &&& ~~~mask) ||| (val &&& mask)

/-- Total vector read: element `i`, or `d` past the end. -/
@[inline] def vget {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (d : α) : α :=
  if h : i < n then v[i] else d

/-- The mask of bits `[lo, lo + w)` of a 32-bit register (`((1 << w) - 1) << lo`). -/
def fieldMask32 (lo w : Nat) : BitVec 32 := (BitVec.allOnes w).setWidth 32 <<< lo

/-- A one-bit field of a 32-bit register. -/
@[inline] def bit32 (x : BitVec 32) (i : Nat) : Bool := x.getLsbD i

end RjIsa
