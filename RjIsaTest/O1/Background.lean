-- SPDX-License-Identifier: MIT

/-!
# O1 background

Every storage word of an O1 record's full pre-state that the record does not list in its
pre-slice holds a seeded background value (`oracle/isarec/src/isarec.h`): word `key` of a record
with seed `seed` is the low 32 bits of `splitmix64(seed + key)`, with keys SGPR `i` ↦ `i`,
TTMP `i` ↦ `0x100 + i` and VGPR `r` lane `l` ↦ `0x10000 + 64 r + l`.
-/

namespace RjIsaTest.O1

/-- The SplitMix64 finalizer (`isarec::splitmix64`). -/
def splitmix64 (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- Background word of cell `key` (`isarec::background`). -/
def background (seed key : UInt64) : BitVec 32 := BitVec.ofNat 32 (splitmix64 (seed + key)).toNat

def keySgpr (i : Nat) : UInt64 := i.toUInt64
def keyTtmp (i : Nat) : UInt64 := 0x100 + i.toUInt64
def keyVgpr (r l : Nat) : UInt64 := 0x10000 + (64 * r + l).toUInt64

-- The first SplitMix64 output for state 0 (Vigna's reference generator).
#guard splitmix64 0 = 0xe220a8397b1dcdaf

end RjIsaTest.O1
