-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Disasm
import RjIsa.Decode.Cdna5.Disasm

/-!
# Decoding for a target

The arch-generic decoder entry points: `decodeWindowFor a` selects the decoder of target `a`'s
ISA family, as rocjitsu's target registry does (`create_target_decoder`): the cdna4 decoder for
gfx950 (`RjIsa.Decode.decodeWindow`, unchanged), the cdna5 decoder with the target's
instruction-feature mask for gfx1250 and gfx1251 (`RjIsa.Decode.Cdna5.decodeWindow`). Targets
without a Lean decoder are rejected.

An `AnyInst` is a decoded instruction of either family; its views (size, words, mnemonic,
disassembly) are the family's.
-/

namespace RjIsa.Decode

/-- The cdna5 decoder's instruction-feature mask of a target (`target_descriptor.h`), none for
other families.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/target_descriptor.h:20,27 @ e74d2436 -/
def cdna5Features : Arch → Option Nat
  | .gfx1250 => some Cdna5.gfx1250Features
  | .gfx1251 => some Cdna5.gfx1251Features
  | _ => none

/-- A decoded instruction of the cdna4 or the cdna5 decoder. -/
inductive AnyInst where
  | cdna4 (i : DecodedInst)
  | cdna5 (i : Cdna5.DecodedInst)
  deriving Inhabited, DecidableEq, Repr

/-- `Decoder::decode_window` of target `a`'s decoder: the instruction and its length in words,
or rocjitsu's error message. -/
def decodeWindowFor (a : Arch) (ws : Array (BitVec 32)) : Except String (AnyInst × Nat) :=
  match a with
  | .gfx950 =>
    match decodeWindow ws with
    | .ok (i, n) => .ok (.cdna4 i, n)
    | .error e => .error e
  | _ =>
    match cdna5Features a with
    | some feats =>
      match Cdna5.decodeWindow feats ws with
      | .ok (i, n) => .ok (.cdna5 i, n)
      | .error e => .error e
    | none => .error ("no Lean decoder for target " ++ a.name)

/-- Decode the first instruction of a word stream for target `a`. -/
def decodeFor (a : Arch) (ws : Array (BitVec 32)) : Option (AnyInst × Nat) :=
  match decodeWindowFor a ws with
  | .ok r => some r
  | .error _ => none

/-- The instruction's words. -/
def AnyInst.encode : AnyInst → Array (BitVec 32)
  | .cdna4 i => RjIsa.Decode.encode i
  | .cdna5 i => Cdna5.encode i

/-- Size in bytes. -/
def AnyInst.size : AnyInst → Nat
  | .cdna4 i => i.size
  | .cdna5 i => i.size

/-- `mnemonic()`. -/
def AnyInst.mnemonic : AnyInst → String
  | .cdna4 i => i.mnemonic
  | .cdna5 i => i.mnemonic

/-- `disassemble()`. -/
def AnyInst.disasm : AnyInst → String
  | .cdna4 i => i.disasm
  | .cdna5 i => i.disasm

/-- The gfx950 entry point is the cdna4 decoder. -/
theorem decodeWindowFor_gfx950 (ws : Array (BitVec 32)) :
    decodeWindowFor .gfx950 ws = (decodeWindow ws).map fun r => (.cdna4 r.1, r.2) := by
  unfold decodeWindowFor
  cases decodeWindow ws <;> rfl

/-- The gfx1250 and gfx1251 entry points are the cdna5 decoder with the target's feature mask. -/
theorem decodeWindowFor_gfx1250 (ws : Array (BitVec 32)) :
    decodeWindowFor .gfx1250 ws =
      (Cdna5.decodeWindow Cdna5.gfx1250Features ws).map fun r => (.cdna5 r.1, r.2) := by
  simp only [decodeWindowFor, cdna5Features]
  cases Cdna5.decodeWindow Cdna5.gfx1250Features ws <;> rfl

theorem decodeWindowFor_gfx1251 (ws : Array (BitVec 32)) :
    decodeWindowFor .gfx1251 ws =
      (Cdna5.decodeWindow Cdna5.gfx1251Features ws).map fun r => (.cdna5 r.1, r.2) := by
  simp only [decodeWindowFor, cdna5Features]
  cases Cdna5.decodeWindow Cdna5.gfx1251Features ws <;> rfl

end RjIsa.Decode
