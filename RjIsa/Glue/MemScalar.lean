-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Scalar
import RjIsa.Mem.Request

/-!
# Memory glue: scalar operands by selector

The address helpers read scalar operands by their raw encoded selector (SBASE, SOFFSET, SADDR,
SRSRC) through `scalar_operand_read.h`, not through the decoded operands: a selector resolves to
one complete, homogeneous register range (`resolve_scalar_storage_range`), TTMPs read as
`DISCARD` without TTMP access, and a range that does not resolve makes the reader fail
(`try_read_scalar_selector`), which the callers turn into a rejected request or no request.

`resolveScalarStorageRange` is pure in the configuration; the readers are read programs.
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- `scalar_register_for_selector`: the register file and index of one selector.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:22-52 @ e74d2436 -/
def scalarRegisterForSelector (c : WaveConfig) (sel : Nat) : Option ScalarRange :=
  let f := c.family
  if f.usesLegacyFlatScratchSgprs && Sel.flatScratchLo ≤ sel && sel ≤ Sel.flatScratchHi then
    some ⟨.flatScratch, sel - Sel.flatScratchLo, 1⟩
  else if sel ≤ Sel.sgprLast then some ⟨.sgpr, sel, 1⟩
  else if sel ≤ Sel.vccHi then some ⟨.vcc, sel - Sel.vccLo, 1⟩
  else if sel ≤ Sel.ttmpLast then some ⟨.ttmp, sel - Sel.ttmpFirst, 1⟩
  else if scalarSelectorIsNull f sel then some ⟨.discard, 0, 1⟩
  else if sel == scalarM0Selector f then some ⟨.m0, 0, 1⟩
  else if Sel.execLo ≤ sel && sel ≤ Sel.execHi then some ⟨.exec, sel - Sel.execLo, 1⟩
  else none

/-- `resolve_scalar_storage_range`: `count` selectors from `sel` name consecutive storage of one
register file (NULL is complete by itself); SGPR ranges must lie in the rounded allocation and
the wave's block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:58-90 @ e74d2436 -/
def resolveScalarStorageRange (c : WaveConfig) (sel count : Nat) : Option ScalarRange :=
  if count == 0 || count > 255 || sel + (count - 1) > 0xFFFFFFFF then none
  else match scalarRegisterForSelector c sel with
    | none => none
    | some r =>
      let first := { r with width := count }
      if first.storage == .sgpr && exceedsRoundedSgprAllocation c first.index count then none
      else if first.storage == .discard then some first
      else if !((List.range count).drop 1).all (fun o =>
          match scalarRegisterForSelector c (sel + o) with
          | some cur => cur.storage == first.storage && cur.index == first.index + o
          | none => false) then none
      else if first.storage == .sgpr && !ownsSgpr c first.index count then none
      else some first

/-- `resolve_scalar_register_range`: a TTMP range reads as `DISCARD` without TTMP access.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:93-101 @ e74d2436 -/
def resolveScalarRegisterRangeP (c : WaveConfig) (sel count : Nat) : Rd (Option ScalarRange) :=
  match resolveScalarStorageRange c sel count with
  | none => pure none
  | some r =>
    if r.storage == .ttmp then do
      let ok ← shaderCanAccessTtmpP c
      pure (some (if ok then r else ⟨.discard, 0, r.width⟩))
    else pure (some r)

/-- `resolve_scalar_destination_range`: the register range, with a TTMP destination the shader
may not write turned into `DISCARD` (`scalar_write_range`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:136-152 @ e74d2436 -/
def resolveScalarDestinationRangeP (c : WaveConfig) (sel count : Nat) :
    Rd (Option ScalarRange) := do
  match ← resolveScalarRegisterRangeP c sel count with
  | none => pure none
  | some r =>
    if r.storage == .ttmp then do
      let w ← shaderCanWriteTtmpP
      pure (some (if w then r else { r with storage := .discard }))
    else pure (some r)

/-- `read_scalar_register`: one dword of a resolved range (0 past its width).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:187-216 @ e74d2436 -/
def readScalarRegisterP (c : WaveConfig) (r : ScalarRange) (offset : Nat := 0) :
    Rd (BitVec 32) :=
  if r.width ≤ offset then pure 0
  else
    let index := r.index + offset
    let half (v : BitVec 64) : BitVec 32 := if index == 0 then lo32 v else hi32 v
    match r.storage with
    | .sgpr => readSgprP c index
    | .flatScratch => half <$> flatScratchP c
    | .vcc => half <$> vccRawP c
    | .ttmp => readTtmpP c index
    | .m0 => getCell .m0
    | .exec => half <$> execRawP
    | .discard => pure 0

/-- `read_scalar_register64`: the first two dwords of a resolved range (0 below width 2).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:219-237 @ e74d2436 -/
def readScalarRegister64P (c : WaveConfig) (r : ScalarRange) : Rd (BitVec 64) :=
  if r.width < 2 then pure 0
  else match r.storage with
    | .sgpr => readSgpr64P c r.index
    | .ttmp => readTtmp64P c r.index
    | .flatScratch => flatScratchP c
    | .vcc => vccRawP c
    | _ => do
      let lo ← readScalarRegisterP c r 0
      let hi ← readScalarRegisterP c r 1
      pure (pack hi lo)

/-- `read_scalar_selector`: 0 when the selector does not resolve.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:248-251 @ e74d2436 -/
def readScalarSelectorP (c : WaveConfig) (sel : Nat) : Rd (BitVec 32) := do
  match ← resolveScalarRegisterRangeP c sel 1 with
  | some r => readScalarRegisterP c r
  | none => pure 0

/-- `try_read_scalar_selector`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:263-270 @ e74d2436 -/
def tryReadScalarSelectorP (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 32)) := do
  match ← resolveScalarRegisterRangeP c sel 1 with
  | some r => some <$> readScalarRegisterP c r
  | none => pure none

/-- `try_read_scalar_selector64`: the pair must resolve to one register file.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:272-279 @ e74d2436 -/
def tryReadScalarSelector64P (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 64)) := do
  match ← resolveScalarRegisterRangeP c sel 2 with
  | some r => some <$> readScalarRegister64P c r
  | none => pure none

end RjIsa.Glue.Mem
