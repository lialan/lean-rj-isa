-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Access

/-!
# Instruction-level operand guards

The operand rules `ComputeUnitCore::execute_instruction_locked` applies around every instruction
body:

* `begin_instruction_execution` clears the execution error;
* a VALU instruction whose VGPR destination lies outside its allocated bank (after GPR indexing)
  is discarded on CDNA1/3/4 (`discards_valu_result`): the body does not run;
* a SALU instruction whose first destination is a TTMP the shader may not write keeps SCC: the
  pre-instruction SCC is written back after the body.

Outside this layer: the gfx1250 `S_SETREG`/`S_SET_VGPR_MSB` hazard (never armed on gfx950), the
static ISA diagnostics of flagged instructions, and the memory-destination qualification of
cdna4 memory instructions (`qualify_cdna4_memory_destination`, unit U-MEM).
-/

namespace RjIsa.Operand

open WaveState

/-- One destination of `Wavefront::valu_destinations_allocated` (`ndst` destinations in all): a
VGPR destination (decoded identity, GPR indexing applied to ordinary VGPRs) lies in its bank, and
in a multi-destination instruction an SGPR destination lies in the rounded SGPR allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:29-55 @ e74d2436 -/
def dstAllocatedP (c : WaveConfig) (ndst : Nat) (o : Opnd) : Rd Bool :=
  match o.decodedVgpr with
  | some (idx, w) =>
    if o.size != 0 then do
      let acc := decide (IsaFamily.accVgprOffset ≤ idx)
      let start ← if acc then pure idx else applyGprIdxP c idx o.role
      pure ((c.vgprBank acc).contains start w)
    else byRef
  | none => byRef
where
  byRef : Rd Bool :=
    match o.toRegisterRef with
    | some r =>
      if r.cls == .sgpr && ndst > 1 && exceedsRoundedSgprAllocation c r.index r.width then
        pure false
      else if r.cls == .vgpr || r.cls == .accVgpr then do
        let acc := r.cls == .accVgpr
        let start ← if acc then pure (IsaFamily.accVgprOffset + r.index)
          else applyGprIdxP c r.index o.role
        pure ((c.vgprBank acc).contains start r.width)
      else pure true
    | none => pure true

/-- `Wavefront::valu_destinations_allocated`: every destination passes `dstAllocatedP`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:28-58 @ e74d2436 -/
def valuDestinationsAllocatedP (c : WaveConfig) (dsts : List Opnd) : Rd Bool :=
  go dsts
where
  go : List Opnd → Rd Bool
    | [] => pure true
    | o :: os => do
      let ok ← dstAllocatedP c dsts.length o
      if ok then go os else pure false

/-- `Wavefront::discards_valu_result` for the cdna4 operand backend: VALU instructions on
CDNA1/3/4 with an unallocated destination. (The RDNA arms use a different allocation check and
RDNA operands; they are not part of this layer.)

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:197-213 @ e74d2436 -/
def discardsValuResultP (c : WaveConfig) (isValu : Bool) (dsts : List Opnd) : Rd Bool :=
  if isValu && (c.family == .cdna1 || c.family == .cdna3 || c.family == .cdna4) then
    (fun ok => !ok) <$> valuDestinationsAllocatedP c dsts
  else pure false

/-- Whether a SALU instruction preserves SCC: the shader may not write TTMPs and the first
destination is a TTMP selector (108-123) whose register reference is a TTMP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1692-1701 @ e74d2436 -/
def preserveSccP (isSalu : Bool) (dsts : List Opnd) : Rd Bool :=
  match dsts with
  | [] => pure false
  | d :: _ =>
    if !isSalu then pure false
    else do
      let canWrite ← shaderCanWriteTtmpP
      pure (!canWrite && Sel.ttmpFirst ≤ d.ev && d.ev ≤ Sel.ttmpLast &&
        (match d.toRegisterRef with | some r => r.cls == .ttmp | none => false))

/-- `execute_instruction_locked` around a body: clear the error, discard an unallocated VALU
result, otherwise run the body and, for a protected TTMP destination, restore SCC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:923-927 @ e74d2436 -/
def lockedP (c : WaveConfig) (isValu isSalu : Bool) (dsts : List Opnd) (body : Eff) : Eff := do
  let discard ← discardsValuResultP c isValu dsts
  if discard then pure [.clearError]
  else do
    let preserve ← preserveSccP isSalu dsts
    let saved ← if preserve then sccP else pure false
    let ws ← body
    pure (.clearError :: ws ++ (if preserve then writeSccW saved else []))

end RjIsa.Operand
