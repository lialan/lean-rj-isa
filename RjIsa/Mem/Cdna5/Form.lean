-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.MemForm
import RjIsa.Operand.Slice

/-!
# Running a cdna5 memory form

`runMem` runs a memory class body (`RjIsa.Mem.Cdna5.MemFn`) as `execute_instruction_locked` does
on a memory form (the error and the setreg latch cleared first; neither the `S_SET_VGPR_MSB` drop
nor the TTMP SCC rule applies to a memory form) and `request` is the request it hands over.
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5
open RjIsa.Operand (applyWrites readLoc)

variable {c : WaveConfig}

/-- The state a memory body runs on in `execute_instruction_locked`: the error and the setreg
latch cleared.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1683 @ e74d2436 -/
def lockedPre (s : WaveState c) : WaveState c := (s.clearExecError.consumeSetregVgprMsbHazard).2

/-- A memory body on the locked pre-state: the post-state and its `Res`, or the gap. -/
def runMem (c : WaveConfig) (b : MemFn) (i : Inst) (s : WaveState c) :
    Except Gap (WaveState c × Res) :=
  let s := lockedPre s
  match (ExceptT.run (b c i)).run (readLoc s) with
  | .ok r => .ok (applyWrites s r.result.writes, r)
  | .error g => .error g

/-- The request a memory body hands over at the callback boundary (`none` for a gap). -/
def request (c : WaveConfig) (b : MemFn) (i : Inst) (s : WaveState c) : Option MemRequest :=
  match runMem c b i s with
  | .ok (_, r) => r.req
  | .error _ => none

end RjIsa.Mem.Cdna5
