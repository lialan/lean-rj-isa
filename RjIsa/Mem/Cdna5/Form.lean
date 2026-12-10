-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.MemForm
import RjIsa.Operand.Slice

/-!
# Running a cdna5 memory form

`runMem` runs a memory class body (`RjIsa.Mem.Cdna5.MemFn`) as `execute_instruction_locked` does
on a memory form (the error and the setreg latch cleared first; neither the `S_SET_VGPR_MSB` drop
nor the TTMP SCC rule applies to a memory form) and `request` is the request it hands over;
`formRequest` is a form's (its `memAt` body on the state, else its `mem` body).
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5
open RjIsa.Operand (applyWrites readLoc)

variable {c : WaveConfig}

/-- The state a memory body runs on in `execute_instruction_locked`: the error and the setreg
latch cleared.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1683 @ e74d2436 -/
def lockedPre (s : WaveState c) : WaveState c := (s.clearExecError.consumeSetregVgprMsbHazard).2

/-- A body on a state: the post-state and its `Res`, or the gap. -/
def runBodyOn (b : Body) (s : WaveState c) : Except Gap (WaveState c × Res) :=
  match (ExceptT.run b).run (readLoc s) with
  | .ok r => .ok (applyWrites s r.result.writes, r)
  | .error g => .error g

/-- A memory body on the locked pre-state: the post-state and its `Res`, or the gap. -/
def runMem (c : WaveConfig) (b : MemFn) (i : Inst) (s : WaveState c) :
    Except Gap (WaveState c × Res) :=
  runBodyOn (b c i) (lockedPre s)

/-- The request a memory body hands over at the callback boundary (`none` for a gap). -/
def request (c : WaveConfig) (b : MemFn) (i : Inst) (s : WaveState c) : Option MemRequest :=
  match runMem c b i s with
  | .ok (_, r) => r.req
  | .error _ => none

/-- A form's memory body on the locked pre-state: `memAt` on that state when set, else `mem`
(`none`: not a memory form). -/
def formBody (f : Form) (i : Inst) (s : WaveState c) : Option Body :=
  match f.memAt with
  | some b => some (b c i (lockedPre s))
  | none => f.mem.map fun b => b c i

/-- The request a form's memory body hands over at the callback boundary (`none`: not a memory
form, or a gap). -/
def formRequest (f : Form) (i : Inst) (s : WaveState c) : Option MemRequest :=
  (formBody f i s).bind fun b =>
    match runBodyOn b (lockedPre s) with
    | .ok (_, r) => r.req
    | .error _ => none

end RjIsa.Mem.Cdna5
