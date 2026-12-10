-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Step
import RjIsa.Mem.Cdna5.Request

/-!
# cdna5 memory forms

A gfx1250 memory class body is a `MemFn`: over the cdna5 instruction carrier
(`Exec.Cdna5.Inst`) it reads the pre-state and ends in a `Res`, the register part and the
request (`RjIsa.Mem.Cdna5.Request`). `memForm` makes its `Exec.Cdna5.Form`: not VALU, not SALU,
its kernel the register-level body (`Body.toBody`: the request's cdna4 projection in
`Result.mem`). `runMem` runs the body as `execute_instruction_locked` does on a memory form (the
error and the setreg latch cleared first; neither the `S_SET_VGPR_MSB` drop nor the TTMP SCC rule
applies to a memory form) and `request` is the request it hands over.
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5
open RjIsa.Operand (applyWrites readLoc)

/-- A gfx1250 memory class body. -/
abbrev MemFn := WaveConfig → Inst → Body

/-- The form of a memory class.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436 -/
def memForm (name : String) (b : MemFn) : Form :=
  { name, isValu := false, isSalu := false, kernel := .body fun c i => (b c i).toBody }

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
