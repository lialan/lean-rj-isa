-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.Request

/-!
# cdna5 memory class forms

A gfx1250 memory class body is a `MemFn`: over the cdna5 instruction carrier
(`Exec.Cdna5.Inst`) it reads the pre-state and ends in a `Res`, the register part and the
request (`RjIsa.Mem.Cdna5.Request`). `memForm` makes its `Exec.Cdna5.Form`: not VALU, not SALU,
its kernel the register-level body (`Body.toBody`: the request's cdna4 projection in
`Result.mem`), its `mem` the body itself. A body that also reads wave state outside the read
locations is a `MemFnAt` and `memFormAt` makes its form (kernel on the whole state, `memAt`).

This file sits below the family tables (`RjIsa/Exec/Families/Cdna5/*.lean`), which import it;
running a body on a state (`RjIsa.Mem.Cdna5.runMem`) is in `RjIsa.Mem.Cdna5.Form`.
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5

/-- A gfx1250 memory class body. -/
abbrev MemFn := WaveConfig → Inst → Body

/-- The form of a memory class.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436 -/
def memForm (name : String) (b : MemFn) : Form :=
  { name, isValu := false, isSalu := false, kernel := .body fun c i => (b c i).toBody,
    mem := some b }

/-- A gfx1250 memory class body that reads wave state outside the read locations (such as
`scratch.laneSize`) from the state it runs on. -/
abbrev MemFnAt := (c : WaveConfig) → Inst → WaveState c → Body

/-- The form of a memory class whose body reads wave state outside the read locations: its kernel
runs the body on the whole state (`Kernel.full`), its `memAt` is the body itself.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436 -/
def memFormAt (name : String) (b : MemFnAt) : Form :=
  { name, isValu := false, isSalu := false,
    kernel := .full fun c i s => runBody (b c i s).toBody s, memAt := some b }

end RjIsa.Mem.Cdna5
