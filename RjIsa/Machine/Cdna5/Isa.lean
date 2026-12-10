-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Isa
import RjIsa.Exec.Families.Cdna5Step

/-!
# The gfx1250 instance of the machine

`Isa.cdna5` runs gfx1250 (`cdna5`, wave32) waves on the machine of `RjIsa.Machine.Isa`: the cdna5
decoder (`Decode.Cdna5.decodeWindow` with the gfx1250 features), the class table
`Exec.Table.forms5`, the locked step `Step.Cdna5.executeLocked`, and

* `aluIssue`: `Step.Cdna5.issueWords`, the cdna5 issue boundary (trap entry and `s_code_end`
  after their wait, indirect PC writes, the setreg hazard, the declining ALU exception handler);
* `reachesExecute`: the before-execute hook, which `s_trap` (entering a handler) and `s_code_end`
  reach only once every counter has drained, and which no gfx1250 instruction skips (no cdna5
  class is VSKIP-affected);
* `isMemClass`: the classes of the memory encodings (SMEM, VDS, VBUFFER, VIMAGE, VFLAT, VSCRATCH,
  VGLOBAL) but the SCTRL ones (`s_dcache_inv`, `ds_nop`, `global_inv`, `global_wbinv`, which hand
  over no request);
* `memIssue`, `retryStep`: the memory issue of `RjIsa.Mem.Cdna5.Issue` (p8-mem1, p8-mem2); until
  it is on the branch, a memory class is a model gap (`memIssueGap`).

The machine models `ComputeUnitCore::step()` (`step_impl<false>`): no async instruction window
exists there, so its drain is a no-op and no submit clears the setreg hazard latch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4204-4356 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5

open RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig}

/-- The memory encodings of the cdna5 decoder. -/
def memFam : Decode.Cdna5.Fam → Bool
  | .smem | .vds | .vbuffer | .vimage | .vflat | .vscratch | .vglobal => true
  | _ => false

/-- A cdna5 memory class: a memory encoding whose class the SCTRL family does not own. -/
def isMemClass (cls : Nat) : Bool :=
  memFam (Decode.Cdna5.clsOf cls).fam && (Families.Cdna5.Sctrl.table cls).isNone

/-- The gfx1250 decoder. -/
def decode (w : Array (BitVec 32)) : Except String (Decode.Cdna5.DecodedInst × Nat) :=
  Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w

/-- The instruction reaches execution (`onAmdgpuBeforeExecuteInstruction`): it decodes to a
covered class, and an `s_trap` that enters a handler or an `s_code_end` does not wait for its
counters.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3413-3433 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3651-3662 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3674-3680 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3734 @ e74d2436 -/
def reachesExecute (w : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Exec.Cdna5.Form) : Option Decode.Cdna5.DecodedInst :=
  match decode w with
  | .error _ => none
  | .ok (d, _) =>
    match table d.cls with
    | none => none
    | some f =>
      let trapping := f.softwareTrap || f.codeEnd
      let entersTrap := trapping && !s.trap.inTrapHandler && s.cu.tba != 0
      if (entersTrap || f.codeEnd) && !RjIsa.Step.waitAllTarget.satisfied s.wait then none
      else some d

/-- The memory issue before `RjIsa.Mem.Cdna5.Issue` is on the branch: a model gap. -/
def memIssueGap (_c : WaveConfig) (_table : Nat → Option Exec.Cdna5.Form) (_w : Array (BitVec 32))
    (_s : WaveState _c) (_m : MemSys) : Except Gap (MemStepOf Pending _c) :=
  .error { reason := "the cdna5 memory issue is not modeled on this branch" }

/-- The retry of a retained cdna5 request before `RjIsa.Mem.Cdna5.Issue` is on the branch. -/
def retryStepGap (_tokens : List WaitCounterType) (_issuePc : BitVec 64) (_s : WaveState c)
    (_p : Pending) (_m : MemSys) (_t : Issue.Trace) (_fx : Effects) :
    Except Gap (RetryStepOf Pending c) :=
  .error { reason := "the cdna5 memory retry is not modeled on this branch" }

end RjIsa.Machine.Cdna5

namespace RjIsa.Machine.Isa

open RjIsa.Exec RjIsa.Mem

/-- gfx1250 (module docstring). -/
@[reducible] def cdna5 : Isa where
  name := "cdna5"
  family := .cdna5
  waveSize := 32
  laneMaskBits := 32
  Form := Exec.Cdna5.Form
  Inst := Decode.Cdna5.DecodedInst
  Pend := Pending
  table := Exec.Table.forms5
  decode := Machine.Cdna5.decode
  cls := fun d => d.cls
  mnemonic := fun d => d.mnemonic
  isMemClass := Machine.Cdna5.isMemClass
  locked := fun c f d s => RjIsa.Step.Cdna5.executeLocked c f (RjIsa.Step.Cdna5.instOfDecoded d) s
  reachesExecute := fun w s table => Machine.Cdna5.reachesExecute w s table
  aluIssue := fun c w s table => RjIsa.Step.Cdna5.issueWords c w s table
  memIssue := Machine.Cdna5.memIssueGap
  retryStep := fun tokens issuePc s p m t fx => Machine.Cdna5.retryStepGap tokens issuePc s p m t fx
  pendScalar := fun p => match p with
    | .scalar _ => true
    | .vector _ => false

end RjIsa.Machine.Isa
