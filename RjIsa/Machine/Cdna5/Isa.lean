-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Isa
import RjIsa.Machine.Cdna5.Mem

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
* `isMemClass`: the classes with issue metadata (`Mem.Cdna5.Gen.Meta.classMeta`), as on gfx950, and
  the tensor DMA classes (`Exec.Families.Cdna5.Vimage.classes`, which have no metadata and whose
  request the ALU path would drop); the memory encodings without a request (the SCTRL
  ones, `s_dcache_inv`, `ds_nop`, `global_inv`, `global_wbinv`, and the VINT DS lane operations,
  `ds_swizzle_b32`, `ds_permute_b32`, `ds_bpermute_b32`, `ds_bpermute_fi_b32`) issue as ALU classes;
* `memIssue`, `retryStep`, `Pend`: the memory issue of `RjIsa.Mem.Cdna5.Issue` and the tensor DMA
  issue of `RjIsa.Mem.Cdna5.TensorIssue`, each taken apart into the first step and the
  re-initiations of a kept request (`memIssueAll`, `RjIsa.Machine.Cdna5.Mem`);
* `pendScalar`, `pendTensor`, `tensorPipe`: a kept request waits in the scalar, the global or the
  tensor DMA pipeline; the tensor DMA pipeline ticks after the global one;
* `preIssue`: a pending memory trap (`pendingMemoryTrap`, which a memory violation at the cdna5
  issue boundary leaves) is delivered before the next fetch (`preIssue`);
* `issueTable`: the CU values of `Inputs.cuValues` (global time, doorbell, real time) in the
  bodies that read them (`withCuInputs`).

The machine models `ComputeUnitCore::step()` (`step_impl<false>`): no async instruction window
exists there, so its drain is a no-op and no submit clears the setreg hazard latch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4204-4356 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5

open RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig}

/-- A cdna5 memory class: one with issue metadata (`Mem.Cdna5.Gen.Meta.classMeta`, the classes
`Mem.Cdna5.Issue` issues as memory instructions) or a tensor DMA class (`TENSOR_LOAD_TO_LDS`,
`TENSOR_STORE_FROM_LDS`, which `Mem.Cdna5.TensorIssue` issues: `memIssueAll`). -/
def isMemClass (cls : Nat) : Bool :=
  (Mem.Cdna5.Gen.Meta.classMeta cls).isSome || Exec.Families.Cdna5.Vimage.classes.contains cls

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

/-- `s_get_shader_cycles_u64` with the CU values `v` (`withCuInputs`). -/
def shaderCyclesKernel (v : Exec.Cdna5.CuInputs) : Exec.Cdna5.Kernel :=
  .body fun c i => Glue.Cdna5.ScalarCtrl.sGetShaderCyclesU64Sop1 c v (Exec.Cdna5.opnd i.dsts 0)

/-- `s_sendmsg_rtn_b32`/`_b64` with the CU values `v` (`withCuInputs`). -/
def sendmsgRtnKernel (v : Exec.Cdna5.CuInputs) : Exec.Cdna5.Kernel :=
  .full fun c i s => runBody (Glue.Cdna5.ScalarCtrl.sSendmsgRtn c v s.ident.dispatchId
    (Exec.Cdna5.opnd i.dsts 0) (Exec.Cdna5.opnd i.srcs 0)) s

/-- The cdna5 table with the CU values `v` the SCTRL bodies read outside `CuView`
(`Exec.Cdna5.CuInputs`): `s_get_shader_cycles_u64` (class 7) reads the engine's global time,
`s_sendmsg_rtn_b32`/`_b64` (66, 67) the doorbell resolver's answer (`GET_DOORBELL`) and the
real-time timestamp in nanoseconds (`GET_REALTIME`: the host clock or the model time, as the
wave is configured). `none` is the table as it is, whose bodies take the defaults (a CU without
an engine or a doorbell resolver at model time 0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:132-136 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:414-441 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:247-252 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1232-1235 @ e74d2436 -/
def withCuInputs (v : Option Exec.Cdna5.CuInputs) (t : Nat → Option Exec.Cdna5.Form) :
    Nat → Option Exec.Cdna5.Form :=
  match v with
  | none => t
  | some v => fun k =>
    match k with
    | 7 => (t 7).map fun f => { f with kernel := shaderCyclesKernel v }
    | 66 | 67 => (t k).map fun f => { f with kernel := sendmsgRtnKernel v }
    | k => t k

/-- The start of `issue_instruction_impl`: a pending memory trap is delivered before the fetch.
With a trap handler (TBA set, not in the handler) or an unmaskable trap, the wave first waits for
every counter (`set_wait_all`; the async window it drains does not exist in `step()`); then the
trap is no longer pending and

* with a handler, the trap entry at the instruction's PC with trap id 0 (`enterTrapHandler5`);
* an unmaskable one without a handler is offered to the aperture-violation handler, which
  declines; no queue claims the exception (the CU runs no command processor), so the
  execution-failure handler is offered it and declines, and the dispatch is cancelled
  (`handle_instruction_failure`, `abort_dispatch`): the wave halts where it stands;
* otherwise the instruction issues.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3163-3195 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1548-1568 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1194 @ e74d2436 -/
def preIssue {P : Type} (sl : SlotOf P c) : Except Gap (SlotOf P c ⊕ SlotOf P c × Status) :=
  let s := sl.wave
  let pending := s.trap.pendingMemoryTrap
  if pending == .none then .ok (.inl sl)
  else
    let enters := s.cu.tba != 0 && !s.trap.inTrapHandler
    let unmaskable := pending == .unmaskable
    if (enters || unmaskable) && !s.wait.empty then
      .ok (.inr ({ sl with wave := (Event.waitFor RjIsa.Step.waitAllTarget).apply s }, .live))
    else
      let s := { s with trap := { s.trap with pendingMemoryTrap := .none } }
      if enters then
        match RjIsa.Step.Cdna5.enterTrapHandler5 s 0 s.pc with
        | none => .error { reason := "the HWREG table of this family cannot read STATE_PRIV" }
        | some t =>
          let o := { sl.obs with trapEntries := sl.obs.trapEntries + 1 }
          .ok (.inr ({ sl with wave := t, obs := o }, .live))
      else if unmaskable then
        let o := { sl.obs with apertureViolations := sl.obs.apertureViolations + 1,
                               executionFailures := sl.obs.executionFailures + 1 }
        .ok (.inr ({ sl with wave := s.setRunState .halted, cancelled := true, obs := o },
          .cancelled false))
      else .ok (.inl { sl with wave := s })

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
  Pend := Machine.Cdna5.Pend
  table := Exec.Table.forms5
  decode := Machine.Cdna5.decode
  cls := fun d => d.cls
  mnemonic := fun d => d.mnemonic
  isMemClass := Machine.Cdna5.isMemClass
  locked := fun c f d s => RjIsa.Step.Cdna5.executeLocked c f (RjIsa.Step.Cdna5.instOfDecoded d) s
  reachesExecute := fun w s table => Machine.Cdna5.reachesExecute w s table
  aluIssue := fun c w s table => RjIsa.Step.Cdna5.issueWords c w s table
  memIssue := Machine.Cdna5.memIssueAll
  retryStep := fun tokens issuePc s p m t fx => Machine.Cdna5.retryStep tokens issuePc s p m t fx
  pendScalar := Machine.Cdna5.pendScalar
  pendTensor := Machine.Cdna5.pendTensor
  tensorPipe := true
  preIssue := fun sl => Machine.Cdna5.preIssue sl
  issueTable := fun inp n s t => Machine.Cdna5.withCuInputs (inp.cuValues n s.ident) t

end RjIsa.Machine.Isa
