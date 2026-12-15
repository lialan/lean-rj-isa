-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.Scalar
import RjIsa.State.Hwreg
import RjIsa.Step
import RjIsa.Operand.Cdna5FromDecoded

/-!
# Executing one cdna5 instruction (walking skeleton)

The two boundaries of `RjIsa.Step` for a gfx1250 wave, over the cdna5 table (`Table.forms5`) and
the instruction carrier `Exec.Cdna5.Inst` (built by hand, or from the cdna5 decoder with
`instOfDecoded`; `issueWords` decodes and issues):

* `executeInstruction`: `execute_instruction_locked` (`executeLocked`), the causes and events;
* `issue`: clear the error; `s_trap` entering a handler and `s_code_end` first wait for every
  counter; clear the pending ALU causes; `s_trap` / `s_code_end` take the trap path (`trapIssue`:
  trap entry with the GFX12.5 wave-state layout, `enterTrapHandler5`, or `s_code_end`'s fatal
  halt, or `s_trap`'s PC advance); an indirect PC write checks its target (`indirect`);
  otherwise execute locked and finish (`finish`: a failed instruction halts with PC at the
  instruction, else PC advances; pending ALU causes under the trap enables are offered to the ALU
  exception handler, which declines, as the wave machine does on cdna4: `Machine.finishD`).

Differences from the cdna4 locked step (`Step.lockedX`):

* the setreg hazard: every instruction that reaches `execute_instruction_locked` consumes the
  latch `S_SETREG_IMM32_B32` to MODE arms (`WaveState.consumeSetregVgprMsbHazard`); when it was
  armed, an `S_SET_VGPR_MSB` is dropped: it succeeds and changes nothing;
* no VALU result discard (`discards_valu_result` is false on cdna5);
* no VSKIP: no cdna5 class is VSKIP-affected.

`s_trap` and `s_code_end` never reach `execute_instruction_locked` at issue: the trap path
clears the hazard latch itself (`begin_trap`) when the instruction proceeds.

Static ISA diagnostics (`check_static_isa_diagnostics`, the first check of
`execute_instruction_locked` after the setreg drop) are reported where the flags are: the families
whose bodies check them report them first in their body's events (VOPD
`INVALID_VOPD_OPERANDS`; WMMA IU8 and the VFP `V_DOT4_I32_IU8` `INVALID_IU_MODIFIERS`; the VFP
conversions `RESERVED_CVT_SCALE_SELECTOR`, `CHECK_CVT_SCALE_OVERLAP`); `staticUb` reports the rest
(`MISALIGNED_SCALAR_DATA`, set by `S_MOV_B64` and 15 SMEM loads) in front of the body's events at
both boundaries. No class is in both sets (`RjIsa.Verify.MachineCdna5`).

Not modeled here: memory, an illegal-instruction handler for `s_code_end` (the CU has none: the
wave takes the fatal halt). The async window does not exist at the pin (`async_mma_policy::
supported` is false for every family, so no CU runs `step_impl<true>` and nothing is submitted).
Handlers decline (`docs/machine.md`, "Handlers"): an ALU exception offer is recorded in
`Effects.aluExceptions` and the PC advances.
-/

namespace RjIsa.Step.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5
open RjIsa.Operand (applyWrites readLoc sccP writeSccW)

variable {c : WaveConfig}

/-- The TTMP SCC rule of `execute_instruction_locked` around a body: a SALU instruction whose
first destination is a protected TTMP restores SCC after the body.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1692-1702 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1713-1715 @ e74d2436 -/
def lockedBody (f : Form) (i : Inst) (body : Body) : Body := do
  let preserve ← liftRd (Operand.Cdna5.preserveSccP f.isSalu i.dsts)
  let saved ← liftRd (if preserve then sccP else pure false)
  let r ← body
  return { r with writes := r.writes ++ (if preserve then writeSccW saved else []) }

/-- A form's kernel under the TTMP SCC rule (a full-state kernel restores SCC on its result
state). -/
def runKernel (c : WaveConfig) (f : Form) (i : Inst) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  match f.kernel with
  | .body b => runBody (lockedBody f i (b c i)) s
  | .full k =>
    let preserve := (Operand.Cdna5.preserveSccP f.isSalu i.dsts).run (readLoc s)
    let saved := sccP.run (readLoc s)
    (k c i s).map fun (t, r) => (if preserve then applyWrites t (writeSccW saved) else t, r)

/-- `execute_instruction_locked` on a gfx1250 wave: begin the instruction (clear the error),
consume the setreg hazard latch, drop an `S_SET_VGPR_MSB` when it was armed, otherwise run the
kernel (`discards_valu_result` is false on cdna5).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:249-253 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:197-213 @ e74d2436 -/
def executeLocked (c : WaveConfig) (f : Form) (i : Inst) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (armed, s) := s.clearExecError.consumeSetregVgprMsbHazard
  if armed && f.setVgprMsb then .ok (s, { writes := [] })
  else runKernel c f i s

/-- The drop: with the latch armed, an `S_SET_VGPR_MSB` form only clears the error and the
latch. -/
theorem executeLocked_drop (f : Form) (i : Inst) (s : WaveState c) (hf : f.setVgprMsb = true)
    (h : s.ext.setregVgprMsbHazard = true) :
    executeLocked c f i s = .ok (s.clearExecError.clearSetregVgprMsbHazard, { writes := [] }) := by
  simp [executeLocked, WaveState.consumeSetregVgprMsbHazard, WaveState.clearExecError, h, hf]

/-- Otherwise the kernel runs on the state with the error and the latch cleared: every
instruction that reaches `execute_instruction_locked` consumes the latch. -/
theorem executeLocked_run (f : Form) (i : Inst) (s : WaveState c)
    (h : (s.ext.setregVgprMsbHazard && f.setVgprMsb) = false) :
    executeLocked c f i s = runKernel c f i s.clearExecError.clearSetregVgprMsbHazard := by
  simp [executeLocked, WaveState.consumeSetregVgprMsbHazard, WaveState.clearExecError, h]

/-- The cdna5 table runs only on a cdna5 wave. -/
def wrongFamily (c : WaveConfig) : Option Gap :=
  if c.family == .cdna5 then none
  else some { reason := s!"the cdna5 table needs a cdna5 wave, not {repr c.family}" }

/-- The cdna5 classes whose constructor sets `MISALIGNED_SCALAR_DATA`: `S_MOV_B64` (2), the
`S_LOAD_B64..B512` loads (264-268) and the `S_BUFFER_LOAD_*` loads (273-282). -/
def misalignedClasses : List Nat := [2, 264, 265, 266, 267, 268] ++ (List.range 10).map (273 + ·)

/-- `MISALIGNED_SCALAR_DATA` of a cdna5 instruction of class `k` and first word `w`, as its
constructor computes it from the encoding: an SGPR tuple that starts on an odd register (a 64-bit
tuple) or off a four-register boundary (a wider one), when it ends below VCC (`sdata + n <= 106`;
for `S_MOV_B64` a selector below 105). `S_LOAD_*` check SDATA,
`S_BUFFER_LOAD_B32/I8/U8/I16/U16` the SBASE pair (`sbase` in register pairs), the wider buffer
loads both.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1.cpp:73-75 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:73-75 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:111-113 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:149-151 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:187-189 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:225-227 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:399-401 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:437-442 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:479-484 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:521-526 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:563-568 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:605-610 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:647-649 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:685-687 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:723-725 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem.cpp:761-763 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:28-41 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/machine_insts_scalar.h:28-33 @ e74d2436 -/
def misalignedAt (k w : Nat) : Bool :=
  let sdst := (w >>> 16) % 128
  let ssrc0 := w % 256
  let sbase := w % 64
  let sdata := (w >>> 6) % 128
  let data (n mask : Nat) : Bool := sdata + n ≤ 106 && sdata &&& mask != 0
  let base : Bool := sbase * 2 + 4 ≤ 106 && sbase % 2 == 1
  match k with
  | 2 => (sdst < 105 && sdst % 2 == 1) || (ssrc0 < 105 && ssrc0 % 2 == 1)
  | 264 => data 2 1
  | 265 => data 4 3
  | 266 => data 8 3
  | 267 => data 16 3
  | 268 => data 3 3
  | 274 => data 2 1 || base
  | 275 => data 4 3 || base
  | 276 => data 8 3 || base
  | 277 => data 16 3 || base
  | 278 => data 3 3 || base
  | 273 | 279 | 280 | 281 | 282 => base
  | _ => false

/-- `misalignedAt` on the class and first word of `i`. -/
def misalignedScalarData (i : Inst) : Bool := misalignedAt i.cls (i.words.getD 0 0).toNat

/-- The reason `report_static_isa_diagnostics` gives `MISALIGNED_SCALAR_DATA`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2062-2064 @ e74d2436 -/
def misalignedReason : String := "misaligned scalar data tuple"

/-- `check_static_isa_diagnostics` for the flags no family body reports (module docstring):
`MISALIGNED_SCALAR_DATA`, which does not look at EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:198-205 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1688 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2064 @ e74d2436 -/
def staticUb (i : Inst) : List Event :=
  if misalignedScalarData i then Glue.Diag.ub misalignedReason else []

theorem misalignedAt_classes (k w : Nat) (h : misalignedAt k w = true) :
    k ∈ misalignedClasses := by
  unfold misalignedAt at h
  split at h <;> first | decide | simp at h

/-- Only the classes of `misalignedClasses` report a shared static diagnostic. -/
theorem staticUb_classes (i : Inst) (h : staticUb i ≠ []) : i.cls ∈ misalignedClasses := by
  unfold staticUb at h
  by_cases hm : misalignedScalarData i = true
  · exact misalignedAt_classes _ _ hm
  · simp [hm] at h

/-- `ComputeUnitCore::execute_instruction` on a cdna5 instruction: the locked kernel, its causes
and events after the shared static diagnostics (`staticUb`); the callback result is failure when
the instruction reported an execution error.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1668-1677 @ e74d2436 -/
def executeInstruction (c : WaveConfig) (i : Inst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Outcome c :=
  match wrongFamily c, table i.cls with
  | some g, _ => .gap g
  | none, none => .gap { reason := s!"cdna5 class {i.cls} is not covered" }
  | none, some f =>
    match executeLocked c f i s with
    | .error g => .gap g
    | .ok (t, r) =>
      let t := afterBody t r
      .done t { bodyEffects s t r with
        result := t.execError.isNone, events := staticUb i ++ r.events } r.allow

/-- `ComputeUnitCore::enter_trap_handler` with the GFX12.5 wave-state layout (gfx1250, whose
workgroup ids live in the TTMPs, so TTMP8-10 are left alone): TTMP0/1 the PC (57 bits) with the
four-bit trap id in TTMP1[31:28], TTMP11[23] the debug flag, TTMP12 the whole STATE_PRIV
register, TTMP14/15 the TMA; record the trap state, enter the handler, drop the sleep (the
wakeup-credit targets), STATUS = saved STATUS | PRIV, and jump to the TBA. `none` when the
family's HWREG table cannot read STATE_PRIV.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:888-967 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:233-252 @ e74d2436 -/
def enterTrapHandler5 (s : WaveState c) (trapId : BitVec 32) (savedPc : BitVec 64) :
    Option (WaveState c) :=
  let saved := s.status
  let s := s.setTtmp 0 (lo32 savedPc)
  let s := s.setTtmp 1 ((hi32 savedPc &&& 0x01FFFFFF#32) ||| ((trapId &&& 0xF#32) <<< 28))
  let s := s.setTtmp 11 ((s.readTtmp 11 &&& ~~~(1#32 <<< 23)) |||
    (if s.cu.trapDebugEnabled then 1#32 <<< 23 else 0))
  match Hwreg.getreg s.cu s (BitVec.ofNat 16 (4 + 31 * 2 ^ 11)) with
  | none => none
  | some (_, statePriv) =>
    let s := s.setTtmp 12 statePriv
    let s := s.setTtmp 14 (lo32 s.cu.tma)
    let s := s.setTtmp 15 (hi32 s.cu.tma)
    let s := { s with trap := { s.trap with
      trapId, savedStatus := saved, savedExec := s.execMask, interruptSent := false,
      queueExceptionStatus := 0, runtimeExceptionStatus := 0, selfHalted := false } }
    let s := s.setInTrapHandler true
    let s := { s with sleep := { s.sleep with cycles := 0 } }
    let s := s.setStatusRaw (saved ||| WaveState.bitMask WaveState.statusPrivBit)
    some { s with pc := s.cu.tba }

/-- The trap path of an issue (`s_trap`, `s_code_end`), after the wait and the pending causes:
`s_code_end` sets TRAPSTS.EXCP_FLAG_PRIV.ILLEGAL_INST (bit 11); the instruction proceeds, so the
hazard latch clears (`begin_trap`); then

1. with a handler (`entersTrap`), the trap entry at the instruction's PC (trap id `SIMM16[3:0]`,
   0 for `s_code_end`; `trapEntries = 1`);
2. `s_code_end` without one: no illegal-instruction handler is installed, so STATUS.FATAL_HALT,
   `IllegalInstruction` and `handle_instruction_failure` (the dispatch is cancelled, the wave halts
   with PC at the instruction);
3. `s_trap` without one advances PC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3668-3731 @ e74d2436 -/
def trapIssue (f : Form) (i : Inst) (s : WaveState c) (size : BitVec 64) (entersTrap : Bool) :
    Outcome c :=
  let s := if f.codeEnd then s.setTrapsts (s.trapstsRaw ||| WaveState.bitMask 11) else s
  let s := s.clearSetregVgprMsbHazard
  let trapId : BitVec 32 := if f.codeEnd then 0 else i.words.getD 0 0 &&& 0xF#32
  let ev : List Event := if entersTrap || f.codeEnd then [.waitFor waitAllTarget] else []
  if entersTrap then
    match enterTrapHandler5 s trapId s.pc with
    | none => .gap { reason := "the HWREG table of this family cannot read STATE_PRIV" }
    | some t => .done t { trapEntries := 1, step := runnable t, events := ev } []
  else if f.codeEnd then
    let t := (s.setStatusRaw (s.status ||| WaveState.bitMask WaveState.statusFatalHaltBit))
    .done { t with execError := some .illegalInstruction, pc := s.pc, run := .halted }
      { cancelled := true, events := ev } []
  else
    let t := { s with pc := s.pc + size }
    .done t { step := runnable t } []

/-- The tail of an issue after the locked body ran on `s` (the state at the instruction) and its
writes gave `t` (`Step.finish` with the ALU exception handler of the wave machine,
`Machine.finishD`):

1. on an execution error, `fail_current_instruction`: PC back at the instruction and the dispatch
   cancelled (the wave halts; the error stays visible);
2. a halted wave (`s_endpgm` with nothing outstanding) stops: no PC advance;
3. otherwise the PC advances by the size (onto a written target); pending causes under the trap
   enables (`alu_exception_trap_enables`: TRAP_CTRL on gfx1250) are offered to the ALU exception
   handler, which declines (`Effects.aluExceptions`); a return from the trap handler that leaves the
   wave debug-halted after MSG_INTERRUPT notifies the trap completion.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3759-3782 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4136-4164 @ e74d2436 -/
def finish (s : WaveState c) (size : BitVec 64) (t : WaveState c) (r : Result) : Outcome c :=
  let t := afterBody t r
  let fx : Effects := { sendmsg := Event.sendmsgs r.events, events := r.events, writes := r.writes }
  if t.execError.isSome then
    .done { t with pc := s.pc, run := .halted } { fx with cancelled := true } []
  else if t.isHalted then
    .done t { fx with halted := true } r.allow
  else
    let u := { t with pc := t.pc + size }
    let offered := if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
      [t.trap.pendingAluCauses.toNat] else []
    let ret := s.trap.inTrapHandler && !u.trap.inTrapHandler && u.trap.debugHalted &&
      u.trap.interruptSent
    .done u { fx with step := runnable u, aluExceptions := offered,
                      events := r.events ++ (if ret then [.notifyTrapComplete] else []) } r.allow

/-- An indirect PC write (`s_set_pc_i64`, `s_swap_pc_i64`) reads its target first
(`src_operand(0)`, 64 bits, with its diagnostics): a failed read fails the instruction, target 0
ends the program like `s_endpgm` (no PC advance, the hazard latch untouched), any other target
runs the locked body.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3738-3755 @ e74d2436 -/
def indirect (c : WaveConfig) (f : Form) (i : Inst) (s : WaveState c) (size : BitVec 64) :
    Outcome c :=
  let o := opnd i.srcs 0
  let ub := (Glue.Cdna5.Scalar.src64UbP c o).run (readLoc s)
  let (target, s1) := Operand.runRead s (Operand.Cdna5.readScalar64P c o)
  if s1.execError.isSome then
    .done { s1 with pc := s.pc, run := .halted } { cancelled := true, events := ub } []
  else if target = 0 then
    let t := (Event.end_ .normal).apply s1
    .done t { halted := t.isHalted, step := runnable t, events := ub ++ [.end_ .normal] } []
  else
    match executeLocked c f i s1 with
    | .error g => .gap g
    | .ok (t, r) => prependEvents ub (finish s1 size t r)

/-- One issue of a decoded cdna5 instruction (`i.words`: its words, so its size is
`4 * i.words.size`):

1. clear the error (`begin_instruction_execution`);
2. `s_code_end`, and an `s_trap` that enters a handler (not already in one, TBA set), first wait
   for every counter (`set_wait_all`); while they are outstanding nothing issues;
3. clear the pending ALU causes;
4. `s_trap` / `s_code_end` take the trap path (`trapIssue`); their bodies never run;
5. an indirect PC write checks its target (`indirect`);
6. otherwise execute locked and finish (`finish`), the shared static diagnostics (`staticUb`)
   in front of the events.

No cdna5 class is VSKIP-affected, so MODE.VSKIP skips nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3406-3431 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3625 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3668-3755 @ e74d2436 -/
def issue (c : WaveConfig) (i : Inst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Outcome c :=
  match wrongFamily c, table i.cls with
  | some g, _ => .gap g
  | none, none => .gap { reason := s!"cdna5 class {i.cls} is not covered" }
  | none, some f =>
    let size : BitVec 64 := BitVec.ofNat 64 (4 * i.words.size)
    let s := s.clearExecError
    let trapping := f.softwareTrap || f.codeEnd
    let entersTrap := trapping && !s.trap.inTrapHandler && s.cu.tba != 0
    let waits := entersTrap || f.codeEnd
    let s := if waits then (Event.waitFor waitAllTarget).apply s else s
    if waits && !waitAllTarget.satisfied s.wait then
      .done s { step := runnable s, events := [.waitFor waitAllTarget] } []
    else
      let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
      if trapping then trapIssue f i s size entersTrap
      else if f.indirectPc then indirect c f i s size
      else
        match executeLocked c f i s with
        | .error g => .gap g
        | .ok (t, r) => prependEvents (staticUb i) (finish s size t r)

/-- Issue a straight-line sequence: the state after the last instruction, or the first gap. -/
def issueAll (c : WaveConfig) (is : List Inst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Except Gap (WaveState c) :=
  is.foldlM (fun s i => match issue c i s table with
    | .done t _ _ => .ok t
    | .gap g => .error g) s

/-- The carrier of a decoded cdna5 instruction: its class, words and operands
(`Operand.Cdna5.srcOperands` / `dstOperands`). -/
def instOfDecoded (d : Decode.Cdna5.DecodedInst) : Inst :=
  { cls := d.cls, words := d.words, srcs := Operand.Cdna5.srcOperands d,
    dsts := Operand.Cdna5.dstOperands d }

/-- Decode the first instruction of `ws` for gfx1250 and issue it; a decode error is a gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:82-121 @ e74d2436 -/
def issueWords (c : WaveConfig) (ws : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Outcome c :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features ws with
  | .error e => .gap { reason := s!"cdna5 decode: {e}" }
  | .ok (d, _) => issue c (instOfDecoded d) s table

end RjIsa.Step.Cdna5
