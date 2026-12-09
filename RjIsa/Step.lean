-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Table
import RjIsa.Env
import RjIsa.Glue.MemVector
import RjIsa.Glue.Diag

/-!
# Executing one instruction

Two boundaries, as the O1 recorder exercises them:

* `executeInstruction` (`ComputeUnitCore::execute_instruction`, the callback boundary): the
  operand guards of `execute_instruction_locked` around the class body (`lockedX`), then the
  body's events; the callback fails when the instruction reports an execution error.
* `issue` (`ComputeUnitCore::issue_instruction_impl` for one wave, the issue boundary): decode the
  fetched window at PC, the implicit wait of a trap entry, VSKIP, clear the pending ALU causes,
  then one of
  - a software trap (`s_trap`): enter the trap handler, or step over it without one;
  - an indirect PC write (`s_setpc_b64`, `s_swappc_b64`) to address 0: end the program;
  - otherwise execute locked; on an execution error fail the instruction (PC back at the
    instruction, dispatch cancelled: the wave halts), on a halt stop, else advance the PC by the
    instruction size.

Control flow (`docs/control.md`):

* A body writes the PC as its target minus the instruction size (rocjitsu's target-minus-size
  convention: `wf.pc = target - size_`), so the common advance lands on the target. A PC write
  therefore replaces the advance.
* A body reports everything outside the storage words as events (`RjIsa.Exec.Event`): ending the
  program, wait targets, barriers, sleeps, trap-handler flags, messages, cache requests. Both
  boundaries apply them after the writes and report them in `Effects.events`.
* Waits, barriers and sleeps only change the run state and the wait target; when the wave issues
  again is the scheduler's (Phase 4). `issuable` says whether it may issue right away, `runnable`
  is the issue step's return value (`has_runnable_wfs`, `Effects.step`).
* `s_memtime` and `s_memrealtime` read the CU clocks in `WaveState.cu`; `issueEnv` sets them from
  an `Env` before the issue and consumes one value per read.

Not modeled at issue (each is a model gap or outside the covered instructions): fetch faults and VM
access, decode failures, `s_code_end`, memory instructions and wait states, plugin observers, the
debugger (single step, watchpoints), GWS, the async window, clause rules (gfx10), and ALU exception
delivery (`alu_exception_handler_` with pending causes under the trap enables).
-/

namespace RjIsa.Step

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna4

variable {c : WaveConfig}

/-- `execute_instruction_locked` around a body: clear the error, discard an unallocated VALU
result, otherwise run the body and, for a protected TTMP destination, restore SCC (`lockedP`
for bodies with gaps and results).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436 -/
def lockedX (c : WaveConfig) (isValu isSalu : Bool) (dsts : List Opnd) (body : Body) : Body := do
  let discard ← liftRd (discardsValuResultP c isValu dsts)
  if discard then return { writes := [.clearError] }
  let preserve ← liftRd (preserveSccP isSalu dsts)
  let saved ← liftRd (if preserve then sccP else pure false)
  let r ← body
  return { r with writes := .clearError :: r.writes ++ (if preserve then writeSccW saved else []) }

/-- The locked body of a covered class on a decoded instruction. -/
def lockedBody (c : WaveConfig) (f : Form) (i : Decode.DecodedInst) : Body :=
  lockedX c f.isValu f.isSalu (dstOperandsMeta i) (f.callback c i)

/-- `raise_alu_causes`: OR causes into the pending ALU causes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1132 @ e74d2436 -/
def raiseAluCauses (s : WaveState c) (causes : BitVec 32) : WaveState c :=
  { s with trap := { s.trap with pendingAluCauses := s.trap.pendingAluCauses ||| causes } }

/-- The state after a body's result on the state its writes produced: the causes raised, then the
events applied. -/
def afterBody (t : WaveState c) (r : Result) : WaveState c :=
  applyEvents (raiseAluCauses t r.causes) r.events

/-- `has_runnable_wfs` of a one-wave CU, the issue step's return value: the wave is neither halted
nor paused.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1185-1187 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4353 @ e74d2436 -/
def runnable (s : WaveState c) : Bool := !s.isHalted && !s.debugPaused

/-- The CU issues the wave's next instruction without waiting for anything but a sleep: the wave is
RUNNING and not paused. A wave in WAITCNT, BARRIER or ENDING waits for the memory system or
other waves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4271-4284 @ e74d2436 -/
def issuable (s : WaveState c) : Bool := s.run == .running && !s.debugPaused

/-- `check_static_isa_diagnostics`, the first check of `execute_instruction_locked`: its reports
(`Glue.Diag.staticUb`) come before the body's events at both boundaries. They change nothing,
so the locked body (which the FFI handler and the wave machine run) does not carry them.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1688 @ e74d2436 -/
def withStatic (i : Decode.DecodedInst) : Outcome c → Outcome c
  | .done t fx al => .done t { fx with events := Glue.Diag.staticUb i ++ fx.events } al
  | .gap g => .gap g

/-- Events reported before an outcome (`indirect`'s target read). -/
def prependEvents (es : List Event) : Outcome c → Outcome c
  | .done t fx al => .done t { fx with events := es ++ fx.events } al
  | .gap g => .gap g

/-- The callback-boundary effects of a body's events. -/
def bodyEffects (s t : WaveState c) (r : Result) : Effects :=
  { halted := t.isHalted && !s.isHalted, sendmsg := Event.sendmsgs r.events, events := r.events }

/-- `ComputeUnitCore::execute_instruction` on a decoded instruction: the locked body, its causes
and events after the static diagnostics (`withStatic`); the callback result is failure when the
instruction reported an execution error. The memory request the body handed over is qualified
after the body (`qualify_cdna4_memory_destination`, `Glue.Mem.qualifyMemRequest`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1668-1677 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1716-1718 @ e74d2436 -/
def executeInstruction (c : WaveConfig) (i : Decode.DecodedInst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms) : Outcome c :=
  match table i.cls with
  | none => .gap { reason := s!"class {i.cls} is not covered" }
  | some f =>
    match runBody (lockedBody c f i) s with
    | .error g => .gap g
    | .ok (t, r) =>
      let t := afterBody t r
      .done t { bodyEffects s t r with
        result := t.execError.isNone, mem := r.mem.map (Glue.Mem.qualifyMemRequest c),
        events := Glue.Diag.staticUb i ++ r.events } r.allow

/-- MODE.VSKIP (bit 28).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:662 @ e74d2436 -/
def vskipBit : Nat := 28

/-- `set_wait_all`: every counter's threshold 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:795-806 @ e74d2436 -/
def waitAllTarget : WaitTarget :=
  { vmcnt := 0, lgkmcnt := 0, expcnt := 0, vscnt := 0, dscnt := 0, kmcnt := 0, tensorcnt := 0,
    asynccnt := 0, samplecnt := 0, bvhcnt := 0 }

/-- `ComputeUnitCore::enter_trap_handler` with the legacy wave-state layout and workgroup ids in
TTMP8-10 (CDNA): save the PC, trap id, identity, STATUS and the TMA in the TTMPs, record the trap
state, enter the handler (STATUS.PRIV) and jump to the TBA. The handler addresses and the debug
flag are the CU's for the wave's process (`WaveState.cu`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:888-967 @ e74d2436 -/
def enterTrapHandler (s : WaveState c) (trapId : BitVec 32) (savedPc : BitVec 64) : WaveState c :=
  let saved := s.status
  let s := s.setTtmp 0 (lo32 savedPc)
  let s := s.setTtmp 1 (hi32 savedPc ||| (trapId <<< 16))
  let s := s.setTtmp 8 (s.ident.wgCoord.get ⟨0, by decide⟩)
  let s := s.setTtmp 9 (s.ident.wgCoord.get ⟨1, by decide⟩)
  let s := s.setTtmp 10 (s.ident.wgCoord.get ⟨2, by decide⟩)
  let s := s.setTtmp 11
    (((s.ident.queuePacketId &&& 0x1FFFFFF#32) <<< 6) ||| (s.ident.waveInGroup &&& 0x3F#32))
  let s := s.setTtmp 12 saved
  let s := s.setTtmp 13 ((s.readTtmp 13 &&& ~~~(1#32 <<< 23)) |||
    (if s.cu.trapDebugEnabled then 1#32 <<< 23 else 0))
  let s := s.setTtmp 14 (lo32 s.cu.tma)
  let s := s.setTtmp 15 (hi32 s.cu.tma)
  let s := { s with trap := { s.trap with
    trapId, savedStatus := saved, savedExec := s.execMask, interruptSent := false,
    queueExceptionStatus := 0, runtimeExceptionStatus := 0, selfHalted := false } }
  let s := s.setInTrapHandler true
  { s with pc := s.cu.tba }

/-- The tail of an issue after the locked body ran on `s` (the state at the instruction) and its
writes gave `t`:

1. on an execution error, `fail_current_instruction`: PC back at the instruction and the dispatch
   cancelled (the wave halts; the error stays visible);
2. a halted wave (`s_endpgm` with nothing outstanding) stops: no PC advance;
3. pending causes under the trap enables would go to the ALU exception handler (a model gap);
4. otherwise the PC advances by the size (onto a written target), and a return from the trap
   handler that leaves the wave debug-halted after MSG_INTERRUPT notifies the trap completion.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3759-3782 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3802-3804 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3866-3871 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4040 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4136-4164 @ e74d2436 -/
def finish (s : WaveState c) (size : BitVec 64) (t : WaveState c) (r : Result) : Outcome c :=
  let t := afterBody t r
  let fx : Effects := { sendmsg := Event.sendmsgs r.events, events := r.events }
  if t.execError.isSome then
    .done { t with pc := s.pc, run := .halted } { fx with cancelled := true } []
  else if t.isHalted then
    .done t { fx with halted := true } r.allow
  else if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
    .gap { reason := "ALU exception delivery is not modeled" }
  else
    let u := { t with pc := t.pc + size }
    let ret := s.trap.inTrapHandler && !u.trap.inTrapHandler && u.trap.debugHalted &&
      u.trap.interruptSent
    .done u { fx with step := runnable u,
                      events := r.events ++ (if ret then [.notifyTrapComplete] else []) } r.allow

/-- Run the locked body at issue and finish. -/
def execute (c : WaveConfig) (f : Form) (i : Decode.DecodedInst) (s : WaveState c)
    (size : BitVec 64) : Outcome c :=
  match runBody (lockedBody c f i) s with
  | .error g => .gap g
  | .ok (t, r) => withStatic i (finish s size t r)

/-- An indirect PC write reads its target first (`src_operand(0)`, 64 bits, with its
diagnostics, `Glue.Diag.src64P`): a failed read fails the instruction, target 0 ends the program
like `s_endpgm` (no PC advance), any other target runs the body.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3738-3755 @ e74d2436 -/
def indirect (c : WaveConfig) (f : Form) (i : Decode.DecodedInst) (s : WaveState c)
    (size : BitVec 64) : Outcome c :=
  let o := opnd (srcOperandsMeta i) 0
  let ub := (Glue.Diag.src64P c o).run (readLoc s)
  let (target, s1) := readScalar64 s o
  if s1.execError.isSome then
    .done { s1 with pc := s.pc, run := .halted } { cancelled := true, events := ub } []
  else if target = 0 then
    let t := (Event.end_ .normal).apply s1
    .done t { halted := t.isHalted, step := runnable t, events := ub ++ [.end_ .normal] } []
  else prependEvents ub (execute c f i s1 size)

/-- One issue of the instruction at PC (`window`: the words fetched at PC, at least four).

1. decode the window (a decode failure is a model gap);
2. `begin_instruction_execution` clears the error;
3. an `s_trap` that enters a handler (not already in one, TBA set) first waits for every counter
   (`set_wait_all`); while they are outstanding the wave stays in WAITCNT and nothing issues;
4. a VSKIP-affected instruction under MODE.VSKIP only advances PC;
5. clear the pending ALU causes;
6. `s_trap` enters the trap handler at the instruction's PC with trap id `SIMM16[7:0]`
   (`trapEntries = 1`), or without a handler only advances PC; its body never runs;
7. an indirect PC write checks its target (`indirect`);
8. otherwise run the locked body and finish (`finish`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3433 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3441-3444 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3625 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3667-3731 @ e74d2436 -/
def issue (c : WaveConfig) (window : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form := Table.forms) : Outcome c :=
  match Decode.decodeWindow window with
  | .error e => .gap { reason := s!"decode failure at issue is not modeled: {e}" }
  | .ok (i, n) =>
    match table i.cls with
    | none => .gap { reason := s!"class {i.cls} is not covered" }
    | some f =>
      let size : BitVec 64 := BitVec.ofNat 64 (4 * n)
      let s := s.clearExecError
      let entersTrap := f.softwareTrap && !s.trap.inTrapHandler && s.cu.tba != 0
      let s := if entersTrap then (Event.waitFor waitAllTarget).apply s else s
      if entersTrap && !waitAllTarget.satisfied s.wait then
        .done s { step := runnable s, events := [.waitFor waitAllTarget] } []
      else if s.mode.getLsbD vskipBit && f.vskip then
        let t := { s with pc := s.pc + size }
        .done t { step := runnable t } []
      else
        let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
        if f.softwareTrap then
          if entersTrap then
            let t := enterTrapHandler s (i.words.getD 0 0 &&& 0xFF#32) s.pc
            .done t { trapEntries := 1, step := runnable t, events := [.waitFor waitAllTarget] } []
          else
            let t := { s with pc := s.pc + size }
            .done t { step := runnable t } []
        else if f.indirectPc then indirect c f i s size
        else execute c f i s size

/-- The number of reads of each clock among events. -/
def clockReads (es : List Event) : Nat × Nat :=
  (es.countP (· == .shaderCycles), es.countP (· == .realtimeClock))

/-- One issue with the CU clocks from `e`: before the issue the wave's `cu` view holds the next
value of each clock stream; each read the instruction reports (`Event.shaderCycles`,
`Event.realtimeClock`) consumes one value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:241-252 @ e74d2436 -/
def issueEnv (c : WaveConfig) (e : Env) (k : EnvCursor) (window : Array (BitVec 32))
    (s : WaveState c) (table : Nat → Option Form := Table.forms) : Outcome c × EnvCursor :=
  let s := { s with cu := { s.cu with
    shaderCycles := e.shaderCycles k.shaderCycles, realtime := e.realtime k.realtime } }
  match issue c window s table with
  | .done t fx al =>
    let (nc, nr) := clockReads fx.events
    (.done t fx al,
      { k with shaderCycles := k.shaderCycles + nc, realtime := k.realtime + nr })
  | .gap g => (.gap g, k)

end RjIsa.Step
