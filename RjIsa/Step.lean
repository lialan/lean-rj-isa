-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Glue.MemVector

/-!
# Executing one instruction

Two boundaries, as the O1 recorder exercises them:

* `executeInstruction` (`ComputeUnitCore::execute_instruction`, the callback boundary): the
  operand guards of `execute_instruction_locked` around the class body (`lockedX`); the callback
  fails when the instruction reports an execution error.
* `issue` (`ComputeUnitCore::issue_instruction_impl` for one ALU instruction, the issue
  boundary): decode the fetched window at PC, VSKIP, clear the pending ALU causes, execute
  locked, then either fail the instruction (PC back at the instruction, dispatch cancelled: the
  wave halts) or advance PC by the instruction size.

Not modeled at issue (each is a model gap or outside ALU-only instructions): fetch faults and VM
access, decode failures, `s_code_end`/`s_trap`, indirect branches, memory instructions and wait
states, plugin observers, the debugger, GWS, the async window, clause rules (gfx10), and ALU
exception delivery (`alu_exception_handler_` with pending causes under the trap enables).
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

/-- `ComputeUnitCore::execute_instruction` on a decoded instruction: the locked body; the
callback result is failure when the instruction reported an execution error. The memory request
the body handed over is qualified after the body (`qualify_cdna4_memory_destination`,
`Glue.Mem.qualifyMemRequest`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1668-1677 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1716-1718 @ e74d2436 -/
def executeInstruction (c : WaveConfig) (i : Decode.DecodedInst) (s : WaveState c)
    (table : Nat → Option Form := forms) : Outcome c :=
  match table i.cls with
  | none => .gap { reason := s!"class {i.cls} is not covered" }
  | some f =>
    match runBody (lockedBody c f i) s with
    | .error g => .gap g
    | .ok (t, r) =>
      let t := raiseAluCauses t r.causes
      .done t { result := t.execError.isNone, mem := r.mem.map (Glue.Mem.qualifyMemRequest c) }
        r.allow

/-- MODE.VSKIP (bit 28).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:662 @ e74d2436 -/
def vskipBit : Nat := 28

/-- One issue of an ALU instruction at PC (`window`: the words fetched at PC, at least four).

1. decode the window (a decode failure is a model gap);
2. `begin_instruction_execution` clears the error;
3. a VSKIP-affected instruction under MODE.VSKIP only advances PC;
4. clear the pending ALU causes and run the locked body;
5. on an execution error, `fail_current_instruction`: PC stays at the instruction and the
   dispatch is cancelled (`abort_dispatch`), so the wave halts; the slot's error is reset with it;
6. otherwise PC advances by the size; pending causes under the trap enables would go to the ALU
   exception handler (a model gap).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3406 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3441-3444 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3625 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3762-3784 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3866-3871 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4136-4156 @ e74d2436 -/
def issue (c : WaveConfig) (window : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form := forms) : Outcome c :=
  match Decode.decodeWindow window with
  | .error e => .gap { reason := s!"decode failure at issue is not modeled: {e}" }
  | .ok (i, n) =>
    match table i.cls with
    | none => .gap { reason := s!"class {i.cls} is not covered" }
    | some f =>
      let size : BitVec 64 := BitVec.ofNat 64 (4 * n)
      let s := s.clearExecError
      if s.mode.getLsbD vskipBit && f.vskip then
        .done { s with pc := s.pc + size } { step := true } []
      else
        let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
        match runBody (lockedBody c f i) s with
        | .error g => .gap g
        | .ok (t, r) =>
          let t := raiseAluCauses t r.causes
          if t.execError.isSome then
            .done { t with pc := s.pc, run := .halted, execError := none } { cancelled := true } []
          else if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
            .gap { reason := "ALU exception delivery is not modeled" }
          else
            .done { t with pc := s.pc + size } { step := true } r.allow

end RjIsa.Step
