-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Slice

/-!
# Instruction events

An instruction body reports its effects on the wave's storage words as `Write`s
(`RjIsa.Operand.Write`). Everything else it does is an `Event`, named after the rocjitsu call it
mirrors: ending the program, wait targets, sleep, the run state, trap-handler flags, messages to
the CU, cache maintenance and undefined-behaviour warnings (`docs/control.md` has the vocabulary
and its mapping to the O1 effects).

* An event never changes a storage word (`readCell_apply`), the PC or the execution error; a
  write never changes what an event reads or sets. Writes and events therefore commute, and a
  body's result is its writes followed by its events (`applyEvents`).
* An event that only reaches the CU (a message, a wakeup of other waves, a yield request, a cache
  operation, a diagnostic) leaves the wave unchanged; the issue step reports it
  (`RjIsa.Exec.Effects.events`).
-/

namespace RjIsa.Exec

/-- Cache maintenance a body requests. The model keeps no cache contents, so these are reported
only. -/
inductive CacheOp where
  /-- `instruction_cache().invalidate_all()`. -/
  | icacheInvalidateAll
  /-- `l1_scalar().invalidate_all()`. -/
  | scalarInvalidateAll
  /-- `l1_scalar().writeback_all(process_id)`. -/
  | scalarWritebackAll (processId : BitVec 32)
  /-- `l1_scalar().discard(addr, lines, process_id)`. -/
  | scalarDiscard (addr : BitVec 64) (lines : Nat) (processId : BitVec 32)
  /-- `l1_vector().invalidate_all()`. -/
  | vectorInvalidateAll
  /-- `l2()->flush_all(process_id)`. -/
  | l2FlushAll (processId : BitVec 32)
  /-- `l2()->invalidate_buffer_scope(sc0)`. -/
  | l2InvalidateBufferScope (sc0 : Bool)
  deriving DecidableEq, Repr

/-- One wave or CU effect of an instruction outside the storage words. -/
inductive Event where
  /-- `Wavefront::end(reason)`: halt now when no wait counter is outstanding, else `ENDING`. -/
  | end_ (reason : EndReason)
  /-- `Wavefront::wait_for(target)` (`set_wait_target`, `set_wait_all`): install the target;
  an unsatisfied target stalls the wave (`WAITCNT`). -/
  | waitFor (target : WaitTarget)
  /-- `set_sleep_cycles`. -/
  | setSleepCycles (cycles : BitVec 32)
  /-- `request_functional_yield` (scheduling only). -/
  | requestFunctionalYield
  /-- `set_state`. -/
  | setState (run : RunState)
  /-- `wake_sleeping_workgroup(issuer)`: wakes the issuer's workgroup peers; on CDNA the issuer
  is not a recipient. -/
  | wakeSleepingWorkgroup
  /-- `deliver_sendmsg(message)` with the live M0 (the CU's message handler). -/
  | sendmsg (message m0 : BitVec 32)
  /-- `set_trap_interrupt_sent`. -/
  | setTrapInterruptSent (v : Bool)
  /-- `set_self_halted`. -/
  | setSelfHalted (v : Bool)
  /-- `set_debug_halted`. -/
  | setDebugHalted (v : Bool)
  /-- `set_debug_single_step`. -/
  | setDebugSingleStep (v : Bool)
  /-- The flag part of `set_in_trap_handler(v)`: set the flag and drop the debugger's EXEC edit
  marker when the flag changes. The storage part (EXEC restore, STATUS.PRIV) is in the body's
  writes. -/
  | setInTrapHandler (v : Bool)
  /-- `notify_trap_complete` (the CU's trap-completion handler). -/
  | notifyTrapComplete
  /-- A cache maintenance request. -/
  | cache (op : CacheOp)
  /-- `report_undefined_behavior(reason)`: a diagnostic (the CU's ISA diagnostic count). -/
  | undefinedBehavior (reason : String)
  /-- A read of the CU cycle counter (`Wavefront::shader_cycles`); the value is
  `WaveState.cu.shaderCycles`. -/
  | shaderCycles
  /-- A read of the real-time clock (`Wavefront::realtime_clock`); the value is
  `WaveState.cu.realtime`. -/
  | realtimeClock
  deriving DecidableEq, Repr

namespace Event

variable {c : WaveConfig}

/-- An event's effect on the wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1343-1350 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:787-792 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:867-871 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:983 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1052 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1077 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1138-1147 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1227 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:171-186 @ e74d2436 -/
def apply (s : WaveState c) : Event → WaveState c
  | .end_ r =>
    let s := { s with endReason := r }
    if s.wait.empty then s.setRunState .halted else s.setRunState .ending
  | .waitFor t =>
    let s := { s with waitTarget := t }
    if t.satisfied s.wait then s else s.setRunState .waitcnt
  | .setSleepCycles n => { s with sleep := { s.sleep with cycles := n } }
  | .setState r => s.setRunState r
  | .setTrapInterruptSent v => { s with trap := { s.trap with interruptSent := v } }
  | .setSelfHalted v => { s with trap := { s.trap with selfHalted := v } }
  | .setDebugHalted v => { s with trap := { s.trap with debugHalted := v } }
  | .setDebugSingleStep v => { s with trap := { s.trap with singleStep := v } }
  | .setInTrapHandler v =>
    if s.trap.inTrapHandler == v then s
    else { s with trap := { s.trap with inTrapHandler := v, resumeExecEdited := false } }
  | .requestFunctionalYield | .wakeSleepingWorkgroup | .sendmsg .. | .notifyTrapComplete
  | .cache _ | .undefinedBehavior _ | .shaderCycles | .realtimeClock => s

/-- The messages among the events, as the O1 effects list them (`(message, M0)`). -/
def sendmsgs (es : List Event) : List (Nat × Nat) :=
  es.filterMap fun
    | .sendmsg m m0 => some (m.toNat, m0.toNat)
    | _ => none

/-! ## Wire encoding

The serialization contract of the FFI event record (`docs/ffi.md`, "Events"; `docs/control.md`,
"Wire encoding"): a kind code (never 0) and at most 64 payload words. Flags are 0 or 1, run
states are `RunState.code` (`WfState` order), end reasons `EndReason` order, wait targets the ten
thresholds in record order (`WaitCounters.get`). -/

/-- `Wavefront::EndReason` order. -/
def endReasonCode : EndReason → Nat
  | .none => 0 | .normal => 1 | .saved => 2 | .orderedPsDone => 3

/-- The bytes of a string, at most 252 (63 words), packed little-endian into words. -/
def packBytes (bs : List UInt8) : List (BitVec 32) :=
  (List.range ((bs.length + 3) / 4)).map fun j =>
    (List.range 4).foldl (fun w k =>
      w ||| (BitVec.ofNat 32 (bs.getD (4 * j + k) 0).toNat <<< (8 * k))) 0

/-- The kind code of an event (`docs/control.md`, "Wire encoding"). -/
def wireKind : Event → UInt16
  | .end_ _ => 1
  | .waitFor _ => 2
  | .setSleepCycles _ => 3
  | .requestFunctionalYield => 4
  | .setState _ => 5
  | .wakeSleepingWorkgroup => 6
  | .sendmsg .. => 7
  | .setTrapInterruptSent _ => 8
  | .setSelfHalted _ => 9
  | .setDebugHalted _ => 10
  | .setDebugSingleStep _ => 11
  | .setInTrapHandler _ => 12
  | .notifyTrapComplete => 13
  | .cache .icacheInvalidateAll => 14
  | .cache .scalarInvalidateAll => 15
  | .cache (.scalarWritebackAll _) => 16
  | .cache (.scalarDiscard ..) => 17
  | .cache .vectorInvalidateAll => 18
  | .cache (.l2FlushAll _) => 19
  | .cache (.l2InvalidateBufferScope _) => 20
  | .undefinedBehavior _ => 21
  | .shaderCycles => 22
  | .realtimeClock => 23

/-- The payload words of an event (`docs/control.md`, "Wire encoding"). -/
def wirePayload : Event → List (BitVec 32)
  | .end_ r => [BitVec.ofNat 32 (endReasonCode r)]
  | .waitFor t =>
    [t.vmcnt, t.lgkmcnt, t.expcnt, t.vscnt, t.dscnt, t.kmcnt, t.tensorcnt, t.asynccnt,
      t.samplecnt, t.bvhcnt].map (·.setWidth 32)
  | .setSleepCycles n => [n]
  | .setState r => [BitVec.ofNat 32 r.code]
  | .sendmsg m m0 => [m, m0]
  | .setTrapInterruptSent v | .setSelfHalted v | .setDebugHalted v | .setDebugSingleStep v
  | .setInTrapHandler v => [if v then 1 else 0]
  | .cache (.scalarWritebackAll p) | .cache (.l2FlushAll p) => [p]
  | .cache (.scalarDiscard a n p) => [a.setWidth 32, (a >>> 32).setWidth 32, BitVec.ofNat 32 n, p]
  | .cache (.l2InvalidateBufferScope sc0) => [if sc0 then 1 else 0]
  | .undefinedBehavior why =>
    let bs := why.toUTF8.toList.take 252
    BitVec.ofNat 32 bs.length :: packBytes bs
  | .requestFunctionalYield | .wakeSleepingWorkgroup | .notifyTrapComplete
  | .cache .icacheInvalidateAll | .cache .scalarInvalidateAll | .cache .vectorInvalidateAll
  | .shaderCycles | .realtimeClock => []

/-- No event has kind 0. -/
theorem wireKind_ne_zero (e : Event) : e.wireKind ≠ 0 := by
  cases e with
  | cache op => cases op <;> simp only [wireKind] <;> decide
  | _ => simp only [wireKind] <;> decide

/-- Every payload fits the record (at most 64 words). -/
theorem wirePayload_length_le (e : Event) : e.wirePayload.length ≤ 64 := by
  cases e with
  | cache op => cases op <;> simp [wirePayload]
  | undefinedBehavior why =>
    simp only [wirePayload, packBytes, List.length_cons, List.length_map, List.length_range,
      List.length_take]
    omega
  | _ => simp [wirePayload]

end Event

variable {c : WaveConfig}

/-- Apply events in order. -/
def applyEvents (s : WaveState c) (es : List Event) : WaveState c := es.foldl Event.apply s

@[simp] theorem applyEvents_nil (s : WaveState c) : applyEvents s [] = s := rfl

@[simp] theorem applyEvents_cons (s : WaveState c) (e : Event) (es : List Event) :
    applyEvents s (e :: es) = applyEvents (e.apply s) es := rfl

theorem applyEvents_append (s : WaveState c) (es fs : List Event) :
    applyEvents s (es ++ fs) = applyEvents (applyEvents s es) fs := by
  simp [applyEvents, List.foldl_append]

/-- An event changes no storage word. -/
@[simp] theorem Event.readCell_apply (s : WaveState c) (e : Event) (x : Cell) :
    (e.apply s).readCell x = s.readCell x := by
  cases e <;> simp only [Event.apply] <;> (try split) <;> cases x <;> rfl

@[simp] theorem readCell_applyEvents (s : WaveState c) (es : List Event) (x : Cell) :
    (applyEvents s es).readCell x = s.readCell x := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [applyEvents_cons, ih, Event.readCell_apply]

/-- An event keeps the PC. -/
@[simp] theorem Event.pc_apply (s : WaveState c) (e : Event) : (e.apply s).pc = s.pc := by
  cases e <;> simp only [Event.apply] <;> (try split) <;> rfl

@[simp] theorem pc_applyEvents (s : WaveState c) (es : List Event) :
    (applyEvents s es).pc = s.pc := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [applyEvents_cons, ih, Event.pc_apply]

/-- An event keeps the execution error. -/
@[simp] theorem Event.execError_apply (s : WaveState c) (e : Event) :
    (e.apply s).execError = s.execError := by
  cases e <;> simp only [Event.apply] <;> (try split) <;> rfl

@[simp] theorem execError_applyEvents (s : WaveState c) (es : List Event) :
    (applyEvents s es).execError = s.execError := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [applyEvents_cons, ih, Event.execError_apply]

/-- An event keeps the pending ALU causes. -/
@[simp] theorem Event.pendingAluCauses_apply (s : WaveState c) (e : Event) :
    (e.apply s).trap.pendingAluCauses = s.trap.pendingAluCauses := by
  cases e <;> simp only [Event.apply] <;> (try split) <;> rfl

@[simp] theorem pendingAluCauses_applyEvents (s : WaveState c) (es : List Event) :
    (applyEvents s es).trap.pendingAluCauses = s.trap.pendingAluCauses := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [applyEvents_cons, ih, Event.pendingAluCauses_apply]

end RjIsa.Exec
