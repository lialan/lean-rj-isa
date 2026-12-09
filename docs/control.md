# Control flow, events and clocks

This note covers how the model executes scalar control instructions (family U-SCTRL): branches,
PC writes, the end of the program, waits, sleeps, traps, messages, hardware registers, cache
maintenance and clocks. The code is in `RjIsa/Exec/Event.lean`, `RjIsa/Step.lean` and
`RjIsa/Glue/Sctrl*.lean`; the bodies are in `RjIsa/Exec/Hand/Cdna4/Sctrl/`.

## Results: writes plus events

A body returns a `Result` (`RjIsa/Exec/Types.lean`):

- `writes`: changes to storage words (SGPRs, VGPR lanes, EXEC, VCC, M0, MODE, STATUS, TRAPSTS,
  TTMPs, the PC words);
- `causes`: ALU exception causes;
- `allow`: mirror allowances;
- `events`: everything else, as `RjIsa.Exec.Event` values.

An event never changes a storage word, the PC or the execution error (`readCell_apply`,
`pc_apply`, `execError_apply`). So writes and events commute. Both boundaries apply the writes
first, then raise the causes, then apply the events in order (`Step.afterBody`). They also report
the events in `Effects.events`.

## Event vocabulary

Each event is named after the rocjitsu call it mirrors.

| Event | rocjitsu | Effect on the wave (`Event.apply`) |
|---|---|---|
| `end_ reason` | `Wavefront::end` | Sets the end reason. HALTED if no wait counter is outstanding, else ENDING. |
| `waitFor target` | `wait_for`, `set_wait_target`, `set_wait_all` | Installs the target. WAITCNT if it is not yet satisfied. |
| `setSleepCycles n` | `set_sleep_cycles` | Sets the sleep cycle count. |
| `setState run` | `set_state` | Sets the run state. |
| `setTrapInterruptSent v` | `set_trap_interrupt_sent` | Sets the trap flag. |
| `setSelfHalted v` | `set_self_halted` | Sets the trap flag. |
| `setDebugHalted v` | `set_debug_halted` | Sets the trap flag. |
| `setDebugSingleStep v` | `set_debug_single_step` | Sets the trap flag. |
| `setInTrapHandler v` | `set_in_trap_handler` (flag part) | Sets the flag. Clears the debugger's EXEC edit marker on a change. |
| `requestFunctionalYield` | `request_functional_yield` | None (scheduling only). |
| `wakeSleepingWorkgroup` | `wake_sleeping_workgroup` | None. It wakes the issuer's peers, never the issuer (CDNA). |
| `sendmsg message m0` | `deliver_sendmsg` | None. Goes to the CU's message handler. |
| `notifyTrapComplete` | `notify_trap_complete` | None. Goes to the CU. |
| `cache op` | `l1_scalar()`, `l1_vector()`, `l2()`, `instruction_cache()` | None. The model keeps no cache contents. |
| `undefinedBehavior reason` | `report_undefined_behavior` | None. A diagnostic. |
| `shaderCycles` | `Wavefront::shader_cycles` | None. A read of `WaveState.cu.shaderCycles`. |
| `realtimeClock` | `Wavefront::realtime_clock` | None. A read of `WaveState.cu.realtime`. |

`set_in_trap_handler(false)` also restores EXEC and clears STATUS.PRIV. Those parts are storage
writes in the body's `writes`; only the flag is an event.

## Mapping onto the O1 effects

| O1 effect | Callback boundary (`executeInstruction`) | Issue boundary (`issue`) |
|---|---|---|
| `result` | No execution error after the body | `true` |
| `exec_error` | The wave's error after the body | The same (`ComputeUnitCore::fail_current_instruction` keeps it) |
| `halted` | The wave went from not halted to halted | The wave halted (`end_` with nothing outstanding, or an indirect PC write to 0) |
| `cancelled` | `false` | The instruction failed: the PC goes back to the instruction and the dispatch is cancelled (the wave halts) |
| `trap_entries` | `0` | `1` when `s_trap` entered the trap handler |
| `sendmsg` | The `sendmsg` events, as `(message, M0)` | The same |
| `alu_exceptions` | `[]` | `[]` (delivery is a model gap) |
| `step` | `false` | `has_runnable_wfs` after the issue: not halted and not debug-paused (`Step.runnable`) |
| `isa_diagnostics` | The `undefinedBehavior` events: the static diagnostics (`Step.withStatic`), then the body's | The same, plus an indirect PC write's target read (`Step.indirect`) |
| `slot_released` | `false` | `false` (a boundary never resets a wave without a halt or cancel snapshot) |

The recorder's `detail` (native failure-detail text) and `load_mismatch` (its own pre-state
read-back check) have no model counterpart: the O1 comparator requires `detail` empty when the
replay has no execution error, `load_mismatch` always empty, and fails a record with any other
effect key (`RjIsaTest.O1.excludedEffects`).

Every other event is visible only in `Effects.events`; the recorder has no field for it. That
covers waits, sleeps, run-state changes, cache requests and clock reads. Their effects on the
wave (run state, wait target, sleep count, trap flags) are compared through the post-state.

## PC writes

A body writes the PC as **target minus instruction size**, into the `pcLo`/`pcHi` cells. This is
rocjitsu's own convention: `wf.pc = target - size_`, and the common advance then adds `size_`.
At issue, `Step.finish` advances `t.pc + size` after the body, so a PC write replaces the
advance:

- `s_branch` and the taken `s_cbranch_*` land on `PC + 4 + 4 * simm16`;
- not-taken branches land on `PC + 4`;
- `s_setpc_b64` and `s_swappc_b64` land on the source value;
- `s_call_b64` lands on `PC + 4 + 4 * simm16`, as `s_branch` does.

The PC wraps modulo 2^64. At the callback boundary nothing advances the PC; the post-state keeps
the body's written value (target minus size), as rocjitsu's does.

`s_setpc_b64` and `s_swappc_b64` read their target before the body (`Step.indirect`, from
`issue_instruction_impl`). A failed read fails the instruction. Target 0 ends the program
like `s_endpgm`. The instruction's `Form.indirectPc` flag selects this path.

## End, halt, waits and sleeps

- `s_endpgm` (and its variants) report `end_`. The wave halts at once when no wait counter is
  outstanding, otherwise it moves to ENDING. A halted wave stops: no PC advance, `halted = true`,
  `step = false`.
- `s_sethalt` writes STATUS.HALT and reports `setSelfHalted`. A halted wave is debug-paused, so
  `step` is `false`.
- `s_waitcnt` reports `waitFor`. An unsatisfied target puts the wave in WAITCNT. It is not
  `issuable` but still `runnable` (`step = true`).
- `s_sleep` reports `setSleepCycles`. The issue gate burns the sleep down before the next issue;
  that is the scheduler's job (Phase 4).
- Barriers report `setState .barrier`.

`Step.issuable` (RUNNING and not paused) is what the logic layer needs in order to take another
step. `Step.runnable` is the recorder's `step` effect.

## Traps

`s_trap` (`Form.softwareTrap`) never runs a body at issue (`issue_instruction_impl`):

1. It enters a handler only when the wave is not already in one and the CU's TBA is not 0.
2. Before entering, it waits for every counter (`set_wait_all`). While a counter is outstanding,
   the wave stays in WAITCNT, nothing issues and the PC stays put.
3. With nothing outstanding, `enterTrapHandler` runs. It saves the PC and the trap id
   `SIMM16[7:0]` in TTMP0/1, the identity in TTMP8-11, STATUS in TTMP12, the debug flag in
   TTMP13 and the TMA in TTMP14/15. It then records the trap state, sets STATUS.PRIV and the
   in-handler flag, and jumps to the TBA. `trap_entries` is `1`.
4. Without a handler, `s_trap` only advances the PC.

The recorder's trap handler addresses are `TBA = 0x200000` and `TMA = 0x300000`. The O1 loader
reads them from the record's `trap_handler` field (`RjIsaTest/O1/State.lean`). VSKIP never
skips `s_trap` (a `#guard` in `RjIsa/Exec/Families/Sctrl.lean`).

`s_rfe_b64` and `s_rfe_restore_b64` leave the handler. They restore EXEC and STATUS, then write
the PC. When the wave leaves the handler debug-halted after `MSG_INTERRUPT`, the issue reports
`notifyTrapComplete`.

ALU exception delivery (pending causes under the trap enables) is a model gap.

## Clocks

`s_memtime` reads the CU cycle counter (`Wavefront::shader_cycles`, which is `cycle_count()`).
`s_memrealtime` reads the real-time clock (`Wavefront::realtime_clock`). A body reads them from
`WaveState.cu`, and reports one `shaderCycles` or `realtimeClock` event per read.

**Env rule.** `Step.issueEnv` sets `cu.shaderCycles` and `cu.realtime` from the `Env` clock
streams at the cursor before the issue. Each clock event in the result then advances that
stream's cursor by one. A program run therefore sees `Env.shaderCycles 0, 1, ...` on its
successive `s_memtime` reads, whatever else runs in between.

**O1 rule (exact comparison).** The recorder samples `cycle_count()` and `realtime_clock()` after
the boundary, and stores them in the record's `env` field as `shader_cycles` and `realtime`. The
O1 loader puts those values into `cu`. This is exact for two reasons:

- the CU advances its cycle counter at the start of a tick (`update_wf_states`), before it issues;
- no instruction changes either clock.

So the value after the boundary is the value the instruction read. At the callback boundary
there is no tick, and the value is the restored counter. The harness clock is model time
(`model_realtime_timestamp`), not the host clock, so it is deterministic.

## Wire encoding

Wire v3 carries an event record (`docs/ffi.md`, "Events"): a u16 kind (never 0), a u16 0, a
u32 word count (at most 64), then the payload words. `Event.wireKind` and `Event.wirePayload` are that
encoding; `wireKind_ne_zero` and `wirePayload_length_le` prove the two record constraints.

| Kind | Event | Payload words |
|---|---|---|
| 1 | `end_ reason` | `[reason]`: none 0, normal 1, saved 2, ordered_ps_done 3 |
| 2 | `waitFor target` | 10 thresholds: vmcnt, lgkmcnt, expcnt, vscnt, dscnt, kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt |
| 3 | `setSleepCycles n` | `[n]` |
| 4 | `requestFunctionalYield` | none |
| 5 | `setState run` | `[RunState.code]`: halted 0, running 1, waitcnt 2, vm_retry 3, barrier 4, gws_wait 5, ending 6, export_wait 7, param_wait 8, memory_trap 9 |
| 6 | `wakeSleepingWorkgroup` | none |
| 7 | `sendmsg message m0` | `[message, m0]` |
| 8 | `setTrapInterruptSent v` | `[v]` (0 or 1) |
| 9 | `setSelfHalted v` | `[v]` |
| 10 | `setDebugHalted v` | `[v]` |
| 11 | `setDebugSingleStep v` | `[v]` |
| 12 | `setInTrapHandler v` | `[v]` |
| 13 | `notifyTrapComplete` | none |
| 14 | `cache icacheInvalidateAll` | none |
| 15 | `cache scalarInvalidateAll` | none |
| 16 | `cache (scalarWritebackAll pid)` | `[pid]` |
| 17 | `cache (scalarDiscard addr lines pid)` | `[addr_lo, addr_hi, lines, pid]` |
| 18 | `cache vectorInvalidateAll` | none |
| 19 | `cache (l2FlushAll pid)` | `[pid]` |
| 20 | `cache (l2InvalidateBufferScope sc0)` | `[sc0]` (0 or 1) |
| 21 | `undefinedBehavior reason` | `[byte_len]` then the UTF-8 bytes (at most 252), four per word, little-endian, the last word zero-padded |
| 22 | `shaderCycles` | none |
| 23 | `realtimeClock` | none |

## FFI (wire v3)

Wire v3 (`docs/ffi.md`) serializes a result's events as these records, in order, after its
writes (`RjIsaFfi.Exec.eventRecord`; `RjIsaFfi/Cdna4.lean` `ofExec` answers a model gap only for
more than 64 events). The request carries what the event bodies read: the run state, the wait
counters, the trap fields (saved STATUS and EXEC, the resume-EXEC-edited, self-halt,
debug-halt and interrupt-sent flags), the register block bases, and the CU view (shader engine
and array ids, CUs per array and per engine, the XCC id, the multi-wave workgroup flag, the trap
handler's TBA, TMA and debug flag, and both clocks as rocjitsu returns them at the call), so the
HWREG view (`s_getreg_b32`, `s_setreg_b32`, `s_setreg_imm32_b32`) and the clock reads run in the
model; `RjIsaFfi/Exec.lean` (`loc?`) maps every location.

In `lean` mode the adapter applies the writes, then each event through the rocjitsu call the
native body makes (`apply_events` in `ffi/rocjitsu/lean_backend_cdna4.cpp`: `Wavefront::end`,
`wait_for`, `set_sleep_cycles`, `request_functional_yield`, `set_state`,
`wake_sleeping_workgroup`, `deliver_sendmsg`, the trap flag setters, `set_in_trap_handler`,
`notify_trap_complete`, the instruction, scalar, vector and L2 cache calls,
`report_undefined_behavior`; a clock read changes nothing, its value is in the written
registers). In `shadow` mode the native callback runs once and the events are compared through
what they change: run state, end reason, wait target, sleep count, trap flags, the instruction
cache epoch, and the messages, trap completions and yield request the CU saw (captured around the
callback). Wakeups and the scalar, vector and L2 cache calls leave no state the adapter can read;
they are counted (`shadow_events_uncompared`). `undefinedBehavior` events are counted against
the native `report_undefined_behavior` calls of the same callback (`ub_lean`,
`shadow_ub_native`, `shadow_ub_differ`); a differing count is a mismatch.

Ordering caveat: `s_sendmsghalt` delivers its message natively before it sets STATUS.HALT; Lean's
result writes STATUS first and the adapter applies events after the writes, so in `lean` mode a
message handler sees HALT already set.
