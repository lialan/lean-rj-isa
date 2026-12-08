-- SPDX-License-Identifier: MIT
import RjIsa.State.Types

/-!
# Execution environment

Everything a wave observes that rocjitsu takes from outside the wave's own state: the shader
cycle counter, the real-time clock, the outcome of each virtual-memory access, and the scheduler's
choice of the next wave. In rocjitsu these come from the CU cycle counter, the simulation clock or
the host clock (`use_system_clock_`), the VM backing, and the CU's issue loop; here they are
explicit, replayable streams indexed by how many values have been consumed. A model run is a
function of its initial state and its `Env`, so a recorded run is reproduced by recording the
streams.

`EnvCursor` counts the values consumed from each stream; the `next*` functions return the value
and the advanced cursor.
-/

namespace RjIsa

/-- Outcome of one VM access (`VmAccessOutcome`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm_access.h:101-107 @ e74d2436 -/
inductive VmOutcome where
  /-- The requested operation completed. -/
  | complete
  /-- The backing is temporarily unavailable; the wave retries (`RunState.vmRetry`). -/
  | unavailable
  /-- The mapping is absent or rejects the access. -/
  | faulted
  /-- The address, page-table encoding or request is invalid. -/
  | malformed
  /-- The snapshot was retired; the owner recaptures or terminates. -/
  | revoked
  deriving DecidableEq, Repr, Inhabited

/-- External inputs as streams.

* `shaderCycles n`: the value of the CU cycle counter at the `n`-th read (`shader_cycles()`,
  SHADER_CYCLES, `S_MEMTIME`);
* `realtime n`: the value of the fixed-frequency real-time clock at the `n`-th read
  (`realtime_clock()`, `S_MEMREALTIME`), already in GPU clock units;
* `vm n`: the outcome of the `n`-th VM access;
* `schedule n`: the wave slot the CU issues at the `n`-th scheduling decision.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:241-252 @ e74d2436 -/
structure Env where
  shaderCycles : Nat → BitVec 64
  realtime : Nat → BitVec 64
  vm : Nat → VmOutcome
  schedule : Nat → Nat

/-- How many values of each stream have been consumed. -/
structure EnvCursor where
  shaderCycles : Nat := 0
  realtime : Nat := 0
  vm : Nat := 0
  schedule : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Env

/-- A deterministic default: clocks count reads, every VM access completes, slot 0 is always
issued. -/
def default : Env where
  shaderCycles n := BitVec.ofNat 64 n
  realtime n := BitVec.ofNat 64 n
  vm _ := .complete
  schedule _ := 0

instance : Inhabited Env := ⟨default⟩

/-- Replay recorded values, falling back to `fallback` once a recording runs out. -/
def replay (cycles realtime : List (BitVec 64)) (vm : List VmOutcome) (schedule : List Nat)
    (fallback : Env := default) : Env where
  shaderCycles n := cycles.getD n (fallback.shaderCycles n)
  realtime n := realtime.getD n (fallback.realtime n)
  vm n := vm.getD n (fallback.vm n)
  schedule n := schedule.getD n (fallback.schedule n)

variable (e : Env) (k : EnvCursor)

def nextShaderCycles : BitVec 64 × EnvCursor :=
  (e.shaderCycles k.shaderCycles, { k with shaderCycles := k.shaderCycles + 1 })

def nextRealtime : BitVec 64 × EnvCursor :=
  (e.realtime k.realtime, { k with realtime := k.realtime + 1 })

def nextVm : VmOutcome × EnvCursor :=
  (e.vm k.vm, { k with vm := k.vm + 1 })

def nextSchedule : Nat × EnvCursor :=
  (e.schedule k.schedule, { k with schedule := k.schedule + 1 })

end Env

end RjIsa
