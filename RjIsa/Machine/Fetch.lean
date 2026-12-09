-- SPDX-License-Identifier: MIT
import RjIsa.Machine.State

/-!
# Instruction fetch

The fetch of the 16-byte window at PC through the instruction cache and the wave's address space,
as `ComputeUnitCore::issue_instruction_impl` does it for a wave with a VM address space (the
translated, non-legacy path; `InstructionCache::fetch_miss`):

* the window is split at the 64-byte line boundary into one or two chunks;
* a chunk whose line is resident is served from the cache;
* otherwise the line is queried for execute permission (`query_access`, a translation that counts
  a translation fault but reports none) and, when it translates, filled by one 64-byte backing
  read (`line_for`; a code-page read, `Vm.fetches`);
* a line that does not translate is read directly (`GpuVmAccess::read` of the chunk), which
  faults again and reports the fault (`Vm.translationFault`); the fetch stops at the first chunk
  that does not complete.

The window's words are the backing's bytes at PC: the cache keeps only tags (the
self-modifying-code assumption, `RjIsa.Machine.State`).

The decode does not cache: every issue decodes the fetched window (`Decode.decodeWindow`), so no
decoded-instruction cache has to be shown transparent.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/instruction_cache.h:100-212 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/instruction_cache.h:326-352 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3254-3340 @ e74d2436
-/

namespace RjIsa.Machine

open RjIsa.Mem

/-- The chunks of the window at `pc`: `(address, bytes)`, split at the line boundary. -/
def chunks (pc : Nat) : List (Nat × Nat) :=
  let off := pc % ICache.lineBytes
  if off + 16 ≤ ICache.lineBytes then [(pc, 16)]
  else [(pc, ICache.lineBytes - off), (pc + (ICache.lineBytes - off), off + 16 - ICache.lineBytes)]

/-- One chunk (the `fetch_miss` loop body): served, filled, or the faulting address space. -/
def fetchChunk (ic : ICache) (vm : Vm) (a n : Nat) : Except Vm (ICache × Vm) :=
  let line := a - a % ICache.lineBytes
  if ic.resident line then .ok (ic, vm)
  else
    match vm.layout.translate line .execute with
    | some _ =>
      let (o, _, _, vm) := vm.transfer .execute line ICache.lineBytes 0 0 (zeros ICache.lineBytes)
      if o == .complete then .ok (ic.fill line, vm)
      else .error vm
    | none =>
      let vm := { vm with translationFaults := vm.translationFaults + 1 }
      let (o, _, _, vm) := vm.transfer .execute a n 0 0 (zeros n)
      if o == .complete then .ok (ic, vm) else .error vm

/-- The window's four words from the backing. -/
def window (vm : Vm) (pc : Nat) : Array (BitVec 32) :=
  (Array.range 4).map fun i => BitVec.ofNat 32 (leValue (vm.mem.getN (pc + 4 * i) 4))

/-- The fetch of the window at `pc`: the words, the cache and the address space, or the address
space after a faulting fetch. -/
def fetch (ic : ICache) (vm : Vm) (pc : Nat) : Except Vm (Array (BitVec 32) × ICache × Vm) :=
  match (chunks pc).foldlM (fun (acc : ICache × Vm) (ch : Nat × Nat) =>
      fetchChunk acc.1 acc.2 ch.1 ch.2) (ic, vm) with
  | .ok (ic, vm) => .ok (window vm pc, ic, vm)
  | .error vm => .error vm

/-- Events that invalidate the instruction cache: `s_icache_inv` only. The L2 maintenance of
`buffer_wbl2` (`flush_all`) and `buffer_inv sc1` (`invalidate_buffer_scope`) takes the L2's own
maintenance lock and discards L2 lines; it does not publish the device's instruction epoch
(only a `DeviceCacheMaintenanceLease` does, `complete_cache_maintenance`), so a resident
instruction line survives it (the O2 `cache_ops` region).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/instruction_cache.h:223-233 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/l2_cache.cpp:196-215 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/l2_cache.cpp:1730-1764 @ e74d2436 -/
def invalidatesICache : Exec.Event → Bool
  | .cache .icacheInvalidateAll => true
  | _ => false

end RjIsa.Machine
