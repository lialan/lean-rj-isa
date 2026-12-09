-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Access
import RjIsa.Exec.Types
import RjIsa.Mem.Fields
import RjIsa.Perf.Rd

/-!
# Memory glue: shared request pieces

Pieces every memory class body uses, ported from `mem_state.h`, `register_access.h`, the cache-flag
headers and `buffer_address.h`:

* `mtypeFromFlagsGfx9` / `mtypeFromFlagsGfx940`: the request's `Mtype` from the cache bits;
* VGPR regions (`RegisterAccess::read_vgpr_region`): a region of the wave's own VGPRs read under a
  lane mask is *valid* when the wave owns the whole range and *observed* when the mask is not
  empty; an invalid or unobserved region reads 0 on every lane. `regionLanesP` is one register of
  a region; `laneMajorBytes` is `copy_dwords_lane_major` into a zeroed destination;
* `rejectVectorMemoryAccess`, `prepareLdsDestination`, `bufferVirtualAddress`;
* `qualifyCdna4MemoryDestination`: `execute_instruction_locked` nullifies, on cdna4, a vector
  load whose result VGPRs the wave does not own and allocate. It is a compute-unit step after the
  class callback, inside the callback boundary: `RjIsa.Step.executeInstruction` applies it to the
  body's request (`qualifyMemRequest`); bodies hand the request over unqualified
  (`vectorResult`).
* `emptyMaskIfOutOfRange`: before the class callback, `execute_with_backend` runs a memory
  instruction whose destination VGPR operand lies outside the allocated bank (cdna2-4) with EXEC
  0 (`execute_with_empty_memory_mask`); the body runs under `withEmptyExec`, which answers every
  EXEC read with 0.

Register indices are relative to the wave's VGPR allocation (`RjIsa.Mem.Request`).
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem

/-- `mtype_from_flags_gfx9`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx9_cache_flags.h:27-29 @ e74d2436 -/
def mtypeFromFlagsGfx9 (glc : Bool) : Mtype := if glc then .cc else .rw

/-- `mtype_from_scope_nt`: NT wins, then scope 2+ is UC, scope 1 CC, scope 0 RW.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx940_cache_flags.h:35-46 @ e74d2436 -/
def mtypeFromScopeNt (scope : Nat) (nt : Bool) : Mtype :=
  if nt then .nt else if 2 ≤ scope then .uc else if 1 ≤ scope then .cc else .rw

/-- `mtype_from_flags_gfx940`: scope `sc1:sc0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx940_cache_flags.h:52-54 @ e74d2436 -/
def mtypeFromFlagsGfx940 (sc0 sc1 nt : Bool) : Mtype :=
  mtypeFromScopeNt ((if sc1 then 2 else 0) + (if sc0 then 1 else 0)) nt

/-- `buffer_virtual_address`: the canonical address of a 48-bit buffer address (bit 47
sign-extended).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/buffer_address.h:15-19 @ e74d2436 -/
def bufferVirtualAddress (a : BitVec 64) : BitVec 64 := (a.setWidth 48).signExtend 64

/-- Whether `read_vgpr_region(base, count, mask)` of the wave's own registers is valid and
observed (`vgpr_owner_for_range`, the `lane_mask == 0` case).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1995-2009 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2271-2277 @ e74d2436 -/
def regionLive (c : WaveConfig) (reg count : Nat) (mask : BitVec 64) : Bool :=
  ownsVgpr c reg count && mask != 0

/-- Every lane of one VGPR, lane `l` at `l`, read lane by lane (`VgprReadRegion::lane`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:756-776 @ e74d2436 -/
def readVgprLanesP (reg : Nat) : List Nat → Rd (Nat → BitVec 32)
  | [] => pure fun _ => 0
  | l :: ls => do
    let v ← getCell (.vgpr reg l)
    let rest ← readVgprLanesP reg ls
    pure fun k => if k = l then v else rest k

/-- `readVgprLanesP` with right-nested reads and an array-backed lane function (plan Phase 6, `RjIsa.Perf`); the compiled code runs it
(`readVgprLanesP_csimp`). -/
def _root_.RjIsa.Perf.readVgprLanesPFast (reg : Nat) (ls : List Nat) :
    Rd (Nat → BitVec 32) :=
  Perf.listLoopWith (fun l => getCell (.vgpr reg l)) (Perf.laneTable 0) ls

theorem _root_.RjIsa.Perf.readVgprLanesP_eq (reg : Nat) :
    ∀ ls, readVgprLanesP reg ls = Perf.listLoop (fun l => getCell (.vgpr reg l)) (fun l v r => fun k => if k = l then v else r k) (fun _ => 0) ls
  | [] => rfl
  | l :: ls => by
    rw [readVgprLanesP, Perf.readVgprLanesP_eq reg ls, Perf.listLoop_cons]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.readVgprLanesP_csimp : @readVgprLanesP = @Perf.readVgprLanesPFast := by
  funext reg ls
  rw [Perf.readVgprLanesP_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (Perf.laneTable_eq_combine 0) ls

/-- Register `rel` of the region `[reg, reg + count)` under `mask`: its lanes
(`VgprReadRegion::lane`, `lanes`), all 0 for an invalid or unobserved region.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:756-776 @ e74d2436 -/
def regionLanesP (c : WaveConfig) (reg count : Nat) (mask : BitVec 64) (rel : Nat) :
    Rd (Nat → BitVec 32) :=
  if regionLive c reg count mask then readVgprLanesP (reg + rel) (List.range c.lanes)
  else pure fun _ => 0

/-- Little-endian bytes of a dword (the `std::memcpy` of `copy_dwords_lane_major`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:791-828 @ e74d2436 -/
def le32 (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- `copy_dwords_lane_major` of a `count`-register region into a zeroed destination of
`lanes * count * 4` bytes: lane `l`'s register `r` at byte `(l * count + r) * 4` for the lanes of
`mask`, 0 elsewhere. `v r l` is the region's lane value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:791-828 @ e74d2436 -/
def laneMajorBytes (lanes count : Nat) (mask : BitVec 64) (v : Nat → Nat → BitVec 32) :
    Array (BitVec 8) :=
  ((List.range lanes).flatMap fun l => (List.range count).flatMap fun r =>
    if mask.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).toArray

/-- The store payload of `count` data VGPRs from `reg` on the lanes of `mask`: a region read and
`copy_dwords_lane_major` into `wf_size * count * 4` zero bytes (the bodies' `store_data.resize`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:791-828 @ e74d2436 -/
def storeDataP (c : WaveConfig) (reg count : Nat) (mask : BitVec 64) : Rd (Array (BitVec 8)) := do
  let mut regs : List (Nat → BitVec 32) := []
  for r in List.range count do
    regs := regs ++ [← regionLanesP c reg count mask r]
  pure (laneMajorBytes c.lanes count mask fun r l => (regs.getD r fun _ => 0) l)

/-- `reject_vector_memory_access`: no lane requests traffic; `exec_mask` is kept.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:728-731 @ e74d2436 -/
def rejectVectorMemoryAccess (d : VectorReq) : VectorReq :=
  { d with laneMask := 0, perLaneAddr := Vector.replicate 64 0 }

/-- `kInvalidLdsAddress`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds.h:66 @ e74d2436 -/
def invalidLdsAddress : BitVec 32 := 0xFFFFFFFF

/-- Whether lane `lane`'s LDS destination `base + offset + lane * stride` of `payload` bytes lies
in the allocation `[base, base + size)` and below 4 GiB (`LdsAllocationRange::retained_bytes`
with one element of `payload` bytes).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_allocation.h:12-39 @ e74d2436 -/
def ldsLaneFits (base size : BitVec 32) (offset : Int) (payload stride lane : Nat) : Bool :=
  let relative := offset + lane * stride
  0 ≤ relative &&
    base.toNat + relative.toNat + payload ≤ base.toNat + size.toNat &&
    base.toNat + relative.toNat + payload ≤ 0xFFFFFFFF

/-- `prepare_lds_destination` for a load (the LDS-to-buffer source capture is for stores): the
LDS window, per-lane LDS addresses for the `exec_mask` lanes, and lanes whose destination leaves
the allocation dropped from `lane_mask`. `address_range_violation_lanes` is only cleared, and it
is 0 on cdna4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:697-722 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_allocation.h:12-39 @ e74d2436 -/
def prepareLdsDestination (d : VectorReq) (base size : BitVec 32) (offset : Int)
    (payload stride : Nat) : VectorReq :=
  let active (l : Nat) := l < d.wfSize && d.execMask.getLsbD l
  let ok (l : Nat) := active l && ldsLaneFits base size offset payload stride l
  let dropped := (List.range 64).foldl
    (fun m l => if active l && !ldsLaneFits base size offset payload stride l
      then m ||| BitVec.twoPow 64 l else m) 0
  { d with
    ldsBase := base
    ldsPerLaneAddr := true
    laneMask := d.laneMask &&& ~~~dropped
    perLaneLdsAddr := Vector.ofFn fun l =>
      if ok l then base + BitVec.ofInt 32 (offset + l.val * stride) else invalidLdsAddress }

/-- `destination_vgpr_count` without the BVH and compact global-transpose cases (gfx12/gfx1250
only): the result dwords, at least one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:637-650 @ e74d2436 -/
def destinationVgprCount (d : VectorReq) : Nat :=
  if d.bufferComponents != 0 then
    if d.bufferD16 then (d.bufferComponents + 1) / 2 else d.bufferComponents
  else
    let bytes := if d.atomicOp == .none then d.numElems * d.elemSize else d.elemSize
    max 1 ((bytes + 3) / 4)

/-- `owns_memory_result_vgprs`: the wave's block holds the range and, on cdna4, one allocated bank
does.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1839-1849 @ e74d2436 -/
def ownsMemoryResultVgprs (c : WaveConfig) (base count : Nat) : Bool :=
  ownsVgpr c base count && (c.family != .cdna4 || c.unifiedVgprRangeIsAllocated base count)

/-- `qualify_cdna4_memory_destination`: a cdna4 vector load into VGPRs (not LDS) whose result
registers (both results of a dual DS load) the wave does not own is nullified: no lane is active
and no element mask remains.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1805-1824 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1716-1718 @ e74d2436 -/
def qualifyCdna4MemoryDestination (c : WaveConfig) (d : VectorReq) : VectorReq :=
  if c.family != .cdna4 || !d.isLoad || d.ldsDst then d
  else
    let count := destinationVgprCount d + (if d.ds2Active then destinationVgprCount d else 0)
    if ownsMemoryResultVgprs c (d.dstRegBase.getD 0) count then d
    else { d with execMask := 0, laneMask := 0, elementLaneMasks := #[] }

/-- `qualify_cdna4_memory_destination` on the request a callback handed over: only the
`GLOBAL_MEM` and `LOCAL_MEM` (vector) requests are qualified.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1805-1809 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1716-1718 @ e74d2436 -/
def qualifyMemRequest (c : WaveConfig) : MemRequest → MemRequest
  | .global d => .global (qualifyCdna4MemoryDestination c d)
  | .local d => .local (qualifyCdna4MemoryDestination c d)
  | m => m

/-- A vector body's result: no register writes, the request on its pipeline (`set_data`). The
cdna4 destination qualification is the compute unit's, after the callback
(`qualifyMemRequest`, applied by `RjIsa.Step.executeInstruction`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/instruction.h:357-362 @ e74d2436 -/
def vectorResult (p : Pipeline) (d : VectorReq) : Result :=
  { writes := [], mem := some (.vector p d) }

/-- Whether a location is one of the EXEC words (`exec_raw`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1714-1728 @ e74d2436 -/
def isExecLoc (x : Loc) : Bool := x == .cell .execLo || x == .cell .execHi

/-- `p` with EXEC cleared for its duration: every read of `execLo` or `execHi` answers 0, other
reads are unchanged (the `RestoreExec` guard of `execute_with_empty_memory_mask`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1714-1728 @ e74d2436 -/
def withEmptyExec {α : Type} : Rd α → Rd α
  | .pure a => .pure a
  | .get x k => if isExecLoc x then withEmptyExec (k 0) else .get x fun v => withEmptyExec (k v)

/-- `memory_destination_out_of_range`: on cdna2-4, a destination VGPR operand (unified index,
`max 1 (bits / 32)` registers; `dsts`) outside the allocated bank of its index.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:61-74 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:188-190 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:535-539 @ e74d2436 -/
def memoryDestinationOutOfRange (c : WaveConfig) (dsts : List (Nat × Nat)) : Bool :=
  (c.family == .cdna2 || c.family == .cdna3 || c.family == .cdna4) &&
    dsts.any fun (r, w) => !c.unifiedVgprRangeIsAllocated r w

/-- `execute_with_backend` for a memory instruction: with a destination out of range
(`memoryDestinationOutOfRange`) the body runs with EXEC 0 (`withEmptyExec`), else unchanged.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/execution_backend_exec.cpp:37-53 @ e74d2436 -/
def emptyMaskIfOutOfRange (c : WaveConfig) (dsts : List (Nat × Nat)) (b : Body) : Body :=
  if memoryDestinationOutOfRange c dsts then ExceptT.mk (withEmptyExec b.run) else b

end RjIsa.Glue.Mem
