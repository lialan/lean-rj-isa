-- SPDX-License-Identifier: MIT
import RjIsa.State.Access
import RjIsa.Mem.Pipeline
import RjIsa.Launch.Inputs
import RjIsa.Launch.Image

/-!
# Kernel dispatch: admission, workgroup placement, wave initialisation

The command processor's path from an AQL kernel-dispatch packet to running waves, for gfx950 on
a user queue without the KFD queue ABI (the launch exporter's queue):

* `admit`: `admit_kernel_dispatch` → `DispatchEntry` (register requests, grid shape by dimension
  count, segment sizes, initial MODE, LDS capacity check, dispatch id);
* `PlacementState.allocate`: `dispatch_workgroups` with the SPIs of one XCD: the first shader
  engine (in order) whose round-robin CU selection (`select_cu`) finds a CU that can accept the
  whole workgroup (`can_accept_workgroup`: wave slots, SGPR and VGPR blocks, LDS) places it; the
  CU's LDS bump allocator gives its LDS base;
* `initWave`: `dispatch_wf_at` (`WaveState.dispatchRaw`) followed by `dispatch_to_placement`'s
  per-wave setup and `init_wavefront_regs`: user SGPRs, kernarg preload, system SGPRs (workgroup
  ids, workgroup info), the packed work-item id in v0, and the private segment (FLAT_SCRATCH,
  s32/s33, FLAT_SCRATCH_INIT).

Waves are dispatched workgroup by workgroup in grid order and, within a workgroup, in wave order;
slots and register blocks of a CU are taken in order (nothing retires before the first
instruction).
-/

namespace RjIsa.Launch

/-- The AQL kernel-dispatch packet fields admission reads. -/
structure AqlPacket where
  setup : Nat
  workgroupSize : Dim3
  gridSize : Dim3
  privateSegmentSize : Nat
  groupSegmentSize : Nat
  kernelObject : Nat
  kernargAddress : Nat
  deriving Repr

/-- `lds_allocation_granule`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds.h:26-46 @ e74d2436 -/
def ldsAllocationGranule : IsaFamily → Nat
  | .cdna1 | .cdna2 | .cdna3 | .rdna1 => 512
  | .rdna2 | .rdna3 | .rdna3_5 | .rdna4 => 1024
  | .cdna4 => 1280
  | .cdna5 => 2048

/-- `lds_allocation_bytes` (and, on CDNA4, `lds_workgroup_window_bytes`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds.h:48-63 @ e74d2436 -/
def ldsAllocationBytes (f : IsaFamily) (requested : Nat) : Nat :=
  alignUp requested (ldsAllocationGranule f)

/-- The command processor's record of an admitted kernel dispatch (`DispatchEntry`, the fields
the launch reads). `gridSize` and `gridWgs` are the dimension-adjusted values. -/
structure DispatchEntry where
  dispatchId : Nat
  kernelObject : Nat
  kd : KernelDescriptor
  entryPc : BitVec 64
  waveSize : Nat
  wfsPerWg : Nat
  totalWgs : Nat
  gridSize : Dim3
  gridWgs : Dim3
  workgroupSize : Dim3
  sgprsPerWf : Nat
  vgprsPerWf : Nat
  accumVgprBase : Nat
  numUserSgprs : Nat
  kernargAddr : Nat
  kernargSize : Nat
  privateSegmentFixedSize : Nat
  groupSegmentFixedSize : Nat
  initialMode : BitVec 32
  scratchBacking : Nat
  queuePacketId : Nat
  queueId : Nat
  processId : Nat
  deriving Repr

/-- Why admission rejects a packet. -/
inductive AdmissionError where
  | ldsCapacityExceeded (aligned capacity : Nat)
  deriving Repr, DecidableEq

/-- `admit_kernel_dispatch` on gfx950 without the KFD queue ABI: register requests from the
descriptor granules (SGPRs at least 34 for s32/s33, both capped at the CU's per-wave blocks),
`ceil(work-items / 64)` waves per workgroup, workgroup counts per dimension (with one dimension
the whole grid runs along x), private and group segment sizes as the larger of descriptor and
packet, MODE from COMPUTE_PGM_RSRC1, AccVGPR base from COMPUTE_PGM_RSRC3, and the LDS capacity
check; the dispatch takes the device's next dispatch id. The scratch backing is the resolver's
(`DeviceConfig.scratchBacking`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4514-4579 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4580-4582 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4776-4904 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4915-4929 @ e74d2436 -/
def admit (dev : DeviceConfig) (pkt : AqlPacket) (kd : KernelDescriptor) :
    Except AdmissionError DispatchEntry :=
  let waveSize := kd.waveSize
  let vgprs := kd.vgprs
  let sgprs := kd.sgprs
  let entryPc := BitVec.ofNat 64 pkt.kernelObject + kd.entryOffset
  let w := pkt.workgroupSize
  let g := pkt.gridSize
  let wfsPerWg := (w.prod + waveSize - 1) / waveSize
  let numDims := pkt.setup % 4
  let gw : Dim3 := { x := ceilDivOrOne g.x w.x, y := ceilDivOrOne g.y w.y,
                     z := ceilDivOrOne g.z w.z }
  let totalWgs := gw.prod
  let priv := max kd.privateSegmentFixedSize pkt.privateSegmentSize
  let group := max kd.groupSegmentFixedSize pkt.groupSegmentSize
  let required := max (if sgprs > 0 then sgprs else dev.sgprsPerWf) 34
  let capacity := dev.ldsSizeKb * 1024
  let aligned := ldsAllocationBytes .cdna4 group
  if aligned > capacity then .error (.ldsCapacityExceeded aligned capacity) else
  .ok {
    dispatchId := dev.dispatchId,
    kernelObject := pkt.kernelObject,
    kd := kd, entryPc := entryPc, waveSize := waveSize, wfsPerWg := wfsPerWg,
    totalWgs := totalWgs,
    gridSize := { x := g.x, y := if numDims ≥ 2 then g.y else 1,
                  z := if numDims ≥ 3 then g.z else 1 },
    gridWgs := { x := if numDims ≤ 1 then totalWgs else gw.x, y := if numDims ≥ 2 then gw.y else 1,
                 z := if numDims ≥ 3 then gw.z else 1 },
    workgroupSize := w,
    sgprsPerWf := min required dev.sgprsPerWf,
    vgprsPerWf := min (if vgprs > 0 then vgprs else dev.vgprsPerWf) dev.vgprsPerWf,
    accumVgprBase := kd.accumVgprBase,
    numUserSgprs := kd.userSgprCount,
    kernargAddr := pkt.kernargAddress,
    kernargSize := kd.kernargSize,
    privateSegmentFixedSize := priv,
    groupSegmentFixedSize := group,
    initialMode := kd.initialMode,
    scratchBacking := if priv > 0 then dev.scratchBacking else 0,
    queuePacketId := dev.queuePacketId,
    queueId := dev.queueId,
    processId := dev.processId }

/-! ## Placement -/

/-- What placement tracks per CU before the first instruction: waves resident (their slots and
register blocks are the first `waves` of the CU, taken in order) and the LDS bump pointer. -/
structure CuOccupancy where
  waves : Nat := 0
  nextLds : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Placement state of one XCD: CU `cu` of shader engine `se` is `cus[se * cusPerShaderEngine +
cu]`; `nextCu[se]` is that SPI's round-robin cursor. -/
structure PlacementState where
  cus : Array CuOccupancy
  nextCu : Array Nat
  deriving Repr

def PlacementState.init (dev : DeviceConfig) : PlacementState :=
  { cus := Array.replicate (dev.shaderEngines * dev.cusPerShaderEngine) {},
    nextCu := Array.replicate dev.shaderEngines 0 }

/-- Where a workgroup went: shader engine, CU within it, LDS base and the first slot. -/
structure WgPlacement where
  se : Nat
  cu : Nat
  ldsBase : Nat
  firstSlot : Nat
  deriving Repr, DecidableEq

/-- `ComputeUnitCore::can_accept_workgroup` with unrestricted scratch residency: free wave slots,
SGPR blocks and VGPR blocks (one per slot) for every wave, and room in the LDS bump allocator
when the workgroup uses LDS.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1592-1646 @ e74d2436 -/
def canAccept (dev : DeviceConfig) (cu : CuOccupancy) (wfs lds : Nat) : Bool :=
  cu.waves + wfs ≤ dev.wfSlots &&
    (lds == 0 || cu.nextLds + ldsAllocationBytes .cdna4 lds ≤ dev.ldsSizeKb * 1024)

/-- `ShaderProcessorInput::select_cu` of shader engine `se`: the first CU from the cursor, in
round-robin order, that can accept the workgroup; the cursor moves past it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/spi.h:269-293 @ e74d2436 -/
def PlacementState.selectCu (dev : DeviceConfig) (st : PlacementState) (se wfs lds : Nat) :
    Option (Nat × PlacementState) :=
  let n := dev.cusPerShaderEngine
  let start := st.nextCu[se]?.getD 0
  (List.range n).findSome? fun attempt =>
    let idx := (start + attempt) % n
    let cu := st.cus[se * n + idx]?.getD {}
    if canAccept dev cu wfs lds then some (idx, { st with nextCu := st.nextCu.set! se ((idx + 1) % n) })
    else none

/-- Place one workgroup: the SPIs in order (`spi->allocate_workgroup`), then the chosen CU's LDS
allocation (`allocate_lds`) and wave slots.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/spi.h:298-306 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:3030-3046 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:960-969 @ e74d2436 -/
def PlacementState.allocate (dev : DeviceConfig) (st : PlacementState) (wfs lds : Nat) :
    Option (WgPlacement × PlacementState) :=
  (List.range dev.shaderEngines).findSome? fun se =>
    match st.selectCu dev se wfs lds with
    | none => none
    | some (cu, st) =>
      let k := se * dev.cusPerShaderEngine + cu
      let occ := st.cus[k]?.getD {}
      let pl : WgPlacement := { se, cu, ldsBase := occ.nextLds, firstSlot := occ.waves }
      let occ' : CuOccupancy :=
        { waves := occ.waves + wfs, nextLds := occ.nextLds + ldsAllocationBytes .cdna4 lds }
      some (pl, { st with cus := st.cus.set! k occ' })

/-! ## Wave initialisation -/

/-- `local_wg_coord`: the workgroup coordinates of a flat workgroup id.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:539-543 @ e74d2436 -/
def DispatchEntry.wgCoord (e : DispatchEntry) (wg : Nat) : Nat × Nat × Nat :=
  let gx := if e.gridWgs.x == 0 then 1 else e.gridWgs.x
  let gy := if e.gridWgs.y == 0 then 1 else e.gridWgs.y
  (wg % gx, (wg / gx) % gy, wg / (gx * gy))

/-- `workitem_local_coord`: the work-item of lane `lane` of wave `w` in its workgroup, from the
flat id `w * waveSize + lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:693-701 @ e74d2436 -/
def DispatchEntry.workitem (e : DispatchEntry) (w lane : Nat) : Nat × Nat × Nat :=
  let sx := if e.workgroupSize.x == 0 then 1 else e.workgroupSize.x
  let sy := if e.workgroupSize.y == 0 then 1 else e.workgroupSize.y
  let flat := w * e.waveSize + lane
  (flat % sx, (flat / sx) % sy, flat / (sx * sy))

/-- `pack_workitem_id`: x in bits 0-9, y in 10-19 (one or more extra components), z in 20-29
(two).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:677-691 @ e74d2436 -/
def packWorkitemId (id : Nat × Nat × Nat) (components : Nat) : BitVec 32 :=
  let (x, y, z) := id
  BitVec.ofNat 32 (x % 1024 ||| (if components ≥ 1 then (y % 1024) <<< 10 else 0) |||
    (if components ≥ 2 then (z % 1024) <<< 20 else 0))

/-- The workgroup lies inside the grid and wave `w` is complete (every lane holds a work-item). -/
def DispatchEntry.waveComplete (e : DispatchEntry) (wg w : Nat) : Bool :=
  let (wx, wy, wz) := e.wgCoord wg
  let s := e.workgroupSize
  let sx := if s.x == 0 then 1 else s.x
  let sy := if s.y == 0 then 1 else s.y
  let sz := if s.z == 0 then 1 else s.z
  (wx + 1) * sx ≤ e.gridSize.x && (wy + 1) * sy ≤ e.gridSize.y && (wz + 1) * sz ≤ e.gridSize.z &&
    (w + 1) * e.waveSize ≤ sx * sy * sz

/-- The lane `lane` of wave `w` of workgroup `wg` holds a work-item inside the workgroup and the
grid. -/
def DispatchEntry.laneActive (e : DispatchEntry) (wg w lane : Nat) : Bool :=
  let (wx, wy, wz) := e.wgCoord wg
  let s := e.workgroupSize
  let sx := if s.x == 0 then 1 else s.x
  let sy := if s.y == 0 then 1 else s.y
  let sz := if s.z == 0 then 1 else s.z
  let (x, y, z) := e.workitem w lane
  z < sz && wx * sx + x < e.gridSize.x && wy * sy + y < e.gridSize.y && wz * sz + z < e.gridSize.z

/-- The lanes of `l` that satisfy `p`, as a mask (bit `lane` set), ORed into `m`. -/
def laneMaskOf (p : Nat → Bool) (l : List Nat) (m : Nat) : Nat :=
  l.foldl (fun m lane => if p lane then m ||| 2 ^ lane else m) m

/-- `initial_exec_mask_for_wave`: all lanes when the workgroup lies inside the grid and the wave
is complete; otherwise the lanes whose work-item lies inside the workgroup and the grid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:703-746 @ e74d2436 -/
def DispatchEntry.initialExec (e : DispatchEntry) (wg w : Nat) : BitVec 64 :=
  let lanes := min e.waveSize 64
  if e.waveComplete wg w then BitVec.ofNat 64 (2 ^ lanes - 1)
  else BitVec.ofNat 64 (laneMaskOf (e.laneActive wg w) (List.range lanes) 0)

/-- `ShaderProcessorInput::workgroup_info` on CDNA4: the wave count, bit 31 on the first wave and
the wave index in bits 20 and up (no ordered-append term).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/spi.h:79-96 @ e74d2436 -/
def workgroupInfo (waveCount wave : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (waveCount ||| (if wave == 0 then 2 ^ 31 else 0) ||| wave <<< 20)

/-- The scratch pool base: the resolver's backing, else `0x1_0000_0000`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:885-889 @ e74d2436 -/
def DispatchEntry.scratchPool (e : DispatchEntry) : Nat :=
  if e.scratchBacking == 0 then 0x100000000 else e.scratchBacking

/-- Bytes of one wave's scratch: `priv * 64` rounded up to 1 KiB.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:890-894 @ e74d2436 -/
def DispatchEntry.scratchPerWave (e : DispatchEntry) : Nat :=
  alignUp (e.privateSegmentFixedSize * e.waveSize) 1024

/-- Waves per workgroup as the scratch slot computation counts them (`y` and `z` at least 1).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:895-900 @ e74d2436 -/
def DispatchEntry.scratchWavesPerWg (e : DispatchEntry) : Nat :=
  let total := e.workgroupSize.x * max 1 e.workgroupSize.y * max 1 e.workgroupSize.z
  (total + e.waveSize - 1) / e.waveSize

/-- The wave's identity and placement before `dispatch_wf_at` (generation of the fresh slot 0). -/
def waveIdent (dev : DeviceConfig) (e : DispatchEntry) (pl : WgPlacement) (wg w : Nat) :
    WaveIdent :=
  let slot := pl.firstSlot + w
  let (cx, cy, cz) := e.wgCoord wg
  { slot, generation := 0, wgId := BitVec.ofNat 32 wg,
    wgCoord := #v[BitVec.ofNat 32 cx, BitVec.ofNat 32 cy, BitVec.ofNat 32 cz],
    dispatchId := BitVec.ofNat 32 e.dispatchId, queuePacketId := BitVec.ofNat 32 e.queuePacketId,
    codeLoadBias := 0, waveInGroup := BitVec.ofNat 32 w, processId := BitVec.ofNat 32 e.processId,
    queueId := BitVec.ofNat 32 e.queueId, clusterRank := 0, clusterSize := 1,
    sgprBase := slot * dev.sgprsPerWf, vgprBase := slot * dev.vgprsPerWf }

/-- What the CU supplies to a wave of the workgroup.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:871-883 @ e74d2436 -/
def cuView (dev : DeviceConfig) (e : DispatchEntry) (pl : WgPlacement) : CuView :=
  { shaderEngineId := pl.se,
    shaderArrayCuId := if dev.cusPerShaderArray == 0 then 0 else pl.cu % dev.cusPerShaderArray,
    cusPerShaderArray := dev.cusPerShaderArray, shaderEngineCuCount := dev.cusPerShaderEngine,
    xccId := some dev.xccId, multiwaveWorkgroup := e.wfsPerWg > 1 }

/-- The wave configuration of the dispatch's waves; the SGPR block is the CU's `sgprs_per_wf`. -/
def DispatchEntry.waveConfig (dev : DeviceConfig) (e : DispatchEntry) : WaveConfig :=
  { arch := .gfx950, waveSize := .w64, numSgprs := e.sgprsPerWf, numVgprs := e.vgprsPerWf,
    accumOffset := e.accumVgprBase, semantics := dev.semantics, hostFlags := dev.hostFlags,
    sgprsPerWf := some dev.sgprsPerWf }

/-- Why `init_wavefront_regs` fails (`VmAccessOutcome::Malformed`). -/
inductive InitError where
  | preloadWithoutKernarg
  | preloadPastUserSgprs (idx length userSgprs : Nat)
  | preloadPastKernarg (finish words : Nat)
  | scratchOverflow
  deriving Repr, DecidableEq

section
variable {c : WaveConfig}

/-- Write wave-relative SGPR `i`. -/
def setSgpr (s : WaveState c) (i : Nat) (v : BitVec 32) : WaveState c := s.writeCell (.sgpr i) v

/-- Write the 64-bit value `v` to SGPRs `i`, `i + 1`. -/
def setSgpr64 (s : WaveState c) (i : Nat) (v : Nat) : WaveState c :=
  setSgpr (setSgpr s i (BitVec.ofNat 32 v)) (i + 1) (BitVec.ofNat 32 (v >>> 32))

/-- The user SGPRs of `init_wavefront_regs` without the KFD queue ABI (no queue pointer): the
private segment buffer (4, not written), dispatch pointer (2, zero), queue pointer (2, zero),
kernarg segment pointer (2), dispatch id (2, zero), FLAT_SCRATCH_INIT (2, written with the
private segment), private segment size (1), in that order per KERNEL_CODE_PROPERTIES; then the
kernarg preload words. With KERNEL_CODE_PROPERTIES 0 the kernarg pointer goes to s[0:1] alone.
Returns the state and the FLAT_SCRATCH_INIT index.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:645-762 @ e74d2436 -/
def initUserSgprs (e : DispatchEntry) (img : LaunchImage) (s : WaveState c) :
    Except InitError (WaveState c × Option Nat) := do
  let kd := e.kd
  if kd.codeProperties == 0 then
    let s := if e.kernargAddr != 0 then setSgpr64 s 0 e.kernargAddr else s
    return (s, none)
  let mut s := s
  let mut idx := 0
  let mut fsi : Option Nat := none
  if kd.kcpPrivateSegmentBuffer then idx := idx + 4
  if kd.kcpDispatchPtr then
    s := setSgpr64 s idx 0
    idx := idx + 2
  if kd.kcpQueuePtr then
    s := setSgpr64 s idx 0
    idx := idx + 2
  if kd.kcpKernargSegmentPtr then
    s := setSgpr64 s idx e.kernargAddr
    idx := idx + 2
  if kd.kcpDispatchId then
    s := setSgpr64 s idx 0
    idx := idx + 2
  if kd.kcpFlatScratchInit then
    fsi := some idx
    idx := idx + 2
  if kd.kcpPrivateSegmentSize then
    s := setSgpr s idx (BitVec.ofNat 32 e.privateSegmentFixedSize)
    idx := idx + 1
  let len := kd.preloadLength
  let off := kd.preloadOffset
  if len != 0 then
    if e.kernargAddr == 0 then throw .preloadWithoutKernarg
    if idx + len > e.numUserSgprs then throw (.preloadPastUserSgprs idx len e.numUserSgprs)
    if e.kernargSize != 0 && off + len > e.kernargSize / 4 then
      throw (.preloadPastKernarg (off + len) (e.kernargSize / 4))
    for k in [0:len] do
      s := setSgpr s (idx + k) (BitVec.ofNat 32 (img.readLE (e.kernargAddr + off * 4 + k * 4) 4))
  return (s, fsi)

/-- The system SGPRs after the user SGPRs (from USER_SGPR_COUNT): workgroup id x (the flat
workgroup id unless y or z is enabled), y, z, then workgroup info.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:764-797 @ e74d2436 -/
def initSystemSgprs (e : DispatchEntry) (wg w : Nat) (s : WaveState c) : WaveState c := Id.run do
  let kd := e.kd
  let gx := if e.gridWgs.x == 0 then 1 else e.gridWgs.x
  let gy := if e.gridWgs.y == 0 then 1 else e.gridWgs.y
  let gridX := wg % gx
  let wgY := (wg / gx) % gy
  let wgZ := wg / (gx * gy)
  let wgX := if kd.enableWgIdY == 1 || kd.enableWgIdZ == 1 then gridX else wg
  let mut s := s
  let mut i := e.numUserSgprs
  if kd.enableWgIdX == 1 then
    s := setSgpr s i (BitVec.ofNat 32 wgX)
    i := i + 1
  if kd.enableWgIdY == 1 then
    s := setSgpr s i (BitVec.ofNat 32 wgY)
    i := i + 1
  if kd.enableWgIdZ == 1 then
    s := setSgpr s i (BitVec.ofNat 32 wgZ)
    i := i + 1
  if kd.enableWgInfo == 1 then
    s := setSgpr s i (workgroupInfo e.wfsPerWg w)
  return s

/-- v0 of every lane (active or not): the packed work-item id with ENABLE_VGPR_WORKITEM_ID extra
components (`packed_tid_` on CDNA4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:849-863 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:329-335 @ e74d2436 -/
def initWorkitemIds (e : DispatchEntry) (w : Nat) (s : WaveState c) : WaveState c :=
  (List.range e.waveSize).foldl (fun s lane =>
    s.writeCell (.vgpr 0 lane) (packWorkitemId (e.workitem w lane) e.kd.enableVgprWorkitemId)) s

/-- The private segment of a wave (`private_segment_fixed_size > 0`, no KFD queue ABI): the wave's
scratch is slot `wg * wavesPerWg + w` of the pool (also its scratch scoreboard id), FLAT_SCRATCH
points at it with the private size per lane, s32 = 32 and s33 = 0 when the wave has at least 34
SGPRs, and FLAT_SCRATCH_INIT receives the wave's scratch base (CDNA4 appends no wave-offset
SGPR).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:885-937 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:1015-1054 @ e74d2436 -/
def initScratch (e : DispatchEntry) (wg w : Nat) (fsi : Option Nat) (s : WaveState c) :
    Except InitError (WaveState c) := do
  if e.privateSegmentFixedSize == 0 then return s
  let pool := e.scratchPool
  let perWave := e.scratchPerWave
  let slot := wg * e.scratchWavesPerWg + w
  if perWave != 0 && slot > (2 ^ 64 - 1 - pool) / perWave then throw .scratchOverflow
  let base := pool + slot * perWave
  let scr : ScratchState :=
    { s.scratch with
      flatScratch := BitVec.ofNat 64 base,
      laneSize := BitVec.ofNat 32 e.privateSegmentFixedSize,
      scoreboardId := BitVec.ofNat 32 slot }
  let mut s := { s with scratch := scr }
  if c.numSgprs ≥ 34 then
    s := setSgpr (setSgpr s 32 32) 33 0
  if let some i := fsi then s := setSgpr64 s i base
  return s

end

/-- One dispatched wave and where it runs. -/
structure WaveSlot where
  se : Nat
  cu : Nat
  wg : Nat
  wave : Nat
  deriving Repr, DecidableEq

/-- STATUS.IN_TG (bit 11).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:676 @ e74d2436 -/
def statusInTg : BitVec 32 := 1#32 <<< 11

/-- `set_workgroup_dispatch`: STATUS.IN_TG is set exactly when the workgroup has more than one
wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:321-324 @ e74d2436 -/
def workgroupStatus (status : BitVec 32) (wfsPerWg : Nat) : BitVec 32 :=
  (status &&& ~~~statusInTg) ||| (if wfsPerWg > 1 then statusInTg else 0)

/-- The initial state of wave `w` of workgroup `wg` placed at `pl` (module docstring).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:658-753 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2887-2931 @ e74d2436 -/
def initWave (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) (pl : WgPlacement)
    (wg w : Nat) : Except InitError (WaveState (e.waveConfig dev)) := do
  let c := e.waveConfig dev
  let ident := waveIdent dev e pl wg w
  let scratch : ScratchState :=
    { scoreboardId := BitVec.ofNat 32 (pl.cu * dev.scratchSlotsPerCu + ident.slot),
      shaderEngineId := BitVec.ofNat 32 pl.se }
  let s := WaveState.dispatchRaw c ident e.entryPc scratch
  let s := { s with
    status := workgroupStatus s.status e.wfsPerWg,
    mode := e.initialMode,
    exec := e.initialExec wg w,
    lds := { base := BitVec.ofNat 32 pl.ldsBase,
             size := BitVec.ofNat 32 (ldsAllocationBytes .cdna4 e.groupSegmentFixedSize) },
    cu := cuView dev e pl }
  let (s, fsi) ← initUserSgprs e img s
  let s := initSystemSgprs e wg w s
  let s := initWorkitemIds e w s
  initScratch e wg w fsi s

/-! ## The launch -/

/-- Why a launch fails, in the order the exporter reports load outcomes. -/
inductive LaunchError where
  | inputs (why : String)
  | invalidExecutable (e : LoadError)
  | noCodeObject
  | kernelDescriptorNotFound
  | loadToMemoryFailed
  | admission (e : AdmissionError)
  | placement (wg : Nat)
  | init (wg wave : Nat) (e : InitError)
  | config (why : String)

/-- The exporter's `load.outcome` for a launch that fails before dispatch, `loaded` otherwise. -/
def LaunchError.loadOutcome : LaunchError → String
  | .invalidExecutable _ => "invalid executable"
  | .noCodeObject => "no gfx950 code object"
  | .kernelDescriptorNotFound => "kernel descriptor not found"
  | .loadToMemoryFailed => "load_to_memory failed"
  | _ => "loaded"

def LaunchError.describe : LaunchError → String
  | .inputs why => s!"invalid launch inputs: {why}"
  | .invalidExecutable e => s!"invalid executable: {e.describe}"
  | .noCodeObject => "no gfx950 code object"
  | .kernelDescriptorNotFound => "kernel descriptor not found"
  | .loadToMemoryFailed => "load_to_memory failed"
  | .admission e => s!"admission: {repr e}"
  | .placement wg => s!"workgroup {wg} does not fit while earlier workgroups are resident"
  | .init wg w e => s!"wave {w} of workgroup {wg}: {repr e}"
  | .config why => s!"wave configuration: {why}"

/-- A loaded launch, before admission: the number of gfx950 code objects in the executable, the
first of them, the kernel descriptor's offset and address (`kernelObject`), its bytes right after
the code object is loaded (`kdBytes`, what the kernarg layout reads) and as the command processor
reads it once the kernarg segment and buffers are written (`kd`), the metadata and the kernel's
entry, the kernarg bytes, the memory image (code object, kernarg segment, buffers) and the AQL
packet. -/
structure Loaded where
  gfx950Objects : Nat
  codeObject : CodeObject
  kdOffset : Nat
  kernelObject : Nat
  kdBytes : ByteArray
  kd : KernelDescriptor
  metadata : Except MetadataError MdValue
  kernelEntry : Option MdValue
  kernarg : ByteArray
  image : LaunchImage
  packet : AqlPacket

/-- Load a launch (the exporter's steps up to the queue submission): check the inputs, parse the
executable, take its first gfx950 code object, find the kernel's descriptor, load the code object
at the code base, parse the metadata, build the kernarg segment (its address aligned as the
metadata asks), and write the kernarg segment and the buffers. -/
def loadLaunch (i : LaunchInputs) : Except LaunchError Loaded := do
  i.check.mapError LaunchError.inputs
  if i.device.arch != .gfx950 then throw (.inputs "only gfx950 devices are modelled")
  let cos ← (parseExecutable i.codeObject).mapError LaunchError.invalidExecutable
  let objs := codeObjectsFor cos .gfx950
  let some co := objs[0]? | throw .noCodeObject
  let kdOff := co.kdOffset i.kernel
  if kdOff == 0 then throw .kernelDescriptorNotFound
  let some codeSegs := loadToMemory co i.codeBase | throw .loadToMemoryFailed
  let kernelObject := (i.codeBase + kdOff) % 2 ^ 64
  let md := parseMetadata co.image
  let entry := match md with
    | .ok root => kernelMetadata? root i.kernel
    | .error _ => none
  let kdBytes := ({ segments := codeSegs } : LaunchImage).read kernelObject 64
  let kernarg := buildKernarg i (KernelDescriptor.decode kdBytes) entry
  if kernarg.size != 0 && i.kernargAddress % kernargAlign entry != 0 then
    throw (.inputs s!"kernarg address {hexN i.kernargAddress 1} is not {kernargAlign entry}-byte aligned")
  let kernargSeg : Array Segment :=
    if kernarg.size == 0 then #[]
    else #[{ name := "kernarg", base := i.kernargAddress, bytes := kernarg, size := kernarg.size }]
  let bufSegs : Array Segment := (i.buffers.filter (·.2.size != 0)).toArray.zipIdx.map
    fun ((a, b), k) => { name := s!"buffer[{k}]", base := a, bytes := b, size := b.size }
  let img : LaunchImage := { segments := codeSegs ++ kernargSeg ++ bufSegs }
  let pkt : AqlPacket :=
    { setup := i.setupDims, workgroupSize := i.workgroup, gridSize := i.grid,
      privateSegmentSize := i.privateSegmentSize, groupSegmentSize := i.groupSegmentSize,
      kernelObject := kernelObject, kernargAddress := i.kernargAddress }
  return { gfx950Objects := objs.size, codeObject := co, kdOffset := kdOff,
           kernelObject := kernelObject, kdBytes := kdBytes,
           kd := KernelDescriptor.decode (img.read kernelObject 64),
           metadata := md, kernelEntry := entry, kernarg := kernarg, image := img, packet := pkt }

/-- Admit the loaded launch's packet; the image gains the scratch pool when the dispatch has a
private segment. -/
def Loaded.admit (dev : DeviceConfig) (l : Loaded) :
    Except LaunchError (DispatchEntry × LaunchImage) := do
  let e ← (RjIsa.Launch.admit dev l.packet l.kd).mapError LaunchError.admission
  if e.privateSegmentFixedSize == 0 then return (e, l.image)
  let scratchSeg : Segment :=
    { name := "scratch", base := e.scratchPool, bytes := .empty,
      size := e.scratchPerWave * e.totalWgs * e.scratchWavesPerWg }
  return (e, { segments := l.image.segments.push scratchSeg })

/-- Place every workgroup in grid order and initialise its waves in wave order. Stops at the
first workgroup that does not fit while the earlier ones are resident (`.placement`) or whose
wave initialisation fails (`.init`; the workgroup's reservation is released, none of its waves
is dispatched), returning the workgroups dispatched before it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2887-2929 @ e74d2436 -/
def dispatchWaves (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) :
    Array WgPlacement × Array (WaveSlot × WaveState (e.waveConfig dev)) × Option LaunchError :=
  Id.run do
    let mut st := PlacementState.init dev
    let mut placements : Array WgPlacement := #[]
    let mut waves : Array (WaveSlot × WaveState (e.waveConfig dev)) := #[]
    for wg in [0:e.totalWgs] do
      let some (pl, st') := st.allocate dev e.wfsPerWg e.groupSegmentFixedSize
        | return (placements, waves, some (.placement wg))
      let mut group : Array (WaveSlot × WaveState (e.waveConfig dev)) := #[]
      for w in [0:e.wfsPerWg] do
        match initWave dev e img pl wg w with
        | .ok s => group := group.push ({ se := pl.se, cu := pl.cu, wg := wg, wave := w }, s)
        | .error err => return (placements, waves, some (.init wg w err))
      st := st'
      placements := placements.push pl
      waves := waves ++ group
    return (placements, waves, none)

/-- A launch up to its first instruction: the device, the loaded launch, the admitted dispatch,
the wave configuration and its validity, each workgroup's placement, every wave's slot and
initial state in dispatch order, and the initial memory image (with the scratch pool). -/
structure Launch where
  device : DeviceConfig
  loaded : Loaded
  entry : DispatchEntry
  config : WaveConfig
  valid : config.Valid
  placements : Array WgPlacement
  waves : Array (WaveSlot × WaveState config)
  image : LaunchImage

/-- The wave configuration with its proof, for `WaveState.dispatch`-style consumers. -/
def Launch.validConfig (l : Launch) : ValidConfig := ⟨l.config, l.valid⟩

/-- The memory system the launch's waves start with: the image as the backing store, over the
legacy address space of the exporter's queue (no GPU VM bound: every address mapped) or, with
`legacy := false`, only the image's segments; and the CU's LDS, all zero. -/
def Launch.memSys (l : Launch) (legacy : Bool := true) : RjIsa.Mem.MemSys :=
  { vm := l.image.vm legacy, lds := Array.replicate (l.device.ldsSizeKb * 1024) 0 }

/-- Run a launch to the state before its first instruction (`docs/launch.md`). -/
def launch (i : LaunchInputs) : Except LaunchError Launch := do
  let l ← loadLaunch i
  let (e, img) ← l.admit i.device
  if hv : (e.waveConfig i.device).Valid then
    let (placements, waves, err) := dispatchWaves i.device e img
    if let some err := err then throw err
    return { device := i.device, loaded := l, entry := e, config := e.waveConfig i.device,
             valid := hv, placements, waves, image := img }
  else
    throw (.config (match (e.waveConfig i.device).validate with
      | .error m => m | .ok _ => "invalid"))

end RjIsa.Launch
