-- SPDX-License-Identifier: MIT
import RjIsa.State.Access
import RjIsa.State.Cdna5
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

The gfx1250 (`cdna5`) path (section "gfx1250") shares the packet, the placement state and most of
wave initialisation, and differs in admission (`admitGfx1250`), placement (2048-byte LDS granules,
scratch-limited wave slots, clusters planned over the command processor's CU list) and the
launch ids (TTMP6-9 instead of workgroup-id SGPRs). `loadLaunch`, `Loaded.admit`,
`dispatchWavesOn` and `launch` take the path of the device's target (gfx950 or gfx1250).
-/

namespace RjIsa.Launch

/-- The AQL kernel-dispatch packet fields admission reads. A gfx1250 clustered launch submits the
AMD extended dispatch packet: its cluster counts and sizes (`ClusterDispatchShape`; all 0 for the
standard packet), with the grid size `count * cluster size * workgroup size` per dimension.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/aql/aql_packet_processor.cpp:224-255 @ e74d2436 -/
structure AqlPacket where
  setup : Nat
  workgroupSize : Dim3
  gridSize : Dim3
  privateSegmentSize : Nat
  groupSegmentSize : Nat
  kernelObject : Nat
  kernargAddress : Nat
  clusterCount : Dim3 := { x := 0, y := 0, z := 0 }
  clusterSize : Dim3 := { x := 0, y := 0, z := 0 }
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
  /-- gfx1250 only (CDNA4 admission leaves the defaults): the cluster size (each dimension at
  least 1), the cluster counts, whether the packet has y/z dimensions (TTMP8), the named barriers
  per workgroup and the per-shader-engine scratch wave limit (`none`: unrestricted). -/
  clusterSize : Dim3 := {}
  clusterCount : Dim3 := {}
  gridYzValid : Bool := false
  namedBarriers : Nat := 0
  scratchWaveLimitPerSe : Option Nat := none
  deriving Repr

/-- Why admission rejects a packet. -/
inductive AdmissionError where
  | ldsCapacityExceeded (aligned capacity : Nat)
  /-- `UnsupportedKernelWaveSize`: the descriptor cannot encode VGPRs for the wave size. -/
  | unsupportedWaveSize
  /-- `InvalidClusterShape`: more than 16 workgroups per cluster or an incomplete cluster grid. -/
  | invalidClusterShape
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

/-- `select_cu` of shader engine `se` with an acceptance test on the CU's index in its engine and
its occupancy (`selectCu` is the CDNA4 test). -/
def PlacementState.selectCuBy (dev : DeviceConfig) (st : PlacementState) (se : Nat)
    (accept : Nat → CuOccupancy → Bool) : Option (Nat × PlacementState) :=
  let n := dev.cusPerShaderEngine
  let start := st.nextCu[se]?.getD 0
  (List.range n).findSome? fun attempt =>
    let idx := (start + attempt) % n
    let cu := st.cus[se * n + idx]?.getD {}
    if accept idx cu then some (idx, { st with nextCu := st.nextCu.set! se ((idx + 1) % n) })
    else none

/-- `allocate` with an acceptance test and the LDS bytes the workgroup takes (`allocate` is the
CDNA4 instance, `allocateBy_cdna4`). -/
def PlacementState.allocateBy (dev : DeviceConfig) (st : PlacementState) (wfs ldsBytes : Nat)
    (accept : Nat → CuOccupancy → Bool) : Option (WgPlacement × PlacementState) :=
  (List.range dev.shaderEngines).findSome? fun se =>
    match st.selectCuBy dev se accept with
    | none => none
    | some (cu, st) =>
      let k := se * dev.cusPerShaderEngine + cu
      let occ := st.cus[k]?.getD {}
      let pl : WgPlacement := { se, cu, ldsBase := occ.nextLds, firstSlot := occ.waves }
      let occ' : CuOccupancy := { waves := occ.waves + wfs, nextLds := occ.nextLds + ldsBytes }
      some (pl, { st with cus := st.cus.set! k occ' })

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

/-- The CDNA4 placement is `allocateBy` with `canAccept` and CDNA4 LDS granules. -/
theorem PlacementState.allocateBy_cdna4 (dev : DeviceConfig) (st : PlacementState) (wfs lds : Nat) :
    st.allocateBy dev wfs (ldsAllocationBytes .cdna4 lds) (fun _ cu => canAccept dev cu wfs lds) =
      st.allocate dev wfs lds := rfl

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
  /-- gfx1250: the wave's scratch scoreboard id is not below the dispatch's scratch wave limit or
  stride. -/
  | scratchSlot (scoreboard bound : Nat)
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

/-! ## gfx1250

What the gfx1250 (`cdna5`) command processor does differently on the exporter's queue (no KFD
queue ABI, workgroup id offset 0, one XCD). -/

/-- `kMaxClusterWorkgroups`: a cluster's workgroups fit the 16-bit M0 multicast mask (and TTMP6's
four-bit fields).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:340-344 @ e74d2436 -/
def maxClusterWorkgroups : Nat := 16

/-- `ComputeUnitCore::kMaxNamedBarriers`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:149 @ e74d2436 -/
def maxNamedBarriers : Nat := 16

/-- `nonzero_or_one`. -/
def nonzeroOrOne (n : Nat) : Nat := if n == 0 then 1 else n

/-- `scratch_waves_per_se_` of the command processor: the largest scoreboard end of its CUs
(`scratch_scoreboard_base` = CU index in the engine × scratch slots per CU, plus the slots), at
least 1.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.h:320-323 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:866 @ e74d2436 -/
def scratchWavesPerSe (dev : DeviceConfig) : Nat :=
  max 1 (dev.cusPerShaderEngine * dev.scratchSlotsPerCu)

/-- `admit_kernel_dispatch` on gfx1250 without the KFD queue ABI: wave32; VGPRs in 16-register
granules (`vgprsOn`); the descriptor's SGPR granule only when nonzero, else the CU's
`sgprs_per_wf` (no s32/s33 minimum); no AccVGPR base; the six-bit user-SGPR count; MODE without
DX10_CLAMP/IEEE/DEBUG; named barriers from COMPUTE_PGM_RSRC3 (four per block, at most 16); the
cluster size and counts (`nonzero_or_one` sizes, counts from the grid when the packet has none);
with a private segment, the scratch wave limit `scratch_waves_per_se_`; then the LDS capacity
check (2048-byte granules) and `validate_cluster_shape` (at most 16 workgroups per cluster, the
counts tile the workgroup grid exactly). Everything else as `admit`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4514-4579 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4787-4904 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:397-415 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:530-537 @ e74d2436 -/
def admitGfx1250 (dev : DeviceConfig) (pkt : AqlPacket) (kd : KernelDescriptor) :
    Except AdmissionError DispatchEntry := do
  let f := IsaFamily.cdna5
  let waveSize := kd.waveSizeOn f
  let some vgprs := kd.vgprsOn f | throw .unsupportedWaveSize
  let sgprs := kd.sgprsOn f
  let w := pkt.workgroupSize
  let g := pkt.gridSize
  let numDims := pkt.setup % 4
  let gw : Dim3 := { x := ceilDivOrOne g.x w.x, y := ceilDivOrOne g.y w.y,
                     z := ceilDivOrOne g.z w.z }
  let totalWgs := gw.prod
  let gridWgs : Dim3 := { x := if numDims ≤ 1 then totalWgs else gw.x,
                          y := if numDims ≥ 2 then gw.y else 1,
                          z := if numDims ≥ 3 then gw.z else 1 }
  let cs : Dim3 := { x := nonzeroOrOne pkt.clusterSize.x, y := nonzeroOrOne pkt.clusterSize.y,
                     z := nonzeroOrOne pkt.clusterSize.z }
  let count (n grid size : Nat) := if n == 0 then (grid + size - 1) / size else n
  let cc : Dim3 := { x := count pkt.clusterCount.x gridWgs.x cs.x,
                     y := count pkt.clusterCount.y gridWgs.y cs.y,
                     z := count pkt.clusterCount.z gridWgs.z cs.z }
  let priv := max kd.privateSegmentFixedSize pkt.privateSegmentSize
  let group := max kd.groupSegmentFixedSize pkt.groupSegmentSize
  let capacity := dev.ldsSizeKb * 1024
  let aligned := ldsAllocationBytes f group
  if aligned > capacity then throw (.ldsCapacityExceeded aligned capacity)
  if cs.prod > 1 && (cs.prod > maxClusterWorkgroups || cc.x * cs.x != gridWgs.x ||
      cc.y * cs.y != gridWgs.y || cc.z * cs.z != gridWgs.z) then
    throw .invalidClusterShape
  return {
    dispatchId := dev.dispatchId,
    kernelObject := pkt.kernelObject,
    kd := kd, entryPc := BitVec.ofNat 64 pkt.kernelObject + kd.entryOffset, waveSize := waveSize,
    wfsPerWg := (w.prod + waveSize - 1) / waveSize, totalWgs := totalWgs,
    gridSize := { x := g.x, y := if numDims ≥ 2 then g.y else 1,
                  z := if numDims ≥ 3 then g.z else 1 },
    gridWgs := gridWgs,
    workgroupSize := w,
    sgprsPerWf := min (if sgprs > 0 then sgprs else dev.sgprsPerWf) dev.sgprsPerWf,
    vgprsPerWf := min (if vgprs > 0 then vgprs else dev.vgprsPerWf) dev.vgprsPerWf,
    accumVgprBase := 0,
    numUserSgprs := kd.userSgprCountOn f,
    kernargAddr := pkt.kernargAddress,
    kernargSize := kd.kernargSize,
    privateSegmentFixedSize := priv,
    groupSegmentFixedSize := group,
    initialMode := kd.initialModeOn f,
    scratchBacking := if priv > 0 then dev.scratchBacking else 0,
    queuePacketId := dev.queuePacketId,
    queueId := dev.queueId,
    processId := dev.processId,
    clusterSize := cs, clusterCount := cc, gridYzValid := numDims ≥ 2,
    namedBarriers := min (kd.namedBarrierBlocks * 4) maxNamedBarriers,
    scratchWaveLimitPerSe := if priv > 0 then some (scratchWavesPerSe dev) else none }

/-- The wave slots CU `cu` (index in its engine) offers the dispatch: all of them, or under a
scratch wave limit the slots below the CU's scratch slot count whose scoreboard id
(`cu * scratchSlotsPerCu + slot`) is below the limit, a prefix of the slots.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:622-640 @ e74d2436 -/
def DispatchEntry.slotLimit (dev : DeviceConfig) (e : DispatchEntry) (cu : Nat) : Nat :=
  match e.scratchWaveLimitPerSe with
  | none => dev.wfSlots
  | some limit => min (min dev.wfSlots dev.scratchSlotsPerCu) (limit - cu * dev.scratchSlotsPerCu)

/-- `can_accept_workgroup` on gfx1250 for `wfs` waves taking `ldsBytes` of LDS (allocation
bytes): free wave slots below the CU's slot limit, and room in the LDS bump allocator.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1592-1646 @ e74d2436 -/
def canAcceptGfx1250 (dev : DeviceConfig) (e : DispatchEntry) (cu : Nat) (occ : CuOccupancy)
    (wfs ldsBytes : Nat) : Bool :=
  occ.waves + wfs ≤ e.slotLimit dev cu &&
    (ldsBytes == 0 || occ.nextLds + ldsBytes ≤ dev.ldsSizeKb * 1024)

/-- `flatten_local_wg_coord`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:545-549 @ e74d2436 -/
def DispatchEntry.flatWg (e : DispatchEntry) (x y z : Nat) : Nat :=
  x + nonzeroOrOne e.gridWgs.x * (y + nonzeroOrOne e.gridWgs.y * z)

/-- `cluster_local_wg_coord_for_flat_wg_id`: the workgroup's coordinates within its cluster.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:551-557 @ e74d2436 -/
def DispatchEntry.clusterLocal (e : DispatchEntry) (wg : Nat) : Nat × Nat × Nat :=
  let (x, y, z) := e.wgCoord wg
  (x % nonzeroOrOne e.clusterSize.x, y % nonzeroOrOne e.clusterSize.y,
    z % nonzeroOrOne e.clusterSize.z)

/-- `cluster_rank_for_flat_wg_id`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:559-564 @ e74d2436 -/
def DispatchEntry.clusterRank (e : DispatchEntry) (wg : Nat) : Nat :=
  let (x, y, z) := e.clusterLocal wg
  x + nonzeroOrOne e.clusterSize.x * (y + nonzeroOrOne e.clusterSize.y * z)

/-- `cluster_base_local_wg_id`: the cluster's first workgroup.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:580-589 @ e74d2436 -/
def DispatchEntry.clusterBaseOf (e : DispatchEntry) (wg : Nat) : Nat :=
  let (x, y, z) := e.wgCoord wg
  e.flatWg (x - x % nonzeroOrOne e.clusterSize.x) (y - y % nonzeroOrOne e.clusterSize.y)
    (z - z % nonzeroOrOne e.clusterSize.z)

/-- `cluster_base_local_wg_id_for_ordinal`: the first workgroup of cluster `ordinal` (clusters in
x-major order of the cluster grid).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:591-603 @ e74d2436 -/
def DispatchEntry.clusterBase (e : DispatchEntry) (ordinal : Nat) : Nat :=
  let cx := nonzeroOrOne e.clusterCount.x
  let cy := nonzeroOrOne e.clusterCount.y
  e.flatWg (ordinal % cx * e.clusterSize.x) (ordinal / cx % cy * e.clusterSize.y)
    (ordinal / (cx * cy) * e.clusterSize.z)

/-- `cluster_peer_local_wg_id`: the workgroup of rank `rank` in `wg`'s cluster.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:659-671 @ e74d2436 -/
def DispatchEntry.clusterPeer (e : DispatchEntry) (wg rank : Nat) : Nat :=
  let (bx, b1, b2) := e.wgCoord (e.clusterBaseOf wg)
  let sx := nonzeroOrOne e.clusterSize.x
  let sy := nonzeroOrOne e.clusterSize.y
  e.flatWg (bx + rank % sx) (b1 + rank / sx % sy) (b2 + rank / (sx * sy))

/-- `plan_cluster_workgroups` over the command processor's CU list (CU `cu` of engine `se` is
entry `se * cusPerShaderEngine + cu`, `cus` its occupancy): rank `r` of the cluster whose first
workgroup is `base` takes the first CU from `next + r`, round robin, that accepts every workgroup
planned on it so far plus this one (their waves and LDS together, each within 32 bits). Returns
the planned (workgroup, CU entry) pairs in rank order and the cursor past the last CU planned;
`none` when a rank finds no CU.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:421-466 @ e74d2436 -/
def planCluster (dev : DeviceConfig) (e : DispatchEntry) (cus : Array CuOccupancy) (next base : Nat) :
    Option (List (Nat × Nat) × Nat) := Id.run do
  let n := dev.shaderEngines * dev.cusPerShaderEngine
  let lds := ldsAllocationBytes .cdna5 e.groupSegmentFixedSize
  let mut planned : Array Nat := Array.replicate n 0
  let mut plan : Array (Nat × Nat) := #[]
  let mut last := next
  for rank in [0:e.clusterSize.prod] do
    let fits := fun (attempt : Nat) =>
      let idx := (next + rank + attempt) % n
      let r := planned[idx]?.getD 0 + 1
      e.wfsPerWg * r < 2 ^ 32 && lds * r < 2 ^ 32 &&
        canAcceptGfx1250 dev e (idx % dev.cusPerShaderEngine) (cus[idx]?.getD {}) (e.wfsPerWg * r)
          (lds * r)
    match (List.range n).find? fits with
    | none => return none
    | some attempt =>
      let idx := (next + rank + attempt) % n
      plan := plan.push (e.clusterPeer base rank, idx)
      planned := planned.modify idx (· + 1)
      last := idx
  return some (plan.toList, (last + 1) % n)

/-- `ShaderProcessorInput::workgroup_info` on gfx1250 (TTMP workgroup ids): the wave count and,
without ordered append, the wave index as the term at bit 6; no first-wave bit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/spi.h:79-96 @ e74d2436 -/
def workgroupInfoGfx1250 (waveCount wave : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (waveCount ||| wave <<< 6)

/-- TTMP6-9 of wave `w` of the workgroup with global id `wg` (the architected launch ids of
gfx1250's clustered layout; an unclustered dispatch has cluster size 1): TTMP6 the cluster-local
x, y, z, the cluster maxima x, y, z and the largest flat id in seven 4-bit fields; TTMP7 the
cluster-grid y and z (16 bits each); TTMP8 the queue packet id (25 bits), the wave index at bit
25 and grid-y/z-valid at bit 30; TTMP9 the cluster-grid x.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:346-371 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:764-773 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:798-837 @ e74d2436 -/
def DispatchEntry.launchTtmps (e : DispatchEntry) (wg w : Nat) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (x, y, z) := e.wgCoord wg
  let (lx, ly, lz) := e.clusterLocal wg
  let sx := nonzeroOrOne e.clusterSize.x
  let sy := nonzeroOrOne e.clusterSize.y
  let sz := nonzeroOrOne e.clusterSize.z
  let t6 := lx ||| ly <<< 4 ||| lz <<< 8 ||| (sx - 1) <<< 12 ||| (sy - 1) <<< 16 |||
    (sz - 1) <<< 20 ||| (sx * sy * sz - 1) <<< 24
  let t7 := (z / sz % 2 ^ 16) <<< 16 ||| y / sy % 2 ^ 16
  let t8 := e.queuePacketId % 2 ^ 25 ||| w <<< 25 ||| (if e.gridYzValid then 2 ^ 30 else 0)
  (BitVec.ofNat 32 t6, BitVec.ofNat 32 t7, BitVec.ofNat 32 t8, BitVec.ofNat 32 (x / sx))

/-- The wave configuration of a gfx1250 dispatch's waves: wave32, the dispatch's register counts,
no AccVGPRs, the CU's SGPR block. -/
def DispatchEntry.waveConfigGfx1250 (dev : DeviceConfig) (e : DispatchEntry) : WaveConfig :=
  { arch := .gfx1250, waveSize := .w32, numSgprs := e.sgprsPerWf, numVgprs := e.vgprsPerWf,
    accumOffset := 0, semantics := dev.semantics, hostFlags := dev.hostFlags,
    sgprsPerWf := some dev.sgprsPerWf }

section
variable {c : WaveConfig}

/-- The system SGPR and TTMPs of a gfx1250 wave: workgroup info (when enabled) right after the
user SGPRs (no workgroup-id SGPRs), and the launch ids in TTMP6-9 (`launchTtmps`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:764-841 @ e74d2436 -/
def initLaunchIdsGfx1250 (e : DispatchEntry) (wg w : Nat) (s : WaveState c) : WaveState c :=
  let s := if e.kd.enableWgInfo == 1 then setSgpr s e.numUserSgprs (workgroupInfoGfx1250 e.wfsPerWg w)
    else s
  let (t6, t7, t8, t9) := e.launchTtmps wg w
  (((s.setTtmp 6 t6).setTtmp 7 t7).setTtmp 8 t8).setTtmp 9 t9

/-- The private segment of a gfx1250 wave (`private_segment_fixed_size > 0`): the wave's scratch
scoreboard id must lie below the dispatch's scratch wave limit and the stride
`scratch_waves_per_se_`; its scratch is physical slot `(xcc · shader engines + se) · stride +
scoreboard` of the pool; FLAT_SCRATCH points at it with the private size per lane and
FLAT_SCRATCH_INIT receives it (no s32/s33, no wave-offset SGPR).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:885-944 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:1015-1054 @ e74d2436 -/
def initScratchGfx1250 (dev : DeviceConfig) (e : DispatchEntry) (se scoreboard : Nat)
    (fsi : Option Nat) (s : WaveState c) : Except InitError (WaveState c) := do
  if e.privateSegmentFixedSize == 0 then return s
  let pool := e.scratchPool
  let perWave := e.scratchPerWave
  let stride := scratchWavesPerSe dev
  let limit := e.scratchWaveLimitPerSe.getD (2 ^ 32 - 1)
  if scoreboard ≥ limit || scoreboard ≥ stride then
    throw (.scratchSlot scoreboard (min limit stride))
  let slot := (dev.xccId * dev.shaderEngines + se) * stride + scoreboard
  if perWave != 0 && slot > (2 ^ 64 - 1 - pool) / perWave then throw .scratchOverflow
  let base := pool + slot * perWave
  let s := { s with scratch := { s.scratch with
    flatScratch := BitVec.ofNat 64 base,
    laneSize := BitVec.ofNat 32 e.privateSegmentFixedSize } }
  return match fsi with
    | some i => setSgpr64 s i base
    | none => s

end

/-- The initial state of wave `w` of the workgroup with global id `gwg` (relative id `rwg`) in
slot `slot` (generation `gen + 1`) of CU `pl.cu` of shader engine `pl.se` on gfx1250: the CDNA4
initialisation (`initWave`) with the cluster rank and size in the identity, the scoreboard id
`cu * scratchSlotsPerCu + slot`, the device's flat apertures (compute_unit.cpp:729-730), 2048-byte
LDS granules, the launch ids of `initLaunchIdsGfx1250` instead of the system SGPRs and the gfx1250
scratch slot.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2887-2931 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:658-753 @ e74d2436 -/
def initWaveGfx1250At (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) (pl : WgPlacement)
    (slot gen gwg rwg w : Nat) : Except InitError (WaveState (e.waveConfigGfx1250 dev)) := do
  let c := e.waveConfigGfx1250 dev
  let ident : WaveIdent := { waveIdent dev e { pl with firstSlot := slot } rwg 0 with
    generation := BitVec.ofNat 64 gen, wgId := BitVec.ofNat 32 gwg,
    waveInGroup := BitVec.ofNat 32 w }
  let ident := ident.setClusterInfo (BitVec.ofNat 32 (e.clusterRank gwg))
    (BitVec.ofNat 32 e.clusterSize.prod)
  let scoreboard := pl.cu * dev.scratchSlotsPerCu + slot
  let scratch : ScratchState :=
    { scoreboardId := BitVec.ofNat 32 scoreboard, shaderEngineId := BitVec.ofNat 32 pl.se,
      sharedApertureBase := BitVec.ofNat 64 dev.sharedApertureBase,
      sharedApertureLimit := BitVec.ofNat 64 dev.sharedApertureLimit,
      privateApertureBase := BitVec.ofNat 64 dev.privateApertureBase,
      privateApertureLimit := BitVec.ofNat 64 dev.privateApertureLimit }
  let s := WaveState.dispatchRaw c ident e.entryPc scratch
  let s := { s with
    status := workgroupStatus s.status e.wfsPerWg,
    mode := e.initialMode,
    exec := e.initialExec rwg w,
    lds := { base := BitVec.ofNat 32 pl.ldsBase,
             size := BitVec.ofNat 32 (ldsAllocationBytes .cdna5 e.groupSegmentFixedSize) },
    cu := cuView dev e pl }
  let (s, fsi) ← initUserSgprs e img s
  let s := initLaunchIdsGfx1250 e gwg w s
  let s := initWorkitemIds e w s
  initScratchGfx1250 dev e pl.se scoreboard fsi s

/-- Wave `w` of workgroup `wg` in the next slot of its placement (`initWave`'s gfx1250 form). -/
def initWaveGfx1250 (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) (pl : WgPlacement)
    (wg w : Nat) : Except InitError (WaveState (e.waveConfigGfx1250 dev)) :=
  initWaveGfx1250At dev e img pl (pl.firstSlot + w) 0 wg wg w

/-! ## The launch -/


/-- Why a launch fails, in the order the exporter reports load outcomes. -/
inductive LaunchError where
  | inputs (why : String)
  | invalidExecutable (e : LoadError)
  /-- No code object for the device's target. -/
  | noCodeObject (target : Arch)
  | kernelDescriptorNotFound
  | loadToMemoryFailed
  | admission (e : AdmissionError)
  | placement (wg : Nat)
  | init (wg wave : Nat) (e : InitError)
  | config (why : String)

/-- The exporter's `load.outcome` for a launch that fails before dispatch, `loaded` otherwise. -/
def LaunchError.loadOutcome : LaunchError → String
  | .invalidExecutable _ => "invalid executable"
  | .noCodeObject a => s!"no {a.name} code object"
  | .kernelDescriptorNotFound => "kernel descriptor not found"
  | .loadToMemoryFailed => "load_to_memory failed"
  | _ => "loaded"

def LaunchError.describe : LaunchError → String
  | .inputs why => s!"invalid launch inputs: {why}"
  | .invalidExecutable e => s!"invalid executable: {e.describe}"
  | .noCodeObject a => s!"no {a.name} code object"
  | .kernelDescriptorNotFound => "kernel descriptor not found"
  | .loadToMemoryFailed => "load_to_memory failed"
  | .admission e => s!"admission: {repr e}"
  | .placement wg => s!"workgroup {wg} does not fit while earlier workgroups are resident"
  | .init wg w e => s!"wave {w} of workgroup {wg}: {repr e}"
  | .config why => s!"wave configuration: {why}"

/-- A loaded launch, before admission: the number of code objects of the device's target in the
executable, the first of them, the kernel descriptor's offset and address (`kernelObject`), its
bytes right after the code object is loaded (`kdBytes`, what the kernarg layout reads) and as the
command processor reads it once the kernarg segment and buffers are written (`kd`), the metadata
and the kernel's entry, the kernarg bytes, the memory image (code object, kernarg segment,
buffers) and the AQL packet. -/
structure Loaded where
  targetObjects : Nat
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

/-- Load a launch (the exporter's steps up to the queue submission): check the inputs and that
the device is a modelled one (gfx950 or gfx1250), parse the executable, take its first code
object for the device's target, find the kernel's descriptor, load the code object at the code
base, parse the metadata, build the kernarg segment (its address aligned as the metadata asks),
write the kernarg segment and the buffers, and build the packet (the extended packet of a
clustered launch). -/
def loadLaunch (i : LaunchInputs) : Except LaunchError Loaded := do
  i.check.mapError LaunchError.inputs
  unless i.device.arch == .gfx950 || i.device.arch == .gfx1250 do
    throw (.inputs "only gfx950 and gfx1250 devices are modelled")
  let cos ← (parseExecutable i.codeObject).mapError LaunchError.invalidExecutable
  let objs := codeObjectsFor cos i.device.arch
  let some co := objs[0]? | throw (.noCodeObject i.device.arch)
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
  let pkt := match i.cluster with
    | none => pkt
    | some c =>
      let n := i.clusterCounts c
      { pkt with
        gridSize := { x := n.x * c.x * i.workgroup.x, y := n.y * c.y * i.workgroup.y,
                      z := n.z * c.z * i.workgroup.z },
        clusterCount := n, clusterSize := c }
  return { targetObjects := objs.size, codeObject := co, kdOffset := kdOff,
           kernelObject := kernelObject, kdBytes := kdBytes,
           kd := KernelDescriptor.decode (img.read kernelObject 64),
           metadata := md, kernelEntry := entry, kernarg := kernarg, image := img, packet := pkt }

/-- Admit the loaded launch's packet with the device's admission (`admitGfx1250` on gfx1250,
`admit` otherwise); the image gains the scratch pool when the dispatch has a private segment: the
dispatch's logical wave slots on CDNA4, and on gfx1250 the physical slots of the XCDs up to the
device's (shader engines × `scratch_waves_per_se_` each).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:972-987 @ e74d2436 -/
def Loaded.admit (dev : DeviceConfig) (l : Loaded) :
    Except LaunchError (DispatchEntry × LaunchImage) := do
  let gfx1250 := dev.arch == .gfx1250
  let e ← (if gfx1250 then admitGfx1250 dev l.packet l.kd
    else RjIsa.Launch.admit dev l.packet l.kd).mapError LaunchError.admission
  if e.privateSegmentFixedSize == 0 then return (e, l.image)
  let slots := if gfx1250 then (dev.xccId + 1) * dev.shaderEngines * scratchWavesPerSe dev
    else e.totalWgs * e.scratchWavesPerWg
  let scratchSeg : Segment :=
    { name := "scratch", base := e.scratchPool, bytes := .empty, size := e.scratchPerWave * slots }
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

/-- `dispatchWaves` on gfx1250. Without clusters, workgroups in grid order through the shader
engines' SPIs (`allocateBy` with `canAcceptGfx1250` and 2048-byte LDS granules). With clusters,
cluster by cluster in cluster-grid order: `planCluster` over the command processor's CU list
(its own cursor), then each planned workgroup in rank order takes its CU's LDS and next slots; a
cluster whose planning fails stops the launch at its first workgroup (`.placement`), and one
whose wave initialisation fails dispatches none of its workgroups (the committed peers are rolled
back).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2954-3071 @ e74d2436 -/
def dispatchWavesGfx1250 (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) :
    Array WgPlacement × Array (WaveSlot × WaveState (e.waveConfigGfx1250 dev)) ×
      Option LaunchError :=
  Id.run do
    let lds := ldsAllocationBytes .cdna5 e.groupSegmentFixedSize
    let mut st := PlacementState.init dev
    let mut placements : Array WgPlacement := #[]
    let mut waves : Array (WaveSlot × WaveState (e.waveConfigGfx1250 dev)) := #[]
    if e.clusterSize.prod > 1 then
      let mut next := 0
      for ordinal in [0:e.totalWgs / e.clusterSize.prod] do
        let base := e.clusterBase ordinal
        let some (plan, next') := planCluster dev e st.cus next base
          | return (placements, waves, some (.placement base))
        next := next'
        let mut cluster : Array WgPlacement := #[]
        let mut group : Array (WaveSlot × WaveState (e.waveConfigGfx1250 dev)) := #[]
        for (wg, k) in plan do
          let occ := st.cus[k]?.getD {}
          let pl : WgPlacement :=
            { se := k / dev.cusPerShaderEngine, cu := k % dev.cusPerShaderEngine,
              ldsBase := occ.nextLds, firstSlot := occ.waves }
          for w in [0:e.wfsPerWg] do
            match initWaveGfx1250 dev e img pl wg w with
            | .ok s => group := group.push ({ se := pl.se, cu := pl.cu, wg := wg, wave := w }, s)
            | .error err => return (placements, waves, some (.init wg w err))
          let occ' : CuOccupancy := { waves := occ.waves + e.wfsPerWg, nextLds := occ.nextLds + lds }
          st := { st with cus := st.cus.set! k occ' }
          cluster := cluster.push pl
        placements := placements ++ cluster
        waves := waves ++ group
      return (placements, waves, none)
    for wg in [0:e.totalWgs] do
      let some (pl, st') := st.allocateBy dev e.wfsPerWg lds
          (fun cu occ => canAcceptGfx1250 dev e cu occ e.wfsPerWg lds)
        | return (placements, waves, some (.placement wg))
      let mut group : Array (WaveSlot × WaveState (e.waveConfigGfx1250 dev)) := #[]
      for w in [0:e.wfsPerWg] do
        match initWaveGfx1250 dev e img pl wg w with
        | .ok s => group := group.push ({ se := pl.se, cu := pl.cu, wg := wg, wave := w }, s)
        | .error err => return (placements, waves, some (.init wg w err))
      st := st'
      placements := placements.push pl
      waves := waves ++ group
    return (placements, waves, none)

/-- The wave configuration of the dispatch's waves on the device's target. -/
def DispatchEntry.config (dev : DeviceConfig) (e : DispatchEntry) : WaveConfig :=
  if dev.arch = .gfx1250 then e.waveConfigGfx1250 dev else e.waveConfig dev

/-- `dispatchWaves` of the device's target. -/
def dispatchWavesOn (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) :
    Array WgPlacement × Array (WaveSlot × WaveState (e.config dev)) × Option LaunchError :=
  if h : dev.arch = .gfx1250 then
    have hc : e.config dev = e.waveConfigGfx1250 dev := by simp [DispatchEntry.config, h]
    let (p, w, err) := dispatchWavesGfx1250 dev e img
    (p, hc ▸ w, err)
  else
    have hc : e.config dev = e.waveConfig dev := by simp [DispatchEntry.config, h]
    let (p, w, err) := dispatchWaves dev e img
    (p, hc ▸ w, err)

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
  if hv : (e.config i.device).Valid then
    let (placements, waves, err) := dispatchWavesOn i.device e img
    if let some err := err then throw err
    return { device := i.device, loaded := l, entry := e, config := e.config i.device,
             valid := hv, placements, waves, image := img }
  else
    throw (.config (match (e.config i.device).validate with
      | .error m => m | .ok _ => "invalid"))

end RjIsa.Launch
