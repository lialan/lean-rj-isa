-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Pipeline
import RjIsa.Decode.Types

/-!
# Routing a prepared memory request

What the compute unit does between the class body and the memory pipeline
(`route_prepared_memory_inst` on cdna4, `docs/memory.md`, "Completion"):

* FLAT lanes whose address falls in the wave's shared aperture go to the LDS: their addresses
  become the LDS window base plus the aperture offset, lanes outside the window are marked
  out of bounds, and a request with only shared lanes moves to the local pipeline
  (`normalized_to_local`), counting on the LDS obligation's counter (`routeVector`);
* a FLAT instruction counts on both counter domains unless EXEC is zero, then only on the
  domains its lanes reach (`routed_issue_info`);
* the routed access is reported to observers (`Observation`, `observeVector`, `observeScalar`):
  the route, the decoded space, the lane masks the memory system will use, the addresses after
  normalization, and the LDS allocation.

cdna4 has no distributed LDS, no FLAT shared-atomic alignment check and no native DS atomic
alignment check, so routing never rejects an access here.
-/

namespace RjIsa.Mem

open RjIsa.Glue.Mem

/-- `MemoryAccessObservation` as the routed-access observer sees it (lane masks and addresses as
numbers; `addresses` etc. empty when not reported). -/
structure Observation where
  mnemonic : String
  operation : Nat
  addressing : Nat
  pc : Nat
  processId : Nat
  wavefrontId : Nat
  route : String
  decodedSpace : String
  normalizedToLocal : Bool := false
  isLoad : Bool
  atomicOp : AtomicOp
  mtype : Nat
  waitCounter : Nat
  wavefrontSize : Nat
  elementSizeBytes : Nat
  elementsPerLane : Nat
  activeLaneMask : Nat
  archExecLaneMask : Nat
  validLaneMask : Nat
  requestLaneMask : Nat
  scratchLaneMask : Nat := 0
  flatLocalLaneMask : Nat := 0
  flatLocalOobLaneMask : Nat := 0
  flatLocalAllocationEnd : Option Nat := none
  scratchElementStrideBytes : Nat := 0
  nonTemporal : Bool := false
  ldsDestination : Bool := false
  addresses : Array Nat := #[]
  preRoutingAddresses : Array Nat := #[]
  elementLaneMasks : Array Nat := #[]
  secondaryAddresses : Array Nat := #[]
  ldsAllocation : Option (Nat × Nat) := none
  ldsSourceAddresses : Array Nat := #[]
  dsSuppressedLanes : Nat := 0
  ds2SuppressedLanes : Nat := 0
  deriving Repr, Inhabited

/-- What the observation names about the instruction and the wave. -/
structure InstInfo where
  mnemonic : String
  fam : Decode.Fam
  vt : Option Variant
  pc : Nat
  processId : Nat
  wavefrontId : Nat
  deriving Repr

/-- `decoded_memory_space`: the decoded addressing family (unchanged when FLAT is routed to the
LDS); without metadata, the decoded route.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2677-2712 @ e74d2436 -/
def decodedSpace (i : InstInfo) (decodedTag : String) : String :=
  match (i.vt.map (·.addressing) : Option Addressing) with
  | some .flat => "flat"
  | some .scratch => "scratch"
  | some .lds | some .gds | some .directLds => "local"
  | some .global | some .buffer | some .typedBuffer | some .image =>
    if i.fam == .smem then "scalar" else "global"
  | some .scalar => "scalar"
  | _ => decodedTag

/-- `flat_in_shared_aperture`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/flat_address.h:54-56 @ e74d2436 -/
def inSharedAperture (p base limit : Nat) : Bool := base != 0 && base ≤ p && p ≤ limit

/-- `LdsAllocationRange::retained_bytes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_allocation.h:36-39 @ e74d2436 -/
def retainedBytes (alloc : Nat × Nat) (a bytes elem : Nat) : Nat :=
  if a < alloc.1 then 0 else wholeElementBytes a bytes elem alloc.2

def mask (ls : List Nat) : BitVec 64 := ls.foldl (fun m l => m ||| (1#64 <<< l)) 0

/-- The routed vector request: the FLAT shared-aperture lanes normalized to the LDS, the issue
info, and whether the request moved to the local pipeline. Also returns the shared lanes before
masking with the request (`flat_local_lane_mask`, the observation's) and the pre-routing
addresses when any lane was normalized.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1857-1988 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:138-145 @ e74d2436 -/
def routeVector {c : WaveConfig} (s : WaveState c) (vt : Option Variant) (pipe : Pipeline)
    (d : VectorReq) (issuePc : BitVec 64) :
    VState × Bool × BitVec 64 × Array Nat :=
  let wf := c.waveSize.lanes
  let flat := pipe == .global && vt.map (·.addressing) == some .flat
  let base := s.scratch.sharedApertureBase.toNat
  let limit := s.scratch.sharedApertureLimit.toNat
  let scratchLanes := if d.scratchSwizzle then d.scratchLaneMask else 0
  let shared := if flat && base != 0 then
      mask ((lanesOf (d.laneMask &&& ~~~scratchLanes) wf).filter fun l =>
        inSharedAperture (d.perLaneAddr.toArray.getD l 0).toNat base limit)
    else 0
  let request := d.laneMask
  let flatLocal := shared &&& request
  let ldsBase := s.lds.base.toNat
  let ldsSize := s.lds.size.toNat
  let alloc : Option (Nat × Nat) :=
    if flatLocal != 0 then some (ldsBase, ldsBase + ldsSize) else none
  let pre := if shared != 0 then d.addrs.extract 0 wf else #[]
  let off (l : Nat) : Nat := ((d.perLaneAddr.toArray.getD l 0).toNat + 2 ^ 64 - base) % 2 ^ 64
  let moved (l : Nat) : Nat := (off l + ldsBase) % 2 ^ 64
  let addrs : Vector (BitVec 64) 64 := Vector.ofFn fun l =>
    if shared.getLsbD l.val then BitVec.ofNat 64 (moved l.val) else d.perLaneAddr[l]
  let oob := (lanesOf shared wf).foldl (fun oob l =>
    let oob := if alloc.isSome && (off l ≥ ldsSize || d.elemSize > ldsSize - off l) then
        oob ||| ((1#64 <<< l) &&& request) else oob
    match alloc with
    | some al =>
      if d.elemSize != 0 && flatLocal.getLsbD l &&
          retainedBytes al (moved l) (d.numElems * d.elemSize) d.elemSize == 0 then
        oob ||| (1#64 <<< l) else oob
    | none => oob) 0#64
  let normalized := flat && base != 0 && request != 0 && (request &&& ~~~shared) == 0
  let info := vt.map (·.info)
  let ldsCounter := info.bind fun i => (i.obligations.find? (·.cls == .lds)).map (·.counter)
  let d := { d with perLaneAddr := addrs }
  let d := if normalized then { d with waitCounterType := ldsCounter.getD .lgkmcnt } else d
  let routedInfo := if !flat then none else info.map fun i =>
    if flatIssuesBothCounterDomains s.exec then i
    else i.forFlatMemoryDomains ((request &&& ~~~shared) != 0) ((shared &&& request) != 0)
  ({ req := d, pipe := if normalized then .local else pipe, issuePc, flatLocal,
     flatLocalOob := oob, ldsAlloc := alloc, allocEnd := alloc.map (·.2), info := routedInfo },
   normalized, shared, pre)

/-- `report_routed_access` for a vector request on cdna4 (no GDS register, ordered count or image
taps): `shared` is the FLAT shared lanes before masking, `pre` the pre-routing addresses,
`ldsBytes` the CU's LDS size. A request rejected before any access (a 64-bit private atomic)
reports no valid or requesting lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2716-2740 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2776-2872 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:612-624 @ e74d2436 -/
def observeVector {c : WaveConfig} (s : WaveState c) (i : InstInfo) (decodedTag : String)
    (st : VState) (normalized : Bool) (shared : BitVec 64) (pre : Array Nat) (ldsBytes : Nat) :
    Observation :=
  let d := st.req
  let wf := c.waveSize.lanes
  let wfMask : BitVec 64 := if wf ≥ 64 then BitVec.allOnes 64 else (1#64 <<< wf) - 1
  let rejected := rejectsPrivateAtomic d d.laneMask
  let request := if rejected then 0 else d.laneMask
  let routeLocal := st.pipe == .local
  let alloc := match st.ldsAlloc with
    | some a => some a
    | none => if routeLocal then some (s.lds.base.toNat, s.lds.base.toNat + s.lds.size.toNat)
      else none
  let alloc := alloc.map fun (b, e) => (b, min e ldsBytes)
  let flatLocal := shared &&& request
  let bytes := d.numElems * d.elemSize
  let suppressed (addrs : Array Nat) (lanes : BitVec 64) : Nat :=
    match alloc with
    | none => 0
    | some al => ((lanesOf lanes wf).foldl (fun m l =>
        if retainedBytes al (addrs.getD l 0) bytes bytes != 0 then m &&& ~~~(1#64 <<< l) else m)
        d.execMask).toNat
  let dsLocal := decodedTag == "local" && alloc.isSome
  let second := hasSecondDsAddress d request
  let ds2Addrs := d.ds2PerLaneAddr.toArray.map (·.toNat)
  { mnemonic := i.mnemonic, operation := (i.vt.map (·.operation)).getD 0,
    addressing := (i.vt.map (·.addressing.value)).getD 0, pc := i.pc,
    processId := i.processId, wavefrontId := i.wavefrontId,
    route := if routeLocal then "local" else "global", decodedSpace := decodedSpace i decodedTag,
    normalizedToLocal := normalized, isLoad := d.isLoad, atomicOp := d.atomicOp,
    mtype := d.mtype.value, waitCounter := waitCounterValue d.waitCounterType,
    wavefrontSize := wf, elementSizeBytes := d.elemSize, elementsPerLane := d.numElems,
    activeLaneMask := d.execMask.toNat, archExecLaneMask := (s.exec &&& wfMask).toNat,
    validLaneMask := request.toNat, requestLaneMask := request.toNat,
    scratchLaneMask := if d.scratchSwizzle then (d.scratchLaneMask &&& request).toNat else 0,
    flatLocalLaneMask := flatLocal.toNat,
    flatLocalOobLaneMask := if rejected then 0 else st.flatLocalOob.toNat,
    flatLocalAllocationEnd := if flatLocal != 0 then alloc.map (·.2) else none,
    scratchElementStrideBytes := if d.scratchSwizzle then d.scratchAddrStride else 0,
    nonTemporal := d.nonTemporal, ldsDestination := d.ldsDst,
    addresses := d.addrs.extract 0 wf, preRoutingAddresses := pre,
    elementLaneMasks := if rejected then #[] else d.elementLaneMasks.map (·.toNat),
    secondaryAddresses := if second then ds2Addrs.extract 0 wf else #[],
    ldsAllocation := alloc,
    ldsSourceAddresses := if !d.isLoad && d.ldsPerLaneAddr && !d.ldsDst then
        (d.perLaneLdsAddr.toArray.map (·.toNat)).extract 0 wf else #[],
    dsSuppressedLanes := if dsLocal then suppressed d.addrs request else 0,
    ds2SuppressedLanes := if dsLocal && d.ds2Active then
        suppressed ds2Addrs (if second then request else 0) else 0 }

/-- `report_routed_access` for a scalar request: one address, a one-lane wavefront, valid when
the bounds mask keeps a dword; a partial non-atomic mask is reported per dword.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2740-2774 @ e74d2436 -/
def observeScalar (i : InstInfo) (decodedTag : String) (d : ScalarReq) : Observation :=
  let accessed := d.loadDwordMask != 0
  let masks := (Array.range d.numDwords).map fun w => (d.loadDwordMask.toNat >>> w) % 2
  { mnemonic := i.mnemonic, operation := (i.vt.map (·.operation)).getD 0,
    addressing := (i.vt.map (·.addressing.value)).getD 0, pc := i.pc,
    processId := i.processId, wavefrontId := i.wavefrontId, route := "scalar",
    decodedSpace := decodedSpace i decodedTag, isLoad := d.isLoad, atomicOp := d.atomicOp,
    mtype := d.mtype.value, waitCounter := waitCounterValue d.waitCounterType,
    wavefrontSize := 1, elementSizeBytes := d.elemSize,
    elementsPerLane := if d.atomicOp != .none then 1 else d.numDwords,
    activeLaneMask := 1, archExecLaneMask := 1,
    validLaneMask := if accessed then 1 else 0, requestLaneMask := if accessed then 1 else 0,
    elementLaneMasks := if accessed && d.atomicOp == .none && d.loadDwordMask != 0xffff &&
        masks.contains 0 then masks else #[],
    addresses := #[d.addr.toNat] }

end RjIsa.Mem
