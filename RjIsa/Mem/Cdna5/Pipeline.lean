-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Route
import RjIsa.Mem.Cdna5.Request
import RjIsa.Mem.Cdna5.Transpose

/-!
# The cdna5 memory pipelines and routing

What the gfx1250 compute unit does with a prepared request between the class body and the
completion (`route_prepared_memory_inst`, `report_routed_access`, the pipelines'
`initiate_access` and `complete_access`). The memory system (`RjIsa.Mem.MemSys`: the VM, its
translated accesses and faults, and the LDS bytes), the in-flight state (`RjIsa.Mem.VState`,
`Pending`), the global texel path, the LDS atomics, the scalar pipeline and the register
completion are cdna4's (`RjIsa.Mem.Pipeline`), unchanged: rocjitsu shares them between the
families. What differs on gfx1250, and is modeled here:

* routing (`routeVector`): the FLAT shared aperture is split into the local LDS (offset bit 31
  clear) and the distributed LDS (DDS, bit 31 set); a FLAT atomic to a misaligned local-LDS
  offset, and a native DS atomic to a misaligned address, latch `ds_memviol`;
* the routed-access observation (`observeVector`): no DS suppressed-lane report (cdna4 only), a
  dual DS access always reports its second addresses (`coincident_ds_ignores_data1` is false), a
  `ds_memviol` request reports no valid lane;
* the LDS pipeline (`initiateLocal`, `ldsAccess`): it takes the wave's size (a DS request may
  carry the default 64, U86); a latched `ds_memviol` raises a memory violation; a native DS
  access is checked per granule, not per tuple (`checks_entire_native_ds_address` is false): a
  load's granule is its element up to a dword, a store's a byte, and a lane that runs past the
  window keeps its whole granules; a dual access always performs its second access; a
  `BARRIER_ARRIVE` lane without a payload updates by 1 (`arrivalStore`);
* the global pipeline (`initiateGlobal`): a misaligned FLAT local-LDS atomic raises a memory
  violation, a DDS lane fails unreported ("CDNA5 FLAT DDS backing is not implemented"), and a
  64-bit atomic to swizzled private lanes completes without access as a MEMVIOL
  (`completePrivateMemviol`: no register write, TRAPSTS.MEM_VIOL latched, a memory trap pending);
* the completion (`complete`): the gfx1250 transposes (`RjIsa.Mem.Cdna5.Transpose`), an
  LDS-destination load writes its request lanes, not EXEC (`ldsDstLanes`), and a block load
  writes the DWORDs its M0 mask enables, each checked against the allocation on its own
  (`completeBlock`).

Of the other gfx1250-only request fields, the forced L1 bypass only selects the (unmodeled) L1
cache path and is reported in the routed observation; an async store from the LDS gets its
payload from the LDS at issue (`ldsSourceData`); a cluster multicast load in a cluster of one
workgroup is an ordinary LDS-destination load. A multicast load in a larger cluster (its LDS
writes go through the cluster multicast engine) is not modeled: `unmodeled` names it, and the
issue boundary reports such a request as a gap.
-/

namespace RjIsa.Mem.Cdna5.Pipe

open RjIsa.Mem RjIsa.Glue.Mem

variable {c : WaveConfig}

/-- A routed request in flight on its pipeline, with what gfx1250 adds: the DDS lanes, the latched
`ds_memviol`, a private-atomic MEMVIOL completion, and a block transfer's M0 DWORD mask. -/
structure Inflight where
  p : Pending
  dds : BitVec 64 := 0
  memviol : Bool := false
  privateMemviol : Bool := false
  block : Option (BitVec 32) := none
  deriving Inhabited

/-- What the model does not cover of a gfx1250 vector request in a cluster of `clusterSize`
workgroups (`none`: everything is modeled): a cluster multicast load whose cluster has more than
one workgroup (`complete_lds_dst_load`: one workgroup downgrades it to an ordinary load).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:588-635 @ e74d2436 -/
def unmodeled (clusterSize : Nat) (d : Cdna5.VectorReq) : Option String :=
  if d.clusterMulticast && clusterSize > 1 then some "cluster multicast" else none

/-- The payload of an async store from the LDS (`lds_src`): each EXEC lane's leading
`per_lane_lds_src_bytes` bytes of the LDS at its source address (`Lds::read`: zeros when the
range is outside the LDS), the rest of its `elem_size * num_elems` bytes zero; other lanes zero.
The class bodies read the LDS, which is outside the register-level read locations (the forms run
on an all-zero LDS): the issue boundary, which holds the LDS, rebuilds the payload from the
request's source addresses before routing. `wf` is the wave size, `exec` the wave's EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1967-2109 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds.h:165-174 @ e74d2436 -/
def ldsSourceData (wf : Nat) (exec : BitVec 64) (lds : Array (BitVec 8))
    (d : Cdna5.VectorReq) : Cdna5.VectorReq :=
  if !d.ldsSrc then d
  else
    let bpl := d.elemSize * d.numElems
    let data := (List.range wf).foldl (fun acc l =>
      let n := min bpl (d.perLaneLdsSrcBytes.toArray.getD l 0).toNat
      let a := (d.perLaneLdsAddr.toArray.getD l 0).toNat
      acc ++ (if exec.getLsbD l then ldsRead lds a n ++ zeros (bpl - n) else zeros bpl)) #[]
    { d with storeData := data }

/-- `flat_offset_is_dds`: gfx1250 partitions the shared aperture at offset bit 31.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1840-1843 @ e74d2436 -/
def offsetIsDds (offset : Nat) : Bool := (offset >>> 31) % 2 == 1

/-- `flat_shared_atomic_misaligned` on gfx1250: a FLAT atomic to a local-LDS offset that is not a
multiple of its element size.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1845-1855 @ e74d2436 -/
def flatSharedAtomicMisaligned (d : Mem.VectorReq) (offset : Nat) : Bool :=
  !offsetIsDds offset && d.atomicOp != .none && d.elemSize != 0 && offset % d.elemSize != 0

/-- `native_ds_atomic_misaligned` on gfx1250: a native DS atomic (no FLAT lanes) whose address, or
second address, of some request lane is not a multiple of its element size.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2789-2804 @ e74d2436 -/
def nativeDsAtomicMisaligned (d : Mem.VectorReq) (flatLocal lanes : BitVec 64) : Bool :=
  flatLocal == 0 && d.atomicOp != .none && d.elemSize != 0 &&
    (lanesOf lanes 64).any fun l =>
      (d.perLaneAddr.toArray.getD l 0).toNat % d.elemSize != 0 ||
        (d.ds2Active && (d.ds2PerLaneAddr.toArray.getD l 0).toNat % d.elemSize != 0)

/-- `has_second_ds_address` on gfx1250 (`coincident_ds_ignores_data1` false): every dual access
with a request lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:655-662 @ e74d2436 -/
def hasSecondDsAddress (d : Mem.VectorReq) (lanes : BitVec 64) : Bool := d.ds2Active && lanes != 0

/-- The routed vector request on gfx1250 (`route_prepared_memory_inst`): FLAT lanes in the shared
aperture split into local-LDS and DDS lanes, their addresses rebased onto the wave's LDS, the
local lanes outside the allocation marked out of bounds, a request with only shared lanes moved
to the local pipeline, the FLAT issue info, and `ds_memviol`. Returns the state, whether it was
normalized, the shared lanes before masking (local, DDS), the pre-routing addresses and
`ds_memviol`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1857-2021 @ e74d2436 -/
def routeVector (s : WaveState c) (vt : Option Variant) (pipe : Pipeline) (d : Mem.VectorReq)
    (issuePc : BitVec 64) :
    VState × Bool × BitVec 64 × BitVec 64 × Array Nat × Bool :=
  let wf := c.waveSize.lanes
  let flat := pipe == .global && vt.map (·.addressing) == some .flat
  let base := s.scratch.sharedApertureBase.toNat
  let limit := s.scratch.sharedApertureLimit.toNat
  let scratchLanes := if d.scratchSwizzle then d.scratchLaneMask else 0
  let off (l : Nat) : Nat := ((d.perLaneAddr.toArray.getD l 0).toNat + 2 ^ 64 - base) % 2 ^ 64
  let shared := if flat && base != 0 then
      mask ((lanesOf (d.laneMask &&& ~~~scratchLanes) wf).filter fun l =>
        inSharedAperture (d.perLaneAddr.toArray.getD l 0).toNat base limit)
    else 0
  let ddsAll := mask ((lanesOf shared wf).filter fun l => offsetIsDds (off l))
  let localAll := shared &&& ~~~ddsAll
  let request := d.laneMask
  let flatLocal := localAll &&& request
  let ldsBase := s.lds.base.toNat
  let ldsSize := s.lds.size.toNat
  let alloc : Option (Nat × Nat) :=
    if flatLocal != 0 then some (ldsBase, ldsBase + ldsSize) else none
  let pre := if shared != 0 then d.addrs.extract 0 wf else #[]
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
  let flatMemviol := (lanesOf shared wf).any fun l =>
    flatLocal.getLsbD l && flatSharedAtomicMisaligned d (off l)
  let normalized := flat && base != 0 && request != 0 && (request &&& ~~~shared) == 0
  let info := vt.map (·.info)
  let ldsCounter := info.bind fun i => (i.obligations.find? (·.cls == .lds)).map (·.counter)
  let d := { d with perLaneAddr := addrs }
  let d := if normalized then { d with waitCounterType := ldsCounter.getD .lgkmcnt } else d
  let routedInfo := if !flat then none else info.map fun i =>
    if flatIssuesBothCounterDomains s.exec then i
    else i.forFlatMemoryDomains ((request &&& ~~~shared) != 0) ((shared &&& request) != 0)
  let pipe' := if normalized then Pipeline.local else pipe
  let dsMemviol := flatMemviol ||
    (pipe' == .local && !normalized && nativeDsAtomicMisaligned d 0 request)
  ({ req := d, pipe := pipe', issuePc, flatLocal, flatLocalOob := oob, ldsAlloc := alloc,
     allocEnd := alloc.map (·.2), info := routedInfo },
   normalized, localAll, ddsAll, pre, dsMemviol)

/-- `report_routed_access` for a vector request on gfx1250: `shared` and `dds` are the FLAT
local-LDS and DDS lanes before masking, `pre` the pre-routing addresses, `ldsBytes` the CU's LDS
size. A `ds_memviol` request or a 64-bit private atomic reports no valid or requesting lane. The
cdna4 observation has no DDS lanes and no forced L1 bypass: `observedDds` reports the former.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2716-2740 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2776-2872 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:612-614 @ e74d2436 -/
def observeVector (s : WaveState c) (i : InstInfo) (decodedTag : String) (st : VState)
    (normalized : Bool) (shared : BitVec 64) (pre : Array Nat) (ldsBytes : Nat)
    (memviol : Bool) : Observation :=
  let d := st.req
  let wf := c.waveSize.lanes
  let wfMask : BitVec 64 := if wf ≥ 64 then BitVec.allOnes 64 else (1#64 <<< wf) - 1
  let rejected := memviol || rejectsPrivateAtomic d d.laneMask
  let request := if rejected then 0 else d.laneMask
  let routeLocal := st.pipe == .local
  let alloc := match st.ldsAlloc with
    | some a => some a
    | none => if routeLocal then some (s.lds.base.toNat, s.lds.base.toNat + s.lds.size.toNat)
      else none
  let alloc := alloc.map fun (b, e) => (b, min e ldsBytes)
  let flatLocal := shared &&& request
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
        (d.perLaneLdsAddr.toArray.map (·.toNat)).extract 0 wf else #[] }

/-- The DDS lanes a routed vector observation reports (`flat_dds_lane_mask`): the DDS lanes
before masking (`routeVector`) among its requesting lanes, none for a `ds_memviol` request or a
64-bit private atomic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2802-2811 @ e74d2436 -/
def observedDds (d : Mem.VectorReq) (dds : BitVec 64) (memviol : Bool) : BitVec 64 :=
  if memviol || rejectsPrivateAtomic d d.laneMask then 0 else dds &&& d.laneMask

/-- The operands of a `BARRIER_ARRIVE` as cdna4's `ldsAtomic` reads them (eight bytes a lane, the
update in the low dword): a lane's update is the low dword of its payload, or 1 where the payload
does not reach it (the asynchronous arrive has none).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1913-1921 @ e74d2436 -/
def arrivalStore (d : Mem.VectorReq) (store : Array (BitVec 8)) : Array (BitVec 8) :=
  let ss := atomicSourceStride d store
  (List.range d.wfSize).foldl (fun acc l =>
    acc ++ (if store.size ≥ l * ss + 4 then slice store (l * ss) 4 else leBytes 1 4) ++ zeros 4)
    #[]

/-- `execute_lds_access` on the gfx1250 LDS: lanes outside the window are rejected and return
zeros. A native DS lane is checked against its granule (a load's element up to a dword, a store's
byte; an atomic's whole tuple), a FLAT lane against its element; a lane that fits keeps its
whole granules up to the window end (a load's tail reads 0). Atomics go to `ldsAtomic`. Returns
the response and the LDS.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2073-2159 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/indexed_ds_bounds.h:44-49 @ e74d2436 -/
def ldsAccess (s : WaveState c) (st : VState) (lds : Array (BitVec 8)) (addrs : Array Nat)
    (lanes : BitVec 64) (store resp : Array (BitVec 8)) : Array (BitVec 8) × Array (BitVec 8) :=
  let d := st.req
  let (base, stop) := dsWindow s st lds.size
  let native := st.flatLocal == 0
  let bpl := d.numElems * d.elemSize
  let atomic := d.atomicOp != .none
  let granule := if native && !atomic then (if d.isLoad then min d.elemSize 4 else 1)
    else d.elemSize
  let minimum := if atomic then bpl else granule
  let contains (a n : Nat) := base ≤ a && a < stop && n ≤ stop - a
  let ordinary := !atomic && granule != 0
  let rejected0 := lanes &&& st.flatLocalOob
  let (rejected, resp, lds) := (lanesOf (lanes &&& ~~~rejected0) d.wfSize).foldl
    (fun (rej, resp, lds) l =>
      let a := addrs.getD l 0
      if !contains a minimum then (rej ||| (1#64 <<< l), resp, lds)
      else if !ordinary then (rej, resp, lds)
      else
        let off := l * bpl
        let bytes := if bpl > stop - a then wholeElementBytes a bpl granule stop else bpl
        if d.isLoad then
          let resp := if bytes < bpl then writeAt resp (off + bytes) (zeros (bpl - bytes)) else resp
          (rej, writeAt resp off (ldsRead lds (a % 2 ^ 32) bytes), lds)
        else (rej, resp, ldsWrite lds (a % 2 ^ 32) (slice store off bytes)))
    (rejected0, resp, lds)
  let live := lanes &&& ~~~rejected
  let store := if d.atomicOp == .barrierArrive then arrivalStore d store else store
  let (resp, lds) := if atomic then ldsAtomic d addrs store resp lds live else (resp, lds)
  let resp := if d.isLoad || atomic then
      (lanesOf rejected d.wfSize).foldl (fun r l => writeAt r (l * bpl) (zeros bpl)) resp
    else resp
  (resp, lds)

/-- `LocalMemPipeline::initiate_access` on gfx1250 (no GDS, ordered count or LDS stack): the
wave's size, atomic admission, the DDS rejection, the latched `ds_memviol`, plain loads size
their responses, the first addresses access the LDS, then a dual access's second addresses.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2806-2880 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2183-2191 @ e74d2436 -/
def initiateLocal (s : WaveState c) (f : Inflight) (st : VState) (m : MemSys) :
    Attempt VState :=
  let st := { st with req := { st.req with wfSize := c.waveSize.lanes } }
  let d := st.req
  if rejectsAtomic d true then
    (.malformed, some (.execError .unsupportedOperandValue
      "unsupported atomic operation for this width or memory domain"), st, m)
  else
    let request := d.laneMask
    if (f.dds &&& request) != 0 then
      (.faulted, some (.unreported "CDNA5 FLAT DDS backing is not implemented"), st, m)
    else if f.memviol then (.faulted, some (.memviol "misaligned LDS atomic"), st, m)
    else
      let plainLoad := d.isLoad && d.atomicOp == .none
      let n := d.wfSize * d.numElems * d.elemSize
      let st := if plainLoad then
          { st with response := zeros n,
                    ds2Response := if d.ds2Active then zeros n else st.ds2Response }
        else st
      let (resp, lds) := ldsAccess s st m.lds d.addrs request d.storeData st.response
      let st := { st with response := resp }
      let (st, lds) :=
        if hasSecondDsAddress d request then
          let (r2, lds) := ldsAccess s st lds (d.ds2PerLaneAddr.toArray.map (·.toNat)) d.laneMask
            d.ds2StoreData st.ds2Response
          ({ st with ds2Response := r2 }, lds)
        else (st, lds)
      (.complete, none, st, { m with lds })

/-- `GlobalMemPipeline::initiate_access` on gfx1250: atomic admission, the latched `ds_memviol`,
the DDS rejection, a 64-bit private atomic completing as a MEMVIOL without access
(`privateMemviol`), then the global lanes (`texelAccess`) and, once they completed, the FLAT
local-LDS lanes (`ldsAccess`). Returns the attempt and whether it was a private MEMVIOL.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2237-2295 @ e74d2436 -/
def initiateGlobal (s : WaveState c) (f : Inflight) (st : VState) (m : MemSys) :
    Attempt VState × Bool :=
  let d := st.req
  if rejectsAtomic d false then
    ((.malformed, some (.execError .unsupportedOperandValue
      "unsupported atomic operation for this width or memory domain"), st, m), false)
  else
    let request := d.laneMask
    if f.memviol then ((.faulted, some (.memviol "misaligned LDS atomic"), st, m), false)
    else if (f.dds &&& request) != 0 then
      ((.faulted, some (.unreported "CDNA5 FLAT DDS backing is not implemented"), st, m), false)
    else if rejectsPrivateAtomic d request then ((.complete, none, st, m), true)
    else
      let shared := st.flatLocal &&& request
      let (o, rj, st, m) := texelAccess s st m (request &&& ~~~shared)
      if o != .complete || shared == 0 then ((o, rj, st, m), false)
      else
        let (resp, lds) := ldsAccess s st m.lds d.addrs shared d.storeData st.response
        ((.complete, none, { st with response := resp }, { m with lds }), false)

/-- `initiate_access` of the request's pipeline. -/
def initiate (s : WaveState c) (f : Inflight) (m : MemSys) : Attempt Inflight :=
  match f.p with
  | .scalar st =>
    let (o, rj, st, m) := initiateScalar st m
    (o, rj, { f with p := .scalar st }, m)
  | .vector st =>
    if st.pipe == .local then
      let (o, rj, st, m) := initiateLocal s f st m
      (o, rj, { f with p := .vector st }, m)
    else
      let ((o, rj, st, m), pm) := initiateGlobal s f st m
      (o, rj, { f with p := .vector st, privateMemviol := pm }, m)

/-- A vector request's response after the gfx1250 transposes (`Cdna5.Transpose.response`), as an
untransposed request for cdna4's `completeVector` (`none`: a transpose not modeled). -/
def transposed (st : VState) : Option VState :=
  let d := st.req
  if d.transpose == 0 then some st
  else (Cdna5.Transpose.response d.transpose d.numElems d.wfSize st.response).map fun r =>
    { st with response := r, req := { d with transpose := 0 } }

/-- An LDS-destination load on gfx1250 writes the lanes that requested data (`lane_mask`; cdna4
and lower write EXEC): as a request for cdna4's `completeVector`, whose `writeLdsResult` writes
the request's `execMask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:681-693 @ e74d2436 -/
def ldsDstLanes (st : VState) : VState :=
  if st.req.ldsDst then { st with req := { st.req with execMask := st.req.laneMask } } else st

/-- A private 64-bit atomic's MEMVIOL completion: no access and no register write; TRAPSTS.MEM_VIOL
latches (`complete_flat_memory_violation`) and a memory trap is pending, unmaskable
(`request_unmaskable_memory_trap`) unless MODE bit 20 is set outside a trap handler
(trap-shader-only).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2676-2683 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.h:196-199 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1097-1106 @ e74d2436 -/
def completePrivateMemviol (s : WaveState c) : WaveState c :=
  let s := s.latchMemoryViolation
  let pend : MemoryTrapDelivery :=
    if s.modeRaw.getLsbD 20 && !s.trap.inTrapHandler then .trapShaderOnly else .unmaskable
  { s with trap := { s.trap with pendingMemoryTrap := pend } }

/-- `vector_complete` of a block load (`is_block_transfer`, M0 DWORD mask `mask`): a destination
DWORD is written when the mask enables it (`block_dword_enabled`: every DWORD past the 32-DWORD
block) and the wave owns its register, checked DWORD by DWORD (no whole-range check); the result
lanes get their response DWORD, the EXEC lanes without a result zero.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:720-765 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:854-883 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/block_memory.h:15-18 @ e74d2436 -/
def completeBlock (s : WaveState c) (st : VState) (mask : BitVec 32) : WaveState c :=
  let d := st.req
  let base := d.dstRegBase.getD 0
  let stride := d.numElems * d.elemSize
  let words := (List.range (destinationVgprCount d)).filter fun w =>
    (w ≥ 32 || mask.getLsbD w) && Operand.ownsVgpr c (base + w) 1
  let s := (lanesOf (d.execMask &&& ~~~d.laneMask) d.wfSize).foldl (fun s l =>
    words.foldl (fun s w => s.writeCell (.vgpr (base + w) l) 0) s) s
  (lanesOf d.laneMask d.wfSize).foldl (fun s l =>
    words.foldl (fun s w => s.writeCell (.vgpr (base + w) l)
      (BitVec.ofNat 32 (leValue (slice st.response (l * stride + w * 4) 4)))) s) s

/-- `complete_access` of the request's pipeline (`none`: a completion not modeled): cdna4's, with
the gfx1250 transposes and LDS-destination lanes; a private MEMVIOL is `completePrivateMemviol`,
a block load `completeBlock` (a block store writes no register).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2676-2688 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2958-2973 @ e74d2436 -/
def complete (s : WaveState c) (f : Inflight) (m : MemSys) : Option (WaveState c × MemSys) :=
  if f.privateMemviol then some (completePrivateMemviol s, m)
  else match f.p, f.block with
    | .scalar st, _ => (completeScalar s st).map fun s => (s, m)
    | .vector st, some mask =>
      if st.req.isLoad then some (completeBlock s st mask, m) else some (s, m)
    | .vector st, none =>
      (transposed st).bind fun st =>
        (completeVector s (ldsDstLanes st) m.lds).map fun (s, lds) => (s, { m with lds })

end RjIsa.Mem.Cdna5.Pipe
