-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Vm
import RjIsa.Mem.Lanes
import RjIsa.Mem.Transpose
import RjIsa.Mem.Meta
import RjIsa.Mem.Atomic
import RjIsa.Glue.MemVector
import RjIsa.Operand.Access
import RjIsa.Operand.Scalar

/-!
# Memory pipelines: initiating and completing a prepared request

What rocjitsu's memory pipelines do with a routed request (`docs/memory.md`, "Completion"):

* `initiateScalar`, `initiateGlobal`, `initiateLocal` are the pipelines' `initiate_access` on the
  translated (non-legacy) VM path: they run the request's backing accesses in rocjitsu's order
  and return the access outcome. An `unavailable` outcome leaves the in-flight request with its
  progress (`Progress`, `SState`): the next attempt resumes at the request, byte, atomic lane and
  loaded atomic value where the last one stopped, as `TranslatedMemoryProgress` does.
* `completeScalar` and `completeVector` are `complete_access`: the register writeback of a load
  (and of a returning atomic), and the LDS writes of an LDS-destination load.

`MemSys` is the memory the pipelines reach: the wave's address space (`Vm`) and the CU's LDS.
-/

namespace RjIsa.Mem

open RjIsa.Glue.Mem RjIsa.Operand

/-- The memory of one wave's issue: its address space, the CU's LDS bytes and the process id
(VMID) the observations report. -/
structure MemSys where
  vm : Vm
  lds : Array (BitVec 8)
  vmid : Nat := 0

instance : Inhabited MemSys := ⟨{ vm := default, lds := #[] }⟩

/-- Why an access failed beyond its VM outcome (`Wavefront::take_memory_rejection` and the
execution error): an execution error with its detail, an unreported failure cause, or a
memory violation. -/
inductive Reject where
  | execError (e : ExecError) (detail : String)
  | unreported (cause : String)
  | memviol (why : String)
  deriving DecidableEq, Repr

/-- One translated backing request (`TranslatedMemoryRequest`): `reordered` is the lane mask of a
reordered run (its bytes live in `Progress.reordered` at `offset`), 0 for a lane-ordered one. -/
structure TReq where
  address : Nat
  offset : Nat
  size : Nat
  reordered : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- `TranslatedMemoryProgress`: the request list, the next request and its completed bytes, the
reordered runs' bytes, and the atomic cursor (next lane, loaded value). -/
structure Progress where
  requests : Array TReq := #[]
  index : Nat := 0
  completed : Nat := 0
  reordered : Array (BitVec 8) := #[]
  atomicLane : Nat := 0
  atomicLoaded : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- A vector request in flight: the request, its routed pipeline, the fields routing sets
(`flat_local_lane_mask`, `flat_local_oob_lane_mask`, `flat_local_allocation_end`,
`lds_allocation`, `routed_issue_info`, `issue_pc`), the response bytes and the progress. -/
structure VState where
  req : VectorReq
  pipe : Pipeline
  flatLocal : BitVec 64 := 0
  flatLocalOob : BitVec 64 := 0
  allocEnd : Option Nat := none
  ldsAlloc : Option (Nat × Nat) := none
  info : Option IssueInfo := none
  issuePc : BitVec 64 := 0
  response : Array (BitVec 8) := #[]
  ds2Response : Array (BitVec 8) := #[]
  progress : Progress := {}
  deriving Repr, Inhabited

/-- A scalar request in flight: the response bytes (16 dwords) and the progress. -/
structure SState where
  req : ScalarReq
  response : Array (BitVec 8) := Array.replicate 64 0
  index : Nat := 0
  completed : Nat := 0
  atomicLoaded : Option Nat := none
  deriving Repr, Inhabited

/-- A request in flight on its pipeline. -/
inductive Pending where
  | scalar (s : SState)
  | vector (v : VState)
  deriving Repr, Inhabited

/-- The pipeline outcome of one attempt. -/
abbrev Attempt (σ : Type) := VmOutcome × Option Reject × σ × MemSys

def zeros (n : Nat) : Array (BitVec 8) := Array.replicate n 0

/-- The bytes `[o, o + n)` of a buffer (0 past its end). -/
def slice (b : Array (BitVec 8)) (o n : Nat) : Array (BitVec 8) :=
  (Array.range n).map fun i => b.getD (o + i) 0

def lanesOf (m : BitVec 64) (wf : Nat) : List Nat := Lanes.lanesOf m.toNat wf

def popcount (m : BitVec 64) : Nat := (lanesOf m 64).length

/-- The lane addresses as numbers. -/
def VectorReq.addrs (d : VectorReq) : Array Nat := d.perLaneAddr.toArray.map (·.toNat)

/-! ## Atomics -/

/-- The request's atomic flags (`Atomic.Cfg`). -/
def VectorReq.atomicCfg (d : VectorReq) : Atomic.Cfg :=
  { packedDenormMode := BitVec.ofNat 32 d.packedDenormMode
    denormMode := BitVec.ofNat 32 d.atomicDenormMode
    ldsDenormMode := BitVec.ofNat 32 d.atomicLdsDenormMode
    legacyMinmax := d.atomicLegacyMinmax, minmaxSnanWins := d.atomicMinmaxSnanWins
    sourceNanFirst := d.atomicSourceNanFirst }

/-- `rejects_atomic_operation`: an atomic outside the vector evaluators at its width (`local`:
the LDS pipeline, which also admits APPEND/CONSUME and BARRIER_ARRIVE).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2161-2181 @ e74d2436 -/
def rejectsAtomic (d : VectorReq) (isLocal : Bool) : Bool :=
  d.atomicOp != .none &&
    match Atomic.Width.ofBytes? d.elemSize with
    | some w => Atomic.rejects (if isLocal then .lds else .global) d.atomicOp w
    | none => true

/-- `atomic_source_stride`: the bytes of one lane's atomic operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1334-1343 @ e74d2436 -/
def atomicSourceStride (d : VectorReq) (store : Array (BitVec 8)) : Nat :=
  let fallback := if Atomic.usesTwoSources d.atomicOp then d.elemSize * 2 else d.elemSize
  if d.wfSize == 0 || store.isEmpty then fallback
  else
    let per := store.size / d.wfSize
    if per == 0 then fallback else per

/-- The value an atomic stores for `old` with operands `src` and `cmp` on a path (`none`: the
evaluator fails, which admission excludes). -/
def atomicNew (r : Atomic.Route) (cfg : Atomic.Cfg) (op : AtomicOp) (width old src cmp : Nat) :
    Option Nat :=
  match Atomic.Width.ofBytes? width with
  | none => none
  | some w =>
    match Atomic.apply r cfg op w (BitVec.ofNat _ old) (BitVec.ofNat _ src) (BitVec.ofNat _ cmp) with
    | .ok v => some v.toNat
    | .error _ => none

/-! ## Scalar pipeline -/

/-- One resumable transfer into or out of the scalar response/store bytes. -/
def SState.transfer (st : SState) (m : MemSys) (k : AccessKind) (addr total off : Nat)
    (src : Array (BitVec 8)) : VmOutcome × SState × MemSys :=
  let buf := if k == .write then src else st.response
  let (o, done, buf, vm) := m.vm.transfer k addr total off st.completed buf
  let st := if k == .write then { st with completed := done } else
    { st with completed := done, response := buf }
  (o, st, { m with vm })

/-- `SState.transfer` with the address space (and, for a read, the response) taken out of `m`
and `st` before the transfer: the reference reads them while `m` and `st` stay live, so the
transfer's first update copies the whole access log (`Vm.push`) and the response. The
placeholders are never read and the results go back in their place. -/
def SState.transferF (st : SState) (m : MemSys) (k : AccessKind) (addr total off : Nat)
    (src : Array (BitVec 8)) : VmOutcome × SState × MemSys :=
  let vm := m.vm
  let m := { m with vm := default }
  if k == .write then
    let (o, done, _, vm) := vm.transfer k addr total off st.completed src
    (o, { st with completed := done }, { m with vm })
  else
    let buf := st.response
    let st := { st with response := #[] }
    let (o, done, buf, vm) := vm.transfer k addr total off st.completed buf
    (o, { st with completed := done, response := buf }, { m with vm })

@[csimp] theorem SState.transfer_csimp : @SState.transfer = @SState.transferF := by
  funext st m k addr total off src
  cases k <;> rfl

/-- The scalar store bytes. -/
def ScalarReq.storeBytes (d : ScalarReq) : Array (BitVec 8) :=
  d.storeData.toArray.flatMap fun w => leBytes w.toNat 4

/-- `execute_translated_scalar_atomic_rmw`: load (kept across retries), then compare-exchange the
evaluated value; a failed CMPSWAP returns the loaded value without a write.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:888-937 @ e74d2436 -/
def scalarAtomic (st : SState) (m : MemSys) : Attempt SState :=
  let d := st.req
  let w := d.elemSize
  let operand (i : Nat) := leValue (slice d.storeBytes (i * w) w)
  let loaded := match st.atomicLoaded with
    | some v => (VmOutcome.complete, v, m.vm)
    | none => m.vm.atomicLoadAt d.addr.toNat w
  match loaded with
  | (o, _, vm) =>
    if o != .complete then (o, none, st, { m with vm })
    else
      let old := loaded.2.1 % 2 ^ (8 * w)
      let st := { st with atomicLoaded := some old }
      let m := { m with vm }
      let respond (st : SState) := { st with
        response := writeAt st.response 0 (leBytes old w), atomicLoaded := none }
      if d.atomicOp == .cmpswap && old != operand 1 then (.complete, none, respond st, m)
      else
        match atomicNew .scalar {} d.atomicOp w old (operand 0) (operand 1) with
        | none => (.malformed, none, st, m)
        | some new =>
          let (o, _, ex, vm) := m.vm.compareExchangeAt d.addr.toNat w old new
          let m := { m with vm }
          if o != .complete then (o, none, st, m)
          else if ex then (.complete, none, respond st, m)
          else (.malformed, none, st, m)

/-- `ScalarMemPipeline::initiate_access` on the translated path.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:488-501 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:953-1155 @ e74d2436 -/
def initiateScalar (st : SState) (m : MemSys) : Attempt SState :=
  let d := st.req
  if d.atomicOp != .none && !Atomic.intSupported 32 d.atomicOp then
    (.malformed, some (.execError .unsupportedOperandValue "unsupported integer atomic operation"),
      st, m)
  else if d.atomicOp != .none && ((d.elemSize != 4 && d.elemSize != 8) ||
      d.numDwords * 4 != d.elemSize) then (.malformed, none, st, m)
  else if d.loadDwordMask == 0 then (.complete, none, st, m)
  else if d.atomicOp != .none then scalarAtomic st m
  else
    let a := d.addr.toNat
    let k : AccessKind := if d.isLoad then .read else .write
    let src := d.storeBytes
    if d.isLoad && d.elemSize < 4 then
      let (o, st, m) := st.transfer m .read a d.elemSize 0 src
      if o != .complete then (o, none, st, m)
      else
        let v := leValue (slice st.response 0 d.elemSize)
        let v := if d.signExtend then
            (if d.elemSize == 1 then (BitVec.ofNat 8 v).signExtend 32
             else (BitVec.ofNat 16 v).signExtend 32).toNat
          else v
        (.complete, none, { st with response := writeAt st.response 0 (leBytes v 4) }, m)
    else if (d.isLoad && d.elemSize ≥ 4 && d.loadDwordMask != 0xffff) ||
        (!d.isLoad && d.loadDwordMask != 0xffff) then
      -- One dword at a time from `index`.
      let rec go (fuel : Nat) (st : SState) (m : MemSys) : Attempt SState :=
        match fuel with
        | 0 => (.complete, none, st, m)
        | fuel + 1 =>
          if d.numDwords ≤ st.index then (.complete, none, st, m)
          else if d.loadDwordMask.getLsbD st.index then
            let (o, st, m) := st.transfer m k (a + 4 * st.index) 4 (4 * st.index) src
            if o != .complete then (o, none, st, m)
            else go fuel { st with index := st.index + 1, completed := 0 } m
          else go fuel { st with index := st.index + 1, completed := 0 } m
      go (d.numDwords + 1) st m
    else
      let (o, st, m) := st.transfer m k a (4 * d.numDwords) 0 src
      (o, none, st, m)

/-- `ScalarMemPipeline::complete_access`: a load writes its dwords to the destination SGPRs the
wave owns; a discarded destination writes nothing (`none`: another scalar destination, not
modeled).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1259-1299 @ e74d2436 -/
def completeScalar {c : WaveConfig} (s : WaveState c) (st : SState) : Option (WaveState c) :=
  let d := st.req
  if !d.isLoad then some s
  else match d.dstRegister.storage with
    | .discard => some s
    | .sgpr =>
      let r := d.dstRegister
      if ownsSgpr c r.index r.width then
        some ((List.range (min d.numDwords r.width)).foldl (fun s i =>
          s.writeCell (.sgpr (r.index + i)) (BitVec.ofNat 32 (leValue (slice st.response (4 * i) 4))))
          s)
      else some s
    | _ => none

/-! ## Global pipeline -/

/-- `rejects_private_atomic`: a 64-bit atomic to swizzled private lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:621-624 @ e74d2436 -/
def rejectsPrivateAtomic (d : VectorReq) (lanes : BitVec 64) : Bool :=
  d.requiresScratchBacking && d.scratchSwizzle && d.atomicOp != .none && d.elemSize == 8 &&
    (d.scratchLaneMask &&& lanes) != 0

/-- Append one request. -/
def Progress.add (p : Progress) (r : TReq) : Progress := { p with requests := p.requests.push r }

/-- `append_translated_requests` (default transactions, no page split).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1345-1470 @ e74d2436 -/
def appendRequests (d : VectorReq) (lanes : BitVec 64) (swizzled : Bool) (p : Progress) :
    Progress :=
  let stride := d.numElems * d.elemSize
  let addrs := d.addrs
  let wf := d.wfSize
  let appendRun (p : Progress) (r : Lanes.Run) : Progress :=
    if r.laneOrdered then p.add ⟨r.address, r.firstLane * stride, r.size, 0⟩
    else
      let off := p.reordered.size
      let bytes := if d.isLoad then zeros r.size else Lanes.gather r addrs d.storeData stride wf
      { p.add ⟨r.address, off, r.size, r.laneMask⟩ with reordered := p.reordered ++ bytes }
  let elems := d.elementLaneMasks
  if swizzled && d.scratchAddrStride != 0 then
    (Lanes.swizzledSpans addrs lanes.toNat (elems.map (·.toNat)) d.numElems d.elemSize 4
      d.scratchAddrStride d.scratchAddrBaseOffset wf).foldl (fun p (a, o, n) => p.add ⟨a, o, n, 0⟩) p
  else if !elems.isEmpty && !elems.all (· == lanes) then
    let full := elems.foldl (· &&& ·) lanes
    let p := (Lanes.coalescedRuns addrs full.toNat wf stride).foldl appendRun p
    (List.range d.numElems).foldl (fun p e =>
      (lanesOf (elems.getD e 0 &&& lanes &&& ~~~full) wf).foldl (fun p l =>
        p.add ⟨addrs.getD l 0 + e * d.elemSize, l * stride + e * d.elemSize, d.elemSize, 0⟩) p) p
  else (Lanes.coalescedRuns addrs lanes.toNat wf stride).foldl appendRun p

/-- `execute_translated_transfer`: the requests from `index`, each resumable at its completed
bytes; a reordered load run is scattered to its lanes once complete.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1512-1588 @ e74d2436 -/
def transferRequests (fuel : Nat) (st : VState) (m : MemSys) : VmOutcome × VState × MemSys :=
  match fuel with
  | 0 => (.complete, st, m)
  | fuel + 1 =>
    let p := st.progress
    let d := st.req
    match p.requests[p.index]? with
    | none => (.complete, st, m)
    | some r =>
      let reord := r.reordered != 0
      let buf := if reord then p.reordered else if d.isLoad then st.response else d.storeData
      let k : AccessKind := if d.isLoad then .read else .write
      let (o, done, buf, vm) := m.vm.transfer k r.address r.size r.offset p.completed buf
      let m := { m with vm }
      let p := { p with completed := done }
      let p := if reord then { p with reordered := buf } else p
      let st := if !reord && d.isLoad then { st with response := buf } else st
      if o != .complete then (o, { st with progress := p }, m)
      else
        let st := if reord && d.isLoad then
            let stride := d.numElems * d.elemSize
            let run : Lanes.Run := ⟨r.address, r.reordered, 0, r.size, false⟩
            let out := Lanes.scatter run d.addrs (slice p.reordered r.offset r.size) st.response
              stride d.wfSize
            { st with response := out }
          else st
        transferRequests fuel
          { st with progress := { p with index := p.index + 1, completed := 0 } } m

/-- The transfer of one request of `transferRequests`, with the address space, the progress and
the buffer the transfer fills (the reordered bytes, the response, or the store data, which a
write only reads) taken out of `m` and `st` first, so that the transfer updates them in place. -/
@[inline] def transferOne (r : TReq) (st : VState) (m : MemSys) : VmOutcome × VState × MemSys :=
  let k : AccessKind := if st.req.isLoad then .read else .write
  let vm := m.vm
  let m := { m with vm := default }
  if r.reordered != 0 then
    let p := st.progress
    let st := { st with progress := {} }
    let buf := p.reordered
    let p := { p with reordered := #[] }
    let (o, done, buf, vm) := vm.transfer k r.address r.size r.offset p.completed buf
    (o, { st with progress := { p with completed := done, reordered := buf } }, { m with vm })
  else if st.req.isLoad then
    let buf := st.response
    let st := { st with response := #[] }
    let (o, done, buf, vm) := vm.transfer k r.address r.size r.offset st.progress.completed buf
    (o, { st with response := buf, progress := { st.progress with completed := done } },
      { m with vm })
  else
    let (o, done, _, vm) :=
      vm.transfer k r.address r.size r.offset st.progress.completed st.req.storeData
    (o, { st with progress := { st.progress with completed := done } }, { m with vm })

/-- `transferRequests` with each transfer owning what it updates (`transferOne`). The reference
reads `m.vm` while `m` stays live, so every access the transfer logs copied the whole access log
of the address space: quadratic in the accesses of a run. -/
def transferRequestsF (fuel : Nat) (st : VState) (m : MemSys) : VmOutcome × VState × MemSys :=
  match fuel with
  | 0 => (.complete, st, m)
  | fuel + 1 =>
    match st.progress.requests[st.progress.index]? with
    | none => (.complete, st, m)
    | some r =>
      let (o, st, m) := transferOne r st m
      if o != .complete then (o, st, m)
      else
        let d := st.req
        let st := if r.reordered != 0 && d.isLoad then
            let stride := d.numElems * d.elemSize
            let run : Lanes.Run := ⟨r.address, r.reordered, 0, r.size, false⟩
            let resp := st.response
            let st := { st with response := #[] }
            { st with response :=
                (Lanes.scatter run d.addrs (slice st.progress.reordered r.offset r.size) resp stride
                  d.wfSize) }
          else st
        transferRequestsF fuel
          { st with progress := { st.progress with index := st.progress.index + 1, completed := 0 } } m

theorem transferRequestsF_eq (fuel : Nat) :
    ∀ st m, transferRequestsF fuel st m = transferRequests fuel st m := by
  induction fuel with
  | zero => intro st m; rfl
  | succ fuel ih =>
    intro st m
    unfold transferRequests transferRequestsF
    simp only [ih]
    rcases hreq : st.progress.requests[st.progress.index]? with _ | r
    · rfl
    · simp only [transferOne]
      by_cases h1 : (r.reordered != 0) = true <;> by_cases h2 : st.req.isLoad = true <;>
        simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, and_true, true_and] <;> rfl

@[csimp] theorem transferRequests_csimp : @transferRequests = @transferRequestsF := by
  funext fuel st m
  exact (transferRequestsF_eq fuel st m).symm

/-- `execute_translated_atomic_rmw`: lane by lane from the atomic cursor, load (kept across
retries) and compare-exchange; a failed integer CMPSWAP returns the loaded value without a
write.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1590-1679 @ e74d2436 -/
def globalAtomic (st : VState) (m : MemSys) (lanes : BitVec 64) : VmOutcome × VState × MemSys :=
  let d := st.req
  if d.atomicOp == .append || d.atomicOp == .consume || d.atomicOp == .barrierArrive then
    (.malformed, st, m)
  else
    let w := d.elemSize
    let st := { st with response :=
      if st.response.size < d.wfSize * w then st.response ++ zeros (d.wfSize * w - st.response.size)
      else st.response.extract 0 (d.wfSize * w) }
    let ss := atomicSourceStride d d.storeData
    let two := Atomic.usesTwoSources d.atomicOp
    let cfg := d.atomicCfg
    let rec go (fuel : Nat) (st : VState) (m : MemSys) : VmOutcome × VState × MemSys :=
      match fuel with
      | 0 => (.complete, st, m)
      | fuel + 1 =>
        let p := st.progress
        let lane := p.atomicLane
        if d.wfSize ≤ lane then (.complete, st, m)
        else if !lanes.getLsbD lane then
          go fuel { st with progress := { p with atomicLane := lane + 1 } } m
        else
          let a := d.addrs.getD lane 0
          let loaded := match p.atomicLoaded with
            | some v => (VmOutcome.complete, v, m.vm)
            | none => m.vm.atomicLoadAt a w
          let m := { m with vm := loaded.2.2 }
          if loaded.1 != .complete then (loaded.1, st, m)
          else
            let old := loaded.2.1 % 2 ^ (8 * w)
            let p := { p with atomicLoaded := some old }
            let src := leValue (slice d.storeData (lane * ss) w)
            let cmp := if two then leValue (slice d.storeData (lane * ss + w) w) else 0
            let respond (st : VState) (p : Progress) : VState :=
              { st with response := writeAt st.response (lane * w) (leBytes old w),
                        progress := { p with atomicLoaded := none, atomicLane := lane + 1 } }
            if w != 4 && w != 8 then (.malformed, { st with progress := p }, m)
            else if d.atomicOp == .cmpswap && old != cmp then go fuel (respond st p) m
            else
              match atomicNew .global cfg d.atomicOp w old src cmp with
              | none => (.malformed, { st with progress := p }, m)
              | some new =>
                let (o, _, ex, vm) := m.vm.compareExchangeAt a w old new
                let m := { m with vm }
                if o != .complete then (o, { st with progress := p }, m)
                else if ex then go fuel (respond st p) m
                else (.malformed, { st with progress := p }, m)
    go (d.wfSize + 1) st m

/-! ## LDS -/

/-- `Lds::read`: `n` bytes, zeros when the range is outside the LDS. -/
def ldsRead (lds : Array (BitVec 8)) (a n : Nat) : Array (BitVec 8) :=
  if a + n ≤ lds.size then slice lds a n else zeros n

/-- `Lds::write`: ignored when the range is outside the LDS. -/
def ldsWrite (lds : Array (BitVec 8)) (a : Nat) (bs : Array (BitVec 8)) : Array (BitVec 8) :=
  if a + bs.size ≤ lds.size then writeAt lds a bs else lds

/-- `ds_address_window`: the wave's LDS window (`[base, end)` clipped to the LDS), ending at the
FLAT allocation end when routing set one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1956-1978 @ e74d2436 -/
def dsWindow {c : WaveConfig} (s : WaveState c) (st : VState) (ldsSize : Nat) : Nat × Nat :=
  let base := s.lds.base.toNat
  let stop := st.allocEnd.getD (base + s.lds.size.toNat)
  (base, min stop ldsSize)

/-- `execute_lds_atomic_rmw` on the lanes of `lanes`: APPEND/CONSUME update the first lane's
counter by the active lane count and return its old value to every lane; otherwise each lane
reads, evaluates on the LDS path and writes in lane order, returning the old value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1816-1955 @ e74d2436 -/
def ldsAtomic (d : VectorReq) (addrs : Array Nat) (store resp lds : Array (BitVec 8))
    (lanes : BitVec 64) : Array (BitVec 8) × Array (BitVec 8) :=
  let w := d.elemSize
  let resp := if resp.size < d.wfSize * w then resp ++ zeros (d.wfSize * w - resp.size)
    else resp.extract 0 (d.wfSize * w)
  let ls := lanesOf lanes d.wfSize
  let readW (lds : Array (BitVec 8)) (a n : Nat) : Nat :=
    if a + n ≤ lds.size then leValue (slice lds a n) else 0
  if d.atomicOp == .append || d.atomicOp == .consume then
    match ls with
    | [] => (resp, lds)
    | l0 :: _ =>
      let a := addrs.getD l0 0 % 2 ^ 32
      let old := readW lds a 4
      let resp := ls.foldl (fun r l => writeAt r (l * 4) (leBytes old 4)) resp
      let n := ls.length
      let new := if d.atomicOp == .append then (old + n) % 2 ^ 32 else (old + 2 ^ 32 - n % 2 ^ 32) % 2 ^ 32
      (resp, ldsWrite lds a (leBytes new 4))
  else
    let ss := atomicSourceStride d store
    let two := Atomic.usesTwoSources d.atomicOp
    ls.foldl (fun (resp, lds) l =>
      let a := addrs.getD l 0 % 2 ^ 32
      if w != 4 && w != 8 then (resp, lds)
      else
        let old := readW lds a w
        let src := leValue (slice store (l * ss) w)
        let cmp := if two then leValue (slice store (l * ss + w) w) else 0
        let new := (atomicNew .lds d.atomicCfg d.atomicOp w old src cmp).getD old
        (writeAt resp (l * w) (leBytes old w), ldsWrite lds a (leBytes new w))) (resp, lds)

/-- `whole_element_bytes_in_range`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_allocation.h:16-23 @ e74d2436 -/
def wholeElementBytes (a bytes elem stop : Nat) : Nat :=
  if elem == 0 then 0 else min bytes (stop - a) / elem * elem

/-- `execute_lds_access` on the cdna4 LDS: lanes outside the window (a FLAT lane out of its
allocation, or one whose access does not fit: the whole tuple for native DS and atomics, an
element for FLAT) are rejected and return zeros; other lanes read or write their bytes in lane
order (a FLAT lane is clipped to whole elements at the window end, its tail reads 0); atomics go
to `ldsAtomic`. Returns the response and the LDS.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2073-2159 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/indexed_ds_bounds.h:44-49 @ e74d2436 -/
def ldsAccess {c : WaveConfig} (s : WaveState c) (st : VState) (lds : Array (BitVec 8))
    (addrs : Array Nat) (lanes : BitVec 64) (store resp : Array (BitVec 8)) :
    Array (BitVec 8) × Array (BitVec 8) :=
  let d := st.req
  let (base, stop) := dsWindow s st lds.size
  let native := st.flatLocal == 0
  let bpl := d.numElems * d.elemSize
  let granule := d.elemSize
  let atomic := d.atomicOp != .none
  let minimum := if native || atomic then bpl else granule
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
  let (resp, lds) := if atomic then ldsAtomic d addrs store resp lds live else (resp, lds)
  let resp := if d.isLoad || atomic then
      (lanesOf rejected d.wfSize).foldl (fun r l => writeAt r (l * bpl) (zeros bpl)) resp
    else resp
  (resp, lds)

/-- `GlobalMemPipeline::initiate_texel_access` on the translated path: a private lane without a
scratch base fails unreported; atomics go lane by lane (`globalAtomic`); loads and stores build
the request list once (swizzled lanes first) and transfer it (`transferRequests`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2399-2405 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2448-2456 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2585-2604 @ e74d2436 -/
def texelAccess {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    (lanes : BitVec 64) : Attempt VState :=
  let d := st.req
  if d.requiresScratchBacking && (d.scratchLaneMask &&& lanes) != 0 && s.flatScratch == 0 then
    (.faulted, some (.unreported "private access without scratch backing"), st, m)
  else
    let swz := if d.scratchSwizzle then d.scratchLaneMask &&& lanes else 0
    let plain := lanes &&& ~~~swz
    if d.atomicOp != .none then
      let (o, st, m) := globalAtomic st m lanes
      (o, none, st, m)
    else
      let st := if d.isLoad && st.response.isEmpty then
          { st with response := zeros (d.wfSize * d.numElems * d.elemSize) } else st
      let p := st.progress
      let p := if p.requests.isEmpty && p.index == 0 then
          let p := if swz != 0 then appendRequests d swz true p else p
          if plain != 0 then appendRequests d plain false p else p
        else p
      let (o, st, m) := transferRequests (p.requests.size + 1) { st with progress := p } m
      (o, none, st, m)

/-- `GlobalMemPipeline::initiate_access`: admission (atomic width, 64-bit private atomics), then
the global lanes (`texelAccess`), then, once they completed, the FLAT lanes in the shared
aperture through the LDS (`ldsAccess`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2237-2295 @ e74d2436 -/
def initiateGlobal {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys) :
    Attempt VState :=
  let d := st.req
  if rejectsAtomic d false then
    (.malformed, some (.execError .unsupportedOperandValue
      "unsupported atomic operation for this width or memory domain"), st, m)
  else
    let request := d.laneMask
    if rejectsPrivateAtomic d request then
      (.malformed, some (.execError .unsupportedOperandValue
        "64-bit FLAT atomic addressing private memory"), st, m)
    else
      let shared := st.flatLocal &&& request
      let (o, rj, st, m) := texelAccess s st m (request &&& ~~~shared)
      if o != .complete || shared == 0 then (o, rj, st, m)
      else
        let (resp, lds) := ldsAccess s st m.lds d.addrs shared d.storeData st.response
        (.complete, none, { st with response := resp }, { m with lds })

/-- `initiateGlobal` with the LDS and the response taken out of `m` and `st` for the shared-aperture
lanes' LDS access: the reference passes `m.lds` and `st.response` while `m` and `st` stay live, so
the access's first write copies the whole LDS. -/
def initiateGlobalF {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys) :
    Attempt VState :=
  let d := st.req
  if rejectsAtomic d false then
    (.malformed, some (.execError .unsupportedOperandValue
      "unsupported atomic operation for this width or memory domain"), st, m)
  else
    let request := d.laneMask
    if rejectsPrivateAtomic d request then
      (.malformed, some (.execError .unsupportedOperandValue
        "64-bit FLAT atomic addressing private memory"), st, m)
    else
      let shared := st.flatLocal &&& request
      let (o, rj, st, m) := texelAccess s st m (request &&& ~~~shared)
      if o != .complete || shared == 0 then (o, rj, st, m)
      else
        let lds := m.lds
        let m := { m with lds := #[] }
        let resp := st.response
        let st := { st with response := #[] }
        let (resp, lds) := ldsAccess s st lds d.addrs shared d.storeData resp
        (.complete, none, { st with response := resp }, { m with lds })

@[csimp] theorem initiateGlobal_csimp : @initiateGlobal = @initiateGlobalF := by
  funext c s st m
  rfl

/-- `has_second_ds_address` on cdna4: a dual DS access whose first request lane's two addresses
differ (coincident addresses are one access).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:655-664 @ e74d2436 -/
def hasSecondDsAddress (d : VectorReq) (lanes : BitVec 64) : Bool :=
  d.ds2Active && lanes != 0 &&
    let l := Lanes.ctz lanes.toNat
    d.perLaneAddr.toArray.getD l 0 != d.ds2PerLaneAddr.toArray.getD l 0

/-- `LocalMemPipeline::initiate_access` on cdna4 (no GDS, ordered count or LDS stack): plain
loads size their responses, the first addresses access the LDS, then a dual access's second
addresses (or, coincident, a copy of the first response).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2806-2880 @ e74d2436 -/
def initiateLocal {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys) :
    Attempt VState :=
  let d := st.req
  if rejectsAtomic d true then
    (.malformed, some (.execError .unsupportedOperandValue
      "unsupported atomic operation for this width or memory domain"), st, m)
  else
    let request := d.laneMask
    let plainLoad := d.isLoad && d.atomicOp == .none
    let n := d.wfSize * d.numElems * d.elemSize
    let st := if plainLoad then
        { st with response := zeros n, ds2Response := if d.ds2Active then zeros n else st.ds2Response }
      else st
    let (resp, lds) := ldsAccess s st m.lds d.addrs request d.storeData st.response
    let st := { st with response := resp }
    let (st, lds) :=
      if d.ds2Active && request != 0 then
        if hasSecondDsAddress d request then
          let (r2, lds) := ldsAccess s st lds (d.ds2PerLaneAddr.toArray.map (·.toNat)) d.laneMask
            d.ds2StoreData st.ds2Response
          ({ st with ds2Response := r2 }, lds)
        else if d.isLoad then ({ st with ds2Response := st.response }, lds)
        else (st, lds)
      else (st, lds)
    (.complete, none, st, { m with lds })

/-- `initiateLocal` with the LDS and the response buffers taken out of `m` and `st` for the LDS
accesses (`ldsAccess` does not read `st.response` or `st.ds2Response`): the reference passes
`m.lds` while `m` stays live, so every DS store copied the whole LDS. -/
def initiateLocalF {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys) :
    Attempt VState :=
  let d := st.req
  if rejectsAtomic d true then
    (.malformed, some (.execError .unsupportedOperandValue
      "unsupported atomic operation for this width or memory domain"), st, m)
  else
    let request := d.laneMask
    let plainLoad := d.isLoad && d.atomicOp == .none
    let n := d.wfSize * d.numElems * d.elemSize
    let st := if plainLoad then
        { st with response := zeros n, ds2Response := if d.ds2Active then zeros n else st.ds2Response }
      else st
    let lds := m.lds
    let m := { m with lds := #[] }
    let resp := st.response
    let st := { st with response := #[] }
    let (resp, lds) := ldsAccess s st lds d.addrs request d.storeData resp
    let st := { st with response := resp }
    let (st, lds) :=
      if d.ds2Active && request != 0 then
        if hasSecondDsAddress d request then
          let r2 := st.ds2Response
          let st := { st with ds2Response := #[] }
          let (r2, lds) := ldsAccess s st lds (d.ds2PerLaneAddr.toArray.map (·.toNat)) d.laneMask
            d.ds2StoreData r2
          ({ st with ds2Response := r2 }, lds)
        else if d.isLoad then ({ st with ds2Response := st.response }, lds)
        else (st, lds)
      else (st, lds)
    (.complete, none, st, { m with lds })

@[csimp] theorem initiateLocal_csimp : @initiateLocal = @initiateLocalF := by
  funext c s st m
  rfl

/-! ## Completion -/

/-- `vector_complete` for a VGPR destination (no texture, BVH or block state): nothing for a
store or an unowned destination; on a load or returning atomic the lanes of the request's EXEC
outside `result` are zeroed and each result lane gets its dwords (sign extension of a sub-dword
element; a D16 half placed without the other half, cdna4 having SRAM ECC).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:652-659 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:713-883 @ e74d2436 -/
def writeVgprResult {c : WaveConfig} (s : WaveState c) (d : VectorReq)
    (resp : Array (BitVec 8)) (result : BitVec 64) : WaveState c :=
  let atomic := d.atomicOp != .none
  let stride := if atomic then d.elemSize else d.numElems * d.elemSize
  let count := destinationVgprCount d
  let base := d.dstRegBase.getD 0
  if !ownsVgpr c base count then s
  else
    let oob := d.execMask &&& ~~~result
    let s := (lanesOf oob d.wfSize).foldl (fun s l =>
      (List.range count).foldl (fun s i => s.writeCell (.vgpr (base + i) l) 0) s) s
    (lanesOf result d.wfSize).foldl (fun s l =>
      (List.range count).foldl (fun s i =>
        let off := l * stride + i * 4
        let size := if atomic then min (d.elemSize - i * 4) 4 else min d.elemSize 4
        let v := leValue (slice resp off size)
        let v := if d.signExtend && i == 0 && d.elemSize < 4 then
            (if d.elemSize == 1 then (BitVec.ofNat 8 v).signExtend 32
             else if d.elemSize == 2 then (BitVec.ofNat 16 v).signExtend 32
             else BitVec.ofNat 32 v).toNat
          else v
        let v := if size ≤ 2 && (d.d16Hi || d.d16Lo) then
            (if d.d16Hi then (v <<< 16) % 2 ^ 32 else v % 2 ^ 16) else v
        s.writeCell (.vgpr (base + i) l) (BitVec.ofNat 32 v)) s) s

/-- `complete_lds_dst_load` (no cluster multicast): each lane of the cdna4 write mask (the
request's EXEC, without lanes whose LDS address was invalidated) writes its response bytes, or
its dword-extended element, to its LDS address.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:555-586 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:588-650 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:683-693 @ e74d2436 -/
def writeLdsResult (d : VectorReq) (resp lds : Array (BitVec 8)) : Array (BitVec 8) :=
  let per := d.numElems * d.elemSize
  let mask := (List.range d.wfSize).foldl (fun m l =>
    if d.ldsPerLaneAddr && d.perLaneLdsAddr.toArray.getD l 0 == invalidLdsAddress then
      m &&& ~~~(1#64 <<< l) else m) d.execMask
  (lanesOf mask d.wfSize).foldl (fun lds l =>
    let off := l * per
    let outBytes := if d.ldsDwordExtend then d.numElems * 4 else per
    let la := if d.ldsPerLaneAddr then (d.perLaneLdsAddr.toArray.getD l 0).toNat
      else (d.ldsBase.toNat + l * outBytes) % 2 ^ 32
    if la == invalidLdsAddress.toNat then lds
    else if d.ldsDwordExtend && d.elemSize < 4 then
      let v := leValue (slice resp off d.elemSize)
      let v := if d.signExtend then
          (if d.elemSize == 1 then (BitVec.ofNat 8 v).signExtend 32
           else (BitVec.ofNat 16 v).signExtend 32).toNat else v
      ldsWrite lds la (leBytes v 4)
    else ldsWrite lds la (slice resp off per)) lds

/-- The `BufFmt` request of a formatted access. -/
def VectorReq.bufReq (d : VectorReq) : BufFmt.Req :=
  { prep := { wfSize := d.wfSize, execMask := d.execMask, elemSize := d.elemSize,
              numElems := d.numElems, components := d.bufferComponents,
              bufferFormat := d.bufferFormat.toNat, encoding := d.bufferFormatEncoding,
              selectors := d.bufferSelectors.toNat, decoded := d.decodedBufferFormat }
    d16 := d.bufferD16, d16Hi := d.d16Hi }

/-- `complete_buffer_format_load` for a VGPR destination (`BufFmt.completeLoad`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:881-910 @ e74d2436 -/
def writeFormatResult {c : WaveConfig} (s : WaveState c) (d : VectorReq)
    (resp : Array (BitVec 8)) : WaveState c :=
  let base := d.dstRegBase.getD 0
  let regs := BufFmt.registerCount d.bufferComponents d.bufferD16
  let words := BufFmt.completeLoad d.bufReq BufFmt.cdna4SramEcc (ownsVgpr c base regs) d.execMask
    d.laneMask (resp.map fun b => b.toNat.toUInt8)
    (fun l r => s.readCell (.vgpr (base + r) l))
  words.foldl (fun s (l, ws) =>
    ws.zipIdx.foldl (fun s (w, r) => s.writeCell (.vgpr (base + r) l) w) s) s

/-- `complete_access` of a vector request (`none`: a completion not modeled, a formatted load to
the LDS): the global pipeline completes the request's lanes; the local pipeline first checks a
dual load's two destinations (both must be owned, else nothing is written), transposes, completes
the first result and writes the second one's dwords on the request lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2676-2688 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2958-3041 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:700-712 @ e74d2436 -/
def completeVector {c : WaveConfig} (s : WaveState c) (st : VState) (lds : Array (BitVec 8)) :
    Option (WaveState c × Array (BitVec 8)) :=
  let d := st.req
  let count := destinationVgprCount d
  let ds2 := st.pipe == .local && d.ds2Active && d.isLoad
  if ds2 && !(ownsVgpr c (d.dstRegBase.getD 0) count && ownsVgpr c (d.ds2DstRegBase.getD 0) count)
  then some (s, lds)
  else
    match Transpose.response d.transpose d.numElems d.wfSize st.response with
    | none => none
    | some resp =>
      if !d.isLoad then some (s, lds)
      else if d.bufferComponents != 0 then
        if d.ldsDst then none else some (writeFormatResult s d resp, lds)
      else if d.ldsDst then some (s, writeLdsResult d resp lds)
      else
        let s := writeVgprResult s d resp d.laneMask
        if !ds2 then some (s, lds)
        else
          let b2 := d.ds2DstRegBase.getD 0
          some ((lanesOf d.laneMask d.wfSize).foldl (fun s l =>
            (List.range count).foldl (fun s i =>
              let size := min d.elemSize 4
              s.writeCell (.vgpr (b2 + i) l)
                (BitVec.ofNat 32 (leValue (slice st.ds2Response (l * d.elemSize + i * 4) size))))
              s) s, lds)

end RjIsa.Mem
