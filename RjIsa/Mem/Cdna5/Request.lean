-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Types

/-!
# Memory requests (cdna5)

The request a gfx1250 memory class body prepares (`execute_impl`) and hands to the memory
pipeline with `set_data`. It is the cdna4 request (`RjIsa.Mem.Request`) with the cdna5 additions:

* **Tags.** The O1 recorder's `request_tag`: `scalar` (`ScalarMemState`, SMEM), `global`
  (`VectorMemState(GLOBAL_MEM)`: VGLOBAL, VFLAT, VSCRATCH, VBUFFER and the async/cluster LDS
  forms), `local` (`VectorMemState(LOCAL_MEM)`: VDS), `other` (the tensor DMA state,
  `TENSOR_DMA`, VIMAGE `TENSOR_LOAD_TO_LDS` / `TENSOR_STORE_FROM_LDS`), and `none` for a body that
  returns before `set_data` (`Res.req = none`).
* **Fields.** `ScalarReq` is cdna4's: gfx1250 SMEM sets no other scalar field
  (`generated/cdna5/smem_exec.cpp`, `cdna5/addr_calc.cpp:198-238`). `VectorReq` extends cdna4's
  with the `VectorMemoryFields` a gfx1250 body sets that no cdna4 body sets: the M0 block mask
  (`is_block_transfer`, `block_dword_mask`, `VectorMemState::set_block_dword_mask`), the
  request-side L1 bypass of the cluster loads (`request_force_l1_bypass`), the LDS source of the
  async stores (`lds_src`, `per_lane_lds_src_bytes`) and the cluster multicast (`cluster_multicast`,
  `cluster_mcast_mask`). The C++ fields any gfx1250 body sets are the union of the assignments
  in `generated/cdna5/{vds,smem,vbuffer,vglobal,vflat,vscratch}_exec.cpp`, `cdna5/addr_calc.cpp`
  and `mem_state.h:585-598`; every other field keeps its member initializer, which the O1
  renderer writes.
* **Counters.** The wait counter is the request's `wait_counter_type` (`RjIsa.WaitCounterType`,
  which has the gfx12 counters): SMEM `KMCNT`; VDS `DSCNT` (`ASYNCCNT` for the async barrier
  arrive); VGLOBAL, VFLAT, VSCRATCH and VBUFFER `LOADCNT` for loads and returning atomics and
  `STORECNT` for stores and non-returning atomics; the async and cluster LDS transfers
  `ASYNCCNT`; the tensor DMA `TENSORCNT` (taken inside the body, `tensor_dma.h:1089`).
  `VectorReq.init` keeps the constructor's pipeline rule (`LGKMCNT` on the local pipeline,
  `VMCNT` otherwise); every gfx1250 body overrides it.
* **Cluster.** The wave's cluster placement is `WaveIdent.clusterRank` / `clusterSize`
  (`RjIsa.State.Cdna5`); a cluster load captures its destination mask (M0[15:0]) in
  `cluster_mcast_mask` with `cluster_multicast` set; its `Deferred` completion is p8-mem2's
  (`RjIsa/Mem/Cdna5/Cluster*`).
* **Tensor.** The tensor DMA performs its accesses inside the body (`execute_tensor_dma`), so
  its request is not a `VectorMemState`: `TensorReq` carries the descriptor groups the body reads
  (`read_descriptor`) and the direction; the execution is p8-mem2's (`RjIsa/Mem/Cdna5/Tensor*`).

Wave32: the per-lane arrays keep 64 entries (`std::array<_, 64>`); lanes 32..63 are inactive and
keep their initializers. `wf_size` keeps the C++ initializer 64 unless the body sets it: the VDS
bodies that do not run an address calculation leave it at 64 on a wave32 (issue U86).

A cdna5 memory body (`Body`) ends in a `Res`: the register part (`Exec.Result`, whose cdna4
`mem` it leaves `none`) and the request. `Res.toResult` is what the register-level step sees:
the result with the request's cdna4 projection (`MemRequest.toCdna4`) in `Result.mem`.
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Exec

/-- `VectorMemoryFields` as a gfx1250 body sets them: cdna4's `RjIsa.Mem.VectorReq` and the
fields only gfx1250 bodies set, with their member initializers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:301-303 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:359 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:436 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:440-441 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:485 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/block_memory.h:13 @ e74d2436 -/
structure VectorReq extends Mem.VectorReq where
  /-- `block_dword_mask`: the M0 mask a block transfer captured (all ones otherwise). -/
  blockDwordMask : BitVec 32 := 0xffffffff
  /-- `is_block_transfer`. -/
  isBlockTransfer : Bool := false
  /-- `request_force_l1_bypass`: the cluster loads' request-side vector L1 miss. -/
  requestForceL1Bypass : Bool := false
  /-- `lds_src`: the store payload comes from LDS (`per_lane_lds_addr`), the async stores. -/
  ldsSrc : Bool := false
  /-- `cluster_multicast`: a cluster async-to-LDS load. -/
  clusterMulticast : Bool := false
  /-- `cluster_mcast_mask`: the destination mask (M0) captured at issue. -/
  clusterMcastMask : BitVec 32 := 0
  /-- `per_lane_lds_src_bytes`: the leading LDS bytes each `lds_src` lane reads. -/
  perLaneLdsSrcBytes : Vector (BitVec 8) 64 := Vector.replicate 64 0
  deriving DecidableEq, Repr, Inhabited

/-- `VectorMemState(pipeline)`: the member initializers, `LGKMCNT` on the local pipeline.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:493,672-675 @ e74d2436 -/
def VectorReq.init (p : Pipeline) : VectorReq := { toVectorReq := Mem.VectorReq.init p }

/-- A cdna4-shaped vector request with the gfx1250 fields at their initializers. -/
def VectorReq.ofCdna4 (r : Mem.VectorReq) : VectorReq := { toVectorReq := r }

/-- Whether the gfx1250-only fields are at their member initializers. -/
def VectorReq.extDefault (r : VectorReq) : Bool :=
  r.blockDwordMask == 0xffffffff && !r.isBlockTransfer && !r.requestForceL1Bypass && !r.ldsSrc &&
    !r.clusterMulticast && r.clusterMcastMask == 0 && r.perLaneLdsSrcBytes == Vector.replicate 64 0

/-- The tensor DMA request (`TensorDmaState`, tag `TENSOR_DMA`): the direction and the descriptor
groups the body reads, D0 (4 SGPRs at `vaddr0`), D1 (8 at `vaddr1`), D2 and D3 (4 each, zeros
for `NULL`); p8-mem2 parses and runs it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:331-336 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1059-1085 @ e74d2436 -/
structure TensorReq where
  store : Bool := false
  d0 : Vector (BitVec 32) 4 := Vector.replicate 4 0
  d1 : Vector (BitVec 32) 8 := Vector.replicate 8 0
  d2 : Vector (BitVec 32) 4 := Vector.replicate 4 0
  d3 : Vector (BitVec 32) 4 := Vector.replicate 4 0
  deriving DecidableEq, Repr, Inhabited

/-- The request a gfx1250 class body hands to the memory pipeline, by the recorder's tag.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:57-62 @ e74d2436 -/
inductive MemRequest where
  | scalar (r : Mem.ScalarReq)
  | global (r : VectorReq)
  | local (r : VectorReq)
  | tensor (r : TensorReq)
  deriving DecidableEq, Repr, Inhabited

/-- The O1 recorder's `request_tag`. -/
def MemRequest.tag : MemRequest → String
  | .scalar _ => "scalar" | .global _ => "global" | .local _ => "local" | .tensor _ => "other"

/-- A vector request on its pipeline. -/
def MemRequest.vector : Pipeline → VectorReq → MemRequest
  | .global, r => .global r
  | .local, r => .local r

/-- The vector part of a request. -/
def MemRequest.vector? : MemRequest → Option VectorReq
  | .global r | .local r => some r
  | .scalar _ | .tensor _ => none

/-- The cdna4 projection: the request without the gfx1250-only fields (`none` for the tensor DMA,
which is not a cdna4 request). -/
def MemRequest.toCdna4 : MemRequest → Option Mem.MemRequest
  | .scalar r => some (.scalar r)
  | .global r => some (.global r.toVectorReq)
  | .local r => some (.local r.toVectorReq)
  | .tensor _ => none

/-- A cdna4 request as a gfx1250 one (the gfx1250-only fields at their initializers). -/
def MemRequest.ofCdna4 : Mem.MemRequest → MemRequest
  | .scalar r => .scalar r
  | .global r => .global (.ofCdna4 r)
  | .local r => .local (.ofCdna4 r)

theorem MemRequest.toCdna4_ofCdna4 (r : Mem.MemRequest) : (ofCdna4 r).toCdna4 = some r := by
  cases r <;> rfl

theorem MemRequest.tag_toCdna4 {r : MemRequest} {q : Mem.MemRequest} (h : r.toCdna4 = some q) :
    q.tag = r.tag := by
  cases r <;> simp [toCdna4] at h <;> subst h <;> rfl

/-! ## Bodies -/

/-- What a gfx1250 memory body ends in: the register part (writes, causes, events; its cdna4
`mem` is unused) and the request it hands over. -/
structure Res where
  result : Result
  req : Option MemRequest := none

/-- A gfx1250 memory body: reads, then a `Res` or a gap. -/
abbrev Body := BodyM Res

/-- The register-level result: `result` with the request's cdna4 projection in `mem`. -/
def Res.toResult (r : Res) : Result := { r.result with mem := r.req.bind MemRequest.toCdna4 }

/-- A body's register-level program (`Res.toResult`). -/
def Body.toBody (b : Body) : Exec.Body := Res.toResult <$> b

/-- A result that hands over `q`. -/
def handOver (q : MemRequest) : Res := { result := { writes := [] }, req := some q }

/-- A result that fails the instruction with `e` and hands over nothing. -/
def fail (e : RjIsa.ExecError) : Res := { result := { writes := [.error e] } }

#guard (VectorReq.init .local).waitCounterType == .lgkmcnt
#guard (VectorReq.init .global).extDefault && (VectorReq.init .global).wfSize == 64
#guard (MemRequest.tensor {}).tag == "other" && (MemRequest.tensor {}).toCdna4 == none

end RjIsa.Mem.Cdna5
