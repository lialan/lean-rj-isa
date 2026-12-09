-- SPDX-License-Identifier: MIT
import RjIsa.Mem.AtomicOp
import RjIsa.State.Types

/-!
# Memory requests

The request a memory class body prepares (`execute_impl`) and hands to the memory pipeline with
`set_data`: `ScalarMemState` for SMEM, `VectorMemState` for FLAT/GLOBAL/SCRATCH, MUBUF, MTBUF and
DS. `MemRequest` mirrors the O1 recorder's `request_tag` (`scalar`, `global`, `local`); a body
that returns before `set_data` hands over no request (`Result.mem = none`, tag `none`).

The fields are the ones the O1 comparison schema rules `exact` (`RjIsaTest.O1.Mem.vectorFields`,
`scalarFields`) that some cdna4 body can set, in schema order, with the C++ member initializers as
defaults. The `pipeline` fields (routing, translation, residency, issue PC, response data) are set
after the body and are not part of the request. `docs/memory.md` lists the `exact` fields left
out: no cdna4 body sets them and every callback record of the full memory corpus holds their
initializer, so the O1 renderer writes the initializer.

Representations:
* lane masks are `BitVec 64` (one bit per lane of a wave64, the C++ `uint64_t`);
* per-lane arrays are `Vector _ 64` (`std::array<_, 64>`), element `l` for lane `l`;
* byte data (`store_data`, `ds2_store_data`) is `Array (BitVec 8)`, byte 0 first, sized by the
  body (`std::vector<uint8_t>`); the scalar request's fixed `uint32_t[16]` is `Vector (BitVec 32)
  16`;
* `dst_reg_base` and `ds2_dst_reg_base` are `some` unified VGPR index relative to the wave's
  VGPR allocation when the body sets them (the C++ value adds `vgpr_alloc().base`, 0 for the
  single wave of an O1 record; the O1 renderer and the FFI encoder add it back) and `none` when
  it does not (the C++ initializer 0);
* enum fields are Lean inductives in C++ declaration order with `value` the enumerator value;
  `WaitCounterType` reuses the wave state's `RjIsa.WaitCounterType` (`cppValue`).
-/

namespace RjIsa.Mem

/-- `Mtype`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mtype.h:13-19 @ e74d2436 -/
inductive Mtype where
  | uc | cc | rw | wb | nt
  deriving DecidableEq, Repr, Inhabited

def Mtype.value : Mtype → Nat
  | .uc => 0 | .cc => 1 | .rw => 2 | .wb => 3 | .nt => 4

/-- The C++ enumerator value of a wait-counter kind (`WaitCounterType` declares `VMCNT`,
`LGKMCNT`, `EXPCNT`, `VSCNT`, `LOADCNT`, `STORECNT`, `DSCNT`, `KMCNT`, `TENSORCNT`, `ASYNCCNT`,
`SAMPLECNT`, `BVHCNT`; the Lean constructors are in another order).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/wait_counter.h:20-33 @ e74d2436 -/
def waitCounterValue : RjIsa.WaitCounterType → Nat
  | .vmcnt => 0 | .lgkmcnt => 1 | .expcnt => 2 | .vscnt => 3 | .loadcnt => 4 | .storecnt => 5
  | .dscnt => 6 | .kmcnt => 7 | .tensorcnt => 8 | .asynccnt => 9 | .samplecnt => 10
  | .bvhcnt => 11

/-- `ScalarRegisterStorage`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h:60-68 @ e74d2436 -/
inductive ScalarStorage where
  | sgpr | flatScratch | vcc | ttmp | m0 | exec | discard
  deriving DecidableEq, Repr, Inhabited

def ScalarStorage.value : ScalarStorage → Nat
  | .sgpr => 0 | .flatScratch => 1 | .vcc => 2 | .ttmp => 3 | .m0 => 4 | .exec => 5
  | .discard => 6

/-- `ScalarRegisterRange`: a complete, homogeneous scalar-register range; `index` is relative to
its register file (the SGPR selector for `sgpr`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h:76-79 @ e74d2436 -/
structure ScalarRange where
  storage : ScalarStorage := .discard
  index : Nat := 0
  width : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- `BufferFormatEncoding`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:18 @ e74d2436 -/
inductive BufferFormatEncoding where
  | gfx9 | rdna1 | rdna2 | gfx11
  deriving DecidableEq, Repr, Inhabited

def BufferFormatEncoding.value : BufferFormatEncoding → Nat
  | .gfx9 => 0 | .rdna1 => 1 | .rdna2 => 2 | .gfx11 => 3

/-- A decoded buffer format (`BufferFormat`): component widths in bits and the
`BufferNumberFormat` value (`Unorm` 0 ... `Uint` 4 ... `Float` 6). Only the request's copy of the
decoded format; decoding it from `buffer_format` is U-BUFFMT's (`RjIsa.Mem.BufFmt`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.h:25,28-31 @ e74d2436 -/
structure BufferFormat where
  widths : Vector Nat 4 := #v[0, 0, 0, 0]
  number : Nat := 4
  deriving DecidableEq, Repr, Inhabited

/-- `ScalarMemoryFields` without the pipeline fields (`response_data`) and the fields no cdna4
body sets (`request_force_l1_bypass`, `translation_probe`, `memviol`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:183-206 @ e74d2436 -/
structure ScalarReq where
  addr : BitVec 64 := 0
  dstRegister : ScalarRange := {}
  numDwords : Nat := 0
  elemSize : Nat := 4
  signExtend : Bool := false
  isLoad : Bool := true
  atomicOp : AtomicOp := .none
  mtype : Mtype := .rw
  waitCounterType : RjIsa.WaitCounterType := .lgkmcnt
  loadDwordMask : BitVec 16 := 0xffff
  storeData : Vector (BitVec 32) 16 := Vector.replicate 16 0
  deriving DecidableEq, Repr, Inhabited

/-- `VectorMemoryFields` and the `VectorMemState` members `element_lane_masks`, `store_data` and
`ds2_store_data`, without the pipeline fields and the fields no cdna4 body sets
(`docs/memory.md`). `wait_counter_type` defaults to `VMCNT`; `VectorReq.init` applies the
constructor's pipeline rule.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:297-487 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:499,514-515 @ e74d2436 -/
structure VectorReq where
  laneMask : BitVec 64 := 0
  execMask : BitVec 64 := 0
  wfSize : Nat := 64
  /-- Relative to the wave's VGPR allocation; `none`: not set (module doc). -/
  dstRegBase : Option Nat := none
  elemSize : Nat := 0
  numElems : Nat := 0
  isLoad : Bool := true
  mtype : Mtype := .rw
  waitCounterType : RjIsa.WaitCounterType := .vmcnt
  nonTemporal : Bool := false
  signExtend : Bool := false
  bufferFormat : BitVec 32 := 0
  decodedBufferFormat : BufferFormat := {}
  bufferFormatEncoding : BufferFormatEncoding := .gfx11
  bufferSelectors : BitVec 32 := 0
  bufferComponents : Nat := 0
  bufferD16 : Bool := false
  scratchSwizzle : Bool := false
  requiresScratchBacking : Bool := false
  scratchLaneMask : BitVec 64 := 0
  scratchAddrStride : Nat := 0
  scratchAddrBaseOffset : Nat := 0
  d16Hi : Bool := false
  d16Lo : Bool := false
  atomicOp : AtomicOp := .none
  packedDenormMode : Nat := 3
  atomicDenormMode : Nat := 3
  atomicLdsDenormMode : Nat := 3
  atomicLegacyMinmax : Bool := true
  atomicMinmaxSnanWins : Bool := false
  atomicSourceNanFirst : Bool := false
  ldsDwordExtend : Bool := false
  ldsDst : Bool := false
  ldsBase : BitVec 32 := 0
  ldsPerLaneAddr : Bool := false
  wgId : Nat := 0
  wfId : Nat := 0
  transpose : Nat := 0
  ds2Active : Bool := false
  /-- Relative to the wave's VGPR allocation; `none`: not set (module doc). -/
  ds2DstRegBase : Option Nat := none
  perLaneAddr : Vector (BitVec 64) 64 := Vector.replicate 64 0
  perLaneLdsAddr : Vector (BitVec 32) 64 := Vector.replicate 64 0
  ds2PerLaneAddr : Vector (BitVec 64) 64 := Vector.replicate 64 0
  /-- Empty, or one mask per element (`ElementLaneMasks`). -/
  elementLaneMasks : Array (BitVec 64) := #[]
  storeData : Array (BitVec 8) := #[]
  ds2StoreData : Array (BitVec 8) := #[]
  deriving DecidableEq, Repr, Inhabited

/-- The memory pipeline of a vector request (`MemPipelineTag`: `GLOBAL_MEM`, `LOCAL_MEM`). -/
inductive Pipeline where
  | global | local
  deriving DecidableEq, Repr, Inhabited

/-- `VectorMemState(pipeline)`: the member initializers, and `LGKMCNT` for the local pipeline.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:493,672-675 @ e74d2436 -/
def VectorReq.init : Pipeline → VectorReq
  | .global => {}
  | .local => { waitCounterType := .lgkmcnt }

/-- The request a class body hands to the memory pipeline, by the recorder's request tag. -/
inductive MemRequest where
  | scalar (r : ScalarReq)
  | global (r : VectorReq)
  | local (r : VectorReq)
  deriving DecidableEq, Repr, Inhabited

/-- The O1 recorder's `request_tag`. -/
def MemRequest.tag : MemRequest → String
  | .scalar _ => "scalar" | .global _ => "global" | .local _ => "local"

/-- A vector request on its pipeline. -/
def MemRequest.vector : Pipeline → VectorReq → MemRequest
  | .global, r => .global r
  | .local, r => .local r

/-- The vector part of a request. -/
def MemRequest.vector? : MemRequest → Option VectorReq
  | .global r | .local r => some r
  | .scalar _ => none

end RjIsa.Mem
