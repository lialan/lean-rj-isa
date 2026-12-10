-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.Request

/-!
# cdna5 tensor DMA: descriptor, checks and the class bodies

The VIMAGE `TENSOR_LOAD_TO_LDS` / `TENSOR_STORE_FROM_LDS` bodies (`generated/cdna5/vimage_exec.cpp`,
`execute_tensor_dma` in `shared/tensor_dma.h`). The body reads the descriptor groups
(`read_descriptor`: D0, 4 SGPRs at `vaddr0`, and D1, 8 at `vaddr1`, never `NULL`; D2 and D3,
4 each at `vaddr2` / `vaddr3`, zeros for `NULL` (124), D3 `NULL` outside gather mode when
`vaddr3 == vaddr2`), parses them (`parse_descriptor`, `Desc.parse`) and runs `prepare_tensor`'s
checks (`Desc.prepares`, every descriptor mode). A group that does not read (a register past
s105, or outside the wave's SGPR block) or a failed check fails the instruction with
`UnsupportedOperandValue` and hands over nothing; otherwise it hands over the tensor request
(`TensorReq`, tag `other`), whose global accesses and LDS writes
`RjIsa.Mem.Cdna5.Tensor.resume` performs (`RjIsa/Mem/Cdna5/TensorRun.lean`). `TENSORcnt` is taken
and released inside the body (`ScopedWaitCounter`), so it has no register effect; a `NULL`
descriptor (count 0) does nothing.

Two inputs of the checks are compute-unit properties outside the read locations: the wave is
taken to have GPU memory (`Wavefront::has_gpu_memory`), and the LDS allocation end
(`tensor_dma_lds_allocation_end`, the window end clamped to the compute unit's LDS) is the
window end, the dispatcher placing the window inside the compute unit's LDS. The transfer
(`TensorRun`) takes the compute unit's LDS size from the memory it runs on.
-/

namespace RjIsa.Mem.Cdna5.Tensor

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5

/-! ## Encoding fields -/

/-- The descriptor group selectors of a VIMAGE tensor instruction (`vaddr0`..`vaddr3`, the bytes
of word 2).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:127-149 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vimage.cpp:15-25 @ e74d2436 -/
structure Fields where
  vaddr0 : Nat
  vaddr1 : Nat
  vaddr2 : Nat
  vaddr3 : Nat
  deriving Repr, DecidableEq

/-- The selectors of an instruction's words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:127-149 @ e74d2436 -/
def Fields.ofWords (w : Array (BitVec 32)) : Fields :=
  let w2 := (w.getD 2 0).toNat
  { vaddr0 := w2 % 256, vaddr1 := (w2 / 2 ^ 8) % 256, vaddr2 := (w2 / 2 ^ 16) % 256,
    vaddr3 := w2 / 2 ^ 24 }

/-! ## Descriptor -/

/-- `kSgprNull`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:49 @ e74d2436 -/
def sgprNull : Nat := 124

/-- `read_sgpr_group<N>`: `NULL` reads as zeros when allowed and fails otherwise; a group past
s105 or outside the wave's SGPR block (`read_sgpr_region`) fails.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:69-91 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1884-1891 @ e74d2436 -/
def readGroupP (c : WaveConfig) (reg n : Nat) (allowNull : Bool) : Rd (Option (Array (BitVec 32))) :=
  if reg == sgprNull then pure (if allowNull then some (Array.replicate n 0) else none)
  else if reg > 105 || reg + n > 106 || !ownsSgpr c reg n then pure none
  else some <$> (Array.range n).mapM fun k => getCell (.sgpr (reg + k))

/-- The first `n` words of a group. -/
def toVec (n : Nat) (a : Array (BitVec 32)) : Vector (BitVec 32) n := Vector.ofFn fun k => a.getD k.val 0

/-- `read_descriptor`: the request of the instruction, `none` when a group fails.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1059-1085 @ e74d2436 -/
def readReqP (c : WaveConfig) (store : Bool) (f : Fields) : Rd (Option TensorReq) := do
  let some d0 ← readGroupP c f.vaddr0 4 false | pure none
  let some d1 ← readGroupP c f.vaddr1 8 false | pure none
  let some d2 ← readGroupP c f.vaddr2 4 true | pure none
  let gather := (d0.getD 0 0).getLsbD 31
  let r3 := if !gather && f.vaddr3 == f.vaddr2 then sgprNull else f.vaddr3
  let some d3 ← readGroupP c r3 4 true | pure none
  pure (some { store, d0 := toVec 4 d0, d1 := toVec 8 d1, d2 := toVec 4 d2, d3 := toVec 4 d3 })

/-- The words of a group as one little-endian number. -/
def wordsNat (ws : List (BitVec 32)) : Nat := ws.foldr (fun w acc => w.toNat + acc * 2 ^ 32) 0

/-- `read_bits`: `n` bits from bit `off` of a group (bits past the group read 0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:52-67 @ e74d2436 -/
def readBits (ws : List (BitVec 32)) (off n : Nat) : Nat := (wordsNat ws / 2 ^ off) % 2 ^ n

/-- The parsed descriptor (`TensorDmaDescriptor`). `tensorDims` and `tileDims` have 5 entries,
`strides` 4 (`global_strides`, in elements), `gatherIndices` 16.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:93-125 @ e74d2436 -/
structure Desc where
  count : Nat
  gather : Bool
  gather32 : Bool
  ldsBase : Nat
  globalBase : Nat
  dataSize : Nat
  atomicBarrier : Bool
  barrierAddr : Nat
  iterate : Bool
  pad : Bool
  padInterval : Nat
  padAmount : Nat
  tensorDims : List Nat
  tileDims : List Nat
  strides : List Nat
  ldsIncrement : Nat
  globalIncrement : Nat
  iterationCount : Nat
  validIndices : Nat
  gatherIndices : List Nat
  rank : Nat
  deriving Repr, DecidableEq

/-- `parse_descriptor` (CDNA5 ISA 10.11.4): every field of the four groups; the rank is 2 in
gather mode, else the highest nonzero tile dimension.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:50 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:127-221 @ e74d2436 -/
def Desc.parse (q : TensorReq) : Desc :=
  let d0 := q.d0.toList
  let d1 := q.d1.toList
  let d2 := q.d2.toList
  let d3 := q.d3.toList
  let w0 := (d0.getD 0 0).toNat
  let gather := (w0 / 2 ^ 31) % 2 == 1
  let gather32 := gather && (w0 / 2 ^ 30) % 2 == 1
  let iterate := !gather && readBits d1 19 1 == 1
  let barrier := readBits d1 18 1 == 1
  let pad := readBits d1 20 1 == 1
  let tileDims := [readBits d1 112 16, if gather then 0 else readBits d1 128 16, readBits d1 144 16,
    if iterate then 0 else readBits d2 112 16, readBits d3 80 16]
  let tensorDims := [readBits d1 48 32, readBits d1 80 32, readBits d2 0 32,
    if iterate then 0 else readBits d2 32 32, readBits d3 48 32]
  let strides := [readBits d1 160 48, readBits d1 208 48, if iterate then 0 else readBits d2 64 48,
    readBits d3 0 48]
  let rank := if gather then 2
    else (List.range 5).foldl (fun r k => if tileDims.getD k 0 != 0 then k + 1 else r) 0
  let w (ws : List (BitVec 32)) (k : Nat) : Nat := (ws.getD k 0).toNat
  let gatherIndices := if !gather then List.replicate 16 0
    else if gather32 then (List.range 8).map (fun k => if k < 4 then w d2 k else w d3 (k - 4)) ++
      List.replicate 8 0
    else (List.range 16).map fun k =>
      let src := if k < 8 then w d2 (k / 2) else w d3 ((k - 8) / 2)
      if k % 2 == 0 then src % 2 ^ 16 else src / 2 ^ 16
  { count := w0 % 4, gather, gather32, ldsBase := w d0 1,
    globalBase := w d0 2 + (w d0 3 % 2 ^ 25) * 2 ^ 32,
    dataSize := readBits d1 16 2, atomicBarrier := barrier,
    barrierAddr := if barrier then readBits d1 32 16 * 8 else 0, iterate, pad,
    padInterval := if pad then 2 ^ (readBits d1 22 3 + 1) else 0,
    padAmount := if pad then readBits d1 25 7 + 1 else 0,
    tensorDims, tileDims, strides,
    ldsIncrement := if iterate then readBits d2 32 32 else 0,
    globalIncrement := if iterate then readBits d2 64 48 else 0,
    iterationCount := if iterate then readBits d2 112 16 + 1 else 1,
    validIndices := if gather then readBits d1 128 16 else 0, gatherIndices, rank }

/-- `elem_size`. -/
def Desc.elemSize (d : Desc) : Nat := 2 ^ d.dataSize
/-- `tile_dims[k]`. -/
def Desc.tile (d : Desc) (k : Nat) : Nat := d.tileDims.getD k 0
/-- `tensor_dims[k]`. -/
def Desc.tensor (d : Desc) (k : Nat) : Nat := d.tensorDims.getD k 0
/-- `global_strides[k]`. -/
def Desc.stride (d : Desc) (k : Nat) : Nat := d.strides.getD k 0

/-- `TensorDmaLayout`: the descriptor axes the transfer walks (a higher axis with a zero tile and a
positive tensor extent is unused outside gather mode), and whether one of them has a zero tensor
extent (`empty`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:223-248 @ e74d2436 -/
def Desc.dims (d : Desc) : List Nat :=
  (List.range d.rank).filter fun k => !(k != 0 && !d.gather && d.tile k == 0 && d.tensor k != 0)

/-- `TensorDmaLayout::empty`. -/
def Desc.empty (d : Desc) : Bool := d.dims.any fun k => d.tensor k == 0

/-- `util::checked_*` on `uint64_t`: the value when it fits. -/
def u64 (n : Nat) : Option Nat := if n < 2 ^ 64 then some n else none

/-- `tensor_element_count`: 0 for rank 0 or a zero `tile_dims[0]`; gather `valid_indices *
tile_dims[0]`; else the product of the walked tile dimensions times the iterations, `none` on a
64-bit overflow.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:264-283 @ e74d2436 -/
def Desc.elementCount (d : Desc) : Option Nat :=
  if d.rank == 0 || d.tile 0 == 0 then some 0
  else if d.gather then u64 (d.validIndices * d.tile 0)
  else do
    let perIteration ← d.dims.foldl (fun acc k => acc >>= fun n => u64 (n * d.tile k)) (some 1)
    u64 (perIteration * (if d.iterate then d.iterationCount else 1))

/-- `validate_supported_descriptor`: count at most 1; gather: rank 2 and at most 8 (32-bit) or 16
indices; dense: a nonzero tile needs rank 2 or 3 to iterate and a representable element count.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:285-319 @ e74d2436 -/
def Desc.supported (d : Desc) : Bool :=
  if d.count > 1 then false
  else if !(d.elemSize == 1 || d.elemSize == 2 || d.elemSize == 4 || d.elemSize == 8) then false
  else if d.gather then
    d.rank == 2 && d.validIndices ≤ (if d.gather32 then 8 else 16) && d.elementCount.isSome
  else if d.rank == 0 || d.tile 0 == 0 then true
  else if d.iterate && (d.rank < 2 || d.rank > 3) then false
  else d.elementCount.isSome

/-- `kMaxMaterializedElements`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:364 @ e74d2436 -/
def maxMaterializedElements : Nat := 2 ^ 20

/-- `validate_global_address_range`: the last byte of the furthest in-bounds element is a 64-bit
address (gather: over the valid rows inside the tensor; dense: the last element of the last
iteration; nothing to prove for an empty layout or a zero extent).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:366-420 @ e74d2436 -/
def Desc.globalRangeOk (d : Desc) : Bool :=
  let fits (maxElem : Option Nat) : Bool :=
    match maxElem with
    | none => true
    | some e =>
      match u64 (e * d.elemSize) >>= fun b => u64 (d.globalBase + b) with
      | some a => (u64 (a + (d.elemSize - 1))).isSome
      | none => false
  if d.empty then true
  else if d.gather then
    let extent0 := min (d.tile 0) (d.tensor 0)
    let lasts := (List.range d.validIndices).filterMap fun k =>
      let g := d.gatherIndices.getD k 0
      if extent0 == 0 || g ≥ d.tensor 1 then none
      else some (u64 (g * d.stride 0) >>= fun row => u64 (row + (extent0 - 1)))
    if lasts.any (·.isNone) then false
    else fits (lasts.filterMap id |>.foldl (fun m e => some (max (m.getD 0) e)) none)
  else
    let extents := d.dims.map fun k => (k, min (d.tile k) (d.tensor k))
    if extents.any (·.2 == 0) then true
    else
      let lastIteration := if d.iterate then d.iterationCount - 1 else 0
      let last? := extents.foldl (fun acc (k, e) => do
        let l ← acc
        let delta ← u64 ((e - 1) * (if k == 0 then 1 else d.stride (k - 1)))
        u64 (l + delta)) (u64 (lastIteration * d.globalIncrement))
      match last? with
      | none => false
      | some last => fits (some last)

/-- `validate_materialization_address_ranges`: the atomic-barrier cell (8 bytes at the wave's LDS
base plus `barrierAddr`) ends within the allocation (`stop`); for a nonzero element count, the
global range holds and the last element's LDS end (load padding within a tile, the last
iteration's start) is a 64-bit address. `none` count: fails.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:422-434 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:475-538 @ e74d2436 -/
def Desc.rangesOk (d : Desc) (store : Bool) (waveLds stop : Nat) : Bool :=
  if d.atomicBarrier && waveLds + d.barrierAddr + 8 > stop then false
  else
    match d.elementCount with
    | none => false
    | some 0 => true
    | some total =>
      let iterations := if d.gather then 1 else if d.iterate then d.iterationCount else 1
      if !d.globalRangeOk then false
      else
        let maxTile? := u64 ((total / iterations - 1) * d.elemSize)
        let maxTile? := if d.pad && !store then
            maxTile? >>= fun m =>
              let interval := d.padInterval * 4
              if interval == 0 then none
              else u64 (m / interval * (d.padAmount * 4)) >>= fun extra => u64 (m + extra)
          else maxTile?
        let maxLds? := maxTile? >>= fun m =>
          u64 ((iterations - 1) * d.ldsIncrement) >>= fun f => u64 (f * d.elemSize) >>= fun fb =>
            u64 (fb + m)
        (maxLds? >>= fun m => u64 (waveLds + d.ldsBase) >>= fun b => u64 (b + m) >>= fun l =>
          u64 (l + d.elemSize)).isSome

/-- `prepare_tensor`'s checks for an active descriptor: supported, a representable element count
of at most `kMaxMaterializedElements`, and the address ranges (`stop`: the LDS allocation end).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:698-724 @ e74d2436 -/
def Desc.prepares (d : Desc) (store : Bool) (waveLds stop : Nat) : Bool :=
  d.supported &&
    (match d.elementCount with
     | some n => n ≤ maxMaterializedElements && d.rangesOk store waveLds stop
     | none => false)

/-! ## The class bodies -/

/-- The tensor DMA body (`execute_tensor_dma`, module docstring): `store` for
`TENSOR_STORE_FROM_LDS`. The LDS allocation end is the wave's window end (module docstring).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1041-1057 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1087-1120 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vimage_exec.cpp:22-40 @ e74d2436 -/
def body (store : Bool) (c : WaveConfig) (i : Inst) : Body := do
  match ← liftRd (readReqP c store (Fields.ofWords i.words)) with
  | none => pure (fail .unsupportedOperandValue)
  | some q =>
    let d := Desc.parse q
    if d.count == 0 then pure (handOver (.tensor q))
    else
      let base := (← liftRd (get64 .ldsBase)).toNat % 2 ^ 32
      let size := (← liftRd (get64 .ldsSize)).toNat % 2 ^ 32
      pure (if d.prepares store base (base + size) then handOver (.tensor q)
        else fail .unsupportedOperandValue)

/-- The form of a tensor class (`store`: `TENSOR_STORE_FROM_LDS`). -/
def form (store : Bool) : Form :=
  { name := if store then "tensor_store_from_lds" else "tensor_load_to_lds",
    isValu := false, isSalu := false,
    kernel := .body fun c i => Body.toBody (body store c i) }

-- Descriptor of the corpus's `tensor/0` load: 16x6 bytes, row stride 23, 16x9 tensor.
#guard
  let d := Desc.parse
    { d0 := #v[1, 0x5914, 0x2164, 1], d1 := #v[0, 0x00100000, 0x00090000, 0x00100000, 6, 0x17, 0, 0] }
  d.count == 1 && d.globalBase == 0x100002164 && d.ldsBase == 0x5914 && d.elemSize == 1 &&
    d.tile 0 == 16 && d.tile 1 == 6 && d.tensor 0 == 16 && d.tensor 1 == 9 && d.stride 0 == 23 &&
    d.rank == 2 && d.dims == [0, 1] && d.elementCount == some 96 && d.prepares false 0 0x10000
#guard readBits [0xffffffff, 0x1] 31 3 == 3 && readBits [0x80000000] 31 8 == 1

end RjIsa.Mem.Cdna5.Tensor
