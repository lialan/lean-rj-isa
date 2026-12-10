-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Tensor
import RjIsa.Mem.Pipeline

/-!
# cdna5 tensor DMA: the transfer

What a handed-over tensor request (`RjIsa.Mem.Cdna5.TensorReq`, a descriptor that passed
`Desc.prepares`) does to the wave's memory (`RjIsa.Mem.MemSys`: the address space and the
compute unit's LDS), as `prepare_tensor` and `resume_tensor_dma_state` do it:

* **Elements** (`Desc.elements`, `append_copy` over `for_each_dense_tensor_element`): one per tile
  element in tile order, rows along dimension 0. A row whose dimension-1 coordinate is past the
  tensor, or the part of a row past `tensor_dims[0]`, is out of bounds (no global address). The
  element's LDS address is the wave's LDS base plus the descriptor's plus its tile offset; the
  bytes at or past the allocation end (`tensor_dma_lds_allocation_end`, the window's end clamped
  to the compute unit's LDS) are dropped.
* **Payload.** A store snapshots the LDS bytes of its in-bounds elements when it issues
  (`copy_tensor_lds`); a load fills it from memory and writes every element's kept bytes to the
  LDS (zeros for an out-of-bounds element) only once the last global access completes.
* **Accesses** (`resume_tensor_dma_state`): from the next element on, each in-bounds element is
  one translated transfer of the element size (`Vm.transfer`, resumable within the element). The
  recorder declines the coalesced transfers (`try_coalesced_transfer`), so the backing sees one
  access per element (per page for an element crossing one). A non-complete outcome stops the
  pass with the progress kept; `unavailable` resumes from there on the next execution
  (`RunState.vmRetry` at the issue boundary), any other outcome ends the transfer.

The dense fast path (`dense_lds_base`: a fully in-bounds 2D load whose payload fits the
allocation) addresses the same elements in the same order and writes the same LDS bytes, so it
is not a separate case here.

**Scope.** The transfer is modeled for the dense descriptors the O1 memory corpus records
(`Desc.modeled`): not gather, one iteration, no LDS padding, no atomic barrier, a tile of at most
two dimensions. The register-level body checks every mode; the transfer of any other descriptor
is not modeled.
-/

namespace RjIsa.Mem.Cdna5.Tensor

open RjIsa.Mem

/-- The descriptors whose transfer is modeled (module docstring, "Scope"). Their walked axes are
`0 .. rank - 1`. -/
def Desc.modeled (d : Desc) : Bool :=
  !d.gather && !d.iterate && !d.pad && !d.atomicBarrier && d.rank ≤ 2

/-- A transfer element (`TensorDmaTransferElement`): the global byte address (0 out of bounds),
the absolute LDS address, the LDS bytes kept (the element size minus `lds_dropped_bytes`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:321-329 @ e74d2436 -/
structure Elem where
  global : Nat
  lds : Nat
  kept : Nat
  inBounds : Bool
  deriving Repr, DecidableEq

/-- `append_copy` of a modeled descriptor (no padding, one iteration): `waveLds` the wave's LDS
base, `stop` the allocation end.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:444-452 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:545-577 @ e74d2436 -/
def Desc.elem (d : Desc) (waveLds stop ge tileEl : Nat) (inBounds : Bool) : Elem :=
  let lds := waveLds + d.ldsBase + tileEl * d.elemSize
  { global := if inBounds then d.globalBase + ge * d.elemSize else 0, lds,
    kept := if lds < stop then min d.elemSize (stop - lds) else 0, inBounds }

/-- `tensor_dma_lds_allocation_end`: the wave's LDS window end clamped to the compute unit's LDS
(`cuBytes`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:457-460 @ e74d2436 -/
def allocationEnd (waveLds waveSize cuBytes : Nat) : Nat := min cuBytes (waveLds + waveSize)

/-- The elements of a modeled descriptor in tile order (`for_each_dense_tensor_element` with one
iteration and at most two dimensions).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:634-683 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:725-740 @ e74d2436 -/
def Desc.elements (d : Desc) (waveLds stop : Nat) : Array Elem :=
  let n := d.elementCount.getD 0
  let width := d.tile 0
  if n == 0 then #[]
  else
    ((List.range (n / width)).flatMap fun row =>
      let coord := if d.rank == 2 then row % d.tile 1 else 0
      let rowIn := !d.empty && (d.rank < 2 || coord < d.tensor 1)
      let rowBase := if d.rank == 2 then coord * d.stride 0 else 0
      let valid := if rowIn then min width (d.tensor 0) else 0
      (List.range width).map fun x =>
        if x < valid then d.elem waveLds stop (rowBase + x) (row * width + x) true
        else d.elem waveLds stop 0 (row * width + x) false).toArray

/-- A tensor transfer in flight (`TensorDmaState`): the descriptor, the elements, the payload in
tile order, the next element and the bytes of it already transferred, the last outcome, and
whether the load's LDS write was committed.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:331-361 @ e74d2436 -/
structure Dma where
  store : Bool
  desc : Desc
  elems : Array Elem
  payload : Array (BitVec 8)
  next : Nat := 0
  done : Nat := 0
  outcome : VmOutcome := .complete
  committed : Bool := false

/-- `prepare_tensor` of a handed-over request: the elements (none for a `NULL` descriptor, which
transfers nothing), and a store's LDS snapshot (`copy_tensor_lds`; bytes past the kept ones read
zero). `waveLds` / `waveSize` are the wave's LDS
window, `lds` the compute unit's LDS.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:581-612 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:725-744 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1113-1116 @ e74d2436 -/
def start (q : TensorReq) (waveLds waveSize : Nat) (lds : Array (BitVec 8)) : Dma :=
  let d := Desc.parse q
  let elems := if d.count == 0 then #[] else d.elements waveLds (allocationEnd waveLds waveSize lds.size)
  let size := d.elemSize
  let zero := zeros (elems.size * size)
  let payload := if !q.store then zero else
    elems.zipIdx.foldl (fun buf (e, k) =>
      if e.kept == 0 || !e.inBounds then buf else writeAt buf (k * size) (slice lds e.lds e.kept))
      zero
  { store := q.store, desc := d, elems, payload }

/-- The access loop of `resume_tensor_dma_state` (without coalescing): `fuel` bounds the elements.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:990-1026 @ e74d2436 -/
def passLoop : Nat → Dma → Vm → Dma × Vm
  | 0, t, v => (t, v)
  | fuel + 1, t, v =>
    match t.elems[t.next]? with
    | none => ({ t with outcome := .complete }, v)
    | some e =>
      if !e.inBounds then passLoop fuel { t with next := t.next + 1 } v
      else
        let size := t.desc.elemSize
        let k : AccessKind := if t.store then .write else .read
        let (o, done, buf, v) := v.transfer k e.global size (t.next * size) t.done t.payload
        if o != .complete then ({ t with done, payload := buf, outcome := o }, v)
        else passLoop fuel { t with next := t.next + 1, done := 0, payload := buf } v

/-- The load's LDS write on completion (`copy_tensor_lds`): every element's kept bytes, in tile
order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:581-612 @ e74d2436 -/
def commitLds (t : Dma) (lds : Array (BitVec 8)) : Array (BitVec 8) :=
  let size := t.desc.elemSize
  t.elems.zipIdx.foldl (fun l (e, k) =>
    if e.kept == 0 then l else writeAt l e.lds (slice t.payload (k * size) e.kept)) lds

/-- One execution of the instruction on a transfer in flight (`resume_tensor_dma_state`): nothing
after an outcome other than complete or unavailable; else the access loop, then on completion the
load's LDS write (once).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:977-1039 @ e74d2436 -/
def resume (t : Dma) (m : MemSys) : Dma × MemSys :=
  if t.outcome != .complete && t.outcome != .unavailable then (t, m)
  else
    let (t, vm) := passLoop (t.elems.size - t.next + 1) t m.vm
    let m := { m with vm }
    if t.outcome != .complete || t.committed then (t, m)
    else
      let lds := if t.store then m.lds else commitLds t m.lds
      ({ t with committed := true }, { m with lds })

/-- Executions until the transfer is not `unavailable` (the issue boundary's `vmRetry` steps),
at most `steps`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1132-1140 @ e74d2436 -/
def retry : Nat → Dma → MemSys → Dma × MemSys
  | 0, t, m => (t, m)
  | steps + 1, t, m =>
    let (t, m) := resume t m
    if t.outcome == .unavailable then retry steps t m else (t, m)

end RjIsa.Mem.Cdna5.Tensor
