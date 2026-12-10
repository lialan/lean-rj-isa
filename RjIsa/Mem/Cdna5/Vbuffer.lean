-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Vds

/-!
# cdna5 VBUFFER bodies

The gfx1250 buffer forms of family MEM_VBUFFER (`generated/cdna5/vbuffer_exec.cpp`). Every body
hands a `GLOBAL_MEM` request to the memory pipeline: loads `LOADCNT`, stores `STORECNT`, atomics
`LOADCNT` when TH[0] asks for the old value (`is_load`) and `STORECNT` otherwise; the MTYPE is
`mtype_from_flags_gfx12(scope, th)`, `non_temporal` stays 0. VDATA resolves under `Dst` (also for
the stores, `generated/cdna5/vbuffer.cpp`), VADDR under `Src0`.

The address calculation is `mubuf_calculate_addresses` (`calculateP`): the V# at the RSRC
selector (`readBufferResourceP`; unreadable: the request is rejected, no lane requests traffic);
a V# whose TYPE is not 0 empties EXEC (the access is ignored); SOFFSET (`readSregM0P`: a selector
above M0 reports `UnimplementedInstruction` and rejects the request, the body still hands it over);
a negative IOFFSET drops every lane; then one bound check for a full-EXEC linear single-element
access, else the per-lane path (`laneAddress`): swizzled addresses, or the raw/structured range
checks with the raw-vector crossing rule, per-element lane masks, and address 0 for a lane with no
element in range.

The store payloads read VDATA through the compute unit (`RjIsa.Glue.Mem.dsPayloadP`,
`dsBytePayloadP`; the dword stores' region path, taken when the wave's allocation holds the tuple,
reads the same values) on the lanes of the request's EXEC mask after the address calculation.
-/

namespace RjIsa.Mem.Cdna5.Vbuffer

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand RjIsa.Mem.Cdna5
open RjIsa.Glue.Mem (dsPayloadP dsBytePayloadP regionLanesP)
open RjIsa.Mem.Cdna5.Vds (Fp regs active)

/-- `VbufferMachineInst` (the fields the bodies read).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:107-125 @ e74d2436 -/
structure Fields where
  soffset : Nat
  vdata : Nat
  rsrc : Nat
  scope : Nat
  th : Nat
  offen : Bool
  idxen : Bool
  vaddr : Nat
  ioffset : Nat
  deriving Repr

/-- The fields of a VBUFFER instruction's three words. -/
def Fields.ofInst (i : Inst) : Fields :=
  { soffset := fieldAt i 0 0 7, vdata := fieldAt i 1 0 8, rsrc := fieldAt i 1 9 9,
    scope := fieldAt i 1 18 2, th := fieldAt i 1 20 3, offen := fieldAt i 1 30 1 == 1,
    idxen := fieldAt i 1 31 1 == 1, vaddr := fieldAt i 2 0 8, ioffset := fieldAt i 2 8 24 }

/-- `kBufferOffsetMask`: the 45-bit combined offset.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:28 @ e74d2436 -/
def offsetMod : Nat := 2 ^ 45

/-- `byte_range_exceeds`: a negative offset, or `size` bytes from it pass `bound`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:101-107 @ e74d2436 -/
def byteRangeExceeds (offset : Int) (size bound : Nat) : Bool :=
  offset < 0 || bound < offset.toNat || bound - offset.toNat < size

/-- `swizzled_buffer_offset`: 45-bit combined offset, indexes in groups of 32, 16-byte swizzle
elements.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:84-98 @ e74d2436 -/
def swizzledBufferOffset (index stride voffset : Nat) (ioffset : Int) (soffset : Nat) : Nat :=
  let total := (BitVec.ofInt 64 (voffset + ioffset + soffset)).toNat % offsetMod
  ((index / 32) * stride + (total / 16) * 16) * 32 + (index % 32) * 16 + total % 16

/-- `reject_vector_memory_access`: no lane requests traffic, every address 0; EXEC is kept.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:728-731 @ e74d2436 -/
def reject (d : VectorReq) : VectorReq := { d with laneMask := 0, perLaneAddr := Vector.replicate 64 0 }

/-- One EXEC lane of the per-lane path (`esz`-byte elements, `ne` of them): its address, whether
it requests traffic, and the elements out of bounds. A swizzled lane always requests traffic.
Otherwise the lane is in range when the whole access is inside `NUM_RECORDS` (and, with
`OOB_SELECT`, its record inside `STRIDE`); else each element is checked, a raw multi-dword access
crossing the end keeping a dword only when its end plus 4 bytes is inside, and a lane with no
element in range has address 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:436-483 @ e74d2436 -/
def laneAddress (r : Resource) (idxen : Bool) (esz ne so : Nat) (ioff : Int)
    (index voffset : Nat) : BitVec 64 × Bool × List Nat :=
  if r.swizzle then
    (r.base + BitVec.ofNat 64 (swizzledBufferOffset index r.stride voffset ioff so), true, [])
  else
    let logical : Int := index * r.stride + voffset + ioff
    let addr := r.base + BitVec.ofNat 64 so + BitVec.ofNat 64 ((BitVec.ofInt 64 logical).toNat % offsetMod)
    let record : Int := so + voffset + ioff
    let total : Int := so + logical
    let crosses := byteRangeExceeds total (esz * ne) r.numRecords
    if !crosses && (!r.oobSelect || !byteRangeExceeds record (esz * ne) r.stride) then
      (addr, true, [])
    else
      let cbs := esz + (if !idxen && esz == 4 && 1 < ne && crosses then 4 else 0)
      let oob (e : Nat) : Bool :=
        byteRangeExceeds (total + e * esz) cbs r.numRecords ||
          (r.oobSelect && byteRangeExceeds (record + e * esz) esz r.stride)
      let dropped := (List.range ne).filter oob
      let any := dropped.length < ne
      (if any then addr else 0, any, dropped)

/-- A mask of the lanes below `n` that satisfy `p`. -/
def maskOf (n : Nat) (p : Nat → Bool) : BitVec 64 :=
  (List.range n).foldl (fun m l => if p l then m ||| BitVec.twoPow 64 l else m) 0

/-- The address phase after the V# and SOFFSET reads: a negative IOFFSET drops every lane and
element; a full-EXEC linear single-element access (`offen`, no index, no swizzle) has one bound
(`NUM_RECORDS`, at most `STRIDE` with `OOB_SELECT`) for the 32 or 64 lanes; otherwise the
per-lane path, with per-element lane masks unless swizzled.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:376-484 @ e74d2436 -/
def addresses (c : WaveConfig) (f : Fields) (r : Resource) (so : Nat) (ioff : Int)
    (exec : BitVec 64) (index voff : Nat → BitVec 32) (d : VectorReq) : VectorReq :=
  if ioff < 0 then { d with elementLaneMasks := Array.replicate d.numElems 0, laneMask := 0 }
  else if d.numElems == 1 && !r.swizzle && !f.idxen && f.offen &&
      (exec == 0xFFFFFFFF || exec == BitVec.allOnes 64) then
    let bias := so + ioff.toNat
    let bound := if r.oobSelect then min r.numRecords r.stride else r.numRecords
    let lanes := if exec == 0xFFFFFFFF then 32 else 64
    if bias ≤ bound && d.elemSize ≤ bound - bias then
      let limit := min (bound - bias - d.elemSize) 0xFFFFFFFF
      let valid (l : Nat) : Bool := (voff l).toNat ≤ limit
      let mask := maskOf lanes valid
      let b := r.base + BitVec.ofNat 64 bias
      { d with laneMask := mask, elementLaneMasks := #[mask]
               perLaneAddr := Vector.ofFn fun l =>
                 if l.val < lanes then (if valid l then b + (voff l).setWidth 64 else 0)
                 else d.perLaneAddr[l] }
    else
      { d with laneMask := 0, elementLaneMasks := #[0]
               perLaneAddr := Vector.ofFn fun l => if l.val < lanes then 0 else d.perLaneAddr[l] }
  else
    let res (l : Nat) := laneAddress r f.idxen d.elemSize d.numElems so ioff
      (if f.idxen then (index l).toNat else 0) (if f.offen then (voff l).toNat else 0)
    let act := active c exec
    { d with
      laneMask := maskOf c.lanes fun l => act l && (res l).2.1
      elementLaneMasks := if r.swizzle then #[] else
        (Array.range d.numElems).map fun e => exec &&& ~~~maskOf c.lanes fun l =>
          act l && (res l).2.2.contains e
      perLaneAddr := Vector.ofFn fun l => if act l then (res l).1 else d.perLaneAddr[l] }

/-- `mubuf_calculate_addresses` (`init_vector_mem_state` first): the request and whether SOFFSET
reported `UnimplementedInstruction`. The address VGPRs are one region of `idxen + offen`
registers from VADDR (index first) read under EXEC through the compute unit
(`read_buffer_address_registers`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:341-384 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:407-420 @ e74d2436 -/
def calculateP (c : WaveConfig) (f : Fields) (d : VectorReq) : Rd (VectorReq × Bool) := do
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let d := { d with
    laneMask := exec, execMask := exec, wfSize := c.lanes, wgId := wg.toNat, wfId := wf.toNat }
  match ← readBufferResourceP c f.rsrc with
  | none => pure (reject d, false)
  | some w =>
    let r := decodeResource w[0] w[1] w[2] w[3]
    if r.type != 0 then pure ({ d with execMask := 0, laneMask := 0, elementLaneMasks := #[] }, false)
    else
      let (so, err) ← if hasSmemOffset f.soffset then readSregM0P c f.soffset
        else pure (some 0, false)
      match so with
      | none => pure (reject d, err)
      | some so =>
        let vbase ← if f.idxen || f.offen then vgprBaseP f.vaddr .src0 else pure 0
        let n := if f.idxen && f.offen then 2 else 1
        let index ← if f.idxen then regionLanesP c vbase n exec 0 else pure fun _ => 0
        let voff ← if f.offen then regionLanesP c vbase n exec (if f.idxen then 1 else 0)
          else pure fun _ => 0
        pure (addresses c f r so.toNat (signedIoffset f.ioffset) exec index voff d, false)

/-- `acquire_data<VectorMemState>(GLOBAL_MEM)` with the element shape, the counter and the MTYPE. -/
def req (f : Fields) (esz ne : Nat) (load : Bool) (wc : RjIsa.WaitCounterType) : VectorReq :=
  { VectorReq.init .global with
    elemSize := esz, numElems := ne, isLoad := load, waitCounterType := wc,
    mtype := mtypeFromFlagsGfx12 f.scope f.th }

/-- The request handed over, with the SOFFSET error report. -/
def finish (d : VectorReq) (err : Bool) : Res :=
  { result := { writes := unimplementedIf err }, req := some (.global d) }

/-! ## Shapes -/

/-- A load of `ne` elements of `esz` bytes into VDATA (`flags`: sign extension, d16 half).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vbuffer_exec.cpp:29-157 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vbuffer_exec.cpp:359-461 @ e74d2436 -/
def load (esz ne : Nat) (flags : VectorReq → VectorReq) : MemFn := fun c i => do
  let f := Fields.ofInst i
  let dst ← liftRd (vgprBaseP f.vdata .dst)
  let (d, err) ← liftRd (calculateP c f (flags { req f esz ne true .loadcnt with dstRegBase := some dst }))
  pure (finish d err)

/-- A store of `ne` elements of `esz` bytes (`esz * ne / 4` dwords of VDATA).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vbuffer_exec.cpp:211-357 @ e74d2436 -/
def store (esz ne : Nat) : MemFn := fun c i => do
  let f := Fields.ofInst i
  let (d, err) ← liftRd (calculateP c f (req f esz ne false .storecnt))
  let r ← liftRd (vgprBaseP f.vdata .dst)
  let bytes ← liftRd (dsPayloadP c (regs r (esz * ne / 4)) d.execMask)
  pure (finish { d with storeData := bytes } err)

/-- A byte or short store: `esz` bytes of VDATA from byte `shift` (the `d16_hi` forms: 2).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vbuffer_exec.cpp:159-209 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vbuffer_exec.cpp:463-515 @ e74d2436 -/
def storeBytes (esz shift : Nat) : MemFn := fun c i => do
  let f := Fields.ofInst i
  let (d, err) ← liftRd (calculateP c f (req f esz 1 false .storecnt))
  let r ← liftRd (vgprBaseP f.vdata .dst)
  let bytes ← liftRd (dsBytePayloadP c r shift esz d.execMask)
  pure (finish { d with storeData := bytes } err)

/-- An atomic `op` on one `esz`-byte element: `dst_reg_base` VDATA always, `is_load` and the
counter from TH[0], the `fp` fields, the payload the `n` dwords of VDATA (`cmpswap`: 2 or 4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vbuffer_exec.cpp:517-1723 @ e74d2436 -/
def atomic (op : AtomicOp) (esz n : Nat) (fp : Fp) : MemFn := fun c i => do
  let f := Fields.ofInst i
  let ret := gfx12AtomicReturns f.th
  let dst ← liftRd (vgprBaseP f.vdata .dst)
  let mode ← liftRd (getCell .mode)
  let (d, err) ← liftRd (calculateP c f (fp.apply mode
    { req f esz 1 ret (if ret then .loadcnt else .storecnt) with
      dstRegBase := some dst, atomicOp := op }))
  let bytes ← liftRd (dsPayloadP c (regs dst n) d.execMask)
  pure (finish { d with storeData := bytes } err)

#guard byteRangeExceeds (-1) 0 100 && !byteRangeExceeds 96 4 100 && byteRangeExceeds 97 4 100 &&
  byteRangeExceeds 101 0 100
#guard swizzledBufferOffset 33 64 20 0 0 == (64 + 16) * 32 + 16 + 4

end RjIsa.Mem.Cdna5.Vbuffer
