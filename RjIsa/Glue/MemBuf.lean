-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemScalar
import RjIsa.Glue.MemVector

/-!
# Memory glue: MUBUF addresses (U-ADDR BUF)

`mubuf_calculate_addresses` on GFX9/CDNA (cdna4): read phase (`mubufInputsP`: EXEC, workgroup
and wave ids, the buffer resource, SOFFSET, the index/offset VGPRs) and pure address phase
(`mubufAddresses`).

* The resource is the four selectors `SRSRC*4 ..` (`read_buffer_resource`, which needs the
  complete range to resolve); SOFFSET is an inline constant's raw value or a scalar register
  (`buffer_scalar_offset`). Either failing rejects the request.
* A raw (non-format) access to a resource with `DATA_FORMAT = 0` and no `ADD_TID_ENABLE` is
  rejected (unbound resource).
* Lane `l`'s offset from the base is `gfx9_buffer_lane_offset` (ADD_TID, the swizzled layout,
  SOFFSET last); lanes failing `gfx9_buffer_elems_in_range` leave `lane_mask` with address 0, and
  multi-dword raw accesses clamp per element (`element_lane_masks`).
* The address is the canonical form of `base + offset` (`buffer_virtual_address`).

`MubufFields` holds the encoding fields (`MubufMachineInst`).
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- The MUBUF encoding fields (`MubufMachineInst`, cdna4). -/
structure MubufFields where
  offset : Nat
  offen : Nat
  idxen : Nat
  sc0 : Nat
  sc1 : Nat
  lds : Nat
  nt : Nat
  op : Nat
  vaddr : Nat
  vdata : Nat
  srsrc : Nat
  acc : Nat
  soffset : Nat
  deriving Repr, Inhabited

/-- `gfx9_mubuf_is_format_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:131 @ e74d2436 -/
def gfx9MubufIsFormatOp (op : Nat) : Bool := op ≤ 15 || op == 38 || op == 39

/-- `Gfx9BufferResource`: the V# fields that shape the address.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:134-156 @ e74d2436 -/
structure Gfx9BufferResource where
  stride : Nat
  swizzleEnable : Bool
  addTidWhenIndexed : Bool
  dataFormat : Nat
  indexStride : Nat
  addTidEnable : Bool
  deriving Repr, Inhabited

def gfx9BufferResource (f : IsaFamily) (srd1 srd3 : BitVec 32) : Gfx9BufferResource :=
  let addTid := srd3.getLsbD 23
  let swizzle := srd1.getLsbD 31
  { stride := (srd1.toNat >>> 16) % 0x4000
    swizzleEnable := swizzle && (f == .cdna1 || addTid)
    addTidWhenIndexed := f == .cdna1 || swizzle
    dataFormat := (srd3.toNat >>> 15) % 16
    indexStride := 8 * 2 ^ ((srd3.toNat >>> 21) % 4)
    addTidEnable := addTid }

/-- `gfx9_buffer_lane_offset`: lane `lane`'s byte offset from the V# base.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:159,167-186 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:113-116 @ e74d2436 -/
def gfx9BufferLaneOffset (srd : Gfx9BufferResource) (idxen formatOp : Bool)
    (index offsetPart soffset : BitVec 32) (lane : Nat) : BitVec 64 :=
  let addLane := srd.addTidEnable && (srd.addTidWhenIndexed || !idxen)
  let index := if addLane then index + BitVec.ofNat 32 lane else index
  let stride := if addLane && !formatOp then (srd.dataFormat * 2 ^ 14 + srd.stride) % 2 ^ 32
    else srd.stride
  if !srd.swizzleEnable then
    BitVec.ofNat 64 (index.toNat * stride + offsetPart.toNat + soffset.toNat)
  else
    let indexMsb := index.toNat / srd.indexStride
    let indexLsb := index.toNat % srd.indexStride
    let offsetMsb := offsetPart.toNat / 4
    let offsetLsb := offsetPart.toNat % 4
    BitVec.ofNat 64 ((indexMsb * stride + offsetMsb * 4) * srd.indexStride + indexLsb * 4 +
      offsetLsb + soffset.toNat)

/-- `gfx9_buffer_elems_in_range`: how many leading elements of a lane's access pass the range
check.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:215-228 @ e74d2436 -/
def gfx9BufferElemsInRange (addTidEnable idxen : Bool) (stride numRecords index byteOffset : Nat)
    (elemSize numElems : Nat) : Nat :=
  if addTidEnable && !idxen then numElems
  else if idxen && stride != 0 then (if index < numRecords then numElems else 0)
  else if numRecords ≤ byteOffset then 0
  else min numElems ((numRecords - byteOffset) / elemSize)

/-- What `mubuf_calculate_addresses` reads; `words` or `soffset` is `none` when it does not
resolve. -/
structure MubufInputs where
  exec : BitVec 64
  lanes : Nat
  wgId : Nat
  wfId : Nat
  words : Option (Vector (BitVec 32) 4) := none
  soffset : Option (BitVec 32) := none
  index : Nat → BitVec 32 := fun _ => 0
  voffset : Nat → BitVec 32 := fun _ => 0

/-- `buffer_scalar_offset` (outside RDNA1): an inline constant's raw low dword, or a scalar
register.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:96-105 @ e74d2436 -/
def bufferScalarOffsetP (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 32)) :=
  match resolveSrcScalarStatically sel with
  | some v => pure (some (lo32 v))
  | none => tryReadScalarSelectorP c sel

/-- `read_buffer_resource` (outside RDNA/CDNA5's split SGPR/VCC descriptor): the complete
four-selector range must resolve; each dword reads like `read_scalar_selector` (the SGPR-region
fast path reads the same words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:40-67 @ e74d2436 -/
def readBufferResourceP (c : WaveConfig) (sel : Nat) : Rd (Option (Vector (BitVec 32) 4)) := do
  match ← resolveScalarRegisterRangeP c sel 4 with
  | none => pure none
  | some _ =>
    let w0 ← readScalarSelectorP c sel
    let w1 ← readScalarSelectorP c (sel + 1)
    let w2 ← readScalarSelectorP c (sel + 2)
    let w3 ← readScalarSelectorP c (sel + 3)
    pure (some #v[w0, w1, w2, w3])

/-- The read phase: EXEC, ids, the resource, SOFFSET, then the VGPRs (`read_buffer_address_registers`:
one region of `idxen + offen` registers, index first). A failed resource or SOFFSET read stops.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:407-420 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:431-466,523-525 @ e74d2436 -/
def mubufInputsP (c : WaveConfig) (i : MubufFields) : Rd MubufInputs := do
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let base : MubufInputs := { exec, lanes := c.lanes, wgId := wg.toNat, wfId := wf.toNat }
  match ← readBufferResourceP c (i.srsrc * 4) with
  | none => pure base
  | some words =>
    match ← bufferScalarOffsetP c i.soffset with
    | none => pure { base with words := some words }
    | some so =>
      let idxen := i.idxen != 0
      let offen := i.offen != 0
      let n := if idxen && offen then 2 else 1
      let index ← if idxen then regionLanesP c i.vaddr n exec 0 else pure fun _ => 0
      let voffset ← if offen then regionLanesP c i.vaddr n exec (if idxen then 1 else 0)
        else pure fun _ => 0
      pure { base with words := some words, soffset := some so, index, voffset }

/-- Lane `l`'s range check and address: `none` out of range, else the canonical address; and how
many elements are in range. -/
def mubufLane (f : IsaFamily) (i : MubufFields) (words : Vector (BitVec 32) 4) (so : BitVec 32)
    (inp : MubufInputs) (d : VectorReq) (l : Nat) : Nat × BitVec 64 :=
  let srd1 := words[1]
  let srd := gfx9BufferResource f srd1 words[3]
  let idxen := i.idxen != 0
  let index := if idxen then inp.index l else 0
  let voffset := if i.offen != 0 then inp.voffset l else 0
  let offsetPart := voffset + BitVec.ofNat 32 i.offset
  let total := gfx9BufferLaneOffset srd idxen (gfx9MubufIsFormatOp i.op) index offsetPart so l
  -- MI100's raw-offset exception (`cdna1_raw`) is CDNA1 only.
  let cdna1Raw := f == .cdna1 && !idxen && !srd.swizzleEnable && !srd.addTidEnable
  let inRange := gfx9BufferElemsInRange srd.addTidEnable idxen srd.stride words[2].toNat
    index.toNat (offsetPart.toNat + (if cdna1Raw then 0 else so.toNat)) d.elemSize d.numElems
  let base := pack (srd1 &&& 0xFFFF) words[0]
  (inRange, bufferVirtualAddress (base + total))

/-- The address phase of `mubuf_calculate_addresses` (GFX9/CDNA) on the values read.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:431-566 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:189-198,234-245 @ e74d2436 -/
def mubufAddresses (f : IsaFamily) (i : MubufFields) (inp : MubufInputs) (d : VectorReq) :
    VectorReq :=
  let d := { d with laneMask := inp.exec, execMask := inp.exec, wfSize := inp.lanes,
                    wgId := inp.wgId, wfId := inp.wfId }
  match inp.words, inp.soffset with
  | some words, some so =>
    let srd := gfx9BufferResource f words[1] words[3]
    let formatOp := gfx9MubufIsFormatOp i.op
    if !formatOp && srd.dataFormat == 0 && !srd.addTidEnable then rejectVectorMemoryAccess d
    else
      let perElement := d.numElems > 1 && d.atomicOp == .none && !formatOp
      let active (l : Nat) := l < inp.lanes && inp.exec.getLsbD l
      let lane (l : Nat) := mubufLane f i words so inp d l
      let inRange (l : Nat) := if perElement then (lane l).1 != 0 else (lane l).1 == d.numElems
      let oob := (List.range 64).foldl (fun m l =>
        if active l && !inRange l then m ||| BitVec.twoPow 64 l else m) 0
      let elementLaneMasks := if perElement then
          (Array.range d.numElems).map fun e => (List.range 64).foldl (fun m l =>
            if active l && (lane l).1 ≤ e then m &&& ~~~(BitVec.twoPow 64 l) else m) inp.exec
        else #[]
      let base := pack (words[1] &&& 0xFFFF) words[0]
      let d := if srd.swizzleEnable then
          { d with scratchSwizzle := true, scratchLaneMask := inp.exec,
                   scratchAddrStride := 4 * srd.indexStride,
                   scratchAddrBaseOffset := (base.toNat + so.toNat) % 4 }
        else d
      { d with
        laneMask := inp.exec &&& ~~~oob
        elementLaneMasks
        perLaneAddr := Vector.ofFn fun l =>
          if active l then (if inRange l then (lane l).2 else 0) else d.perLaneAddr[l] }
  | _, _ => rejectVectorMemoryAccess d

/-- `mubuf_calculate_addresses` (cdna4 and the other GFX9/CDNA families; RDNA is not ported).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:29-32 @ e74d2436 -/
def mubufCalculateAddressesP (c : WaveConfig) (i : MubufFields) (d : VectorReq) : Rd VectorReq :=
  (mubufAddresses c.family i · d) <$> mubufInputsP c i

end RjIsa.Glue.Mem
