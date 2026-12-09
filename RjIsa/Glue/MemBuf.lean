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

The encoding fields and the read-phase values are `RjIsa.Mem.MubufFields` and
`RjIsa.Mem.MubufInputs` (`RjIsa/Mem/Fields.lean`); the MTBUF fields are `RjIsa.Mem.MtbufFields`
(below).

MTBUF (`mtbufCalculateAddressesP`) is the MUBUF calculation of a format opcode. The rest of the
group's shared behaviour (U-ADDR BUF):

* `prepareBufferFormatP`: `prepare_buffer_format`'s reads (EXEC, whether the V# selectors
  resolve, V# word 3), then U-BUFFMT's pure `RjIsa.Mem.BufFmt.prepare`; `withPrep` writes its
  request fields;
* store payloads: `perRegStoreDataP` (dword stores and atomics, one register at a time),
  `partStoreDataP` (byte and short stores, a byte range of one register), `formatStoreDataP`
  (`capture_buffer_format_store`);
* `fpDenormModeP`: the MODE denormal fields the FP atomics copy into the request.
-/

namespace RjIsa.Mem

/-- The MTBUF encoding fields (`MtbufMachineInst`, cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:86-102 @ e74d2436 -/
structure MtbufFields where
  offset : Nat
  offen : Nat
  idxen : Nat
  sc0 : Nat
  op : Nat
  dfmt : Nat
  nfmt : Nat
  vaddr : Nat
  vdata : Nat
  srsrc : Nat
  sc1 : Nat
  nt : Nat
  acc : Nat
  soffset : Nat
  deriving Repr, Inhabited

end RjIsa.Mem

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- `gfx9_mubuf_is_format_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:131 @ e74d2436 -/
def gfx9MubufIsFormatOp (op : Nat) : Bool := op ≤ 15 || op == 38 || op == 39

/-- `gfx9_buffer_resource`: the V# fields of words 1 and 3 (`RjIsa.Mem.Gfx9BufferResource`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:143-155 @ e74d2436 -/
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

/-- Lane `l`'s range check and address for `numElems` elements of `elemSize` bytes: how many
elements are in range, and the canonical address.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:526-566 @ e74d2436 -/
def mubufLane (f : IsaFamily) (i : MubufFields) (words : Vector (BitVec 32) 4) (so : BitVec 32)
    (inp : MubufInputs) (elemSize numElems : Nat) (l : Nat) : Nat × BitVec 64 :=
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
    index.toNat (offsetPart.toNat + (if cdna1Raw then 0 else so.toNat)) elemSize numElems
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
      let lane (l : Nat) := mubufLane f i words so inp d.elemSize d.numElems l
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

/-! ## MTBUF addresses -/

/-- The MUBUF fields of an MTBUF instruction for the address calculation: the same address
fields, no LDS bit, and opcode 0, a MUBUF format opcode (`gfx9_mubuf_is_format_op`).

`mtbuf_calculate_addresses` is `mubuf_calculate_addresses` with the opcode's three uses fixed to
a format opcode's: `format_op = true` in `gfx9_buffer_lane_offset`, the all-or-nothing range
check (`per_element = false`), and no raw DATA_FORMAT 0 rejection. Its only other difference is
that it leaves `element_lane_masks` alone (`mtbufAddresses`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:593-684 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:430-584 @ e74d2436 -/
def mtbufAsMubuf (i : MtbufFields) : MubufFields :=
  { offset := i.offset, offen := i.offen, idxen := i.idxen, sc0 := i.sc0, sc1 := i.sc1, lds := 0,
    nt := i.nt, op := 0, vaddr := i.vaddr, vdata := i.vdata, srsrc := i.srsrc, acc := i.acc,
    soffset := i.soffset }

/-- The address phase of `mtbuf_calculate_addresses` (GFX9/CDNA): `mubufAddresses` of the format
opcode, with the request's `element_lane_masks` kept (MUBUF clears them).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:593-684 @ e74d2436 -/
def mtbufAddresses (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs) (d : VectorReq) :
    VectorReq :=
  { mubufAddresses f (mtbufAsMubuf i) inp d with elementLaneMasks := d.elementLaneMasks }

/-- `mtbuf_calculate_addresses` (cdna4 and the other GFX9/CDNA families; RDNA is not ported): the
MUBUF read phase of the same fields, then `mtbufAddresses`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:34-37 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:593-684 @ e74d2436 -/
def mtbufCalculateAddressesP (c : WaveConfig) (i : MtbufFields) (d : VectorReq) : Rd VectorReq :=
  (mtbufAddresses c.family i · d) <$> mubufInputsP c (mtbufAsMubuf i)

/-! ## Buffer formats -/

/-- `buffer_resource_range_is_backed`: the four selectors of a V# resolve; on RDNA and CDNA5 the
descriptor at selector 104 is checked as two pairs (SGPRs and VCC).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:40-52 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:155-158 @ e74d2436 -/
def bufferResourceRangeIsBackedP (c : WaveConfig) (sel : Nat) : Rd Bool := do
  let f := c.family
  if (f == .rdna1 || f == .rdna2 || f == .rdna3 || f == .rdna3_5 || f == .rdna4 ||
      f == .cdna5) && sel == 104 then
    let lo ← resolveScalarRegisterRangeP c sel 2
    let hi ← resolveScalarRegisterRangeP c (sel + 2) 2
    pure (lo.isSome && hi.isSome)
  else
    let r ← resolveScalarRegisterRangeP c sel 4
    pure r.isSome

/-- `rdna_buffer_resource_format`: the V# FORMAT field (six bits on RDNA3/3.5/4, seven
otherwise).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:357-361 @ e74d2436 -/
def rdnaBufferResourceFormat (f : IsaFamily) (srd3 : BitVec 32) : Nat :=
  (srd3.toNat >>> 12) &&& (if f == .rdna3 || f == .rdna3_5 || f == .rdna4 then 0x3f else 0x7f)

/-- The format numbering `prepare_buffer_format` selects: GFX9 through CDNA4, RDNA1, RDNA2, GFX11
otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:492-495 @ e74d2436 -/
def bufferFormatEncoding (f : IsaFamily) : BufFmt.Encoding :=
  if f.isCdna4OrLower then .gfx9 else if f == .rdna1 then .rdna1
  else if f == .rdna2 then .rdna2 else .gfx11

/-- `prepare_buffer_format(wf, d, resource, format, components)` (`format`: `none` for the
descriptor's, MUBUF's `-1`): the reads (EXEC, whether the resource is backed, V# word 3 once it
is) and U-BUFFMT's `RjIsa.Mem.BufFmt.prepare` on them. `isLoad` is the request's `is_load`, set by
the body before the call.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:475-551 @ e74d2436 -/
def prepareBufferFormatP (c : WaveConfig) (resource : Nat) (format : Option Nat)
    (components : Nat) (isLoad : Bool) : Rd BufFmt.Prep := do
  let exec ← execMaskP c
  let backed ← bufferResourceRangeIsBackedP c resource
  let word3 ← if backed then readScalarSelectorP c (resource + 3) else pure 0
  let f := c.family
  pure (BufFmt.prepare
    { enc := bufferFormatEncoding f, backed, word3, format, components, isLoad,
      wfSize := c.lanes, exec, rdnaFormat := rdnaBufferResourceFormat f word3,
      typeRejects := (f == .rdna3 || f == .rdna3_5 || f == .rdna4 || f == .cdna5) &&
        word3.toNat >>> 30 != 0 })

/-- The request members `prepare_buffer_format` writes (`RjIsa.Mem.BufFmt.Prep`; the ones it does
not reach keep their initializers there, as in the request).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:475-551 @ e74d2436 -/
def withPrep (p : BufFmt.Prep) (d : VectorReq) : VectorReq :=
  { d with
    bufferComponents := p.components, wfSize := p.wfSize, execMask := p.execMask,
    elemSize := p.elemSize, numElems := p.numElems, bufferFormat := BitVec.ofNat 32 p.bufferFormat,
    bufferFormatEncoding := p.encoding, bufferSelectors := BitVec.ofNat 32 p.selectors,
    decodedBufferFormat := p.decoded }

/-- The channel policy of an untyped store (`BufferStoreMissingChannel`): RDNA4 replicates X,
other families zero-fill.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:556-558 @ e74d2436 -/
def bufferStoreMissing (f : IsaFamily) : BufFmt.Missing :=
  if f == .rdna4 then .replicateFirst else .zero

/-- `capture_buffer_format_store` for a buffer store (no image state): the data tuple
`[reg, reg + registers)` (one register per component, D16 two halves each) read under
`lane_mask`, all 0 when the tuple leaves the wave's VGPR block or no lane is requested
(`read_vgpr_region`; the byte mask of a D16 tail word only drops the half the conversion does
not read), then U-BUFFMT's `captureStore`: `wf_size * elem_size` bytes, the `lane_mask` lanes'
packed texels, 0 elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/buffer_format.cpp:553-647 @ e74d2436 -/
def formatStoreDataP (c : WaveConfig) (reg : Nat) (r : BufFmt.Req) (laneMask : BitVec 64) :
    Rd (Array (BitVec 8)) := do
  let n := BufFmt.registerCount r.prep.components r.d16
  let mut regs : List (Nat → BitVec 32) := []
  for k in List.range n do
    regs := regs ++ [← regionLanesP c reg n laneMask k]
  let bytes := BufFmt.captureStore r (bufferStoreMissing c.family) laneMask
    fun l k => (regs.getD k fun _ => 0) l
  pure (bytes.map (·.toBitVec))

/-! ## Store payloads -/

/-- The payload of `count` data registers from `reg` on the lanes of `mask`, each register read
on its own (`RegisterAccess(cu).read_vgpr(reg + k, lane)`, the stores' fallback path and the
atomics' only path): a register of the wave's VGPR block reads its value, another reads 0. The
dword stores' region path (`read_vgpr_region` when the allocation holds the tuple) reads the same
words. Lane-major, `wf_size * count * 4` bytes, 0 outside `mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:878-914 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1206-1232 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943,1995-2009 @ e74d2436 -/
def perRegStoreDataP (c : WaveConfig) (reg count : Nat) (mask : BitVec 64) :
    Rd (Array (BitVec 8)) := do
  let mut regs : List (Nat → BitVec 32) := []
  for k in List.range count do
    regs := regs ++ [← regionLanesP c (reg + k) 1 mask 0]
  pure (laneMajorBytes c.lanes count mask fun k l => (regs.getD k fun _ => 0) l)

/-- The payload of a byte or short store: bytes `[off, off + size)` of data register `reg` (the
`read_vgpr` byte mask and the shift of the D16_HI forms) for the lanes of `mask`, `wf_size * size`
bytes, 0 outside `mask`; a register outside the wave's VGPR block reads 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:702-725 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:751-774 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:767-776 @ e74d2436 -/
def partStoreDataP (c : WaveConfig) (reg off size : Nat) (mask : BitVec 64) :
    Rd (Array (BitVec 8)) := do
  let v ← regionLanesP c reg 1 mask 0
  pure ((List.range c.lanes).flatMap fun l =>
    if mask.getLsbD l then ((le32 (v l)).drop off).take size else List.replicate size 0).toArray

/-! ## MODE -/

/-- A MODE denormal field: `fp_denorm_mode_f32` (`shift` 4) or `fp_denorm_mode_f16_f64`
(`shift` 6).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:711-714 @ e74d2436 -/
def fpDenormModeP (shift : Nat) : Rd Nat := do
  let m ← getCell .mode
  pure ((m.toNat >>> shift) % 4)

end RjIsa.Glue.Mem
