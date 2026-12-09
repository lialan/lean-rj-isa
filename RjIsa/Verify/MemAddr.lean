-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemSmem
import RjIsa.Glue.MemFlat
import RjIsa.Glue.MemDs
import RjIsa.Glue.MemBuf

/-!
# Per-lane address formulas (U-ADDR, `docs/memory.md`)

One theorem per encoding group of the memory pilot, on the address phase of its glue:

* SMEM (`smemCalculateAddressP`, non-buffer ops): the dword-aligned base pair plus the aligned
  signed 21-bit immediate (`smemCalculateAddress_imm`), and with SOE plus the aligned SOFFSET
  register (`smemCalculateAddress_soe`).
* FLAT (`flatAddresses`): an EXEC lane's address is `flatLaneAddress` (`flatAddresses_lane`);
  GLOBAL with SADDR is `saddr + zext(vaddr) + sext13(offset)` (`flatAddresses_global_saddr`) and
  GLOBAL without SADDR `vaddr64 + sext13(offset)` (`flatAddresses_global_vaddr`).
* DS (`dsAddresses`): `lds_base + u32(addr + offset1:offset0)` (`dsAddresses_lane`).
* MUBUF (`mubufAddresses`): an EXEC lane in range of a bound resource is the canonical
  `base + gfx9_buffer_lane_offset` (`mubufAddresses_lane`, `mubufLane_addr`); unswizzled, without
  ADD_TID, OFFEN and not IDXEN this is `base + (voffset + offset) + soffset`
  (`mubufAddresses_offen`).
-/

namespace RjIsa.Verify.Mem

open RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem

variable {c : WaveConfig}

/-! ## SMEM -/

theorem smemCalculateAddress_imm (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (base : BitVec 64) (himm : i.imm ≠ 0) (hsoe : i.soffsetEn = 0)
    (hop : gfx9SmemIsBufferOp i.op = false)
    (hb : (tryReadScalarSelector64P c (smemBaseSelector c i)).run g = some base) :
    (smemCalculateAddressP c i d).run g =
      (some ((base &&& ~~~3) + ((BitVec.ofNat 21 i.offset).signExtend 64 &&& ~~~3)), d) := by
  simp only [smemCalculateAddressP, Rd.run_bind, hb]
  simp [himm, hsoe, hop]

theorem smemCalculateAddress_soe (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (base : BitVec 64) (rv : BitVec 32) (himm : i.imm ≠ 0) (hsoe : i.soffsetEn ≠ 0)
    (hop : gfx9SmemIsBufferOp i.op = false) (hscratch : smemIsScratchOp i.op = false)
    (hb : (tryReadScalarSelector64P c (smemBaseSelector c i)).run g = some base)
    (hr : (tryReadScalarSelectorP c i.soffset).run g = some rv) :
    (smemCalculateAddressP c i d).run g =
      (some ((base &&& ~~~3) + ((BitVec.ofNat 21 i.offset).signExtend 64 &&& ~~~3) +
        (rv.setWidth 64 &&& ~~~3)), d) := by
  simp only [smemCalculateAddressP, Rd.run_bind, hb]
  simp [himm, hsoe, hop, hscratch, hr]

/-! ## FLAT -/

theorem flatAddresses_lane (i : FlatFields) (inp : FlatInputs) (d : VectorReq) (s : BitVec 64)
    (l : Fin 64) (hs : inp.saddr = some s) (hl : l.val < inp.lanes)
    (he : inp.exec.getLsbD l = true) :
    (flatAddresses i inp d).perLaneAddr[l] = (flatLaneAddress i inp s l).1 := by
  simp [flatAddresses, hs, hl, he]

theorem flatAddresses_global_saddr (i : FlatFields) (inp : FlatInputs) (d : VectorReq)
    (s : BitVec 64) (l : Fin 64) (hseg : i.seg = 2) (hsa : i.saddr ≠ 0x7F)
    (hs : inp.saddr = some s) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (flatAddresses i inp d).perLaneAddr[l] = s + (inp.v0 l).setWidth 64 +
      (BitVec.ofNat 13 (i.offset % 4096 + (i.pad12 % 2) * 4096)).signExtend 64 := by
  rw [flatAddresses_lane i inp d s l hs hl he]
  simp [flatLaneAddress, flatOffset, hseg, hsa]

theorem flatAddresses_global_vaddr (i : FlatFields) (inp : FlatInputs) (d : VectorReq)
    (l : Fin 64) (hseg : i.seg = 2) (hsa : i.saddr = 0x7F) (hs : inp.saddr = some 0)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (flatAddresses i inp d).perLaneAddr[l] = pack (inp.v1 l) (inp.v0 l) +
      (BitVec.ofNat 13 (i.offset % 4096 + (i.pad12 % 2) * 4096)).signExtend 64 := by
  rw [flatAddresses_lane i inp d 0 l hs hl he]
  simp [flatLaneAddress, flatOffset, hseg, hsa]

/-! ## DS -/

theorem dsAddresses_lane (i : DsFields) (inp : DsInputs) (d : VectorReq) (l : Fin 64)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (dsAddresses i inp d).perLaneAddr[l] = inp.ldsBase.setWidth 64 +
      (inp.addr l + BitVec.ofNat 32 ((i.offset1 % 256) * 256 + i.offset0 % 256)).setWidth 64 := by
  simp [dsAddresses, dsAddress, hl, he]

/-! ## MUBUF -/

/-- The address of an EXEC lane in range of a bound resource (the raw-access rejection does not
apply) for a single-element access: `mubufLane`'s address. -/
theorem mubufAddresses_lane (f : IsaFamily) (i : MubufFields) (inp : MubufInputs)
    (d : VectorReq) (words : Vector (BitVec 32) 4) (so : BitVec 32) (l : Fin 64)
    (hw : inp.words = some words) (hso : inp.soffset = some so)
    (hbound : (!gfx9MubufIsFormatOp i.op &&
      (gfx9BufferResource f words[1] words[3]).dataFormat == 0 &&
      !(gfx9BufferResource f words[1] words[3]).addTidEnable) = false)
    (hn : d.numElems = 1) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hin : (mubufLane f i words so inp d.elemSize 1 l).1 = 1) :
    (mubufAddresses f i inp d).perLaneAddr[l] = (mubufLane f i words so inp d.elemSize 1 l).2 := by
  simp only [mubufAddresses, hw, hso, hbound, Bool.false_eq_true, ↓reduceIte, hn]
  simp [hl, he, hin]

/-- `mubufLane`'s address: the canonical `base + gfx9_buffer_lane_offset`. -/
theorem mubufLane_addr (f : IsaFamily) (i : MubufFields) (inp : MubufInputs)
    (words : Vector (BitVec 32) 4) (so : BitVec 32) (e n l : Nat) :
    (mubufLane f i words so inp e n l).2 =
      bufferVirtualAddress (pack (words[1] &&& 0xFFFF) words[0] +
        gfx9BufferLaneOffset (gfx9BufferResource f words[1] words[3]) (i.idxen != 0)
          (gfx9MubufIsFormatOp i.op) (if i.idxen != 0 then inp.index l else 0)
          ((if i.offen != 0 then inp.voffset l else 0) + BitVec.ofNat 32 i.offset) so l) := rfl

/-- Unswizzled, without ADD_TID, OFFEN and not IDXEN: `base + (voffset + offset) + soffset`. -/
theorem mubufAddresses_offen (f : IsaFamily) (i : MubufFields) (inp : MubufInputs)
    (d : VectorReq) (words : Vector (BitVec 32) 4) (so : BitVec 32) (l : Fin 64)
    (hw : inp.words = some words) (hso : inp.soffset = some so)
    (hbound : (!gfx9MubufIsFormatOp i.op &&
      (gfx9BufferResource f words[1] words[3]).dataFormat == 0 &&
      !(gfx9BufferResource f words[1] words[3]).addTidEnable) = false)
    (hn : d.numElems = 1) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hin : (mubufLane f i words so inp d.elemSize 1 l).1 = 1) (hidx : i.idxen = 0)
    (hoff : i.offen ≠ 0) (hsw : (gfx9BufferResource f words[1] words[3]).swizzleEnable = false)
    (htid : (gfx9BufferResource f words[1] words[3]).addTidEnable = false) :
    (mubufAddresses f i inp d).perLaneAddr[l] =
      bufferVirtualAddress (pack (words[1] &&& 0xFFFF) words[0] +
        BitVec.ofNat 64 ((inp.voffset l + BitVec.ofNat 32 i.offset).toNat + so.toNat)) := by
  rw [mubufAddresses_lane f i inp d words so l hw hso hbound hn hl he hin, mubufLane_addr]
  simp [gfx9BufferLaneOffset, hidx, hoff, hsw, htid]

end RjIsa.Verify.Mem
