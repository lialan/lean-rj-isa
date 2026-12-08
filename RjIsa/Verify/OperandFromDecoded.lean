-- SPDX-License-Identifier: MIT
import RjIsa.Operand.FromDecoded
import RjIsa.Verify.Operand
import RjIsa.Verify.OperandSmoke

/-!
# Decoded operands: adapter lemmas and smoke tests

The decoder-derived path (`ofDecodedMeta`, `srcOperandsMeta`, ...) agrees with the setters path
when the setters are the decoder's; the source reads of a decoded instruction depend only on
their slice; and executable checks of the adapter on real gfx950 encodings (SOP1/SOP2 with
literals, VOP1 with SGPR, VGPR, inline and 64-bit F64 literal sources, AccVGPR reads and writes,
GPR indexing by decoded role, SDWA, op_sel byte masks, lane inline-float formats).
-/

namespace RjIsa.Operand

variable {c : WaveConfig}

/-- A decoded instruction's source reads for one lane depend only on `srcLaneSlice`. -/
theorem srcLaneReads_slice (s : WaveState c) (i : Decode.DecodedInst) (lane : Nat)
    (set : Nat → Setters) :
    (srcLaneReadsP c i lane set).run (srcLaneSlice s i lane set).get =
      (srcLaneReadsP c i lane set).run (readLoc s) := run_project s _

/-- A fieldless decoder operand is inert: it reads no state and writes nothing. -/
theorem ofDecoded_fieldless (o : Decode.Opnd) (x : Setters) (h : o.fieldless = true) :
    (Opnd.ofDecoded o x).readsValue = false ∧ (Opnd.ofDecoded o x).writable = false := by
  simp [Opnd.ofDecoded, h, Opnd.inert]

/-! ## The decoder-derived path -/

/-- The decoder-derived operand is the setters path with the decoder's setters. -/
theorem ofDecodedMeta_eq (o : Decode.Opnd) :
    Opnd.ofDecodedMeta o = Opnd.ofDecoded o (Setters.ofDecoded o) := by
  by_cases hf : o.fieldless <;> by_cases hp : o.preserve <;>
    simp [Opnd.ofDecodedMeta, Opnd.ofDecoded, Setters.ofDecoded, hf, hp]

/-- With the default setters, the setters path is the decoder-derived one for an operand whose
constructor applies no setter (role `None`, lane format `F16`, mask `0xF`, no preservation). -/
theorem ofDecoded_default_eq (o : Decode.Opnd) (hr : o.role = .none) (hl : o.laneFmt = .f16)
    (hm : o.bmask = 0xF) (hp : o.preserve = false) :
    Opnd.ofDecoded o = Opnd.ofDecodedMeta o := by
  simp [Opnd.ofDecodedMeta, Opnd.ofDecoded, hr, hl, hm, hp, VgprMsbRole.ofDecode,
    LaneFloatFormat.ofDecode]

/-- A fieldless decoder operand is inert on the decoder-derived path too. -/
theorem ofDecodedMeta_fieldless (o : Decode.Opnd) (h : o.fieldless = true) :
    (Opnd.ofDecodedMeta o).readsValue = false ∧ (Opnd.ofDecodedMeta o).writable = false := by
  rw [ofDecodedMeta_eq]; exact ofDecoded_fieldless o _ h

/-- The byte mask a write of a decoder-derived operand uses: `operand_write_byte_mask` over the
recorded `preserve_unwritten_bytes` and `register_byte_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2238-2241 @ e74d2436 -/
theorem ofDecodedMeta_writeByteMask (o : Decode.Opnd) :
    (Opnd.ofDecodedMeta o).writeByteMask =
      if !o.fieldless && o.preserve then BitVec.ofNat 4 o.bmask else 0xF := by
  by_cases hf : o.fieldless <;> by_cases hp : o.preserve <;>
    simp [Opnd.ofDecodedMeta, Opnd.writeByteMask, Opnd.inert, hf, hp]

/-- `mapIdx` with the decoder's setters of the same list is `map ofDecodedMeta`. -/
theorem mapIdx_decodedSetters (l : List Decode.Opnd) :
    l.mapIdx (fun j o => Opnd.ofDecoded o (decodedSetters l j)) = l.map Opnd.ofDecodedMeta := by
  apply List.ext_getElem
  · simp
  · intro n _ h
    have h : n < l.length := by simpa using h
    simp [decodedSetters, ofDecodedMeta_eq, List.getElem?_eq_getElem h]

/-- The decoder-derived sources are `srcOperands` with the decoder's setters. -/
theorem srcOperandsMeta_eq (i : Decode.DecodedInst) :
    srcOperandsMeta i = srcOperands i (decodedSetters i.srcs) :=
  (mapIdx_decodedSetters i.srcs).symm

/-- The decoder-derived destinations are `dstOperands` with the decoder's setters. -/
theorem dstOperandsMeta_eq (i : Decode.DecodedInst) :
    dstOperandsMeta i = dstOperands i (decodedSetters i.dsts) :=
  (mapIdx_decodedSetters i.dsts).symm

/-- The decoder-derived source reads are `srcLaneReadsP` with the decoder's setters. -/
theorem srcLaneReadsMetaP_eq (i : Decode.DecodedInst) (lane : Nat) :
    srcLaneReadsMetaP c i lane = srcLaneReadsP c i lane (decodedSetters i.srcs) := by
  simp only [srcLaneReadsMetaP, srcLaneReadsP, srcOperandsMeta_eq]

/-- The decoder-derived source slice is `srcLaneSlice` with the decoder's setters. -/
theorem srcLaneSliceMeta_eq (s : WaveState c) (i : Decode.DecodedInst) (lane : Nat) :
    srcLaneSliceMeta s i lane = srcLaneSlice s i lane (decodedSetters i.srcs) := by
  simp only [srcLaneSliceMeta, srcLaneSlice, srcLaneReadsMetaP_eq]

/-- The decoder-derived source reads for one lane depend only on `srcLaneSliceMeta`. -/
theorem srcLaneReadsMeta_slice (s : WaveState c) (i : Decode.DecodedInst) (lane : Nat) :
    (srcLaneReadsMetaP c i lane).run (srcLaneSliceMeta s i lane).get =
      (srcLaneReadsMetaP c i lane).run (readLoc s) := run_project s _

namespace Smoke

open WaveState

def dec (ws : Array (BitVec 32)) : Decode.DecodedInst := ((Decode.decode ws).map (·.1)).getD default

/-- `s_add_u32 s5, s1, 0x12345678`. -/
def iSAdd := dec #[0x8005FF01, 0x12345678]
#guard iSAdd.mnemonic == "s_add_u32"
#guard srcOperands iSAdd == [.reg .ssrc 32 1, .reg .simm32 32 0x12345678]
#guard (srcOperands iSAdd).map (rs s1) == [0x101, 0x12345678]
#guard (dstOperands iSAdd)[0]? == some (.reg .sdst 32 5)
-- The implicit SCC destination is fieldless, hence inert.
#guard (dstOperands iSAdd)[1]? == some (.inert .ssrcSpecialScc 1 253)

/-- `s_mov_b32 s0, 0xfffffff0`: the literal `val` is -16; `ev` is its 32-bit pattern. -/
def iSMovLit := dec #[0xBE8000FF, 0xFFFFFFF0]
#guard (iSMovLit.srcs.map (·.val)) == [-16]
#guard (srcOperands iSMovLit).map (rs s1) == [0xFFFFFFF0]
#guard ((srcLaneReadsP cfg.1 iSMovLit 0).run (readLoc s1)).1 == [0xFFFFFFF0]

-- `s_mov_b32 s0, m0`.
#guard (srcOperands (dec #[0xBE80007C])).map (rs s1) == [0x1234]

-- `v_mov_b32 v1, s2`, `v_mov_b32 v1, v2`, `v_mov_b32 v1, -1`.
#guard (srcOperands (dec #[0x7E020202])).map (rl s1 · 7) == [0x102]
#guard (srcOperands (dec #[0x7E020302])).map (rl s1 · 7) == [2007]
#guard (srcOperands (dec #[0x7E0202C1])).map (rl s1 · 7) == [0xFFFFFFFF]
#guard (dstOperands (dec #[0x7E020302])) == [.reg .vgpr 32 1]

/-- `v_cvt_f32_f64 v0, 0x40490fdb`: a 64-bit literal source with the F64 high-bits widening. -/
def iCvt := dec #[0x7E001EFF, 0x40490FDB]
def litF64 : Opnd :=
  { type := .simm32, size := 64, ev := 0x40490FDB, widening := some .f64HighBits }
#guard srcOperands iCvt == [litF64]
#guard (srcOperands iCvt).map (rl64 s1 · 3) == [0x40490FDB00000000]
#guard ((srcLaneReadsP cfg.1 iCvt 3).run (readLoc s1)).1 == [0x40490FDB00000000]

-- `v_accvgpr_read_b32 v1, a3` reads unified VGPR 259; `v_accvgpr_write_b32 a2, v1` writes
-- unified VGPR 258, which `v_accvgpr_read_b32 v1, a2` reads back.
#guard (srcOperands (dec #[0xD3D84001, 0x18000103])).map (rl s1 · 4) == [259004]
def iAccW := dec #[0xD3D94002, 0x18000101]
def iAccR := dec #[0xD3D84001, 0x18000102]
#guard (dstOperands iAccW) == [.reg .accvgpr 32 514]
#guard match (dstOperands iAccW)[0]?, (srcOperands iAccR)[0]? with
  | some d, some r => rl (writeLane32 s1 d 4 0xABCD) r 4 == 0xABCD && rl s1 r 4 == 0
  | _, _ => false

/-- GPR indexing applies by role: with M0 = (SRC0 mode, offset 3) the Src0 source of
`v_mov_b32 v1, v2` reads v5; without the role it reads v2. -/
def iVMov := dec #[0x7E020302]
#guard (srcOperands iVMov fun _ => { role := .src0 }).map (rl (sIdx 1) · 7) == [5007]
#guard (srcOperands iVMov).map (rl (sIdx 1) · 7) == [2007]

-- The slice suffices: the reads evaluated on the projection agree with the full state.
#guard ((srcLaneReadsP cfg.1 iVMov 7 fun _ => { role := .src0 }).run
  (srcLaneSlice (sIdx 1) iVMov 7 fun _ => { role := .src0 }).get).1 == [5007]
#guard ((srcLaneReadsP cfg.1 iSAdd 0).run (srcLaneSlice s1 iSAdd 0).get).1 == [0x101, 0x12345678]

/-! ## Decoder-derived setters -/

-- An operand with no setter reads the same on both paths.
#guard srcOperandsMeta iSAdd == srcOperands iSAdd
#guard srcOperandsMeta iVMov == srcOperands iVMov fun _ => { role := .src0 }

/-- `v_fmac_f32_e32 v5, v1, v5`: the read-modify-write `vdst` is source 2 with role `Dst`. With
M0 = (DST mode, offset 3) the decoder-derived path reads it from v8, like the write; the
default setters (role `None`) read v5. -/
def iFmac := dec #[0x760A0B01]
#guard (srcOperandsMeta iFmac).map (·.role) == [.src0, .src1, .dst]
#guard (dstOperandsMeta iFmac).map (·.role) == [.dst]
#guard ((srcLaneReadsMetaP cfg.1 iFmac 7).run (readLoc (sIdx 8))).1 == [1007, 5007, 8007]
#guard ((srcLaneReadsP cfg.1 iFmac 7).run (readLoc (sIdx 8))).1 == [1007, 5007, 5007]
#guard match (dstOperandsMeta iFmac)[0]? with
  | some d => (writeLane32 (sIdx 8) d 7 1).readVgprLane 8 7 == 1
  | none => false

/-- `v_fmamk_f32 v1, v3, 0x3f800000, v2`: `vsrc1` is source 2 with role `Src2`, so SRC2-mode GPR
indexing (offset 3) moves it to v5. -/
def iFmamk := dec #[0x2E020503, 0x3F800000]
#guard (srcOperandsMeta iFmamk).map (·.role) == [.src0, .none, .src2]
#guard ((srcLaneReadsMetaP cfg.1 iFmamk 7).run (readLoc (sIdx 4))).1 == [3007, 0x3F800000, 5007]
#guard ((srcLaneReadsP cfg.1 iFmamk 7).run (readLoc (sIdx 4))).1 == [3007, 0x3F800000, 2007]
#guard ((srcLaneReadsMetaP cfg.1 iFmamk 7).run (srcLaneSliceMeta (sIdx 4) iFmamk 7).get).1 ==
  [3007, 0x3F800000, 5007]

/-- `v_cvt_f32_bf16_e32 v4, 1.0`: the 16-bit source has lane inline-float format `BF16`, so the
inline constant 1.0 reads 0x3F80; with the default `F16` it reads 0x3C00. -/
def iCvtBf16 := dec #[0x7E08B6F2]
#guard (srcOperandsMeta iCvtBf16).map (·.laneFloat) == [.bf16]
#guard ((srcLaneReadsMetaP cfg.1 iCvtBf16 7).run (readLoc s1)).1 == [0x3F80]
#guard ((srcLaneReadsP cfg.1 iCvtBf16 7).run (readLoc s1)).1 == [0x3C00]

/-- `v_mad_legacy_f16 v3, v4, v5, v6 op_sel:[0,0,0,1]`: op_sel bit 3 gives `vdst` byte mask 0xC
with byte preservation, so a write keeps bytes 0-1 (3001 = 0xBB9). Without the bit the mask is
0xF. -/
def iMadOpSel := dec #[0xD1EA4003, 0x041A0B04]
def iMad := dec #[0xD1EA0003, 0x041A0B04]
#guard iMadOpSel.opSel == 8 && iMad.opSel == 0
#guard (dstOperandsMeta iMadOpSel).map (·.writeByteMask) == [0xC]
#guard (dstOperandsMeta iMad).map (·.writeByteMask) == [0xF]
#guard (dstOperands iMadOpSel).map (·.writeByteMask) == [0xF]
#guard match (dstOperandsMeta iMadOpSel)[0]? with
  | some d => (writeLane32 s1 d 1 0x12345678).readVgprLane 3 1 == 0x12340BB9
  | none => false

/-- `v_mad_mix_f32 v4, v1, v2, v3 op_sel:[1,0,0] op_sel_hi:[1,1,0]`: a VGPR source with its
op_sel_hi bit selects the high (0xC) or low (0x3) half by op_sel; without it the mask is 0xF.
An SGPR source keeps 0xF. -/
def iMix := dec #[0xD3A00804, 0x1C0E0501]
#guard iMix.opSel == 1 && iMix.opSelHi == 3
#guard (srcOperandsMeta iMix).map (·.byteMask) == [0xC, 0x3, 0xF]
#guard (srcOperandsMeta (dec #[0xD3A00804, 0x1C0E0402])).map (·.byteMask) == [0xF, 0x3, 0xF]

/-- `v_add_f32_sdwa v1, v2, v3 dst_sel:WORD_0 dst_unused:UNUSED_PRESERVE src0_sel:BYTE_1
src1_sel:WORD_1`: the SDWA members, with the source operands they point at. The operands read
whole registers; the selection is the body's. -/
def iSdwa := dec #[0x020206F9, 0x05011402]
#guard iSdwa.sdwa == some
  { src0Sel := 1, src0Sext := false, src0Neg := false, src0Abs := false, src1Sel := 5,
    src1Sext := false, src1Neg := false, src1Abs := false, src0 := some 0, src1 := some 1,
    src0Fmt := 3, src1Fmt := 3, dstSel := 4, dstUnused := 2, clamp := false, omod := 0,
    sdst := 106, sd := false }
#guard iSdwa.dpp == none && iFmac.sdwa == none
#guard (srcOperandsMeta iSdwa).map (·.role) == [.src0, .src1]
#guard ((srcLaneReadsMetaP cfg.1 iSdwa 7).run (readLoc s1)).1 == [2007, 3007]

-- `v_fract_f32_dpp v95, v43 wave_shr:1 row_mask:0x0 bank_mask:0x8` with DPP src0_neg.
#guard (dec #[0x7EBE36FA, 0x0811382B]).dpp == some
  { ctrl := 312, rowMask := 0, bankMask := 8, boundCtrl := 0, fi := 0, absolute := 0, negate := 1 }

end Smoke

end RjIsa.Operand
