-- SPDX-License-Identifier: MIT
import RjIsa.Verify.MemPilot
import RjIsa.Verify.MemAddr

/-!
# MUBUF/MTBUF lemmas (U-ADDR `Buf`, `docs/memory.md`)

The buffer bodies of `RjIsa/Exec/Hand/Cdna4/Mem/Buf.lean` and the address phase of
`RjIsa/Glue/MemBuf.lean`:

* Register writes: every shape and every class body writes no register at the callback
  (`*_noRegWrites`); `memForm_of_memBuf` (`RjIsa/Verify/MemPilot.lean`) uses the shapes.
* Request lane masks: every shape's requests satisfy `MasksOk` for the wave's EXEC
  (`mubufLoadRaw_masks`, `mubufStoreDwords_masks`, `mubufStorePart_masks`, `mubufAtomic_masks`,
  `bufFormatLoad_masks`, `bufFormatStore_masks`, and the MUBUF/MTBUF format wrappers). The format
  shapes rest on `prepare_buffer_format` keeping EXEC or clearing it (`prepare_execMask`) and on
  the address phase being skipped when the format is not ready; the MTBUF address phase keeps the
  MUBUF masks (`mtbufAddresses_masks`).
* Per-lane addresses:
  * MTBUF (`mtbufAddresses`) is the MUBUF address phase of a format opcode: same lane addresses
    and masks, the request's `element_lane_masks` kept (`mtbufAddresses_perLaneAddr`,
    `mtbufAddresses_laneMask`, `mtbufAddresses_elementLaneMasks`). A bound resource is never
    rejected, and an EXEC lane with every element in range is at
    `base + gfx9_buffer_lane_offset` of a format opcode (`mtbufAddresses_lane`); unswizzled and
    without ADD_TID this is `base + index * stride + (voffset + offset) + soffset`
    (`mtbufAddresses_linear`).
  * Format strides: with ADD_TID (unswizzled) a lane's offset is
    `(index + lane) * stride + offset + soffset`, where a raw opcode extends the stride with
    DATA_FORMAT (`data_format << 14 | stride`) and a format opcode does not
    (`gfx9BufferLaneOffset_addTid`); without ADD_TID it is `index * stride + offset + soffset`
    (`gfx9BufferLaneOffset_linear`).
  * Multi-element raw accesses (DWORDX2-X4): an EXEC lane with at least one element in range is
    at its lane address (`mubufAddresses_perElement_lane`).
  * LDS destination (the `lds` bit): a lane that fits the LDS window lands at
    `lds_base + (M0 & 0x3ffff) + OFFSET + lane * stride` (`mubufLdsDestination_lane`).
-/

namespace RjIsa.Verify.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem RjIsa.Exec.Hand.Cdna4.Mem

variable {c : WaveConfig}

/-! ## Register writes: shapes -/

theorem mubufLoadRaw_noRegWrites (e n r : Nat) (s lo hi : Bool) (p t : Nat) (i : MubufFields) :
    NoRegWrites (mubufLoadRaw c e n r s lo hi p t i) := by
  unfold mubufLoadRaw mubufLdsDestination; no_reg_writes

theorem mubufStoreDwords_noRegWrites (n : Nat) (i : MubufFields) :
    NoRegWrites (mubufStoreDwords c n i) := by
  unfold mubufStoreDwords; no_reg_writes

theorem mubufStorePart_noRegWrites (size off : Nat) (i : MubufFields) :
    NoRegWrites (mubufStorePart c size off i) := by
  unfold mubufStorePart; no_reg_writes

theorem mubufAtomic_noRegWrites (e n r : Nat) (op : AtomicOp) (fl : VectorReq → Rd VectorReq)
    (i : MubufFields) : NoRegWrites (mubufAtomic c e n r op fl i) := by
  unfold mubufAtomic; no_reg_writes

theorem bufFormatLoad_noRegWrites (a : VectorReq → Rd VectorReq) (fm : Option Nat) (n r : Nat)
    (d16 hi : Bool) (p t : Nat) (i : MubufFields) :
    NoRegWrites (bufFormatLoad c a fm n r d16 hi p t i) := by
  unfold bufFormatLoad bufFormatLoadReq mubufLdsDestination; no_reg_writes

theorem bufFormatStore_noRegWrites (a : VectorReq → Rd VectorReq) (fm : Option Nat) (n : Nat)
    (d16 hi : Bool) (i : MubufFields) : NoRegWrites (bufFormatStore c a fm n d16 hi i) := by
  unfold bufFormatStore; no_reg_writes

theorem mubufFormatLoad_noRegWrites (n r : Nat) (d16 hi : Bool) (p t : Nat) (i : MubufFields) :
    NoRegWrites (mubufFormatLoad c n r d16 hi p t i) := by
  unfold mubufFormatLoad; exact bufFormatLoad_noRegWrites _ _ _ _ _ _ _ _ _

theorem mubufFormatStore_noRegWrites (n : Nat) (d16 hi : Bool) (i : MubufFields) :
    NoRegWrites (mubufFormatStore c n d16 hi i) := by
  unfold mubufFormatStore; exact bufFormatStore_noRegWrites _ _ _ _ _ _

theorem mtbufLoad_noRegWrites (n r : Nat) (d16 : Bool) (i : MtbufFields) :
    NoRegWrites (mtbufLoad c n r d16 i) := by
  unfold mtbufLoad; exact bufFormatLoad_noRegWrites _ _ _ _ _ _ _ _ _

theorem mtbufStore_noRegWrites (n : Nat) (d16 : Bool) (i : MtbufFields) :
    NoRegWrites (mtbufStore c n d16 i) := by
  unfold mtbufStore; exact bufFormatStore_noRegWrites _ _ _ _ _ _

/-! ## Register writes: classes -/

theorem bufferLoadFormatX_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatX c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferLoadFormatXy_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatXy c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferLoadFormatXyz_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatXyz c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferLoadFormatXyzw_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatXyzw c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferStoreFormatX_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatX c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferStoreFormatXy_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatXy c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferStoreFormatXyz_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatXyz c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferStoreFormatXyzw_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatXyzw c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferLoadFormatD16X_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatD16X c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferLoadFormatD16Xy_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatD16Xy c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferLoadFormatD16Xyz_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatD16Xyz c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferLoadFormatD16Xyzw_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatD16Xyzw c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferStoreFormatD16X_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatD16X c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferStoreFormatD16Xy_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatD16Xy c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferStoreFormatD16Xyz_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatD16Xyz c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferStoreFormatD16Xyzw_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatD16Xyzw c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferLoadUbyte_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadUbyte c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadSbyte_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadSbyte c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadUshort_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadUshort c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadSshort_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadSshort c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadDwordx2_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadDwordx2 c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadDwordx3_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadDwordx3 c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadDwordx4_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadDwordx4 c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferStoreByte_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreByte c i) :=
  mubufStorePart_noRegWrites _ _ _

theorem bufferStoreByteD16Hi_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreByteD16Hi c i) :=
  mubufStorePart_noRegWrites _ _ _

theorem bufferStoreShort_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreShort c i) :=
  mubufStorePart_noRegWrites _ _ _

theorem bufferStoreShortD16Hi_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreShortD16Hi c i) :=
  mubufStorePart_noRegWrites _ _ _

theorem bufferStoreDword_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreDword c i) :=
  mubufStoreDwords_noRegWrites _ _

theorem bufferStoreDwordx2_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreDwordx2 c i) :=
  mubufStoreDwords_noRegWrites _ _

theorem bufferStoreDwordx3_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreDwordx3 c i) :=
  mubufStoreDwords_noRegWrites _ _

theorem bufferStoreDwordx4_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreDwordx4 c i) :=
  mubufStoreDwords_noRegWrites _ _

theorem bufferLoadUbyteD16_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadUbyteD16 c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadUbyteD16Hi_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadUbyteD16Hi c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadSbyteD16_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadSbyteD16 c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadSbyteD16Hi_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadSbyteD16Hi c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadShortD16_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadShortD16 c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadShortD16Hi_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadShortD16Hi c i) :=
  mubufLoadRaw_noRegWrites _ _ _ _ _ _ _ _ _

theorem bufferLoadFormatD16HiX_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadFormatD16HiX c i) :=
  mubufFormatLoad_noRegWrites _ _ _ _ _ _ _

theorem bufferStoreFormatD16HiX_noRegWrites (i : MubufFields) : NoRegWrites (bufferStoreFormatD16HiX c i) :=
  mubufFormatStore_noRegWrites _ _ _ _

theorem bufferAtomicSwap_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSwap c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicCmpswap_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicCmpswap c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicAdd_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicAdd c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSub_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSub c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSmin_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSmin c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicUmin_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicUmin c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSmax_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSmax c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicUmax_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicUmax c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicAnd_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicAnd c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicOr_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicOr c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicXor_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicXor c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicInc_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicInc c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicDec_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicDec c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicAddF32_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicAddF32 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicPkAddF16_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicPkAddF16 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicAddF64_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicAddF64 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicMinF64_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicMinF64 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicMaxF64_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicMaxF64 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicPkAddBf16_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicPkAddBf16 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSwapX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSwapX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicCmpswapX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicCmpswapX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicAddX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicAddX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSubX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSubX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSminX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSminX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicUminX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicUminX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicSmaxX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicSmaxX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicUmaxX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicUmaxX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicAndX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicAndX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicOrX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicOrX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicXorX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicXorX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicIncX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicIncX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem bufferAtomicDecX2_noRegWrites (i : MubufFields) : NoRegWrites (bufferAtomicDecX2 c i) :=
  mubufAtomic_noRegWrites _ _ _ _ _ _

theorem tbufferLoadFormatX_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatX c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferLoadFormatXy_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatXy c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferLoadFormatXyz_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatXyz c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferLoadFormatXyzw_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatXyzw c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferStoreFormatX_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatX c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferStoreFormatXy_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatXy c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferStoreFormatXyz_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatXyz c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferStoreFormatXyzw_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatXyzw c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferLoadFormatD16X_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatD16X c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferLoadFormatD16Xy_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatD16Xy c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferLoadFormatD16Xyz_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatD16Xyz c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferLoadFormatD16Xyzw_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferLoadFormatD16Xyzw c i) :=
  mtbufLoad_noRegWrites _ _ _ _

theorem tbufferStoreFormatD16X_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatD16X c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferStoreFormatD16Xy_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatD16Xy c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferStoreFormatD16Xyz_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatD16Xyz c i) :=
  mtbufStore_noRegWrites _ _ _

theorem tbufferStoreFormatD16Xyzw_noRegWrites (i : MtbufFields) : NoRegWrites (tbufferStoreFormatD16Xyzw c i) :=
  mtbufStore_noRegWrites _ _ _

/-! ## Request lane masks -/

theorem prepareState_execMask (p : BufFmt.Prep) :
    (BufFmt.prepareState p).execMask = p.execMask := by
  unfold BufFmt.prepareState
  split
  · rfl
  · split <;> rfl

/-- `prepare_buffer_format` keeps the request's EXEC, or clears it (a type-rejecting descriptor
outside GFX9). -/
theorem prepare_execMask (i : BufFmt.PrepIn) :
    (BufFmt.prepare i).execMask = i.exec ∨ (BufFmt.prepare i).execMask = 0 := by
  by_cases hb : i.backed = true
  · by_cases ht : i.typeRejects = true
    · simp [BufFmt.prepare, hb, ht]
    · left
      cases hf : i.format with
      | some f =>
        simp only [BufFmt.prepare, hb, ht, hf, apply_ite BufFmt.Prep.execMask,
          prepareState_execMask]
        simp
      | none =>
        simp only [BufFmt.prepare, hb, ht, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.isNone_none, Option.isSome_none]
        generalize hq : BufFmt.prepareState _ = q
        have hqe : q.execMask = i.exec := by rw [← hq, prepareState_execMask]
        by_cases h0 : (if i.enc = BufFmt.Encoding.gfx9 then i.word3.toNat >>> 15 &&& 15
            else i.rdnaFormat) = 0
        · simp only [h0, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
          by_cases hr : (q.result != .ready) = true
          · simp only [hr, ↓reduceIte]; exact hqe
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            cases hl : i.isLoad
            · simp only [Bool.not_false, and_false, ↓reduceIte, and_self, Bool.false_eq_true,
                false_and]
              split <;> simp [hqe]
            · simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte, true_and]
              split <;> simp [hqe]
  · simp [BufFmt.prepare, hb]

theorem prepareBufferFormatP_execMask (r : Nat) (fm : Option Nat) (n : Nat) (ld : Bool)
    (g : Loc → BitVec 64) :
    ((prepareBufferFormatP c r fm n ld).run g).execMask = (execMaskP c).run g ∨
      ((prepareBufferFormatP c r fm n ld).run g).execMask = 0 := by
  simp only [prepareBufferFormatP, Rd.run_bind]
  split <;> simp only [Rd.run_bind, Rd.run_pure'] <;> exact prepare_execMask _

/-- A fresh request (`lane_mask` 0) after `prepare_buffer_format`. -/
theorem withPrep_masks {e : BitVec 64} (p : BufFmt.Prep) (d : VectorReq) (hd : d.laneMask = 0)
    (hp : p.execMask = e ∨ p.execMask = 0) : MasksOk e (withPrep p d) :=
  ⟨fun l h => by simp [withPrep, hd] at h, hp⟩

theorem mubufLdsDestination_masks {e : BitVec 64} {d d' : VectorReq} (h : MasksOk e d)
    (i : MubufFields) (p t : Nat) (g : Loc → BitVec 64)
    (hr : (ExceptT.run (mubufLdsDestination i p t d)).run g = .ok d') : MasksOk e d' := by
  simp only [mubufLdsDestination, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  exact prepareLdsDestination_masks h _ _ _ _ _

theorem mtbufAddresses_masks (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) : MasksOk inp.exec (mtbufAddresses f i inp d) :=
  mubufAddresses_masks f (mtbufAsMubuf i) inp d

theorem mtbufCalculateAddressesP_masks (i : MtbufFields) (d : VectorReq) (g : Loc → BitVec 64) :
    MasksOk ((execMaskP c).run g) ((mtbufCalculateAddressesP c i d).run g) := by
  simp only [mtbufCalculateAddressesP, Rd.run_map]
  rw [← mubufInputsP_exec (mtbufAsMubuf i) g]
  exact mtbufAddresses_masks _ _ _ _

theorem mubufLoadRaw_masks (e n r : Nat) (s lo hi : Bool) (p t : Nat) (i : MubufFields) :
    ReqMasks c (mubufLoadRaw c e n r s lo hi p t i) := by
  unfold mubufLoadRaw
  split
  · intro g res h m d hm hv
    simp only [run_bindX, run_liftRd] at h
    split at h
    · next d' hd' =>
      simp only [run_pureX, Except.ok.injEq] at h
      subst h
      exact vectorResult_masks
        (mubufLdsDestination_masks (mubufCalculateAddressesP_masks i _ g) i p t g hd') hm hv
    · cases h
  · apply ReqMasks.emptyMask
    intro g res h m d hm hv
    simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
    subst h
    exact vectorResult_masks (mubufCalculateAddressesP_masks i _ g) hm hv

theorem mubufStoreDwords_masks (n : Nat) (i : MubufFields) :
    ReqMasks c (mubufStoreDwords c n i) := by
  unfold mubufStoreDwords
  intro g res h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
  subst h
  exact vectorResult_masks ((mubufCalculateAddressesP_masks i _ g).storeData _) hm hv

theorem mubufStorePart_masks (size off : Nat) (i : MubufFields) :
    ReqMasks c (mubufStorePart c size off i) := by
  unfold mubufStorePart
  intro g res h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
  subst h
  exact vectorResult_masks ((mubufCalculateAddressesP_masks i _ g).storeData _) hm hv

/-- Atomics: whatever the operation's request flags (`fl`), the address phase sets the masks. -/
theorem mubufAtomic_masks (e n r : Nat) (op : AtomicOp) (fl : VectorReq → Rd VectorReq)
    (i : MubufFields) : ReqMasks c (mubufAtomic c e n r op fl i) := by
  unfold mubufAtomic
  apply ReqMasks.emptyMask
  intro g res h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
  subst h
  exact vectorResult_masks ((mubufCalculateAddressesP_masks i _ g).storeData _) hm hv

/-- The format load request, for an address phase `a` that sets `MasksOk` for the wave's EXEC
(`mubufCalculateAddressesP_masks`, `mtbufCalculateAddressesP_masks`): a format that is not ready
skips it and keeps the fresh request's empty `lane_mask`. -/
theorem bufFormatLoadReq_masks (a : VectorReq → Rd VectorReq)
    (ha : ∀ d g, MasksOk ((execMaskP c).run g) ((a d).run g)) (fm : Option Nat) (n : Nat)
    (d16 hi : Bool) (p t : Nat) (i : MubufFields) :
    ReqMasks c (bufFormatLoadReq c a fm n d16 hi p t i) := by
  unfold bufFormatLoadReq
  intro g res h m d hm hv
  have hp := prepareBufferFormatP_execMask (c := c) (i.srsrc * 4) fm n true g
  simp only [run_bindX, run_liftRd, run_pureX, runX_ite] at h
  generalize (prepareBufferFormatP c (i.srsrc * 4) fm n true).run g = P at h hp
  by_cases hf : (P.result == .failure) = true
  · simp only [hf, ↓reduceIte, Except.ok.injEq] at h
    subst h
    simp at hm
  · have h0 (d : VectorReq) (hd : d.laneMask = 0) := withPrep_masks P d hd hp
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr : (P.result == .ready) = true
    · simp only [hr, ↓reduceIte] at h
      split at h
      · split at h
        · next d' hd' =>
          simp only [Except.ok.injEq] at h
          subst h
          exact vectorResult_masks (mubufLdsDestination_masks (ha _ g) i p t g hd') hm hv
        · cases h
      · simp only [Except.ok.injEq] at h
        subst h
        exact vectorResult_masks (ha _ g) hm hv
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · next d' hd' =>
          simp only [Except.ok.injEq] at h
          subst h
          exact vectorResult_masks
            (mubufLdsDestination_masks (h0 _ (by rfl)) i p t g hd') hm hv
        · cases h
      · simp only [Except.ok.injEq] at h
        subst h
        exact vectorResult_masks (h0 _ (by rfl)) hm hv

theorem bufFormatLoad_masks (a : VectorReq → Rd VectorReq)
    (ha : ∀ d g, MasksOk ((execMaskP c).run g) ((a d).run g)) (fm : Option Nat) (n r : Nat)
    (d16 hi : Bool) (p t : Nat) (i : MubufFields) :
    ReqMasks c (bufFormatLoad c a fm n r d16 hi p t i) := by
  unfold bufFormatLoad
  dsimp only
  split
  · exact bufFormatLoadReq_masks a ha fm n d16 hi p t i
  · exact ReqMasks.emptyMask _ (bufFormatLoadReq_masks a ha fm n d16 hi p t i)

theorem bufFormatStore_masks (a : VectorReq → Rd VectorReq)
    (ha : ∀ d g, MasksOk ((execMaskP c).run g) ((a d).run g)) (fm : Option Nat) (n : Nat)
    (d16 hi : Bool) (i : MubufFields) : ReqMasks c (bufFormatStore c a fm n d16 hi i) := by
  unfold bufFormatStore
  intro g res h m d hm hv
  have hp := prepareBufferFormatP_execMask (c := c) (i.srsrc * 4) fm n false g
  simp only [run_bindX, run_liftRd, run_pureX, runX_ite] at h
  generalize (prepareBufferFormatP c (i.srsrc * 4) fm n false).run g = P at h hp
  by_cases hf : (P.result == .failure) = true
  · simp only [hf, ↓reduceIte, Except.ok.injEq] at h
    subst h
    simp at hm
  · have h0 (d : VectorReq) (hd : d.laneMask = 0) := withPrep_masks P d hd hp
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr : (P.result == .ready) = true
    · simp only [hr, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact vectorResult_masks ((ha _ g).storeData _) hm hv
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact vectorResult_masks ((h0 _ (by rfl)).storeData _) hm hv

theorem mubufFormatLoad_masks (n r : Nat) (d16 hi : Bool) (p t : Nat) (i : MubufFields) :
    ReqMasks c (mubufFormatLoad c n r d16 hi p t i) :=
  bufFormatLoad_masks _ (mubufCalculateAddressesP_masks i) _ _ _ _ _ _ _ _

theorem mubufFormatStore_masks (n : Nat) (d16 hi : Bool) (i : MubufFields) :
    ReqMasks c (mubufFormatStore c n d16 hi i) :=
  bufFormatStore_masks _ (mubufCalculateAddressesP_masks i) _ _ _ _ _

theorem mtbufLoad_masks (n r : Nat) (d16 : Bool) (i : MtbufFields) :
    ReqMasks c (mtbufLoad c n r d16 i) :=
  bufFormatLoad_masks _ (mtbufCalculateAddressesP_masks i) _ _ _ _ _ _ _ _

theorem mtbufStore_masks (n : Nat) (d16 : Bool) (i : MtbufFields) :
    ReqMasks c (mtbufStore c n d16 i) :=
  bufFormatStore_masks _ (mtbufCalculateAddressesP_masks i) _ _ _ _ _

/-! ## Per-lane addresses -/

/-- Without ADD_TID, unswizzled: `index * stride + offset + soffset` (the index is IDXEN's). -/
theorem gfx9BufferLaneOffset_linear (srd : Gfx9BufferResource) (idxen formatOp : Bool)
    (index offsetPart soffset : BitVec 32) (lane : Nat) (htid : srd.addTidEnable = false)
    (hsw : srd.swizzleEnable = false) :
    gfx9BufferLaneOffset srd idxen formatOp index offsetPart soffset lane =
      BitVec.ofNat 64 (index.toNat * srd.stride + offsetPart.toNat + soffset.toNat) := by
  simp [gfx9BufferLaneOffset, htid, hsw]

/-- Format strides. With ADD_TID adding the lane (unswizzled):
`(index + lane) * stride + offset + soffset`, where a raw opcode extends the stride with
DATA_FORMAT (`data_format << 14 | stride`) and a format opcode (MUBUF `*_FORMAT_*`, MTBUF) uses
the descriptor's stride. -/
theorem gfx9BufferLaneOffset_addTid (srd : Gfx9BufferResource) (idxen formatOp : Bool)
    (index offsetPart soffset : BitVec 32) (lane : Nat) (htid : srd.addTidEnable = true)
    (hidx : (srd.addTidWhenIndexed || !idxen) = true) (hsw : srd.swizzleEnable = false) :
    gfx9BufferLaneOffset srd idxen formatOp index offsetPart soffset lane =
      BitVec.ofNat 64 ((index + BitVec.ofNat 32 lane).toNat *
          (if formatOp then srd.stride else (srd.dataFormat * 2 ^ 14 + srd.stride) % 2 ^ 32) +
        offsetPart.toNat + soffset.toNat) := by
  simp only [gfx9BufferLaneOffset, htid, hidx, hsw, Bool.true_and, Bool.not_false, ↓reduceIte]
  cases formatOp <;> simp

/-- MTBUF's lane addresses are MUBUF's for a format opcode. -/
theorem mtbufAddresses_perLaneAddr (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) :
    (mtbufAddresses f i inp d).perLaneAddr =
      (mubufAddresses f (mtbufAsMubuf i) inp d).perLaneAddr := rfl

theorem mtbufAddresses_laneMask (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) :
    (mtbufAddresses f i inp d).laneMask = (mubufAddresses f (mtbufAsMubuf i) inp d).laneMask :=
  rfl

/-- MTBUF keeps the request's `element_lane_masks`. -/
theorem mtbufAddresses_elementLaneMasks (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) : (mtbufAddresses f i inp d).elementLaneMasks = d.elementLaneMasks := rfl

/-- MTBUF: a bound resource is never rejected, and an EXEC lane with every element in range is
at `base + gfx9_buffer_lane_offset` of a format opcode. -/
theorem mtbufAddresses_lane (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) (words : Vector (BitVec 32) 4) (so : BitVec 32) (l : Fin 64)
    (hw : inp.words = some words) (hso : inp.soffset = some so)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hin : (mubufLane f (mtbufAsMubuf i) words so inp d.elemSize d.numElems l).1 = d.numElems) :
    (mtbufAddresses f i inp d).perLaneAddr[l] =
      bufferVirtualAddress (pack (words[1] &&& 0xFFFF) words[0] +
        gfx9BufferLaneOffset (gfx9BufferResource f words[1] words[3]) (i.idxen != 0) true
          (if i.idxen != 0 then inp.index l else 0)
          ((if i.offen != 0 then inp.voffset l else 0) + BitVec.ofNat 32 i.offset) so l) := by
  have hfmt : gfx9MubufIsFormatOp (mtbufAsMubuf i).op = true := rfl
  have hidx : (mtbufAsMubuf i).idxen = i.idxen := rfl
  have hoff : (mtbufAsMubuf i).offen = i.offen := rfl
  have hofs : (mtbufAsMubuf i).offset = i.offset := rfl
  rw [mtbufAddresses_perLaneAddr]
  simp only [mubufAddresses, hw, hso, hfmt, Bool.not_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  simp [hl, he, hin, mubufLane_addr, hidx, hoff, hofs, hfmt]

/-- MTBUF, unswizzled and without ADD_TID: `base + index * stride + (voffset + offset) + soffset`. -/
theorem mtbufAddresses_linear (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) (words : Vector (BitVec 32) 4) (so : BitVec 32) (l : Fin 64)
    (hw : inp.words = some words) (hso : inp.soffset = some so)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hin : (mubufLane f (mtbufAsMubuf i) words so inp d.elemSize d.numElems l).1 = d.numElems)
    (hsw : (gfx9BufferResource f words[1] words[3]).swizzleEnable = false)
    (htid : (gfx9BufferResource f words[1] words[3]).addTidEnable = false) :
    (mtbufAddresses f i inp d).perLaneAddr[l] =
      bufferVirtualAddress (pack (words[1] &&& 0xFFFF) words[0] +
        BitVec.ofNat 64 ((if i.idxen != 0 then inp.index l else 0).toNat *
            (gfx9BufferResource f words[1] words[3]).stride +
          ((if i.offen != 0 then inp.voffset l else 0) + BitVec.ofNat 32 i.offset).toNat +
          so.toNat)) := by
  rw [mtbufAddresses_lane f i inp d words so l hw hso hl he hin,
    gfx9BufferLaneOffset_linear _ _ _ _ _ _ _ htid hsw]

/-- MTBUF with ADD_TID adding the lane (unswizzled): the descriptor's stride, not extended with
DATA_FORMAT. -/
theorem mtbufAddresses_addTid (f : IsaFamily) (i : MtbufFields) (inp : MubufInputs)
    (d : VectorReq) (words : Vector (BitVec 32) 4) (so : BitVec 32) (l : Fin 64)
    (hw : inp.words = some words) (hso : inp.soffset = some so)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hin : (mubufLane f (mtbufAsMubuf i) words so inp d.elemSize d.numElems l).1 = d.numElems)
    (hsw : (gfx9BufferResource f words[1] words[3]).swizzleEnable = false)
    (htid : (gfx9BufferResource f words[1] words[3]).addTidEnable = true)
    (hidx : ((gfx9BufferResource f words[1] words[3]).addTidWhenIndexed || !(i.idxen != 0)) =
      true) :
    (mtbufAddresses f i inp d).perLaneAddr[l] =
      bufferVirtualAddress (pack (words[1] &&& 0xFFFF) words[0] +
        BitVec.ofNat 64 (((if i.idxen != 0 then inp.index l else 0) + BitVec.ofNat 32 l.val).toNat *
            (gfx9BufferResource f words[1] words[3]).stride +
          ((if i.offen != 0 then inp.voffset l else 0) + BitVec.ofNat 32 i.offset).toNat +
          so.toNat)) := by
  rw [mtbufAddresses_lane f i inp d words so l hw hso hl he hin,
    gfx9BufferLaneOffset_addTid _ _ _ _ _ _ _ htid hidx hsw]
  rfl

/-- MUBUF loads into LDS (the `lds` bit: raw loads and MUBUF format loads): an EXEC lane whose
payload fits the wave's LDS window lands at `lds_base + (M0 & 0x3ffff) + OFFSET + lane * stride`. -/
theorem mubufLdsDestination_lane (i : MubufFields) (p t : Nat) (d d' : VectorReq)
    (g : Loc → BitVec 64) (l : Fin 64)
    (hr : (ExceptT.run (mubufLdsDestination i p t d)).run g = .ok d')
    (hl : l.val < d.wfSize) (he : d.execMask.getLsbD l = true)
    (hfit : ldsLaneFits (((get64 .ldsBase).run g).setWidth 32)
      (((get64 .ldsSize).run g).setWidth 32)
      ((((getCell .m0).run g &&& 0x3ffff).toNat : Int) + i.offset) p t l = true) :
    d'.perLaneLdsAddr[l] = ((get64 .ldsBase).run g).setWidth 32 +
      BitVec.ofInt 32 ((((getCell .m0).run g &&& 0x3ffff).toNat : Int) + i.offset + l.val * t) := by
  simp only [mubufLdsDestination, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp at hfit
  simp [prepareLdsDestination, hl, he, hfit]

/-- A multi-element raw access (DWORDX2-X4: not atomic, not a format opcode) that is not
rejected: an EXEC lane with at least one element in range is at its lane address (the elements
out of range are dropped per element, not the lane). -/
theorem mubufAddresses_perElement_lane (f : IsaFamily) (i : MubufFields) (inp : MubufInputs)
    (d : VectorReq) (words : Vector (BitVec 32) 4) (so : BitVec 32) (l : Fin 64)
    (hw : inp.words = some words) (hso : inp.soffset = some so)
    (hbound : (!gfx9MubufIsFormatOp i.op &&
      (gfx9BufferResource f words[1] words[3]).dataFormat == 0 &&
      !(gfx9BufferResource f words[1] words[3]).addTidEnable) = false)
    (hn : 1 < d.numElems) (hop : d.atomicOp = .none) (hfmt : gfx9MubufIsFormatOp i.op = false)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hin : (mubufLane f i words so inp d.elemSize d.numElems l).1 ≠ 0) :
    (mubufAddresses f i inp d).perLaneAddr[l] =
      (mubufLane f i words so inp d.elemSize d.numElems l).2 := by
  simp only [mubufAddresses, hw, hso, hbound, Bool.false_eq_true, ↓reduceIte]
  simp [hl, he, hn, hop, hfmt, hin]

end RjIsa.Verify.Mem
