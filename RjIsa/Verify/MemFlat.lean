-- SPDX-License-Identifier: MIT
import RjIsa.Verify.MemPilot
import RjIsa.Verify.MemAddr

/-!
# Lemmas about the MEM_FLAT forms (U-ADDR FLAT, `docs/memory.md`)

* Register writes: every FLAT class body writes no register at the callback (`*_noRegWrites`,
  one per class, from the shape lemmas `flatLoadSub_noRegWrites`, `flatStoreSub_noRegWrites`,
  `flatAtomic_noRegWrites`, `flatLoadLds_noRegWrites` and the pilot's `flatLoad_noRegWrites`,
  `flatStore_noRegWrites`). `RjIsa.Verify.Mem.memForm_of_memFlat` covers the table.
* Request lane masks (`ReqMasks`): `flatLoadSub_masks`, `flatStoreSub_masks`,
  `flatAtomic_masks`, `flatLoadLds_masks`.
* Per-lane addresses, on the address phase `flatAddresses` (`RjIsa.Verify.MemAddr` has GLOBAL):
  * SCRATCH: the dword-interleaved backing address of `vaddr + sext32(saddr) + sext13(offset)`
    (`flatAddresses_scratch`), and every EXEC lane is a scratch lane
    (`flatAddresses_scratch_layout`);
  * FLAT: `vaddr64 + offset12` (`flatAddresses_flat_global`), or its swizzled private offset when
    it is in the private aperture (`flatAddresses_flat_private`);
  * LDS destination (`prepareLdsDestination`): a lane whose destination fits gets
    `base + offset + lane * stride` and keeps its `lane_mask` bit
    (`prepareLdsDestination_fits`); an EXEC lane whose destination does not fit gets
    `kInvalidLdsAddress` and leaves `lane_mask` (`prepareLdsDestination_drops`); for the
    `*_LOAD_LDS` bodies the offset is `(M0 & 0x3fffc) + sext13(offset)`
    (`flatLoadLds_ldsAddr`).
* Destination widths: the width `emptyMaskIfOutOfRange` checks (the `vdst` operand's bits / 32)
  equals the count `qualifyCdna4MemoryDestination` checks (`destinationVgprCount`) of every
  request a FLAT load or atomic body hands over (`ReqAll`; `flatLoad_dstWidth`,
  `flatLoadSub_dstWidth`, `flatAtomic_dstWidth` for the FP-field setters that keep the sizes,
  `KeepsSizes`). Stores, non-returning atomics and the LDS forms have no VGPR destination for
  either check.
-/

namespace RjIsa.Verify.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem RjIsa.Exec.Hand.Cdna4.Mem

variable {c : WaveConfig}

/-! ## Register writes -/

theorem flatLoadSub_noRegWrites (elem : Nat) (sext d16Hi d16Lo : Bool) (i : FlatFields) :
    NoRegWrites (flatLoadSub c elem sext d16Hi d16Lo i) := by
  unfold flatLoadSub; no_reg_writes

theorem flatStoreSub_noRegWrites (elem shift : Nat) (i : FlatFields) :
    NoRegWrites (flatStoreSub c elem shift i) := by
  unfold flatStoreSub; no_reg_writes

theorem flatAtomic_noRegWrites (op : AtomicOp) (elem k : Nat) (fp : Rd (VectorReq → VectorReq))
    (i : FlatFields) : NoRegWrites (flatAtomic c op elem k fp i) := by
  unfold flatAtomic; no_reg_writes

theorem flatLoadLds_noRegWrites (elem n : Nat) (sext : Bool) (payload stride : Nat)
    (i : FlatFields) : NoRegWrites (flatLoadLds c elem n sext payload stride i) := by
  unfold flatLoadLds; no_reg_writes

/-! The classes (1448 and 1456 are the pilot's, `flatLoadDword_noRegWrites` and
`flatStoreDword_noRegWrites`). -/

theorem flatLoadUbyte_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadUbyte c i) :=
  flatLoadSub_noRegWrites 1 false false false i

theorem flatLoadSbyte_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadSbyte c i) :=
  flatLoadSub_noRegWrites 1 true false false i

theorem flatLoadUshort_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadUshort c i) :=
  flatLoadSub_noRegWrites 2 false false false i

theorem flatLoadSshort_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadSshort c i) :=
  flatLoadSub_noRegWrites 2 true false false i

theorem flatLoadDwordx2_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadDwordx2 c i) :=
  flatLoad_noRegWrites 2 i

theorem flatLoadDwordx3_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadDwordx3 c i) :=
  flatLoad_noRegWrites 3 i

theorem flatLoadDwordx4_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadDwordx4 c i) :=
  flatLoad_noRegWrites 4 i

theorem flatStoreByte_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreByte c i) :=
  flatStoreSub_noRegWrites 1 0 i

theorem flatStoreByteD16Hi_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreByteD16Hi c i) :=
  flatStoreSub_noRegWrites 1 16 i

theorem flatStoreShort_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreShort c i) :=
  flatStoreSub_noRegWrites 2 0 i

theorem flatStoreShortD16Hi_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreShortD16Hi c i) :=
  flatStoreSub_noRegWrites 2 16 i

theorem flatStoreDwordx2_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreDwordx2 c i) :=
  flatStore_noRegWrites 2 i

theorem flatStoreDwordx3_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreDwordx3 c i) :=
  flatStore_noRegWrites 3 i

theorem flatStoreDwordx4_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreDwordx4 c i) :=
  flatStore_noRegWrites 4 i

theorem flatLoadUbyteD16_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadUbyteD16 c i) :=
  flatLoadSub_noRegWrites 1 false false true i

theorem flatLoadUbyteD16Hi_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadUbyteD16Hi c i) :=
  flatLoadSub_noRegWrites 1 false true false i

theorem flatLoadSbyteD16_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadSbyteD16 c i) :=
  flatLoadSub_noRegWrites 1 true false true i

theorem flatLoadSbyteD16Hi_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadSbyteD16Hi c i) :=
  flatLoadSub_noRegWrites 1 true true false i

theorem flatLoadShortD16_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadShortD16 c i) :=
  flatLoadSub_noRegWrites 2 false false true i

theorem flatLoadShortD16Hi_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadShortD16Hi c i) :=
  flatLoadSub_noRegWrites 2 false true false i

theorem flatAtomicSwap_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSwap c i) :=
  flatAtomic_noRegWrites .swap 4 1 (pure id) i

theorem flatAtomicCmpswap_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicCmpswap c i) :=
  flatAtomic_noRegWrites .cmpswap 4 2 (pure id) i

theorem flatAtomicAdd_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicAdd c i) :=
  flatAtomic_noRegWrites .add 4 1 (pure id) i

theorem flatAtomicSub_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSub c i) :=
  flatAtomic_noRegWrites .sub 4 1 (pure id) i

theorem flatAtomicSmin_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSmin c i) :=
  flatAtomic_noRegWrites .smin 4 1 (pure id) i

theorem flatAtomicUmin_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicUmin c i) :=
  flatAtomic_noRegWrites .umin 4 1 (pure id) i

theorem flatAtomicSmax_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSmax c i) :=
  flatAtomic_noRegWrites .smax 4 1 (pure id) i

theorem flatAtomicUmax_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicUmax c i) :=
  flatAtomic_noRegWrites .umax 4 1 (pure id) i

theorem flatAtomicAnd_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicAnd c i) :=
  flatAtomic_noRegWrites .and 4 1 (pure id) i

theorem flatAtomicOr_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicOr c i) :=
  flatAtomic_noRegWrites .or 4 1 (pure id) i

theorem flatAtomicXor_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicXor c i) :=
  flatAtomic_noRegWrites .xor 4 1 (pure id) i

theorem flatAtomicInc_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicInc c i) :=
  flatAtomic_noRegWrites .inc 4 1 (pure id) i

theorem flatAtomicDec_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicDec c i) :=
  flatAtomic_noRegWrites .dec 4 1 (pure id) i

theorem flatAtomicAddF32_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicAddF32 c i) :=
  flatAtomic_noRegWrites .fadd 4 1 atomicAddF32Fields i

theorem flatAtomicPkAddF16_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicPkAddF16 c i) :=
  flatAtomic_noRegWrites .pkAddF16 4 1 atomicPkAddFields i

theorem flatAtomicAddF64_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicAddF64 c i) :=
  flatAtomic_noRegWrites .fadd 8 2 atomicAddF64Fields i

theorem flatAtomicMinF64_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicMinF64 c i) :=
  flatAtomic_noRegWrites .fmin 8 2 atomicMinMaxF64Fields i

theorem flatAtomicMaxF64_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicMaxF64 c i) :=
  flatAtomic_noRegWrites .fmax 8 2 atomicMinMaxF64Fields i

theorem flatAtomicPkAddBf16_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicPkAddBf16 c i) :=
  flatAtomic_noRegWrites .pkAddBf16 4 1 atomicPkAddFields i

theorem flatAtomicSwapX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSwapX2 c i) :=
  flatAtomic_noRegWrites .swap 8 2 (pure id) i

theorem flatAtomicCmpswapX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicCmpswapX2 c i) :=
  flatAtomic_noRegWrites .cmpswap 8 4 (pure id) i

theorem flatAtomicAddX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicAddX2 c i) :=
  flatAtomic_noRegWrites .add 8 2 (pure id) i

theorem flatAtomicSubX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSubX2 c i) :=
  flatAtomic_noRegWrites .sub 8 2 (pure id) i

theorem flatAtomicSminX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSminX2 c i) :=
  flatAtomic_noRegWrites .smin 8 2 (pure id) i

theorem flatAtomicUminX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicUminX2 c i) :=
  flatAtomic_noRegWrites .umin 8 2 (pure id) i

theorem flatAtomicSmaxX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicSmaxX2 c i) :=
  flatAtomic_noRegWrites .smax 8 2 (pure id) i

theorem flatAtomicUmaxX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicUmaxX2 c i) :=
  flatAtomic_noRegWrites .umax 8 2 (pure id) i

theorem flatAtomicAndX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicAndX2 c i) :=
  flatAtomic_noRegWrites .and 8 2 (pure id) i

theorem flatAtomicOrX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicOrX2 c i) :=
  flatAtomic_noRegWrites .or 8 2 (pure id) i

theorem flatAtomicXorX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicXorX2 c i) :=
  flatAtomic_noRegWrites .xor 8 2 (pure id) i

theorem flatAtomicIncX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicIncX2 c i) :=
  flatAtomic_noRegWrites .inc 8 2 (pure id) i

theorem flatAtomicDecX2_noRegWrites (i : FlatFields) : NoRegWrites (flatAtomicDecX2 c i) :=
  flatAtomic_noRegWrites .dec 8 2 (pure id) i

theorem globalLoadLdsUbyte_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsUbyte c i) :=
  flatLoadLds_noRegWrites 1 1 false 4 4 i

theorem globalLoadLdsSbyte_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsSbyte c i) :=
  flatLoadLds_noRegWrites 1 1 true 4 4 i

theorem globalLoadLdsUshort_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsUshort c i) :=
  flatLoadLds_noRegWrites 2 1 false 4 4 i

theorem globalLoadLdsSshort_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsSshort c i) :=
  flatLoadLds_noRegWrites 2 1 true 4 4 i

theorem globalLoadLdsDword_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsDword c i) :=
  flatLoadLds_noRegWrites 4 1 false 4 4 i

theorem globalLoadLdsDwordx4_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsDwordx4 c i) :=
  flatLoadLds_noRegWrites 4 4 false 16 16 i

theorem globalLoadLdsDwordx3_noRegWrites (i : FlatFields) : NoRegWrites (globalLoadLdsDwordx3 c i) :=
  flatLoadLds_noRegWrites 4 3 false 12 16 i

theorem scratchLoadLdsUbyte_noRegWrites (i : FlatFields) : NoRegWrites (scratchLoadLdsUbyte c i) :=
  flatLoadLds_noRegWrites 1 1 false 4 4 i

theorem scratchLoadLdsSbyte_noRegWrites (i : FlatFields) : NoRegWrites (scratchLoadLdsSbyte c i) :=
  flatLoadLds_noRegWrites 1 1 true 4 4 i

theorem scratchLoadLdsUshort_noRegWrites (i : FlatFields) : NoRegWrites (scratchLoadLdsUshort c i) :=
  flatLoadLds_noRegWrites 2 1 false 4 4 i

theorem scratchLoadLdsSshort_noRegWrites (i : FlatFields) : NoRegWrites (scratchLoadLdsSshort c i) :=
  flatLoadLds_noRegWrites 2 1 true 4 4 i

theorem scratchLoadLdsDword_noRegWrites (i : FlatFields) : NoRegWrites (scratchLoadLdsDword c i) :=
  flatLoadLds_noRegWrites 4 1 false 4 4 i


/-! ## Request lane masks -/

theorem MasksOk.ldsDst {e : BitVec 64} {d : VectorReq} (h : MasksOk e d) :
    MasksOk e { d with ldsDst := true, ldsDwordExtend := true } := h

theorem flatLoadSub_masks (elem : Nat) (sext d16Hi d16Lo : Bool) (i : FlatFields) :
    ReqMasks c (flatLoadSub c elem sext d16Hi d16Lo i) := by
  unfold flatLoadSub
  apply ReqMasks.emptyMask
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks (flatCalculateAddressesP_masks i _ g) hm hv
  · cases h

theorem flatStoreSub_masks (elem shift : Nat) (i : FlatFields) :
    ReqMasks c (flatStoreSub c elem shift i) := by
  unfold flatStoreSub
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks ((flatCalculateAddressesP_masks i _ g).storeData _) hm hv
  · cases h

theorem flatAtomic_masks (op : AtomicOp) (elem k : Nat) (fp : Rd (VectorReq → VectorReq))
    (i : FlatFields) : ReqMasks c (flatAtomic c op elem k fp i) := by
  unfold flatAtomic
  apply ReqMasks.emptyMask
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks ((flatCalculateAddressesP_masks i _ g).storeData _) hm hv
  · cases h

theorem flatLoadLds_masks (elem n : Nat) (sext : Bool) (payload stride : Nat) (i : FlatFields) :
    ReqMasks c (flatLoadLds c elem n sext payload stride i) := by
  unfold flatLoadLds
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks
      (prepareLdsDestination_masks (flatCalculateAddressesP_masks i _ g).ldsDst _ _ _ _ _) hm hv
  · cases h

/-! ## Per-lane addresses -/

/-- SCRATCH: an EXEC lane's address is the dword-interleaved backing address (at FLAT_SCRATCH) of
its private offset `vaddr + sext32(saddr) + sext13(offset)`. -/
theorem flatAddresses_scratch (i : FlatFields) (inp : FlatInputs) (d : VectorReq) (s : BitVec 64)
    (l : Fin 64) (hseg : i.seg = 1) (hs : inp.saddr = some s) (hl : l.val < inp.lanes)
    (he : inp.exec.getLsbD l = true) :
    (flatAddresses i inp d).perLaneAddr[l] =
      scratchLaneAddress inp.scratchBase
        ((inp.v0 l).setWidth 64 + (s.setWidth 32).signExtend 64 +
          (BitVec.ofNat 13 (i.offset % 4096 + (i.pad12 % 2) * 4096)).signExtend 64)
        l inp.lanes := by
  rw [flatAddresses_lane i inp d s l hs hl he]
  simp [flatLaneAddress, flatOffset, hseg]

/-- SCRATCH: every EXEC lane is a scratch lane of the swizzled layout, `lanes * 4` bytes per
dword row. -/
theorem flatAddresses_scratch_layout (i : FlatFields) (inp : FlatInputs) (d : VectorReq)
    (s : BitVec 64) (hseg : i.seg = 1) (hs : inp.saddr = some s) :
    (flatAddresses i inp d).scratchLaneMask = d.scratchLaneMask ||| inp.exec ∧
      (flatAddresses i inp d).scratchSwizzle = true ∧
      (flatAddresses i inp d).requiresScratchBacking = true ∧
      (flatAddresses i inp d).scratchAddrStride = inp.lanes * 4 := by
  simp [flatAddresses, hs, hseg, addPrivateScratchLanes]

/-- FLAT: an EXEC lane whose address `vaddr64 + offset12` is outside the private aperture keeps
it. -/
theorem flatAddresses_flat_global (i : FlatFields) (inp : FlatInputs) (d : VectorReq)
    (s : BitVec 64) (l : Fin 64) (hseg : i.seg = 0) (hs : inp.saddr = some s)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hp : flatPrivateOffset inp.privateBase
      (pack (inp.v1 l) (inp.v0 l) + BitVec.ofNat 64 (i.offset % 4096)) = none) :
    (flatAddresses i inp d).perLaneAddr[l] =
      pack (inp.v1 l) (inp.v0 l) + BitVec.ofNat 64 (i.offset % 4096) := by
  rw [flatAddresses_lane i inp d s l hs hl he]
  simp [flatLaneAddress, flatOffset, hseg] at hp ⊢
  simp [hp]

/-- FLAT: an EXEC lane whose address is in the private aperture gets the interleaved backing
address of its private offset, like SCRATCH. -/
theorem flatAddresses_flat_private (i : FlatFields) (inp : FlatInputs) (d : VectorReq)
    (s : BitVec 64) (l : Fin 64) (p : BitVec 64) (hseg : i.seg = 0) (hs : inp.saddr = some s)
    (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true)
    (hp : flatPrivateOffset inp.privateBase
      (pack (inp.v1 l) (inp.v0 l) + BitVec.ofNat 64 (i.offset % 4096)) = some p) :
    (flatAddresses i inp d).perLaneAddr[l] = scratchLaneAddress inp.scratchBase p l inp.lanes := by
  rw [flatAddresses_lane i inp d s l hs hl he]
  simp [flatLaneAddress, flatOffset, hseg] at hp ⊢
  simp [hp]

/-- Bit `j` of the mask a fold over `L` builds by setting the lanes where `P` holds. -/
theorem getLsbD_foldl_twoPow (P : Nat → Bool) (L : List Nat) (m : BitVec 64) (j : Nat) :
    (L.foldl (fun m k => if P k then m ||| BitVec.twoPow 64 k else m) m).getLsbD j =
      (m.getLsbD j || (decide (j ∈ L) && P j && decide (j < 64))) := by
  induction L generalizing m with
  | nil => simp
  | cons k L ih =>
    rw [List.foldl_cons, ih]
    by_cases hj : j = k
    · subst hj
      by_cases hP : P j = true
      · simp only [hP, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, List.mem_cons]
        cases decide (j < 64) <;> simp
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        simp
    · by_cases hP : P k = true
      · simp only [hP, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, List.mem_cons, hj,
          false_or]
        simp [Ne.symm hj]
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hj, false_or]

/-- LDS destination: an EXEC lane whose destination fits the allocation gets
`base + offset + lane * stride` and keeps its `lane_mask` bit. -/
theorem prepareLdsDestination_fits (d : VectorReq) (base size : BitVec 32) (offset : Int)
    (payload stride : Nat) (l : Fin 64) (hl : l.val < d.wfSize) (he : d.execMask.getLsbD l = true)
    (hf : ldsLaneFits base size offset payload stride l = true) :
    (prepareLdsDestination d base size offset payload stride).perLaneLdsAddr[l] =
        base + BitVec.ofInt 32 (offset + l.val * stride) ∧
      (prepareLdsDestination d base size offset payload stride).laneMask.getLsbD l =
        d.laneMask.getLsbD l := by
  refine ⟨by simp [prepareLdsDestination, hl, he, hf], ?_⟩
  simp only [prepareLdsDestination, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_foldl_twoPow]
  simp [hl, hf]

/-- LDS destination: an EXEC lane whose destination leaves the allocation (or 4 GiB) gets
`kInvalidLdsAddress` and is dropped from `lane_mask`. -/
theorem prepareLdsDestination_drops (d : VectorReq) (base size : BitVec 32) (offset : Int)
    (payload stride : Nat) (l : Fin 64) (hl : l.val < d.wfSize) (he : d.execMask.getLsbD l = true)
    (hf : ldsLaneFits base size offset payload stride l = false) :
    (prepareLdsDestination d base size offset payload stride).perLaneLdsAddr[l] =
        invalidLdsAddress ∧
      (prepareLdsDestination d base size offset payload stride).laneMask.getLsbD l = false := by
  refine ⟨by simp [prepareLdsDestination, hf], ?_⟩
  simp only [prepareLdsDestination, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_foldl_twoPow]
  simp [hl, he, hf]

/-- `*_LOAD_LDS`: the LDS address of an EXEC lane of the request whose destination fits is
`lds_base + (M0 & 0x3fffc) + sext13(offset) + lane * stride`. -/
theorem flatLoadLds_ldsAddr (elem n : Nat) (sext : Bool) (payload stride : Nat) (i : FlatFields)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (flatLoadLds c elem n sext payload stride i)).run g = .ok r)
    (d : VectorReq) (hm : r.mem = some (.global d)) (l : Fin 64) (hl : l.val < d.wfSize)
    (he : d.execMask.getLsbD l = true)
    (hf : ldsLaneFits (((get64 .ldsBase).run g).setWidth 32) (((get64 .ldsSize).run g).setWidth 32)
      (flatLdsOffset i ((getCell .m0).run g)) payload stride l = true) :
    d.perLaneLdsAddr[l] = ((get64 .ldsBase).run g).setWidth 32 +
      BitVec.ofInt 32 ((((getCell .m0).run g &&& 0x3fffc).toNat : Int) + flatOffset13 i +
        l.val * stride) := by
  unfold flatLoadLds at h
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp only [vectorResult, MemRequest.vector, Option.some.injEq, MemRequest.global.injEq] at hm
    subst hm
    exact (prepareLdsDestination_fits _ _ _ _ _ _ l hl he hf).1
  · cases h

/-! ## Destination widths

`emptyMaskIfOutOfRange` checks the `vdst` operand (bits / 32 registers); the cdna4 qualification
after the body checks `destination_vgpr_count` of the request. The address phase keeps the fields
the count reads, and for every FLAT load and returning atomic the two widths agree. -/

/-- The address phase keeps the element size and count, the atomic op and the buffer fields. -/
theorem flatAddresses_sizes (i : FlatFields) (inp : FlatInputs) (d : VectorReq) :
    (flatAddresses i inp d).elemSize = d.elemSize ∧
      (flatAddresses i inp d).numElems = d.numElems ∧
      (flatAddresses i inp d).atomicOp = d.atomicOp ∧
      (flatAddresses i inp d).bufferComponents = d.bufferComponents ∧
      (flatAddresses i inp d).bufferD16 = d.bufferD16 := by
  unfold flatAddresses
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem flatAddresses_destinationVgprCount (i : FlatFields) (inp : FlatInputs) (d : VectorReq) :
    destinationVgprCount (flatAddresses i inp d) = destinationVgprCount d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := flatAddresses_sizes i inp d
  simp only [destinationVgprCount, h1, h2, h3, h4, h5]

/-- `flatLoad n` (`dwordxn`): `n` dwords, the `vdst` operand's `n` registers. -/
theorem destinationVgprCount_flatLoad (d : VectorReq) (n : Nat) (hn : 0 < n)
    (hb : d.bufferComponents = 0) (ha : d.atomicOp = .none) (he : d.elemSize = 4)
    (hk : d.numElems = n) : destinationVgprCount d = n := by
  simp only [destinationVgprCount, hb, ha, he, hk]
  simp
  omega

/-- `flatLoadSub` (byte, short, d16): one element of 1 or 2 bytes, the 32-bit `vdst`'s one
register. -/
theorem destinationVgprCount_flatLoadSub (d : VectorReq) (elem : Nat) (h0 : 0 < elem)
    (h4 : elem ≤ 4) (hb : d.bufferComponents = 0) (ha : d.atomicOp = .none)
    (he : d.elemSize = elem) (hk : d.numElems = 1) : destinationVgprCount d = 1 := by
  simp only [destinationVgprCount, hb, ha, he, hk]
  simp
  omega

/-- `flatAtomic` (returning): one element of 4 or 8 bytes, the `vdst` operand's `elem / 4`
registers (the data operand, two or four registers for CMPSWAP, is not a destination). -/
theorem destinationVgprCount_flatAtomic (d : VectorReq) (elem : Nat) (he4 : elem = 4 ∨ elem = 8)
    (hb : d.bufferComponents = 0) (ha : d.atomicOp ≠ .none) (he : d.elemSize = elem) :
    destinationVgprCount d = elem / 4 := by
  simp only [destinationVgprCount, hb, he]
  rcases he4 with rfl | rfl <;> simp [ha]

/-- Every vector request a body hands over satisfies `P`. -/
def ReqAll (P : VectorReq → Prop) (b : Body) : Prop :=
  ∀ g r, (ExceptT.run b).run g = .ok r → ∀ m d, r.mem = some m → m.vector? = some d → P d

theorem ReqAll.emptyMask {P : VectorReq → Prop} (dsts : List (Nat × Nat)) {b : Body}
    (h : ReqAll P b) : ReqAll P (emptyMaskIfOutOfRange c dsts b) := by
  intro g r hr m d hm hv
  unfold emptyMaskIfOutOfRange at hr
  split at hr
  · exact h (emptyExec g) r (by rw [← withEmptyExec_run]; exact hr) m d hm hv
  · exact h g r hr m d hm hv

/-- `flatLoad n`: the request's `destination_vgpr_count` is the `n` registers
`emptyMaskIfOutOfRange` checks. -/
theorem flatLoad_dstWidth (n : Nat) (hn : 0 < n) (i : FlatFields) :
    ReqAll (fun d => destinationVgprCount d = n) (flatLoad c n i) := by
  unfold flatLoad
  apply ReqAll.emptyMask
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp only [vectorResult, Option.some.injEq] at hm
    subst hm
    simp only [MemRequest.vector, MemRequest.vector?, Option.some.injEq] at hv
    subst hv
    simp only [flatCalculateAddressesP, Rd.run_map, flatAddresses_destinationVgprCount]
    exact destinationVgprCount_flatLoad _ n hn rfl rfl rfl rfl
  · cases h

/-- `flatLoadSub` (byte, short, d16): the request's `destination_vgpr_count` is the one register
`emptyMaskIfOutOfRange` checks. -/
theorem flatLoadSub_dstWidth (elem : Nat) (h0 : 0 < elem) (h4 : elem ≤ 4) (sext d16Hi d16Lo : Bool)
    (i : FlatFields) :
    ReqAll (fun d => destinationVgprCount d = 1) (flatLoadSub c elem sext d16Hi d16Lo i) := by
  unfold flatLoadSub
  apply ReqAll.emptyMask
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp only [vectorResult, Option.some.injEq] at hm
    subst hm
    simp only [MemRequest.vector, MemRequest.vector?, Option.some.injEq] at hv
    subst hv
    simp only [flatCalculateAddressesP, Rd.run_map, flatAddresses_destinationVgprCount]
    exact destinationVgprCount_flatLoadSub _ elem h0 h4 rfl rfl rfl rfl
  · cases h

/-- An FP-field setter of a FLAT atomic keeps the fields `destination_vgpr_count` reads. -/
def KeepsSizes (fp : Rd (VectorReq → VectorReq)) : Prop :=
  ∀ g d, (fp.run g d).elemSize = d.elemSize ∧ (fp.run g d).atomicOp = d.atomicOp ∧
    (fp.run g d).bufferComponents = d.bufferComponents

theorem keepsSizes_id : KeepsSizes (pure id) := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsSizes_atomicAddF32Fields : KeepsSizes atomicAddF32Fields := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsSizes_atomicPkAddFields : KeepsSizes atomicPkAddFields := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsSizes_atomicAddF64Fields : KeepsSizes atomicAddF64Fields := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsSizes_atomicMinMaxF64Fields : KeepsSizes atomicMinMaxF64Fields :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- `flatAtomic` with an operation (4 or 8 bytes): the request's `destination_vgpr_count` is the
`elem / 4` registers `emptyMaskIfOutOfRange` checks when SC0 makes `vdst` a destination. -/
theorem flatAtomic_dstWidth (op : AtomicOp) (hop : op ≠ .none) (elem k : Nat)
    (he4 : elem = 4 ∨ elem = 8) (fp : Rd (VectorReq → VectorReq)) (hfp : KeepsSizes fp)
    (i : FlatFields) :
    ReqAll (fun d => destinationVgprCount d = elem / 4) (flatAtomic c op elem k fp i) := by
  unfold flatAtomic
  apply ReqAll.emptyMask
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp only [vectorResult, Option.some.injEq] at hm
    subst hm
    simp only [MemRequest.vector, MemRequest.vector?, Option.some.injEq] at hv
    subst hv
    have hs (x : VectorReq) (s : Array (BitVec 8)) :
        destinationVgprCount { x with storeData := s } = destinationVgprCount x := rfl
    simp only [hs, flatCalculateAddressesP, Rd.run_map, flatAddresses_destinationVgprCount]
    obtain ⟨h1, h2, h3⟩ := hfp g { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := elem, numElems := 1,
      isLoad := i.sc0 != 0, atomicOp := op, waitCounterType := .vmcnt }
    exact destinationVgprCount_flatAtomic _ elem he4 h3 (fun e => hop (h2.symm.trans e)) h1
  · cases h

end RjIsa.Verify.Mem
