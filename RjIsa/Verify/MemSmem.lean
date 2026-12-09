-- SPDX-License-Identifier: MIT
import RjIsa.Verify.MemPilot
import RjIsa.Verify.MemAddr

/-!
# Lemmas about the SMEM forms (U-ADDR SMEM, `docs/memory.md`)

Every SMEM class body is one of three shape bodies (`RjIsa.Exec.Hand.Cdna4.Mem.Smem`): `smemLoad`,
`smemStore` and `smemAtomic`.

* Register writes: the shape bodies and every class body write no register at the callback
  (`smemLoad_noRegWrites`, `smemStore_noRegWrites`, `smemAtomic_noRegWrites`, and one
  `*_noRegWrites` per class; `sLoadDword_noRegWrites` is in `RjIsa.Verify.MemPilot`, which also
  covers the family table, `memForm_of_memSmem`).
* Request lane masks: an SMEM body hands over a scalar request or none, so the vector-request
  masks hold vacuously (`smemLoad_masks`, `smemStore_masks`, `smemAtomic_masks`).
* Scalar requests: `smem_calculate_address` changes only the dword mask
  (`smemCalculateAddressP_snd`); an atomic's mask is all or nothing (`scalarBufferAddressP_atomic`,
  `smemCalculateAddressP_atomic_mask`); the resolved ranges have the requested width
  (`resolveScalarRegisterRangeP_width`, `resolveScalarDestinationRangeP_width`,
  `scalarWriteRangeP_width`); the store data are the first dwords of the SDATA range
  (`scalarStoreDataP_get`). Per shape: `smemLoad_req`, `smemStore_req`, `smemAtomic_req`.
* Addresses: OFFSET[6:0] as the register offset (`smemCalculateAddress_offsetSel`), the
  `s_scratch_*` offset scaled by 64 (`smemCalculateAddress_scratch`), and the `s_buffer_*` address
  and dword mask (`smemCalculateAddress_buffer`, `smemCalculateAddress_buffer_mask`).
-/

namespace RjIsa.Verify.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem RjIsa.Exec.Hand.Cdna4.Mem

variable {c : WaveConfig}

/-! ## Register writes -/

theorem smemLoad_noRegWrites (n : Nat) (i : SmemFields) : NoRegWrites (smemLoad c n i) := by
  unfold smemLoad; no_reg_writes

theorem smemStore_noRegWrites (n : Nat) (i : SmemFields) : NoRegWrites (smemStore c n i) := by
  unfold smemStore; no_reg_writes

theorem smemAtomic_noRegWrites (op : AtomicOp) (n w : Nat) (i : SmemFields) :
    NoRegWrites (smemAtomic c op n w i) := by
  unfold smemAtomic; no_reg_writes

/-! The class bodies. -/

theorem sLoadDwordx2_noRegWrites (i : SmemFields) : NoRegWrites (sLoadDwordx2 c i) :=
  smemLoad_noRegWrites 2 i

theorem sLoadDwordx4_noRegWrites (i : SmemFields) : NoRegWrites (sLoadDwordx4 c i) :=
  smemLoad_noRegWrites 4 i

theorem sLoadDwordx8_noRegWrites (i : SmemFields) : NoRegWrites (sLoadDwordx8 c i) :=
  smemLoad_noRegWrites 8 i

theorem sLoadDwordx16_noRegWrites (i : SmemFields) : NoRegWrites (sLoadDwordx16 c i) :=
  smemLoad_noRegWrites 16 i

theorem sScratchLoadDword_noRegWrites (i : SmemFields) : NoRegWrites (sScratchLoadDword c i) :=
  smemLoad_noRegWrites 1 i

theorem sScratchLoadDwordx2_noRegWrites (i : SmemFields) : NoRegWrites (sScratchLoadDwordx2 c i) :=
  smemLoad_noRegWrites 2 i

theorem sScratchLoadDwordx4_noRegWrites (i : SmemFields) : NoRegWrites (sScratchLoadDwordx4 c i) :=
  smemLoad_noRegWrites 4 i

theorem sBufferLoadDword_noRegWrites (i : SmemFields) : NoRegWrites (sBufferLoadDword c i) :=
  smemLoad_noRegWrites 1 i

theorem sBufferLoadDwordx2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferLoadDwordx2 c i) :=
  smemLoad_noRegWrites 2 i

theorem sBufferLoadDwordx4_noRegWrites (i : SmemFields) : NoRegWrites (sBufferLoadDwordx4 c i) :=
  smemLoad_noRegWrites 4 i

theorem sBufferLoadDwordx8_noRegWrites (i : SmemFields) : NoRegWrites (sBufferLoadDwordx8 c i) :=
  smemLoad_noRegWrites 8 i

theorem sBufferLoadDwordx16_noRegWrites (i : SmemFields) : NoRegWrites (sBufferLoadDwordx16 c i) :=
  smemLoad_noRegWrites 16 i

theorem sStoreDword_noRegWrites (i : SmemFields) : NoRegWrites (sStoreDword c i) :=
  smemStore_noRegWrites 1 i

theorem sStoreDwordx2_noRegWrites (i : SmemFields) : NoRegWrites (sStoreDwordx2 c i) :=
  smemStore_noRegWrites 2 i

theorem sStoreDwordx4_noRegWrites (i : SmemFields) : NoRegWrites (sStoreDwordx4 c i) :=
  smemStore_noRegWrites 4 i

theorem sScratchStoreDword_noRegWrites (i : SmemFields) : NoRegWrites (sScratchStoreDword c i) :=
  smemStore_noRegWrites 1 i

theorem sScratchStoreDwordx2_noRegWrites (i : SmemFields) : NoRegWrites (sScratchStoreDwordx2 c i) :=
  smemStore_noRegWrites 2 i

theorem sScratchStoreDwordx4_noRegWrites (i : SmemFields) : NoRegWrites (sScratchStoreDwordx4 c i) :=
  smemStore_noRegWrites 4 i

theorem sBufferStoreDword_noRegWrites (i : SmemFields) : NoRegWrites (sBufferStoreDword c i) :=
  smemStore_noRegWrites 1 i

theorem sBufferStoreDwordx2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferStoreDwordx2 c i) :=
  smemStore_noRegWrites 2 i

theorem sBufferStoreDwordx4_noRegWrites (i : SmemFields) : NoRegWrites (sBufferStoreDwordx4 c i) :=
  smemStore_noRegWrites 4 i

theorem sBufferAtomicSwap_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSwap c i) :=
  smemAtomic_noRegWrites .swap 1 1 i

theorem sBufferAtomicCmpswap_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicCmpswap c i) :=
  smemAtomic_noRegWrites .cmpswap 1 2 i

theorem sBufferAtomicAdd_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicAdd c i) :=
  smemAtomic_noRegWrites .add 1 1 i

theorem sBufferAtomicSub_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSub c i) :=
  smemAtomic_noRegWrites .sub 1 1 i

theorem sBufferAtomicSmin_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSmin c i) :=
  smemAtomic_noRegWrites .smin 1 1 i

theorem sBufferAtomicUmin_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicUmin c i) :=
  smemAtomic_noRegWrites .umin 1 1 i

theorem sBufferAtomicSmax_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSmax c i) :=
  smemAtomic_noRegWrites .smax 1 1 i

theorem sBufferAtomicUmax_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicUmax c i) :=
  smemAtomic_noRegWrites .umax 1 1 i

theorem sBufferAtomicAnd_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicAnd c i) :=
  smemAtomic_noRegWrites .and 1 1 i

theorem sBufferAtomicOr_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicOr c i) :=
  smemAtomic_noRegWrites .or 1 1 i

theorem sBufferAtomicXor_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicXor c i) :=
  smemAtomic_noRegWrites .xor 1 1 i

theorem sBufferAtomicInc_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicInc c i) :=
  smemAtomic_noRegWrites .inc 1 1 i

theorem sBufferAtomicDec_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicDec c i) :=
  smemAtomic_noRegWrites .dec 1 1 i

theorem sBufferAtomicSwapX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSwapX2 c i) :=
  smemAtomic_noRegWrites .swap 2 2 i

theorem sBufferAtomicCmpswapX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicCmpswapX2 c i) :=
  smemAtomic_noRegWrites .cmpswap 2 4 i

theorem sBufferAtomicAddX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicAddX2 c i) :=
  smemAtomic_noRegWrites .add 2 2 i

theorem sBufferAtomicSubX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSubX2 c i) :=
  smemAtomic_noRegWrites .sub 2 2 i

theorem sBufferAtomicSminX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSminX2 c i) :=
  smemAtomic_noRegWrites .smin 2 2 i

theorem sBufferAtomicUminX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicUminX2 c i) :=
  smemAtomic_noRegWrites .umin 2 2 i

theorem sBufferAtomicSmaxX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicSmaxX2 c i) :=
  smemAtomic_noRegWrites .smax 2 2 i

theorem sBufferAtomicUmaxX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicUmaxX2 c i) :=
  smemAtomic_noRegWrites .umax 2 2 i

theorem sBufferAtomicAndX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicAndX2 c i) :=
  smemAtomic_noRegWrites .and 2 2 i

theorem sBufferAtomicOrX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicOrX2 c i) :=
  smemAtomic_noRegWrites .or 2 2 i

theorem sBufferAtomicXorX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicXorX2 c i) :=
  smemAtomic_noRegWrites .xor 2 2 i

theorem sBufferAtomicIncX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicIncX2 c i) :=
  smemAtomic_noRegWrites .inc 2 2 i

theorem sBufferAtomicDecX2_noRegWrites (i : SmemFields) : NoRegWrites (sBufferAtomicDecX2 c i) :=
  smemAtomic_noRegWrites .dec 2 2 i

theorem sAtomicSwap_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSwap c i) :=
  smemAtomic_noRegWrites .swap 1 1 i

theorem sAtomicCmpswap_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicCmpswap c i) :=
  smemAtomic_noRegWrites .cmpswap 1 2 i

theorem sAtomicAdd_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicAdd c i) :=
  smemAtomic_noRegWrites .add 1 1 i

theorem sAtomicSub_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSub c i) :=
  smemAtomic_noRegWrites .sub 1 1 i

theorem sAtomicSmin_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSmin c i) :=
  smemAtomic_noRegWrites .smin 1 1 i

theorem sAtomicUmin_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicUmin c i) :=
  smemAtomic_noRegWrites .umin 1 1 i

theorem sAtomicSmax_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSmax c i) :=
  smemAtomic_noRegWrites .smax 1 1 i

theorem sAtomicUmax_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicUmax c i) :=
  smemAtomic_noRegWrites .umax 1 1 i

theorem sAtomicAnd_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicAnd c i) :=
  smemAtomic_noRegWrites .and 1 1 i

theorem sAtomicOr_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicOr c i) :=
  smemAtomic_noRegWrites .or 1 1 i

theorem sAtomicXor_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicXor c i) :=
  smemAtomic_noRegWrites .xor 1 1 i

theorem sAtomicInc_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicInc c i) :=
  smemAtomic_noRegWrites .inc 1 1 i

theorem sAtomicDec_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicDec c i) :=
  smemAtomic_noRegWrites .dec 1 1 i

theorem sAtomicSwapX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSwapX2 c i) :=
  smemAtomic_noRegWrites .swap 2 2 i

theorem sAtomicCmpswapX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicCmpswapX2 c i) :=
  smemAtomic_noRegWrites .cmpswap 2 4 i

theorem sAtomicAddX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicAddX2 c i) :=
  smemAtomic_noRegWrites .add 2 2 i

theorem sAtomicSubX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSubX2 c i) :=
  smemAtomic_noRegWrites .sub 2 2 i

theorem sAtomicSminX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSminX2 c i) :=
  smemAtomic_noRegWrites .smin 2 2 i

theorem sAtomicUminX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicUminX2 c i) :=
  smemAtomic_noRegWrites .umin 2 2 i

theorem sAtomicSmaxX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicSmaxX2 c i) :=
  smemAtomic_noRegWrites .smax 2 2 i

theorem sAtomicUmaxX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicUmaxX2 c i) :=
  smemAtomic_noRegWrites .umax 2 2 i

theorem sAtomicAndX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicAndX2 c i) :=
  smemAtomic_noRegWrites .and 2 2 i

theorem sAtomicOrX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicOrX2 c i) :=
  smemAtomic_noRegWrites .or 2 2 i

theorem sAtomicXorX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicXorX2 c i) :=
  smemAtomic_noRegWrites .xor 2 2 i

theorem sAtomicIncX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicIncX2 c i) :=
  smemAtomic_noRegWrites .inc 2 2 i

theorem sAtomicDecX2_noRegWrites (i : SmemFields) : NoRegWrites (sAtomicDecX2 c i) :=
  smemAtomic_noRegWrites .dec 2 2 i

/-! ## Ranges and store data -/

theorem resolveScalarStorageRange_width (sel count : Nat) {r : ScalarRange}
    (h : resolveScalarStorageRange c sel count = some r) : r.width = count := by
  unfold resolveScalarStorageRange at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h; rfl
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; rfl

theorem resolveScalarRegisterRangeP_width (sel count : Nat) (g : Loc → BitVec 64)
    {r : ScalarRange} (h : (resolveScalarRegisterRangeP c sel count).run g = some r) :
    r.width = count := by
  unfold resolveScalarRegisterRangeP at h
  split at h
  · cases h
  · rename_i r' hr
    have hw := resolveScalarStorageRange_width sel count hr
    split at h
    · simp only [Rd.run_bind, Rd.run_pure'] at h
      split at h <;> (cases h; first | exact hw | rfl)
    · cases h; exact hw

theorem scalarWriteRangeP_width (r : ScalarRange) (g : Loc → BitVec 64) :
    ((scalarWriteRangeP r).run g).width = r.width := by
  unfold scalarWriteRangeP
  split
  · simp only [Rd.run_bind, Rd.run_pure']
    split <;> rfl
  · rfl

theorem resolveScalarDestinationRangeP_width (sel count : Nat) (g : Loc → BitVec 64)
    {r : ScalarRange} (h : (resolveScalarDestinationRangeP c sel count).run g = some r) :
    r.width = count := by
  unfold resolveScalarDestinationRangeP at h
  simp only [Rd.run_bind] at h
  split at h
  · simp at h
  · rename_i r' hr
    have hw := resolveScalarRegisterRangeP_width sel count g hr
    split at h
    · simp only [Rd.run_bind, Rd.run_pure', Option.some.injEq] at h
      subst h
      split <;> exact hw
    · simp only [Rd.run_pure', Option.some.injEq] at h
      subst h; exact hw

theorem scalarStoreWordsP_get (r : ScalarRange) (n k : Nat) (g : Loc → BitVec 64) (j : Nat)
    (hj : j < 16) :
    ((scalarStoreWordsP c r n k).run g)[j] =
      if j < k ∧ j < n then (readScalarRegisterP c r j).run g else 0 := by
  induction k with
  | zero => simp [scalarStoreWordsP]
  | succ k ih =>
    rw [scalarStoreWordsP]
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte, Rd.run_bind, Rd.run_pure', Vector.getElem_setIfInBounds, ih]
      by_cases hjk : k = j
      · subst hjk; simp [hk]
      · simp only [hjk, ↓reduceIte]
        by_cases h1 : j < k ∧ j < n <;> by_cases h2 : j < k + 1 ∧ j < n <;>
          simp only [h1, h2, ↓reduceIte] <;> first | rfl | (exfalso; omega)
    · simp only [hk, ↓reduceIte, Rd.run_bind, Rd.run_pure', ih]
      by_cases h1 : j < k ∧ j < n <;> by_cases h2 : j < k + 1 ∧ j < n <;>
        simp only [h1, h2, ↓reduceIte] <;> first | rfl | (exfalso; omega)

/-- The store data: dword `j` of the range for `j < n`, 0 otherwise. -/
theorem scalarStoreDataP_get (r : ScalarRange) (n : Nat) (g : Loc → BitVec 64) (j : Nat)
    (hj : j < 16) :
    ((scalarStoreDataP c r n).run g)[j] =
      if j < n then (readScalarRegisterP c r j).run g else 0 := by
  rw [scalarStoreDataP, scalarStoreWordsP_get r n 16 g j hj]
  simp [hj]

/-! ## Scalar requests -/

theorem ite_zero_or {p : Prop} [Decidable p] (x : BitVec 16) :
    (if p then x else 0) = 0 ∨ (if p then x else 0) = x := by
  by_cases hp : p <;> simp [hp]

/-- The scalar-buffer path changes only the dword mask; an atomic's mask is all or nothing. -/
theorem scalarBufferAddressP_atomic (sel : Nat) (base off : BitVec 64) (d : ScalarReq)
    (am sm : BitVec 64) (g : Loc → BitVec 64) {a : BitVec 64} {d' : ScalarReq}
    (h : (scalarBufferAddressP c sel base off d am sm).run g = some (a, d')) :
    d' = { d with loadDwordMask := d'.loadDwordMask } ∧
      (d.atomicOp ≠ .none → d'.loadDwordMask = 0 ∨
        d'.loadDwordMask = BitVec.ofNat 16 (2 ^ d.numDwords - 1)) := by
  unfold scalarBufferAddressP at h
  simp only [Rd.run_bind] at h
  split at h
  · simp at h
  · simp only [Rd.run_pure', Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨rfl, fun hop => ?_⟩
    have : (d.atomicOp != .none) = true := by simpa using hop
    simp only [this, ↓reduceIte]
    exact ite_zero_or _

/-- `smem_calculate_address` changes only the request's dword mask. -/
theorem smemCalculateAddressP_snd (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64) :
    ((smemCalculateAddressP c i d).run g).2 =
      { d with loadDwordMask := ((smemCalculateAddressP c i d).run g).2.loadDwordMask } := by
  unfold smemCalculateAddressP
  simp only [Rd.run_bind]
  rd_unfold
  all_goals first | rfl | exact (scalarBufferAddressP_atomic _ _ _ _ _ _ g ‹_›).1

/-- An atomic's dword mask is the initializer (not a buffer op) or all or nothing. -/
theorem smemCalculateAddressP_atomic_mask (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (hop : d.atomicOp ≠ .none) :
    ((smemCalculateAddressP c i d).run g).2.loadDwordMask = d.loadDwordMask ∨
      ((smemCalculateAddressP c i d).run g).2.loadDwordMask = 0 ∨
      ((smemCalculateAddressP c i d).run g).2.loadDwordMask =
        BitVec.ofNat 16 (2 ^ d.numDwords - 1) := by
  unfold smemCalculateAddressP
  simp only [Rd.run_bind]
  rd_unfold
  all_goals first
    | exact .inl (by trivial)
    | exact .inr ((scalarBufferAddressP_atomic _ _ _ _ _ _ g ‹_›).2 hop)

/-- The fields `smem_calculate_address` keeps. -/
theorem smemCalculateAddressP_fields (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64) :
    ((smemCalculateAddressP c i d).run g).2.dstRegister = d.dstRegister ∧
      ((smemCalculateAddressP c i d).run g).2.numDwords = d.numDwords ∧
      ((smemCalculateAddressP c i d).run g).2.elemSize = d.elemSize ∧
      ((smemCalculateAddressP c i d).run g).2.isLoad = d.isLoad ∧
      ((smemCalculateAddressP c i d).run g).2.atomicOp = d.atomicOp ∧
      ((smemCalculateAddressP c i d).run g).2.mtype = d.mtype ∧
      ((smemCalculateAddressP c i d).run g).2.waitCounterType = d.waitCounterType ∧
      ((smemCalculateAddressP c i d).run g).2.storeData = d.storeData := by
  rw [smemCalculateAddressP_snd i d g]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A body that hands over at most a scalar request satisfies `ReqMasks` vacuously. -/
theorem ReqMasks.of_scalar {b : Body}
    (h : ∀ g r, (ExceptT.run b).run g = .ok r → ∀ m, r.mem = some m → ∃ q, m = .scalar q) :
    ReqMasks c b := by
  intro g r hr m d hm hv
  obtain ⟨q, rfl⟩ := h g r hr m hm
  cases hv

/-- The request of an SMEM load: `n` dwords to the resolved destination (`n` registers). -/
theorem smemLoad_req (n : Nat) (i : SmemFields) (g : Loc → BitVec 64) {r : Result}
    (h : (ExceptT.run (smemLoad c n i)).run g = .ok r) {m : MemRequest} (hm : r.mem = some m) :
    ∃ q, m = .scalar q ∧ q.numDwords = n ∧ q.dstRegister.width = n ∧ q.isLoad = true ∧
      q.atomicOp = .none ∧ q.waitCounterType = .lgkmcnt := by
  unfold smemLoad at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
  · rename_i dst hdst
    have hw := resolveScalarDestinationRangeP_width i.sdata n g hdst
    simp only [run_bindX, run_liftRd] at h
    split at h
    · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
    · simp only [run_pureX, Except.ok.injEq] at h; subst h
      simp only [Option.some.injEq] at hm; subst hm
      obtain ⟨hd, hn, -, hl, ha, -, hc, -⟩ := smemCalculateAddressP_fields (c := c) i
        { dstRegister := dst, numDwords := n, elemSize := 4, signExtend := false, isLoad := true,
          waitCounterType := .lgkmcnt, mtype := mtypeFromFlagsGfx9 (i.glc != 0) } g
      exact ⟨_, rfl, hn, by rw [hd]; exact hw, hl, ha, hc⟩

/-- The request of an SMEM store: `n` dwords whose store data are the first `n` dwords of the
SDATA range. -/
theorem smemStore_req (n : Nat) (i : SmemFields) (g : Loc → BitVec 64) {r : Result}
    (h : (ExceptT.run (smemStore c n i)).run g = .ok r) {m : MemRequest} (hm : r.mem = some m) :
    ∃ q src, m = .scalar q ∧ (resolveScalarRegisterRangeP c i.sdata n).run g = some src ∧
      q.numDwords = n ∧ q.isLoad = false ∧ q.atomicOp = .none ∧
      ∀ j (hj : j < 16), q.storeData[j] =
        if j < n then (readScalarRegisterP c src j).run g else 0 := by
  unfold smemStore at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
  · rename_i src hsrc
    simp only [run_bindX, run_liftRd] at h
    split at h
    · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
    · simp only [run_pureX, Except.ok.injEq] at h; subst h
      simp only [Option.some.injEq] at hm; subst hm
      obtain ⟨-, hn, -, hl, ha, -, -, hs⟩ := smemCalculateAddressP_fields (c := c) i
        { numDwords := n, isLoad := false, waitCounterType := .lgkmcnt,
          mtype := mtypeFromFlagsGfx9 (i.glc != 0),
          storeData := (scalarStoreDataP c src n).run g } g
      exact ⟨_, src, rfl, hsrc, hn, hl, ha, fun j hj => by
        dsimp only; rw [hs]; exact scalarStoreDataP_get src n g j hj⟩

/-- The request of an SMEM atomic: one element of `n` dwords (`4 n` bytes) with the operation,
returning when GLC, Mtype UC, the destination the first `n` dwords of the SDATA range, the store
data its first `w` dwords, and the dword mask the initializer or all or nothing. -/
theorem smemAtomic_req (op : AtomicOp) (n w : Nat) (i : SmemFields) (hop : op ≠ .none)
    (g : Loc → BitVec 64) {r : Result} (h : (ExceptT.run (smemAtomic c op n w i)).run g = .ok r)
    {m : MemRequest} (hm : r.mem = some m) :
    ∃ q src, m = .scalar q ∧ (resolveScalarRegisterRangeP c i.sdata w).run g = some src ∧
      q.atomicOp = op ∧ q.numDwords = n ∧ q.elemSize = 4 * n ∧ q.isLoad = (i.glc != 0) ∧
      q.mtype = .uc ∧ q.dstRegister.width = n ∧
      (∀ j (hj : j < 16), q.storeData[j] =
        if j < w then (readScalarRegisterP c src j).run g else 0) ∧
      (q.loadDwordMask = 0xffff ∨ q.loadDwordMask = 0 ∨
        q.loadDwordMask = BitVec.ofNat 16 (2 ^ n - 1)) := by
  unfold smemAtomic at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
  · rename_i src hsrc
    simp only [run_bindX, run_liftRd] at h
    split at h
    · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
    · simp only [run_pureX, Except.ok.injEq] at h; subst h
      simp only [Option.some.injEq] at hm; subst hm
      have hmask := smemCalculateAddressP_atomic_mask (c := c) i
        { dstRegister := { (scalarWriteRangeP src).run g with width := n }, numDwords := n,
          elemSize := 4 * n, atomicOp := op, isLoad := i.glc != 0, mtype := .uc,
          storeData := (scalarStoreDataP c src w).run g, waitCounterType := .lgkmcnt } g hop
      obtain ⟨hd, hn, he, hl, ha, hmt, -, hs⟩ := smemCalculateAddressP_fields (c := c) i
        { dstRegister := { (scalarWriteRangeP src).run g with width := n }, numDwords := n,
          elemSize := 4 * n, atomicOp := op, isLoad := i.glc != 0, mtype := .uc,
          storeData := (scalarStoreDataP c src w).run g, waitCounterType := .lgkmcnt } g
      exact ⟨_, src, rfl, hsrc, ha, hn, he, hl, hmt, by rw [hd], fun j hj => by
        dsimp only; rw [hs]; exact scalarStoreDataP_get src w g j hj, hmask⟩

theorem smemLoad_masks (n : Nat) (i : SmemFields) : ReqMasks c (smemLoad c n i) :=
  ReqMasks.of_scalar fun g _ h _ hm =>
    let ⟨q, hq, _⟩ := smemLoad_req n i g h hm
    ⟨q, hq⟩

theorem smemStore_masks (n : Nat) (i : SmemFields) : ReqMasks c (smemStore c n i) :=
  ReqMasks.of_scalar fun g _ h _ hm =>
    let ⟨q, _, hq, _⟩ := smemStore_req n i g h hm
    ⟨q, hq⟩

/-- `smemAtomic_req` needs an operation; the masks hold for any. -/
theorem smemAtomic_masks (op : AtomicOp) (n w : Nat) (i : SmemFields) :
    ReqMasks c (smemAtomic c op n w i) := by
  refine ReqMasks.of_scalar fun g r h m hm => ?_
  unfold smemAtomic at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
  · simp only [run_bindX, run_liftRd] at h
    split at h
    · simp only [done, run_pureX, Except.ok.injEq] at h; subst h; cases hm
    · simp only [run_pureX, Except.ok.injEq] at h; subst h
      simp only [Option.some.injEq] at hm; subst hm
      exact ⟨_, rfl⟩

/-! ## Addresses -/

/-- IMM = 0 and SOE = 0: the register offset is the scalar selector `OFFSET[6:0]`. -/
theorem smemCalculateAddress_offsetSel (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (base : BitVec 64) (rv : BitVec 32) (himm : i.imm = 0) (hsoe : i.soffsetEn = 0)
    (hop : gfx9SmemIsBufferOp i.op = false) (hscratch : smemIsScratchOp i.op = false)
    (hb : (tryReadScalarSelector64P c (smemBaseSelector c i)).run g = some base)
    (hr : (tryReadScalarSelectorP c (i.offset % 128)).run g = some rv) :
    (smemCalculateAddressP c i d).run g =
      (some ((base &&& ~~~3) + (rv.setWidth 64 &&& ~~~3)), d) := by
  simp only [smemCalculateAddressP, Rd.run_bind, hb]
  simp [himm, hsoe, hop, hscratch, hr]

theorem smemIsScratchOp_not_buffer {op : Nat} (h : smemIsScratchOp op = true) :
    gfx9SmemIsBufferOp op = false := by
  simp only [smemIsScratchOp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [gfx9SmemIsBufferOp, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

/-- `s_scratch_*` with SOE: the SOFFSET register scaled by 64, then dword-aligned. -/
theorem smemCalculateAddress_scratch (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (base : BitVec 64) (rv : BitVec 32) (himm : i.imm ≠ 0) (hsoe : i.soffsetEn ≠ 0)
    (hscratch : smemIsScratchOp i.op = true)
    (hb : (tryReadScalarSelector64P c (smemBaseSelector c i)).run g = some base)
    (hr : (tryReadScalarSelectorP c i.soffset).run g = some rv) :
    (smemCalculateAddressP c i d).run g =
      (some ((base &&& ~~~3) + ((BitVec.ofNat 21 i.offset).signExtend 64 &&& ~~~3) +
        (rv.setWidth 64 * 64 &&& ~~~3)), d) := by
  have hop := smemIsScratchOp_not_buffer hscratch
  simp only [smemCalculateAddressP, Rd.run_bind, hb]
  simp [himm, hsoe, hop, hscratch, hr]

/-- `s_buffer_*` with IMM and without SOE: the canonical `base + offset` (both dword-aligned),
low two bits cleared. -/
theorem smemCalculateAddress_buffer (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (base : BitVec 64) (records : BitVec 32) (himm : i.imm ≠ 0) (hsoe : i.soffsetEn = 0)
    (hop : gfx9SmemIsBufferOp i.op = true)
    (hb : (tryReadScalarSelector64P c (smemBaseSelector c i)).run g = some base)
    (hr : (tryReadScalarSelectorP c (smemBaseSelector c i + 2)).run g = some records) :
    ((smemCalculateAddressP c i d).run g).1 =
      some (bufferVirtualAddress ((base &&& ~~~3) +
        ((BitVec.ofNat 21 i.offset).signExtend 64 &&& ~~~3)) &&& ~~~3) := by
  simp only [smemCalculateAddressP, Rd.run_bind, hb]
  simp [himm, hsoe, hop, scalarBufferAddressP, hr]

/-- `s_buffer_*` loads and stores with IMM and without SOE: the dword mask selects each dword whose
first byte is below the record bound (`records × stride`, rounded down to dwords). -/
theorem smemCalculateAddress_buffer_mask (i : SmemFields) (d : ScalarReq) (g : Loc → BitVec 64)
    (base : BitVec 64) (records : BitVec 32) (himm : i.imm ≠ 0) (hsoe : i.soffsetEn = 0)
    (hop : gfx9SmemIsBufferOp i.op = true) (hat : d.atomicOp = .none)
    (hb : (tryReadScalarSelector64P c (smemBaseSelector c i)).run g = some base)
    (hr : (tryReadScalarSelectorP c (smemBaseSelector c i + 2)).run g = some records) :
    ((smemCalculateAddressP c i d).run g).2 =
      let off := (BitVec.ofNat 21 i.offset).signExtend 64 &&& ~~~3
      let stride := ((base &&& ~~~3) >>> 48).toNat % 0x4000
      let bound := BitVec.ofNat 64 (records.toNat * (if stride == 0 then 1 else stride)) &&& ~~~3
      { d with loadDwordMask := scalarBufferLoadMask d.numDwords off.toInt bound.toNat } := by
  simp only [smemCalculateAddressP, Rd.run_bind, hb]
  simp [himm, hsoe, hop, scalarBufferAddressP, hr, hat]

end RjIsa.Verify.Mem
