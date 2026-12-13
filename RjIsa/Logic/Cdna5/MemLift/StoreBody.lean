-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.StoreIssue

/-!
# The body of a global store with SADDR

`gstore_run`: the body of `global_store_b32/b64 vaddr, vdata, s[S:S+1]` forms the request of
`gaddrReq` (SADDR plus the VGPR offset plus the offset field) with the payload of its data VGPRs.
`gstoreReq_of`: under VGPR-MSB mode 0, with the VGPR offset `C` on every EXEC lane, that request
is uniform (`GStoreReq`): every EXEC lane stores its data VGPRs' bytes (`laneByte`) at
`gAddr5`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf)

/-- A GLOBAL store descriptor of `n` dwords (`global_store_b32` .. `_b128`). -/
def gstoreSpec (name : String) (n : Nat) : Mem.Cdna5.Flat.Spec :=
  { name, seg := .global, shape := .store n, elemSize := 4, numElems := n }

/-- The request of `globalAddressesP` with SADDR (no FLAT translation, no scale). -/
def gaddrReq (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) (d : Mem.Cdna5.VectorReq) (V : Nat) :
    Mem.Cdna5.VectorReq :=
  { d with
    laneMask := s.execMask
    execMask := s.execMask
    wfSize := 32
    wgId := (readLoc s Loc.wgId).toNat
    wfId := (readLoc s Loc.waveSlot).toNat
    perLaneAddr := Vector.ofFn fun l =>
      if Mem.Cdna5.Flat.active cfg s.execMask l.val then
        pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
          ((regionLanesP cfg V 1 s.execMask 0).run (readLoc s) l.val).signExtend 64 *
            BitVec.ofNat 64 1 + Mem.Cdna5.Flat.signedIoffset F
      else d.perLaneAddr[l] }

theorem foldl_keep {α β : Type} (a : α) (l : List β) : List.foldl (fun m _ => m) a l = a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact ih a

/-- The SADDR fields of a store's encoding name an SGPR pair the wave owns. -/
structure SaddrOk (F : Mem.Cdna5.Flat.Fields) : Prop where
  le : F.saddr ≤ Sel.modernNull
  ne : F.saddr ≠ Sel.modernNull
  res : resolveScalarStorageRange cfg F.saddr 2 = some ⟨.sgpr, F.saddr, 2⟩
  own : ownsSgpr cfg F.saddr 2 = true
  scale : F.scaleOffset = false

set_option maxHeartbeats 1000000 in
theorem gaddr_run (env : Mem.Cdna5.Flat.Env) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (d : Mem.Cdna5.VectorReq) (V : Nat) (htr : d.transpose = 0) (hF : SaddrOk F)
    (hV : (Mem.Cdna5.Flat.vgprP F.vaddr .src0).run (readLoc s) = V) :
    (Mem.Cdna5.Flat.globalAddressesP cfg env F false d).run (readLoc s) =
      (gaddrReq F s d V, []) := by
  simp [Mem.Cdna5.Flat.globalAddressesP,
    Mem.Cdna5.Flat.initP, Mem.Cdna5.Flat.readSreg64OperandP, hF.le, tryReadScalarSelector64P,
    resolveScalarRegisterRangeP, hF.res, readScalarRegister64P, readSgpr64P, hF.own,
    Mem.Cdna5.Flat.hasSaddr, hF.ne, hF.scale, Vint.execMaskP_readLoc, htr, hV, foldl_keep,
    gaddrReq]
  with_unfolding_all rfl

set_option maxHeartbeats 1000000 in
/-- **The body of a GLOBAL store with SADDR**: the request of `gaddrReq` with the store payload
of the data VGPRs. -/
theorem gstore_run (name : String) (n : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (V R : Nat) (hF : SaddrOk F)
    (hV : (Mem.Cdna5.Flat.vgprP F.vaddr .src0).run (readLoc s) = V)
    (hR : (Mem.Cdna5.Flat.vgprP F.vsrc .src1).run (readLoc s) = R) :
    ((gstoreSpec name n).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] },
        req := some (.global { gaddrReq F s ((gstoreSpec name n).baseReq F) V with
          storeData := (storeDataP cfg R n s.execMask).run (readLoc s) }) } := by
  have hg : ∀ env, _ := fun env =>
    gaddr_run env F s ((gstoreSpec name n).baseReq F) V rfl hF hV
  simp only [gstoreSpec] at hg
  simp [Mem.Cdna5.Flat.Spec.run, gstoreSpec, Mem.Cdna5.Flat.Spec.setsDst,
    Mem.Cdna5.Flat.Spec.transposeEventsP, hg, hR, Vint.execMaskP_readLoc]

/-- A VGPR field under VGPR-MSB mode 0 names its register. -/
theorem vgprP_run (s : WaveState cfg) (hm : s.vgprMsbMode = 0) (f : Nat) (role : VgprMsbRole) :
    (Mem.Cdna5.Flat.vgprP f role).run (readLoc s) = f := by
  have hvo : Cdna5.OprType.vgpr.isVgprOnly = true := rfl
  have hst : Cdna5.staticVgprOffset .vgpr f = some f := by
    simp [Cdna5.staticVgprOffset, Cdna5.vgprIndex, hvo]
  have hb : s.vgprMsbForRole role = 0 := by
    simp only [WaveState.vgprMsbForRole, hm]
    cases role <;> rfl
  simp [Mem.Cdna5.Flat.vgprP, Cdna5.resolvedVgprOffsetP_run s hst, hb]

/-! ## The payload -/

theorem flatMap_block {α : Type} (g : Nat → List α) (K : Nat) (hg : ∀ l, (g l).length = K) :
    ∀ N, ((List.range N).flatMap g).length = N * K ∧
      ∀ l < N, ∀ j < K, ((List.range N).flatMap g)[l * K + j]? = (g l)[j]?
  | 0 => by simp
  | N + 1 => by
    obtain ⟨ih1, ih2⟩ := flatMap_block g K hg N
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ⟨by rw [List.length_append, ih1, hg, Nat.succ_mul], fun l hl j hj => ?_⟩
    by_cases h : l < N
    · have hlt : l * K + j < N * K :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K h)
      rw [List.getElem?_append_left (by rw [ih1]; exact hlt)]
      exact ih2 l h j hj
    · have e : l = N := by omega
      subst e
      rw [List.getElem?_append_right (by rw [ih1]; omega), ih1, Nat.add_sub_cancel_left]

/-- Byte `j` of lane `l`'s slot of a wave32 lane-major payload of `n` registers. -/
theorem laneMajorBytes_getD32 (n : Nat) (E : BitVec 64) (v : Nat → Nat → BitVec 32) {l j : Nat}
    (hl : l < 32) (hj : j < 4 * n) :
    (laneMajorBytes 32 n E v).getD (l * (4 * n) + j) 0 =
      if E.getLsbD l then BitVec.ofNat 8 ((v (j / 4) l).toNat >>> (8 * (j % 4))) else 0 := by
  have hin : ∀ l r, (if E.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).length = 4 := by
    intro l r; split <;> rfl
  have hout : ∀ l, ((List.range n).flatMap fun r =>
      if E.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).length = 4 * n := by
    intro l; rw [(flatMap_block _ 4 (hin l) n).1, Nat.mul_comm]
  obtain ⟨-, h2⟩ := flatMap_block _ (4 * n) hout 32
  unfold laneMajorBytes
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, h2 l hl j hj]
  have hj' : j = j / 4 * 4 + j % 4 := by omega
  rw [hj', (flatMap_block _ 4 (hin l) n).2 (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))]
  have e1 : (j / 4 * 4 + j % 4) / 4 = j / 4 := by omega
  have e2 : (j / 4 * 4 + j % 4) % 4 = j % 4 := by omega
  rw [e1, e2]
  have hk : j % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases he : E.getLsbD l = true
  · rw [ite_eq_left he, ite_eq_left he, Verify.MachineMem.le32_byte _ _ hk]
  · rw [ite_eq_right he, ite_eq_right he, Verify.MachineMem.zeros4_byte _ hk]

theorem size_laneMajorBytes32 (n : Nat) (E : BitVec 64) (v : Nat → Nat → BitVec 32) :
    (laneMajorBytes 32 n E v).size = 32 * (4 * n) := by
  have hin : ∀ l r, (if E.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).length = 4 := by
    intro l r; split <;> rfl
  have hout : ∀ l, ((List.range n).flatMap fun r =>
      if E.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).length = 4 * n := by
    intro l; rw [(flatMap_block _ 4 (hin l) n).1, Nat.mul_comm]
  unfold laneMajorBytes
  rw [List.size_toArray, (flatMap_block _ (4 * n) hout 32).1]

/-- A region read of the wave's VGPRs on an EXEC lane. -/
theorem regionLanesP_run5 (s : WaveState cfg) (R count : Nat) (E : BitVec 64) (rel : Nat)
    (ho : ownsVgpr cfg R count = true) {l : Nat} (hl : l < 32) (hE : E.getLsbD l = true) :
    (regionLanesP cfg R count E rel).run (readLoc s) l = s.readCell (.vgpr (R + rel) l) := by
  have hE0 : E ≠ 0 := by
    rintro rfl
    simp at hE
  have hlv : regionLive cfg R count E = true := by
    simp only [regionLive, ho, Bool.true_and, bne_iff_ne, ne_eq]
    exact hE0
  simp only [regionLanesP, hlv, ↓reduceIte]
  rw [Verify.MachineMem.readVgprLanesP_run]
  have : l ∈ List.range (cfg).lanes := by
    rw [List.mem_range]; exact hl
  simp [this]

theorem storeDataP_one (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    (storeDataP cfg R 1 E).run (readLoc s) =
      laneMajorBytes 32 1 E fun r l =>
        ([(regionLanesP cfg R 1 E 0).run (readLoc s)].getD r fun _ => 0) l := by
  simp [storeDataP, List.range_one, List.forIn_cons]
  rfl

theorem storeDataP_two (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    (storeDataP cfg R 2 E).run (readLoc s) =
      laneMajorBytes 32 2 E fun r l =>
        ([(regionLanesP cfg R 2 E 0).run (readLoc s),
          (regionLanesP cfg R 2 E 1).run (readLoc s)].getD r fun _ => 0) l := by
  simp [storeDataP, List.range_succ, List.forIn_cons]
  rfl

/-- The payload of a store of `n` (1 or 2) owned data VGPRs from `R`: lane `l`'s bytes are
`laneByte`. -/
theorem storeDataP_getD (s : WaveState cfg) (R n : Nat) (E : BitVec 64) (hn : n = 1 ∨ n = 2)
    (ho : ownsVgpr cfg R n = true) {l j : Nat} (hl : l < 32) (hE : E.getLsbD l = true)
    (hj : j < 4 * n) :
    ((storeDataP cfg R n E).run (readLoc s)).getD (l * (4 * n) + j) 0 = laneByte s R l j := by
  rcases hn with rfl | rfl
  · rw [storeDataP_one, laneMajorBytes_getD32 _ _ _ hl hj, ite_eq_left hE]
    have e : j / 4 = 0 := by omega
    rw [e]
    simp only [List.getD_cons_zero]
    rw [regionLanesP_run5 s R 1 E 0 ho hl hE, laneByte, e]
  · rw [storeDataP_two, laneMajorBytes_getD32 _ _ _ hl hj, ite_eq_left hE]
    have e : j / 4 = 0 ∨ j / 4 = 1 := by omega
    rcases e with e | e
    · rw [e]
      simp only [List.getD_cons_zero]
      rw [regionLanesP_run5 s R 2 E 0 ho hl hE, laneByte, e]
    · rw [e]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [regionLanesP_run5 s R 2 E 1 ho hl hE, laneByte, e]

theorem size_storeDataP (s : WaveState cfg) (R n : Nat) (E : BitVec 64) (hn : n = 1 ∨ n = 2) :
    ((storeDataP cfg R n E).run (readLoc s)).size = 32 * (4 * n) := by
  rcases hn with rfl | rfl
  · rw [storeDataP_one, size_laneMajorBytes32]
  · rw [storeDataP_two, size_laneMajorBytes32]

/-! ## The request of a GLOBAL store -/

/-- The request a GLOBAL store with SADDR hands over (`gstore_run`, the VGPR fields resolved). -/
def gstoreQ (name : String) (n : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) :
    Mem.Cdna5.VectorReq :=
  { gaddrReq F s ((gstoreSpec name n).baseReq F) F.vaddr with
    storeData := (storeDataP cfg F.vsrc n s.execMask).run (readLoc s) }

/-- The address of a GLOBAL store with SADDR whose VGPR offset is `C` on every EXEC lane. -/
def gAddr5 (s : WaveState cfg) (F : Mem.Cdna5.Flat.Fields) (C : BitVec 32) : BitVec 64 :=
  pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
    C.signExtend 64 * BitVec.ofNat 64 1 + Mem.Cdna5.Flat.signedIoffset F

/-- **The request of a GLOBAL store** of 1 or 2 owned data VGPRs with SADDR, under VGPR-MSB mode
0, whose VGPR offset is `C` on every EXEC lane: every EXEC lane stores its data VGPRs' bytes at
`gAddr5`. -/
theorem gstoreReq_of (name : String) (n : Nat) (hn : n = 1 ∨ n = 2) (F : Mem.Cdna5.Flat.Fields)
    (s : WaveState cfg) (C : BitVec 32) (hm : s.vgprMsbMode = 0) (hF : SaddrOk F)
    (hoV : ownsVgpr cfg F.vaddr 1 = true) (hoR : ownsVgpr cfg F.vsrc n = true)
    (hC : ∀ l < 32, s.execMask.getLsbD l = true → s.readCell (.vgpr F.vaddr l) = C) :
    ((gstoreSpec name n).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] }, req := some (.global (gstoreQ name n F s)) } ∧
    GStoreReq (gstoreQ name n F s) s.execMask (gAddr5 s F C).toNat n (laneByte s F.vsrc) := by
  refine ⟨gstore_run name n F s F.vaddr F.vsrc hF (vgprP_run s hm _ _) (vgprP_run s hm _ _), ?_⟩
  have hn0 : 0 < n := by omega
  refine ⟨rfl, rfl, by show n * 4 = 4 * n; omega, hn0, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩
  · intro l hl
    obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
    have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
    rw [Verify.MachineMem.addrs_getD _ (by omega)]
    have ha : Mem.Cdna5.Flat.active cfg s.execMask l = true := by
      simp [Mem.Cdna5.Flat.active, hE]
      exact hl1
    show ((Vector.ofFn fun l : Fin 64 =>
      if Mem.Cdna5.Flat.active cfg s.execMask l.val then
        pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
          ((regionLanesP cfg F.vaddr 1 s.execMask 0).run (readLoc s) l.val).signExtend 64 *
            BitVec.ofNat 64 1 + Mem.Cdna5.Flat.signedIoffset F
      else _)[l]'(by omega)).toNat = _
    rw [Vector.getElem_ofFn]
    simp only [ha, ↓reduceIte]
    rw [regionLanesP_run5 s F.vaddr 1 s.execMask 0 hoV hl1 hE]
    simp only [Nat.add_zero]
    rw [hC l hl1 hE]
    rfl
  · intro l hl j hj
    obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
    have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
    exact storeDataP_getD s F.vsrc n s.execMask hn hoR hl1 hE hj
  · exact size_storeDataP s F.vsrc n s.execMask hn

end RjIsa.Logic.Cdna5.MemLift
