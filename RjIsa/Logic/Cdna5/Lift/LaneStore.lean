-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneRuns

/-!
# The machine step of a per-lane global store

`global_store_b32/b64 v[V], v[R ..], s[S:S+1] [offset:ioff] [scale_offset]` with SADDR: every
EXEC lane `l` writes its data VGPRs' bytes (`laneByte`) at its own address
`laneAddr s S V sc ioff l = s[S:S+1] + sext(v[V][l]) * sc + ioff` (64-bit), the scale `sc` being
`4 * cnt` under `scale_offset` and 1 otherwise (`scaleOf`, `Mem.Cdna5.Flat.globalAddressesP`).

The library's `MemLift.machine_step_gstore` needs one VGPR offset on every EXEC lane and no
`scale_offset` (`MemLift.SaddrOk.scale`). This file drops both:

* `gstoreReqL_of`: the body forms the request of `gaddrReqS` (the lane addresses with the scale),
  which is a per-lane request (`GStoreReqL`).
* `texelAccess_lstore`, `memIssue_lstore`: when the EXEC lanes ascend (`LaneAsc`) the coalescer
  takes the lane-ordered path (`coalescedRuns_asc`), whose transfers write the lanes' bytes in
  ascending lane order (`lstoreMem`).
* `machine_step_lstore`: the machine step.

Open: lanes that do not ascend (an overlap, or slots out of lane order) take the reordered or
interleaved paths of `Lanes.coalescedRuns` (`Lanes.reorderedRuns`, `Lanes.splitRuns`,
`Lanes.groupRuns`, `Lanes.gather`, `Lanes.interleavedRowMask`), which this file does not cover.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem RjIsa.Logic
open RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf foldl_add_req)
open RjIsa.Verify.AccessLog (LogExt transferKeys)

-- Generic over the wave's register counts (`Gfx1250Regs`); the launch supplies its own.
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


variable {inp : Inputs}

/-! ## The body -/

/-- The SADDR fields of a store's encoding name an SGPR pair the wave owns (any `scale_offset`). -/
structure SaddrOkL (F : Mem.Cdna5.Flat.Fields) : Prop where
  le : F.saddr ≤ Sel.modernNull
  ne : F.saddr ≠ Sel.modernNull
  res : resolveScalarStorageRange cfg F.saddr 2 = some ⟨.sgpr, F.saddr, 2⟩
  own : ownsSgpr cfg F.saddr 2 = true

/-- The request of `globalAddressesP` with SADDR (no FLAT translation), the VGPR offset scaled by
the access size under `scale_offset`. -/
def gaddrReqS (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) (d : Mem.Cdna5.VectorReq) (V : Nat) :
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
            BitVec.ofNat 64 (if F.scaleOffset then d.elemSize * d.numElems else 1) +
            Mem.Cdna5.Flat.signedIoffset F
      else d.perLaneAddr[l] }

set_option maxHeartbeats 1000000 in
theorem gaddr_runS (env : Mem.Cdna5.Flat.Env) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (d : Mem.Cdna5.VectorReq) (V : Nat) (htr : d.transpose = 0) (hF : SaddrOkL F)
    (hV : (Mem.Cdna5.Flat.vgprP F.vaddr .src0).run (readLoc s) = V) :
    (Mem.Cdna5.Flat.globalAddressesP cfg env F false d).run (readLoc s) =
      (gaddrReqS F s d V, []) := by
  simp [Mem.Cdna5.Flat.globalAddressesP,
    Mem.Cdna5.Flat.initP, Mem.Cdna5.Flat.readSreg64OperandP, hF.le, tryReadScalarSelector64P,
    resolveScalarRegisterRangeP, hF.res, readScalarRegister64P, readSgpr64P, hF.own,
    Mem.Cdna5.Flat.hasSaddr, hF.ne, Vint.execMaskP_readLoc, htr, hV, foldl_keep,
    gaddrReqS]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The body of a GLOBAL store with SADDR** (any `scale_offset`): the request of `gaddrReqS`
with the store payload of the data VGPRs. -/
theorem gstore_runS (name : String) (n : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (V R : Nat) (hF : SaddrOkL F)
    (hV : (Mem.Cdna5.Flat.vgprP F.vaddr .src0).run (readLoc s) = V)
    (hR : (Mem.Cdna5.Flat.vgprP F.vsrc .src1).run (readLoc s) = R) :
    ((gstoreSpec name n).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] },
        req := some (.global { gaddrReqS F s ((gstoreSpec name n).baseReq F) V with
          storeData := (storeDataP cfg R n s.execMask).run (readLoc s) }) } := by
  have hg : ∀ env, _ := fun env =>
    gaddr_runS env F s ((gstoreSpec name n).baseReq F) V rfl hF hV
  simp only [gstoreSpec] at hg
  simp [Mem.Cdna5.Flat.Spec.run, gstoreSpec, Mem.Cdna5.Flat.Spec.setsDst,
    Mem.Cdna5.Flat.Spec.transposeEventsP, hg, hR, Vint.execMaskP_readLoc]

/-- The request a GLOBAL store with SADDR hands over (`gstore_runS`, the VGPR fields resolved). -/
def gstoreQS (name : String) (n : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) :
    Mem.Cdna5.VectorReq :=
  { gaddrReqS F s ((gstoreSpec name n).baseReq F) F.vaddr with
    storeData := (storeDataP cfg F.vsrc n s.execMask).run (readLoc s) }

/-- The scale of the VGPR offset of a store of `n` dwords: `4 * n` under `scale_offset`. -/
def scaleOf (F : Mem.Cdna5.Flat.Fields) (n : Nat) : Nat := if F.scaleOffset then 4 * n else 1

/-- The address of lane `l` of a global store with SADDR `s[S:S+1]`, VGPR offset `v[V]`, scale
`sc` and offset field `ioff`. -/
def laneAddr (s : WaveState cfg) (S V sc : Nat) (ioff : BitVec 64) (l : Nat) : BitVec 64 :=
  pack (s.readCell (.sgpr (S + 1))) (s.readCell (.sgpr S)) +
    (s.readCell (.vgpr V l)).signExtend 64 * BitVec.ofNat 64 sc + ioff

/-- The lane addresses of a store as numbers. -/
def laneAddrs (s : WaveState cfg) (S V sc : Nat) (ioff : BitVec 64) : Nat → Nat :=
  fun l => (laneAddr s S V sc ioff l).toNat

/-- The request of a plain global store of `n` dwords on the lanes of `E`, lane `l` at `a l`,
lane `l`'s byte `j` being `byte l j`. -/
structure GStoreReqL (q : Mem.Cdna5.VectorReq) (E : BitVec 64) (a : Nat → Nat) (n : Nat)
    (byte : Nat → Nat → BitVec 8) : Prop where
  lanes : q.laneMask = E
  wf : q.wfSize = 32
  stride : q.numElems * q.elemSize = 4 * n
  pos : 0 < n
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = a l
  data : ∀ l ∈ Lanes.lanesOf E.toNat 32, ∀ j < 4 * n,
    q.storeData.getD (l * (4 * n) + j) 0 = byte l j
  size : q.storeData.size = 32 * (4 * n)
  isLoad : q.isLoad = false
  atomic : q.atomicOp = .none
  scratch : q.requiresScratchBacking = false
  swizzle : q.scratchSwizzle = false
  elems : q.elementLaneMasks = #[]
  transpose : q.transpose = 0
  ldsDst : q.ldsDst = false
  ds2 : q.ds2Active = false
  ldsSrc : q.ldsSrc = false
  cluster : q.clusterMulticast = false
  block : q.isBlockTransfer = false

/-- **The request of a GLOBAL store** of 1 or 2 owned data VGPRs with SADDR, under VGPR-MSB mode
0: every EXEC lane stores its data VGPRs' bytes at its lane address. -/
theorem gstoreReqL_of (name : String) (n : Nat) (hn : n = 1 ∨ n = 2) (F : Mem.Cdna5.Flat.Fields)
    (s : WaveState cfg) (hm : s.vgprMsbMode = 0) (hF : SaddrOkL F)
    (hoV : ownsVgpr cfg F.vaddr 1 = true) (hoR : ownsVgpr cfg F.vsrc n = true) :
    ((gstoreSpec name n).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] }, req := some (.global (gstoreQS name n F s)) } ∧
    GStoreReqL (gstoreQS name n F s) s.execMask
      (laneAddrs s F.saddr F.vaddr (scaleOf F n) (Mem.Cdna5.Flat.signedIoffset F)) n
      (laneByte s F.vsrc) := by
  refine ⟨gstore_runS name n F s F.vaddr F.vsrc hF (vgprP_run s hm _ _) (vgprP_run s hm _ _), ?_⟩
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
            BitVec.ofNat 64 (if F.scaleOffset then 4 * n else 1) +
            Mem.Cdna5.Flat.signedIoffset F
      else _)[l]'(by omega)).toNat = _
    rw [Vector.getElem_ofFn]
    simp only [ha, ↓reduceIte]
    rw [regionLanesP_run5 s F.vaddr 1 s.execMask 0 hoV hl1 hE]
    rfl
  · intro l hl j hj
    obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
    have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
    exact storeDataP_getD s F.vsrc n s.execMask hn hoR hl1 hE hj
  · exact size_storeDataP s F.vsrc n s.execMask hn

/-! ## The issue -/

/-- The request list of a store whose EXEC lanes ascend: one request per lane-ordered run. -/
theorem reqsOf_lanes {q : Mem.Cdna5.VectorReq} {E : BitVec 64} {a : Nat → Nat} {n : Nat}
    {byte : Nat → Nat → BitVec 8} (h : GStoreReqL q E a n byte) (hasc : LaneAsc E a (4 * n))
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).map
          (runReq (4 * n))).toArray } := by
  have hS : 0 < 4 * n := by have := h.pos; omega
  have hlane : ∀ l < 32, E.toNat.testBit l = true →
      Lanes.addr q.toVectorReq.addrs l = a l := fun l h1 h2 => h.addr l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[] := h.elems
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, Array.isEmpty_empty,
      Bool.not_true]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = 4 * n := h.stride
    have hwf : q.toVectorReq.wfSize = 32 := h.wf
    rw [hst, hwf, coalescedRuns_asc hS
      (fun p l hpl hl hp hlb => by
        have hp32 : p < 32 := by omega
        rw [hlane p hp32 hp, hlane l hl hlb]
        exact hasc p l hpl hl (by rw [← BitVec.testBit_toNat]; exact hp)
          (by rw [← BitVec.testBit_toNat]; exact hlb))
      (fun l hl hlb => by
        rw [hlane l hl hlb]; exact htop l hl (by rw [← BitVec.testBit_toNat]; exact hlb))]
    rw [foldl_add_req (runReq (4 * n)) (fun p r hr => by simp only [hr, ↓reduceIte]; rfl)
      (fun r hr => ((laneOrderedRuns_runs _ _ _ hS).1 r hr).1)]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    unfold Lanes.laneOrderedRuns
    rw [this]
    rfl

theorem foldl_laneWrite_congr {a₁ a₂ : Nat → Nat} {S : Nat} {b₁ b₂ : Nat → Nat → BitVec 8} :
    ∀ (ls : List Nat) (M : Nat → BitVec 8),
      (∀ l ∈ ls, a₁ l = a₂ l ∧ ∀ j < S, b₁ l j = b₂ l j) →
      ls.foldl (laneWrite a₁ S b₁) M = ls.foldl (laneWrite a₂ S b₂) M
  | [], _, _ => rfl
  | l :: ls, M, h => by
    rw [List.foldl_cons, List.foldl_cons]
    obtain ⟨h1, h2⟩ := h l (List.mem_cons_self ..)
    have e : laneWrite a₁ S b₁ M l = laneWrite a₂ S b₂ M l := by
      funext x
      simp only [laneWrite, h1]
      by_cases hx : a₂ l ≤ x ∧ x < a₂ l + S
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact h2 _ (by omega)
      · rw [ite_eq_right hx, ite_eq_right hx]
    rw [e]
    exact foldl_laneWrite_congr ls _ fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- The transfers of a store whose EXEC lanes ascend complete and write `lstoreMem`. -/
theorem texelAccess_lstore {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {n : Nat} {byte : Nat → Nat → BitVec 8}
    (h : GStoreReqL q E a n byte) (hasc : LaneAsc E a (4 * n)) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 * n →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      m'.vm.mem.get = lstoreMem m.vm.mem.get E a (4 * n) byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  have hS : 0 < 4 * n := by have := h.pos; omega
  rw [Verify.MachineMem.texelAccess_store_eq s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl,
    reqsOf_lanes h hasc htop]
  obtain ⟨hR, hflat⟩ := laneOrderedRuns_runs q.toVectorReq.addrs E.toNat 32 hS
  generalize Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n) = R at hR hflat
  have hlane : ∀ r ∈ R, ∀ i < r.size / (4 * n), r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    intro r hr i hi
    rw [← hflat]
    exact List.mem_flatMap.2 ⟨r, hr, by simp [runLanes]; omega⟩
  have hE : ∀ l ∈ Lanes.lanesOf E.toNat 32, l < 32 ∧ E.getLsbD l = true := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact ⟨h1, by rw [← BitVec.testBit_toNat]; exact h2⟩
  have hsz : q.toVectorReq.storeData.size = 32 * (4 * n) := h.size
  have hW : ∀ r ∈ (R.map (runReq (4 * n))).toArray.toList.drop 0,
      WReqOk m.vm.layout q.toVectorReq.storeData.size r := fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨-, k, hk, hsize, ha⟩ := hR r0 hr0
      have hdiv : r0.size / (4 * n) = k := by rw [hsize, Nat.mul_div_cancel _ hS]
      have hin : ∀ i < k, r0.firstLane + i ∈ Lanes.lanesOf E.toNat 32 :=
        fun i hi => hlane r0 hr0 i (by omega)
      have haddr : ∀ i < k, a (r0.firstLane + i) = r0.address + i * (4 * n) := fun i hi => by
        rw [← h.addr _ (hin i hi)]; exact ha i hi
      obtain ⟨hl32, hlE⟩ := hE _ (hin (k - 1) (by omega))
      have htk := htop _ hl32 hlE
      rw [haddr (k - 1) (by omega)] at htk
      have e1 : (k - 1) * (4 * n) + 4 * n = k * (4 * n) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (Nat.succ_mul k' (4 * n)).symm
      refine ⟨rfl, ?_, ?_, fun x h1 h2 => ?_⟩
      · show r0.firstLane * (4 * n) + r0.size ≤ q.toVectorReq.storeData.size
        rw [hsz, hsize, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      · show r0.address + r0.size ≤ 2 ^ 64
        rw [hsize]; omega
      · simp only [runReq] at h1 h2
        rw [hsize] at h2
        have hd := Nat.div_add_mod (x - r0.address) (4 * n)
        have hm := Nat.mod_lt (x - r0.address) hS
        generalize (x - r0.address) / (4 * n) = i at hd
        have hik : i < k := by
          refine Nat.lt_of_not_le fun hki => ?_
          have := Nat.mul_le_mul_right (4 * n) hki
          rw [Nat.mul_comm (4 * n) i] at hd
          omega
        obtain ⟨hl1, hl2⟩ := hE _ (hin i hik)
        refine hdata _ hl1 hl2 x ?_ ?_ <;> rw [haddr i hik] <;> rw [Nat.mul_comm (4 * n) i] at hd <;>
          omega
  obtain ⟨t1, t0, t2, t3, t4, t5⟩ := transferRequests_writes m.vm.layout hp
    ((R.map (runReq (4 * n))).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := (R.map (runReq (4 * n))).toArray } }
    m hW rfl h.isLoad (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .write
    ((R.map (runReq (4 * n))).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := (R.map (runReq (4 * n))).toArray } }
    m (fun r hr => have w := hW r hr; ⟨w.plain, w.top, fun _ => w.fits, w.data⟩)
    (by rw [show q.toVectorReq.isLoad = false from h.isLoad]; rfl) rfl (by simp) rfl hs
  refine ⟨_, _, Prod.ext t1 (Prod.ext rfl rfl), t0, ?_, t3, t4, t5,
    lg.keys (by simp [List.flatMap_map, runReq])⟩
  rw [t2]
  simp only [List.drop_zero]
  rw [foldl_writeReq_runs hS _ R _ hR, hflat]
  unfold lstoreMem
  refine foldl_laneWrite_congr _ _ fun l hl => ⟨h.addr l hl, fun j hj => ?_⟩
  exact h.data l hl j hj

/-- The gfx1250 initiation of a per-lane global store whose EXEC lanes ascend: its transfers. -/
theorem initiate5_lstore (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {n : Nat} {byte : Nat → Nat → BitVec 8} (h : GStoreReqL q E a n byte)
    (hasc : LaneAsc E a (4 * n)) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 * n →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧
      m'.vm.mem.get = lstoreMem m.vm.mem.get E a (4 * n) byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6⟩ := texelAccess_lstore s h hasc pc m htop hdata hs hp
  refine ⟨st', m', ?_, r1, r2, r3, r4, r5, r6⟩
  have hl : q.toVectorReq.laneMask = E := h.lanes
  have hat : Mem.rejectsAtomic q.toVectorReq false = false := by
    simp [Mem.rejectsAtomic, h.atomic]
  have hpa : Mem.rejectsPrivateAtomic q.toVectorReq E = false := by
    simp [Mem.rejectsPrivateAtomic, h.scratch]
  have hpl : (Pipeline.global == Pipeline.local) = false := rfl
  unfold Mem.Cdna5.Pipe.initiate Mem.Cdna5.Pipe.initiateGlobal
  simp only [hl, hat, hpa, hpl, Bool.false_eq_true, ↓reduceIte, Verify.MachineMem.zero_and64,
    Verify.MachineMem.and_not_zero64, Verify.MachineMem.zero_bne64, e,
    Verify.MachineMem.zero_beq64, Bool.or_true]

theorem memIssue_lstore {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {n : Nat} {byte : Nat → Nat → BitVec 8} {s : WaveState cfg}
    {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .global) (htok : vt.info.tokens = [.storecnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : GStoreReqL q E a n byte) (hasc : LaneAsc E a (4 * n))
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 * n →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvs : s.wait.vscnt.toNat < 63) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧ dn.post = issuePost s [] k ∧
      dn.mem.vm.mem.get = lstoreMem m.vm.mem.get E a (4 * n) byte ∧
      dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  have hwf : Step.Cdna5.wrongFamily cfg = none := rfl
  have hcls : (Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  have hb' : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc (issuePre s)) = .ok { result := { writes := [] }, req := some (.global q) } := by
    rw [readLoc_issuePre]; exact hbody
  unfold Machine.Cdna5.memIssue
  rw [hd]
  simp only [hwf, hcls, hform]
  rw [executeLocked_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  rw [formRequest_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  simp only [WaveSctrl.raiseAluCauses_zero, issuePre_eq]
  have he : (issuePre s).execError.isSome = false := rfl
  have hc : ((issuePre s).trap.pendingAluCauses &&& (issuePre s).aluExceptionTrapEnables != 0) =
      false := by
    show ((0 : BitVec 32) &&& _ != 0) = false
    simp
  have hm : ((Mem.Cdna5.memForm name bf).mem.isNone &&
      (Mem.Cdna5.memForm name bf).memAt.isNone &&
      (Mem.Cdna5.Gen.Meta.classMeta d.cls).isSome) = false := rfl
  simp only [he, hc, hm, Bool.false_eq_true, ↓reduceIte]
  have hlsd : Mem.Cdna5.Pipe.ldsSourceData (cfg).waveSize.lanes (issuePre s).exec m.lds q = q := by
    simp [Mem.Cdna5.Pipe.ldsSourceData, hq.ldsSrc]
  have hun : Mem.Cdna5.Pipe.unmodeled (issuePre s).ident.clusterSize.toNat q = none := by
    simp [Mem.Cdna5.Pipe.unmodeled, hq.cluster]
  have hrv : ∀ pc, _ := fun pc => routeVector5_global (issuePre s) (some vt) q.toVectorReq
    pc (by simp [hva])
  have htag : ((Mem.Cdna5.MemRequest.global q).tag == "local") = false := rfl
  simp only [Machine.Cdna5.issueRequest1, hmeta, hlsd, hun, htag, Bool.false_eq_true,
    ↓reduceIte, hrv, hq.block]
  unfold Machine.Cdna5.issueRouted1
  have htk : ∀ pc, Mem.Issue.tokensOf (some vt)
      (.vector { req := q.toVectorReq, pipe := .global, issuePc := pc }) =
      [.storecnt] := by
    intro pc
    simp [Mem.Issue.tokensOf, htok]
  simp only [htk]
  obtain ⟨st', m', hI, i1, i2, i3, i4, -, i6⟩ := initiate5_lstore
    (Mem.Issue.acquire (issuePre s) [.storecnt]) hq hasc s.clearExecError.pc
    (Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) [.storecnt]) m) htop hdata hs hp
  simp only [hI]
  have hcu : (VmOutcome.complete == VmOutcome.unavailable) = false := rfl
  have hcc : (VmOutcome.complete == VmOutcome.complete) = true := rfl
  have hC := complete5_store (Mem.Issue.acquire (issuePre s) [.storecnt]) st' m'
    (by rw [i1]; exact hq.isLoad) (by rw [i1]; exact hq.ds2) (by rw [i1]; exact hq.transpose)
    (by rw [i1]; exact hq.ldsDst)
  simp only [hcu, hcc, Bool.false_eq_true, ↓reduceIte, hC]
  subst hsz
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact gstore_post s _ _ rfl hvs
  · exact i2
  · exact i3
  · exact i4
  · exact LogExt.congr_right (LogExt.congr_left i6 rfl rfl rfl) rfl rfl rfl

/-! ## The machine step -/

/-- The global store at word `k`: a decoded GLOBAL store of `cnt` (1 or 2) dwords with SADDR
whose encoding fields are `F` (any `scale_offset`), the SADDR pair and the VGPRs owned. -/
structure StoreOkL (b : BitVec 64) (code : Array (BitVec 32)) (k n cnt : Nat)
    (F : Mem.Cdna5.Flat.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((gstoreSpec name cnt).body {})) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .global ∧ vt.info.tokens = [.storecnt] ∧
    Mem.Cdna5.Flat.Fields.ofWords d.words = F
  hcnt : cnt = 1 ∨ cnt = 2
  saddr : SaddrOkL F
  ownV : ownsVgpr cfg F.vaddr 1 = true
  ownR : ownsVgpr cfg F.vsrc cnt = true

/-- **The machine step of a per-lane global store** (`global_store_b32/b64 vaddr, vdata,
s[S:S+1]`, any `scale_offset`): under VGPR-MSB mode 0, when the EXEC lanes' addresses ascend
(`LaneAsc`) and every lane's bytes are in bounds on a data page, each EXEC lane in ascending lane
order writes its data VGPRs' bytes at its lane address (`lstoreMem`); the wave is the plain issue
without writes (STOREcnt acquired and released at the completion), the code stays loaded. -/
theorem machine_step_lstore (b : BitVec 64) {code : Array (BitVec 32)}
    {st : Isa.cdna5.State cfg} {k n cnt : Nat} {F : Mem.Cdna5.Flat.Fields}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : StoreOkL b code k n cnt F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0)
    (hasc : LaneAsc st.slot.wave.execMask
      (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F))
      (4 * cnt))
    (htop : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true →
      laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F) l +
        4 * cnt ≤ 2 ^ 64)
    (hdata : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true → ∀ x,
      laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F) l
        ≤ x →
      x < laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F)
        l + 4 * cnt → DataOk st.cu.mem.vm.layout .write x)
    (hs : Scripted st.cu.mem.vm) (hvs : st.slot.wave.wait.vscnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave [] n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem.get = lstoreMem st.cu.mem.vm.mem.get st.slot.wave.execMask
        (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F))
        (4 * cnt) (laneByte st.slot.wave F.vsrc) ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .write st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F))
          (4 * cnt)) := by
  obtain ⟨d, name, vt, hd, hsz, hmc, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  obtain ⟨hrun, hq⟩ := gstoreReqL_of name cnt hS.hcnt F st.slot.wave hm hS.saddr hS.ownV hS.ownR
  have hbody : (ExceptT.run ((gstoreSpec name cnt).body {} cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }
            req := some (.global (gstoreQS name cnt F st.slot.wave)) } := by
    rw [gstore_body]
    have hw : (Step.Cdna5.instOfDecoded d).words = d.words := rfl
    rw [hw, hF, hrun]
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧ dn.post = issuePost st.slot.wave [] n ∧
        dn.mem.vm.mem.get = lstoreMem st.cu.mem.vm.mem.get st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt)
            (Mem.Cdna5.Flat.signedIoffset F)) (4 * cnt) (laneByte st.slot.wave F.vsrc) ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        LogExt vm dn.mem.vm (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .write st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F))
          (4 * cnt)) := by
    intro w ic vm hf hdw hvl hvm hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run ((gstoreSpec name cnt).body {} cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }
              req := some (.global (gstoreQS name cnt F st.slot.wave)) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_lstore (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hasc htop
      (fun l h1 h2 x h3 h4 => by
        show DataOk vm.layout .write x; rw [hvl]; exact hdata l h1 h2 x h3 h4) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvs
    refine ⟨dn, h1, h2, h3, ?_, ?_, h6, ?_⟩
    · rw [h4]; show lstoreMem vm.mem.get _ _ _ _ = _; rw [hvm]
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      have hS0 : 0 < 4 * cnt := by have := hq.pos; omega
      rw [Verify.AccessLog.laneOrderedRuns_laneArr hS0 hq.addr] at h7
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm, hvs'⟩ := fetch_decode hl hS.lt hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm hvs'
  have hfl : LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hS.lt (by rw [← hpc]; exact hf)
  have hpw : Auto.PlainW ([] : List Write) := fun _ h => by cases h
  have hiss' : RjIsa.Step.issuable dn.post = true := by
    rw [h3, issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hiss
  have hcode : ∀ j (h : j < code.size),
      MachineLift.wordAt dn.mem.vm.mem (b.toNat + 4 * j) = code[j] := by
    intro j hj
    rw [wordAt_of_data hl.lines hj (m := st.cu.mem.vm.mem)]
    · exact hl.words j hj
    · intro x hx
      rw [h4] at hx
      by_cases hin : ∃ l, l < 32 ∧ st.slot.wave.execMask.getLsbD l = true ∧
          laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt) (Mem.Cdna5.Flat.signedIoffset F)
            l ≤ x ∧
          x < laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt)
            (Mem.Cdna5.Flat.signedIoffset F) l + 4 * cnt
      · obtain ⟨l, h1, h2, h3, h4⟩ := hin
        exact (hdata l h1 h2 x h3 h4).2
      · exact absurd (lstoreMem_out (fun l h1 h2 hc => hin ⟨l, h1, h2, hc⟩)) hx
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := machine_step_mem (inp := inp) b hiss hrel hidle hl hS.lt
    hpc hd hmc (fun w' ic' vm' hf' hdw' hvl' hvm' hvs'' => by
      rw [hf] at hf'
      cases hf'
      exact h1) h2 hiss'
    (by rw [h3, issuePost_sleep]; exact hidle.sleep)
    (by rw [h3, issuePost_trap]; exact hidle.pend)
    h5 hcode
  refine ⟨u, u1, by rw [u2, h3], u4, u5, u6, ?_, ?_, ?_, ?_⟩
  · rw [u3, h4]
  · rw [u3, h5]
  · rw [u3]; exact h6
  · rw [u3]; exact hfl.trans h7

end RjIsa.Logic.Cdna5.Lift
