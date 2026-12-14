-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Store
import RjIsa.Verify.ExecVint
import RjIsa.Verify.OperandCdna5
import RjIsa.Verify.Operand

/-!
# The issue of a global store

`storeMem M E A size byte`: the bytes after every lane `l` of `E`, in lane order, writes
`byte l j` at `A + j` for `j < size` (a later lane overwrites an earlier one). `storeMem_congr`: stores of equal lane bytes give equal
memory. `memIssue_gstore`: the memory issue of a decoded global store whose request is uniform
(`GStoreReq`) finishes at once with the bytes `storeMem`, the wave the plain issue without
writes and the counters back (STOREcnt acquired and released at the completion).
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
open RjIsa.Verify.AccessLog (LogExt transferKeys)

/-! ## The bytes of a store -/

/-- Byte `j` of lane `l`'s data of a store from the VGPRs at `R`: byte `j % 4` of VGPR
`R + j / 4`. -/
def laneByte (s : WaveState cfg) (R l j : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((s.readCell (.vgpr (R + j / 4) l)).toNat >>> (8 * (j % 4)))

/-- The bytes after a store of `size` bytes at `A` from every lane of `E`, in lane order: byte
`j` of the range from lane `l` is `byte l j`. -/
def storeMem (M : Nat → BitVec 8) (E : BitVec 64) (A size : Nat)
    (byte : Nat → Nat → BitVec 8) : Nat → BitVec 8 :=
  (Lanes.lanesOf E.toNat 32).foldl
    (fun g l x => if A ≤ x ∧ x < A + size then byte l (x - A) else g x) M

theorem storeMem_out {M : Nat → BitVec 8} {E : BitVec 64} {A size : Nat}
    {byte : Nat → Nat → BitVec 8} {x : Nat} (hx : ¬ (A ≤ x ∧ x < A + size)) :
    storeMem M E A size byte x = M x := by
  unfold storeMem
  generalize Lanes.lanesOf E.toNat 32 = ls
  induction ls generalizing M with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons, ih]
    simp [hx]

/-- **Stores of equal lane bytes give equal memory**: the same EXEC lanes, address and size, and
on every EXEC lane the same bytes. -/
theorem storeMem_congr {M : Nat → BitVec 8} {E : BitVec 64} {A size : Nat}
    {b₁ b₂ : Nat → Nat → BitVec 8}
    (h : ∀ l < 32, E.getLsbD l = true → ∀ j < size, b₁ l j = b₂ l j) :
    storeMem M E A size b₁ = storeMem M E A size b₂ := by
  unfold storeMem
  have hm : ∀ l ∈ Lanes.lanesOf E.toNat 32, ∀ j < size, b₁ l j = b₂ l j := by
    intro l hl j hj
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact h l h1 (by rw [← BitVec.testBit_toNat]; exact h2) j hj
  revert hm
  generalize Lanes.lanesOf E.toNat 32 = ls
  intro hm
  induction ls generalizing M with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have e : (fun x => if A ≤ x ∧ x < A + size then b₁ l (x - A) else M x) =
        (fun x => if A ≤ x ∧ x < A + size then b₂ l (x - A) else M x) := by
      funext x
      by_cases hx : A ≤ x ∧ x < A + size
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact hm l (List.mem_cons_self ..) _ (by omega)
      · rw [ite_eq_right hx, ite_eq_right hx]
    rw [e]
    exact ih (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl'))

/-! ## The request -/

/-- The request of a plain global store of `n` dwords on the lanes of `E`, every one at `A`, lane
`l`'s byte `j` being `byte l j`. -/
structure GStoreReq (q : Mem.Cdna5.VectorReq) (E : BitVec 64) (A n : Nat)
    (byte : Nat → Nat → BitVec 8) : Prop where
  lanes : q.laneMask = E
  wf : q.wfSize = 32
  stride : q.numElems * q.elemSize = 4 * n
  pos : 0 < n
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = A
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

/-- The request list of a store whose lanes share one address: one request per EXEC lane, in lane
order. -/
theorem reqsOf_uniform {q : Mem.Cdna5.VectorReq} {E : BitVec 64} {A n : Nat}
    {byte : Nat → Nat → BitVec 8} (h : GStoreReq q E A n byte) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.lanesOf E.toNat 32).map (laneReq A (4 * n))).toArray } := by
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[] := h.elems
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, Array.isEmpty_empty,
      Bool.not_true]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = 4 * n := h.stride
    rw [hst, h.wf, coalescedRuns_uniform (by have := h.pos; omega) h.addr]
    rw [foldl_add_runs _ (fun p r hr => by simp [hr]) A]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    rw [this]
    rfl

/-- The memory after the requests of a uniform store. -/
theorem foldl_laneReq {buf : Array (BitVec 8)} {A n : Nat} {byte : Nat → Nat → BitVec 8} :
    ∀ (ls : List Nat) (M : Nat → BitVec 8),
      (∀ l ∈ ls, ∀ j < 4 * n, buf.getD (l * (4 * n) + j) 0 = byte l j) →
      (ls.map (laneReq A (4 * n))).foldl (writeReq buf) M =
        ls.foldl (fun g l x => if A ≤ x ∧ x < A + 4 * n then byte l (x - A) else g x) M
  | [], _, _ => rfl
  | l :: ls, M, h => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have e : writeReq buf M (laneReq A (4 * n) l) =
        fun x => if A ≤ x ∧ x < A + 4 * n then byte l (x - A) else M x := by
      funext x
      simp only [writeReq, laneReq]
      by_cases hx : A ≤ x ∧ x < A + 4 * n
      · simp only [hx, and_self, ↓reduceIte]
        exact h l (List.mem_cons_self ..) _ (by omega)
      · simp only [hx, ↓reduceIte]
    rw [e]
    exact foldl_laneReq ls _ (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))

/-- The transfers of a uniform store complete and write `storeMem`. -/
theorem texelAccess_gstore {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {A n : Nat} {byte : Nat → Nat → BitVec 8} (h : GStoreReq q E A n byte)
    (pc : BitVec 64) (m : MemSys) (hA : A + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ x, A ≤ x → x < A + 4 * n → DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      m'.vm.mem.get = storeMem m.vm.mem.get E A (4 * n) byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.lanesOf E.toNat 32).flatMap fun _ =>
        transferKeys m.vm.layout.pageBytes .write A (4 * n)) := by
  rw [Verify.MachineMem.texelAccess_store_eq s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl,
    reqsOf_uniform h]
  have hW : ∀ r ∈ (((Lanes.lanesOf E.toNat 32).map (laneReq A (4 * n))).toArray).toList.drop 0,
      WReqOk m.vm.layout q.toVectorReq.storeData.size r := fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨l, hl, rfl⟩ := hr
      have hl32 := (mem_lanesOf.1 hl).1
      have hsz : q.toVectorReq.storeData.size = 32 * (4 * n) := h.size
      refine ⟨rfl, ?_, hA, fun x h1 h2 => hdata x h1 h2⟩
      show l * (4 * n) + 4 * n ≤ q.toVectorReq.storeData.size
      rw [hsz]
      have : (l + 1) * (4 * n) ≤ 32 * (4 * n) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      exact this
  obtain ⟨t1, t0, t2, t3, t4, t5⟩ := transferRequests_writes m.vm.layout hp
    (((Lanes.lanesOf E.toNat 32).map (laneReq A (4 * n))).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := ((Lanes.lanesOf E.toNat 32).map (laneReq A (4 * n))).toArray } }
    m hW rfl h.isLoad (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .write
    (((Lanes.lanesOf E.toNat 32).map (laneReq A (4 * n))).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := ((Lanes.lanesOf E.toNat 32).map (laneReq A (4 * n))).toArray } }
    m (fun r hr => have w := hW r hr; ⟨w.plain, w.top, fun _ => w.fits, w.data⟩)
    (by rw [show q.toVectorReq.isLoad = false from h.isLoad]; rfl) rfl (by simp) rfl hs
  refine ⟨_, _, Prod.ext t1 (Prod.ext rfl rfl), t0, ?_, t3, t4, t5,
    lg.keys (by simp [List.flatMap_map, laneReq])⟩
  · rw [t2]
    simp only [List.drop_zero]
    unfold storeMem
    exact foldl_laneReq _ _ fun l hl j hj => h.data l hl j hj

/-! ## The gfx1250 pipeline -/

/-- The gfx1250 routing of a GLOBAL (not FLAT) request: no lane in the shared aperture, nothing
moved, no routed issue info, no `ds_memviol`. -/
theorem routeVector5_global (s : WaveState cfg) (vt : Option Variant) (d : Mem.VectorReq)
    (pc : BitVec 64) (hv : vt.map (·.addressing) = some .global) :
    Mem.Cdna5.Pipe.routeVector s vt .global d pc =
      ({ req := d, pipe := .global, issuePc := pc }, false, 0, 0, #[], false) := by
  unfold Mem.Cdna5.Pipe.routeVector
  simp only [hv]
  simp (config := { decide := true }) only [↓reduceIte]
  have hz : Mem.lanesOf (0#64) (cfg).waveSize.lanes = [] := by
    simp [Mem.lanesOf, Lanes.lanesOf]
  simp [hz]
  rfl

/-- The gfx1250 initiation of a uniform global store: its transfers. -/
theorem initiate5_gstore (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {A n : Nat} {byte : Nat → Nat → BitVec 8} (h : GStoreReq q E A n byte)
    (pc : BitVec 64) (m : MemSys) (hA : A + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ x, A ≤ x → x < A + 4 * n → DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧
      m'.vm.mem.get = storeMem m.vm.mem.get E A (4 * n) byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.lanesOf E.toNat 32).flatMap fun _ =>
        transferKeys m.vm.layout.pageBytes .write A (4 * n)) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6⟩ := texelAccess_gstore s h pc m hA hdata hs hp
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

/-- The gfx1250 completion of a store writes nothing. -/
theorem complete5_store (s : WaveState cfg) (st : VState) (m : MemSys)
    (hl : st.req.isLoad = false) (hds2 : st.req.ds2Active = false) (ht : st.req.transpose = 0)
    (hlds : st.req.ldsDst = false) :
    Mem.Cdna5.Pipe.complete s { p := .vector st, privateMemviol := false } m = some (s, m) := by
  have htr : Mem.Cdna5.Pipe.transposed st = some st := by
    simp [Mem.Cdna5.Pipe.transposed, ht]
  have hld : Mem.Cdna5.Pipe.ldsDstLanes st = st := by
    simp [Mem.Cdna5.Pipe.ldsDstLanes, hlds]
  unfold Mem.Cdna5.Pipe.complete
  simp only [Bool.false_eq_true, ↓reduceIte, htr, Option.bind_some, hld,
    Verify.MachineMem.completeVector_store s st m.lds hl hds2 ht, Option.map_some]

/-- Acquiring then releasing one STOREcnt token restores a VScnt below the maximum. -/
theorem storecnt_roundtrip (w : WaitCounters) (h : w.vscnt.toNat < 63) :
    [WaitCounterType.storecnt].foldl WaitCounters.decrement
      ([WaitCounterType.storecnt].foldl WaitCounters.increment w) = w := by
  have hv : BitVec.ofNat 8 (min (w.vscnt.toNat + 1) WaitCounters.vscntMax) - 1 = w.vscnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.vscnt.isLt
    have h1 : (1 : BitVec 8).toNat = 1 := rfl
    simp only [WaitCounters.vscntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  simp only [List.foldl_cons, List.foldl_nil, WaitCounters.increment, WaitCounters.decrement,
    WaitCounters.satInc, hv]

/-- The post-state of a store issue is the plain issue without writes when the STOREcnt round
trip is the identity. -/
theorem gstore_post (s : WaveState cfg) (k : Nat) (p : BitVec 64)
    (hp : p = s.pc + BitVec.ofNat 64 (4 * k)) (hv : s.wait.vscnt.toNat < 63) :
    ({ Mem.Issue.release (Mem.Issue.acquire (issuePre s) [.storecnt]) [.storecnt] with pc := p } :
        WaveState cfg) = issuePost s [] k := by
  unfold issuePost
  rw [WaveSctrl.raiseAluCauses_zero, hp]
  have hw := storecnt_roundtrip s.wait hv
  simp only [Mem.Issue.release, Mem.Issue.acquire]
  rw [show (issuePre s).wait = s.wait from rfl, hw]
  rfl

theorem memIssue_gstore {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {A n : Nat} {byte : Nat → Nat → BitVec 8} {s : WaveState cfg} {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .global) (htok : vt.info.tokens = [.storecnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : GStoreReq q E A n byte) (hA : A + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ x, A ≤ x → x < A + 4 * n → DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvs : s.wait.vscnt.toNat < 63) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧ dn.post = issuePost s [] k ∧
      dn.mem.vm.mem.get = storeMem m.vm.mem.get E A (4 * n) byte ∧
      dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.lanesOf E.toNat 32).flatMap fun _ =>
        transferKeys m.vm.layout.pageBytes .write A (4 * n)) := by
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
  obtain ⟨st', m', hI, i1, i2, i3, i4, -, i6⟩ := initiate5_gstore
    (Mem.Issue.acquire (issuePre s) [.storecnt]) hq s.clearExecError.pc
    (Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) [.storecnt]) m) hA hdata hs hp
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

end RjIsa.Logic.Cdna5.MemLift
