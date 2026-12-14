-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLift
import RjIsa.Verify.MachineCdna5Mem
import RjIsa.Verify.MachineMem
import RjIsa.Verify.AccessLog
import RjIsa.Logic.Examples.Cdna5.Bodies

/-!
# The scalar load on the gfx1250 machine

The pieces of one `s_load_b32/b64/b96/b128` (no SOFFSET) on the gfx1250 wave machine with memory
(`Logic.Cdna5.mmachine`, the `forms5` table): the locked execution of a memory form
(`executeLocked_memForm`), the scalar request the body forms (`sloadReq`), its initiation and
completion (`initiateScalar_load`, `completeScalar_load`: the destination SGPRs get the
little-endian dwords `wordOf` of the backing, the writes `loadW`), KMcnt's round trip
(`kmcnt_roundtrip`) and the memory issue of a decoded scalar load (`memIssue_sload`). `cfg` is
gfx1250 wave32 (`WaveConfig.gfx1250Full`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjIsa.Verify.AccessLog (LogExt transferKeys)

abbrev cfg : WaveConfig := WaveConfig.gfx1250Full

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


/-- The locked pre-state of a memory body: the error and the setreg latch cleared. -/
theorem executeLocked_memForm {name : String} {b : Mem.Cdna5.MemFn} {i : Cdna5.Inst}
    {s : WaveState cfg} {q : Mem.Cdna5.MemRequest}
    (hb : (ExceptT.run (b cfg i)).run (readLoc s.clearExecError.clearSetregVgprMsbHazard) =
      .ok { result := { writes := [] }, req := some q }) :
    Step.Cdna5.executeLocked cfg (Mem.Cdna5.memForm name b) i s =
      .ok (s.clearExecError.clearSetregVgprMsbHazard, { writes := [], mem := q.toCdna4 }) := by
  have h1 : (ExceptT.run (b cfg i).toBody).run (readLoc s.clearExecError.clearSetregVgprMsbHazard) =
      .ok { writes := [], mem := q.toCdna4 } := by
    simp only [Mem.Cdna5.Body.toBody, Functor.map, ExceptT.map, ExceptT.mk, ExceptT.run,
      Rd.run_bind]
    simp only [ExceptT.run] at hb
    rw [hb]
    rfl
  have h2 := Examples.Cdna5.lockedBody_run (f := Mem.Cdna5.memForm name b) rfl i _ h1
  unfold Step.Cdna5.executeLocked
  simp only [WaveState.consumeSetregVgprMsbHazard, Mem.Cdna5.memForm, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Step.Cdna5.runKernel, runBody]
  simp only [Mem.Cdna5.memForm] at h2
  rw [h2]
  rfl

/-! ## Bytes -/

/-- The little-endian word of the four bytes of `f` at `a`. -/
def wordOf (f : Nat → BitVec 8) (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (leValue #[f a, f (a + 1), f (a + 2), f (a + 3)])

theorem wordAt_eq (m : Backing) (a : Nat) : MachineLift.wordAt m a = wordOf m.get a := by
  rw [MachineLift.wordAt, MachineLift.getN_four]
  rfl

/-! ## The scalar pipeline -/

/-- The scalar load request of an `s_load` of `n` dwords into `s[D:D+n-1]` at `A`. -/
def sloadReq (D n : Nat) (mt : Mtype) (A : BitVec 64) : ScalarReq :=
  { addr := A, dstRegister := ⟨.sgpr, D, n⟩, numDwords := n, elemSize := 4, signExtend := false,
    isLoad := true, waitCounterType := .kmcnt, mtype := mt }

/-- A plain scalar load over data bytes completes and fills the response from the backing. -/
theorem initiateScalar_load {D n : Nat} {mt : Mtype} {A : BitVec 64} {m : MemSys}
    (hA : A.toNat + 4 * n ≤ 2 ^ 64) (hn : n ≤ 16)
    (hdata : ∀ x, A.toNat ≤ x → x < A.toNat + 4 * n → DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    (initiateScalar { req := sloadReq D n mt A } m).1 = .complete ∧
      (initiateScalar { req := sloadReq D n mt A } m).2.1 = none ∧
      (initiateScalar { req := sloadReq D n mt A } m).2.2.1.req = sloadReq D n mt A ∧
      (∀ j, (initiateScalar { req := sloadReq D n mt A } m).2.2.1.response.getD j 0 =
        if j < 4 * n then m.vm.mem.get (A.toNat + j) else 0) ∧
      (initiateScalar { req := sloadReq D n mt A } m).2.2.2.vm.mem = m.vm.mem ∧
      (initiateScalar { req := sloadReq D n mt A } m).2.2.2.vm.layout = m.vm.layout ∧
      Scripted (initiateScalar { req := sloadReq D n mt A } m).2.2.2.vm ∧
      (initiateScalar { req := sloadReq D n mt A } m).2.2.2.lds = m.lds ∧
      LogExt m.vm (initiateScalar { req := sloadReq D n mt A } m).2.2.2.vm
        (transferKeys m.vm.layout.pageBytes .read A.toNat (4 * n)) := by
  have hbuf : 0 + 4 * n ≤ (Array.replicate 64 (0 : BitVec 8)).size := by simp; omega
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := Verify.MachineMem.transferLoop_read A.toNat (4 * n) 0
    (4 * n + 1) 0 m.vm (Array.replicate 64 0) hs hp (by omega) (Nat.zero_le _) hbuf
    (fun x h1 h2 => hdata x (by omega) h2)
  obtain ⟨-, l2, -, -⟩ := Verify.AccessLog.transferLoop_log .read A.toNat (4 * n) 0
    (4 * n + 1) 0 m.vm (Array.replicate 64 0) hs hp (by omega) (fun h => by cases h)
    (fun x h1 h2 => hdata x (by omega) h2)
  have ht := Verify.MachineMem.transfer_eq m.vm .read A.toNat (4 * n) 0 0
    (Array.replicate 64 0) hA
  unfold initiateScalar
  have hk : (AccessKind.read == AccessKind.write) = false := rfl
  simp (config := { decide := true }) only [sloadReq, SState.transfer, hk, Bool.false_eq_true,
    ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false]
  rw [ht]
  refine ⟨r1, trivial, trivial, fun j => ?_, r4, r5, r6, trivial, l2⟩
  rw [r3]
  by_cases hj : j < 4 * n
  · simp [hj]
  · simp only [Nat.zero_add, Nat.zero_le, hj, and_false, ↓reduceIte]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl

/-- The SGPR writes of an `s_load` of `n` dwords into `s[D:D+n-1]` from the bytes `f` at `A`. -/
theorem initiateScalar_load' {D n : Nat} {mt : Mtype} {A : BitVec 64} {m : MemSys}
    (hA : A.toNat + 4 * n ≤ 2 ^ 64) (hn : n ≤ 16)
    (hdata : ∀ x, A.toNat ≤ x → x < A.toNat + 4 * n → DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st m', initiateScalar { req := sloadReq D n mt A } m = (.complete, none, st, m') ∧
      st.req = sloadReq D n mt A ∧
      (∀ j, st.response.getD j 0 = if j < 4 * n then m.vm.mem.get (A.toNat + j) else 0) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm (transferKeys m.vm.layout.pageBytes .read A.toNat (4 * n)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ :=
    initiateScalar_load (D := D) (mt := mt) hA hn hdata hs hp
  refine ⟨_, _, ?_, i3, i4, i5, i6, i7, i8, i9⟩
  rw [← i1, ← i2]

def loadW (f : Nat → BitVec 8) (D n : Nat) (A : BitVec 64) : List Write :=
  (List.range n).map fun i => .word (.sgpr (D + i)) (wordOf f (A.toNat + 4 * i))

theorem applyWrite_word (s : WaveState cfg) (x : Cell) (v : BitVec 32) :
    applyWrite s (.word x v) = s.writeCell x v := by
  simp only [Write.word, applyWrite, BitVec.not_allOnes, BitVec.and_zero, BitVec.zero_or,
    BitVec.and_allOnes]

/-- The completion of a plain scalar load writes its dwords to the owned SGPRs. -/
theorem completeScalar_load (s : WaveState cfg) {st : SState} {D n : Nat} {mt : Mtype}
    {A : BitVec 64} (hreq : st.req = sloadReq D n mt A) (hD : ownsSgpr cfg D n = true) :
    completeScalar s st = some ((List.range n).foldl (fun s i =>
      s.writeCell (.sgpr (D + i)) (BitVec.ofNat 32 (leValue (slice st.response (4 * i) 4)))) s) := by
  unfold completeScalar
  simp only [hreq, sloadReq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD, Nat.min_self]

theorem foldl_writeCell_eq (s : WaveState cfg) (D : Nat) (F : Nat → BitVec 32) :
    ∀ L : List Nat, L.foldl (fun s i => s.writeCell (.sgpr (D + i)) (F i)) s =
      applyWrites s (L.map fun i => .word (.sgpr (D + i)) (F i))
  | [] => rfl
  | i :: L => by
    simp only [List.foldl_cons, List.map_cons, applyWrites, List.foldl_cons]
    rw [applyWrite_word]
    exact foldl_writeCell_eq _ D F L

/-- A scalar response word from the backing bytes. -/
theorem slice_word {resp : Array (BitVec 8)} {f : Nat → BitVec 8} {a n : Nat}
    (h : ∀ j, resp.getD j 0 = if j < 4 * n then f (a + j) else 0) {i : Nat} (hi : i < n) :
    BitVec.ofNat 32 (leValue (slice resp (4 * i) 4)) = wordOf f (a + 4 * i) := by
  have e : slice resp (4 * i) 4 = #[f (a + 4 * i), f (a + 4 * i + 1), f (a + 4 * i + 2),
      f (a + 4 * i + 3)] := by
    have hs : (slice resp (4 * i) 4).size = 4 := by simp [slice]
    apply Array.ext
    · rw [hs]; rfl
    · intro j h1 _
      rw [hs] at h1
      simp only [slice, Array.getElem_map, Array.getElem_range]
      rw [h, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      obtain _ | _ | _ | _ | j := j
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  rw [e]
  rfl

/-! ## The issue of an `s_load` -/

theorem lockedPre_issue (s : WaveState cfg) :
    Mem.Cdna5.lockedPre ({ s.clearExecError with
      trap := { s.clearExecError.trap with pendingAluCauses := 0 } } : WaveState cfg) =
      issuePre s := rfl

theorem issuePre_eq (s : WaveState cfg) :
    (({ s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } } :
      WaveState cfg).clearExecError.clearSetregVgprMsbHazard) = issuePre s := rfl

theorem formRequest_memForm {name : String} {b : Mem.Cdna5.MemFn} {i : Cdna5.Inst}
    {s : WaveState cfg} {q : Mem.Cdna5.MemRequest}
    (hb : (ExceptT.run (b cfg i)).run (readLoc (Mem.Cdna5.lockedPre s)) =
      .ok { result := { writes := [] }, req := some q }) :
    Mem.Cdna5.formRequest (Mem.Cdna5.memForm name b) i s = some q := by
  simp only [Mem.Cdna5.formRequest, Mem.Cdna5.formBody, Mem.Cdna5.memForm, Option.map_some,
    Option.bind_some, Mem.Cdna5.runBodyOn, hb]

/-- The tokens of a scalar load as `Mem.Cdna5.Issue.metaOf` gives them: KMcnt once
(`s_load_b32`) or twice (`s_load_b64` and wider). -/
def kmTok (t : List WaitCounterType) : Bool :=
  t == [.kmcnt] || t == [.kmcnt, .kmcnt]

theorem kmTok_cases {t : List WaitCounterType} (h : kmTok t = true) :
    t = [.kmcnt] ∨ t = [.kmcnt, .kmcnt] := by
  simpa [kmTok] using h

theorem kmcnt_roundtrip1 (w : WaitCounters) (hk : w.kmcnt.toNat < 30)
    (hl : w.lgkmcnt.toNat < 62) :
    [WaitCounterType.kmcnt].foldl WaitCounters.decrement
      ([WaitCounterType.kmcnt].foldl WaitCounters.increment w) = w := by
  have h1 : (1 : BitVec 8).toNat = 1 := rfl
  have hk' : BitVec.ofNat 8 (min (w.kmcnt.toNat + 1) WaitCounters.kmcntMax) - 1 = w.kmcnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.kmcnt.isLt
    simp only [WaitCounters.kmcntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  have hl' : BitVec.ofNat 8 (min (w.lgkmcnt.toNat + 1) WaitCounters.lgkmcntMax) - 1 =
      w.lgkmcnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.lgkmcnt.isLt
    simp only [WaitCounters.lgkmcntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  simp only [List.foldl_cons, List.foldl_nil, WaitCounters.increment, WaitCounters.decrement,
    WaitCounters.satInc, hk', hl']

theorem kmcnt_roundtrip2 (w : WaitCounters) (hk : w.kmcnt.toNat < 30)
    (hl : w.lgkmcnt.toNat < 62) :
    [WaitCounterType.kmcnt, .kmcnt].foldl WaitCounters.decrement
      ([WaitCounterType.kmcnt, .kmcnt].foldl WaitCounters.increment w) = w := by
  have h1 : (1 : BitVec 8).toNat = 1 := rfl
  have hk' : BitVec.ofNat 8 (min ((BitVec.ofNat 8 (min (w.kmcnt.toNat + 1) WaitCounters.kmcntMax)).toNat + 1)
      WaitCounters.kmcntMax) - 1 - 1 = w.kmcnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.kmcnt.isLt
    simp only [WaitCounters.kmcntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  have hl' : BitVec.ofNat 8 (min ((BitVec.ofNat 8 (min (w.lgkmcnt.toNat + 1) WaitCounters.lgkmcntMax)).toNat + 1)
      WaitCounters.lgkmcntMax) - 1 - 1 = w.lgkmcnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.lgkmcnt.isLt
    simp only [WaitCounters.lgkmcntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  simp only [List.foldl_cons, List.foldl_nil, WaitCounters.increment, WaitCounters.decrement,
    WaitCounters.satInc, hk', hl']

/-- KMcnt's round trip over a scalar load's tokens (`kmTok`): acquired at the issue, released at
the completion. -/
theorem kmcnt_roundtrip {t : List WaitCounterType} (ht : kmTok t = true) (w : WaitCounters)
    (hk : w.kmcnt.toNat < 30) (hl : w.lgkmcnt.toNat < 62) :
    t.foldl WaitCounters.decrement (t.foldl WaitCounters.increment w) = w := by
  rcases kmTok_cases ht with rfl | rfl
  · exact kmcnt_roundtrip1 w hk hl
  · exact kmcnt_roundtrip2 w hk hl

theorem writeCell_sgpr_wait (x : WaveState cfg) (i : Nat) (v : BitVec 32) (w : WaitCounters) :
    ({ x with wait := w } : WaveState cfg).writeCell (.sgpr i) v =
      { x.writeCell (.sgpr i) v with wait := w } := rfl

theorem foldl_writeCell_wait (D : Nat) (F : Nat → BitVec 32) (w : WaitCounters) :
    ∀ (L : List Nat) (x : WaveState cfg),
      L.foldl (fun s i => s.writeCell (.sgpr (D + i)) (F i)) ({ x with wait := w } : WaveState cfg) =
        { L.foldl (fun s i => s.writeCell (.sgpr (D + i)) (F i)) x with wait := w }
  | [], _ => rfl
  | i :: L, x => by
    simp only [List.foldl_cons]
    rw [writeCell_sgpr_wait]
    exact foldl_writeCell_wait D F w L _

theorem foldl_writeCell_wait_eq (D : Nat) (F : Nat → BitVec 32) :
    ∀ (L : List Nat) (x : WaveState cfg),
      (L.foldl (fun s i => s.writeCell (.sgpr (D + i)) (F i)) x).wait = x.wait
  | [], _ => rfl
  | i :: L, x => by
    simp only [List.foldl_cons]
    rw [foldl_writeCell_wait_eq D F L]
    rfl

/-- The post-state of an `s_load` issue is the plain issue of its SGPR writes when the KMcnt round
trip is the identity. -/
theorem sload_post {t : List WaitCounterType} (s : WaveState cfg) (D n k : Nat)
    (F : Nat → BitVec 32) (p : BitVec 64) (hp : p = s.pc + BitVec.ofNat 64 (4 * k))
    (hkm : s.wait.kmcnt.toNat < 30) (hlg : s.wait.lgkmcnt.toNat < 62) (ht : kmTok t = true) :
    ({ Mem.Issue.release ((List.range n).foldl (fun s i => s.writeCell (.sgpr (D + i)) (F i))
        (Mem.Issue.acquire (issuePre s) t)) t with pc := p } :
        WaveState cfg) =
      issuePost s ((List.range n).map fun i => .word (.sgpr (D + i)) (F i)) k := by
  unfold issuePost
  rw [WaveSctrl.raiseAluCauses_zero, ← foldl_writeCell_eq, hp]
  have hw := kmcnt_roundtrip ht s.wait hkm hlg
  have ha : Mem.Issue.acquire (issuePre s) t =
      { issuePre s with wait := List.foldl WaitCounters.increment (issuePre s).wait t } :=
    rfl
  rw [ha, foldl_writeCell_wait]
  simp only [Mem.Issue.release]
  rw [foldl_writeCell_wait_eq]
  rw [show (issuePre s).wait = s.wait from rfl, hw]

theorem memIssue_sload {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {n D : Nat} {mt : Mtype} {Af : (Loc → BitVec 64) → BitVec 64} {vt : Variant}
    {s : WaveState cfg} {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load n 4 false)))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (htok : kmTok vt.info.tokens = true)
    (hbody : ∀ g, (ExceptT.run (Mem.Cdna5.Smem.load n 4 false cfg
      (Step.Cdna5.instOfDecoded d))).run g =
        .ok { result := { writes := [] }, req := some (.scalar (sloadReq D n mt (Af g))) })
    (hD : ownsSgpr cfg D n = true) (hn : n ≤ 16)
    (hA : (Af (readLoc s)).toNat + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ x, (Af (readLoc s)).toNat ≤ x → x < (Af (readLoc s)).toNat + 4 * n →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes)
    (hkm : s.wait.kmcnt.toNat < 30) (hlg : s.wait.lgkmcnt.toNat < 62) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧
      dn.post = issuePost s (loadW m.vm.mem.get D n (Af (readLoc s))) k ∧
      dn.mem.vm.mem = m.vm.mem ∧ dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm
        (transferKeys m.vm.layout.pageBytes .read (Af (readLoc s)).toNat (4 * n)) := by
  have hwf : Step.Cdna5.wrongFamily cfg = none := rfl
  have hcls : (Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  have hreq := hbody (readLoc (issuePre s))
  rw [readLoc_issuePre] at hreq
  unfold Machine.Cdna5.memIssue
  rw [hd]
  simp only [hwf, hcls, hform]
  rw [executeLocked_memForm (q := .scalar (sloadReq D n mt (Af (readLoc s)))) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    rw [readLoc_issuePre]; exact hbody _)]
  rw [formRequest_memForm (q := .scalar (sloadReq D n mt (Af (readLoc s)))) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    rw [readLoc_issuePre]; exact hbody _)]
  simp only [WaveSctrl.raiseAluCauses_zero, issuePre_eq]
  have he : (issuePre s).execError.isSome = false := rfl
  have hc : ((issuePre s).trap.pendingAluCauses &&& (issuePre s).aluExceptionTrapEnables != 0) =
      false := by
    show ((0 : BitVec 32) &&& _ != 0) = false
    simp
  have hm : ((Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load n 4 false)).mem.isNone &&
      (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load n 4 false)).memAt.isNone &&
      (Mem.Cdna5.Gen.Meta.classMeta d.cls).isSome) = false := rfl
  simp only [he, hc, hm, Bool.false_eq_true, ↓reduceIte]
  have htk : Mem.Issue.tokensOf (some vt) (.scalar { req := sloadReq D n mt (Af (readLoc s)) }) =
      vt.info.tokens := rfl
  simp only [Machine.Cdna5.issueRequest1, hmeta]
  unfold Machine.Cdna5.issueRouted1
  simp only [htk]
  obtain ⟨st', m', hI, i3, i4, i5, i6, i7, -, i9⟩ := initiateScalar_load' (D := D) (mt := mt)
    (m := Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) vt.info.tokens) m) hA hn hdata hs hp
  simp only [Mem.Cdna5.Pipe.initiate, hI]
  have hcu : (VmOutcome.complete == VmOutcome.unavailable) = false := rfl
  have hcc : (VmOutcome.complete == VmOutcome.complete) = true := rfl
  simp only [hcu, hcc, Bool.false_eq_true, ↓reduceIte, Mem.Cdna5.Pipe.complete,
    completeScalar_load _ i3 hD, Option.map_some]
  have hsm : ∀ x : WaveState cfg, (Mem.Issue.stamp x m).vm.mem = m.vm.mem := fun _ => rfl
  have hsl : ∀ x : WaveState cfg, (Mem.Issue.stamp x m).vm.layout = m.vm.layout := fun _ => rfl
  rw [hsm] at i4 i5
  rw [hsl] at i6
  subst hsz
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [sload_post s D n d.words.size _
      (s.clearExecError.pc + BitVec.ofNat 64 (4 * (Step.Cdna5.instOfDecoded d).words.size)) rfl hkm hlg htok]
    unfold loadW
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [slice_word i4 (List.mem_range.mp hi)]
  · exact i5
  · exact i6
  · exact i7
  · exact LogExt.congr_right (LogExt.congr_left i9 rfl rfl rfl) rfl rfl rfl

end RjIsa.Logic.Cdna5.MemLift
