-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecSalu

/-!
# Lemmas about the scalar control family (U-SCTRL)

V1 lemmas per glue shape for the forms of `RjIsa.Exec.Families.Sctrl.table`: the relative
branches (`condBranch`), the indirect PC writes (`s_setpc_b64`, `s_swappc_b64`), `s_call_b64`, the
trap returns, the branch stack (`cbranchForkP`, `cbranchJoinP`), the HWREG port, GPR indexing and
VSKIP, the STATUS writers, the clock reads and the event-only bodies.

* Writes ⊆ the ExecSpec write set: each body writes only the cells its class declares
  (`declared`; `table_frame`): the PC for a branch, the PC and the `sdst` cells for
  `s_swappc_b64`/`s_call_b64`, MODE/STATUS/TRAPSTS for `s_setreg*`, M0 and MODE for GPR
  indexing, ...; the event-only classes (`s_endpgm`, `s_waitcnt`, the cache operations, ...) write
  nothing. Operand reads write nothing (`readScalar32P_locs`, `readScalar64P_locs`).
* SCC, VCC and EXEC unchanged unless declared: at the callback boundary every cell outside the
  declared set keeps its value (`sctrl_unchanged`), STATUS included: the locked body's SCC restore
  writes back the SCC it read (`lockedX_unchanged`). EXEC is declared only by the trap returns and
  the branch stack, VCC only through an `sdst` (`s_swappc_b64`, `s_call_b64`, `s_getreg_b32`) or a
  raw selector (`s_memtime`, `s_memrealtime`).
* Lanes outside the write mask unchanged: no SCTRL class writes a VGPR lane
  (`sctrl_vgpr_unchanged`).
* Slice factoring: at the callback boundary of `RjIsa.Exec.Table.forms`, an SCTRL class runs as
  its slice (`sctrl_eq_slice`, instantiating `exec_eq_slice`).
* `forms_of_sctrl`: the family's forms are the production table's.
-/

namespace RjIsa.Exec.Sctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Salu RjIsa.Glue.Sctrl RjIsa.Exec.Hand.Cdna4.Sctrl

variable {c : WaveConfig}

/-! ## Cell classes and frames -/

/-- The PC words. -/
def PcCell (x : Loc) : Prop := x = .cell .pcLo ∨ x = .cell .pcHi

/-- The EXEC words. -/
def ExecCell (x : Loc) : Prop := x = .cell .execLo ∨ x = .cell .execHi

/-- An SGPR. -/
def SgprCell (x : Loc) : Prop := ∃ i, x = .cell (.sgpr i)

/-- A body writes only within `D`, on every valuation. -/
def Frames (b : Body) (D : Loc → Prop) : Prop :=
  ∀ g r, (ExceptT.run b).run g = .ok r → ∀ x ∈ writeSet r.writes, D x

theorem Frames.mono {b : Body} {D D' : Loc → Prop} (h : Frames b D) (hD : ∀ x, D x → D' x) :
    Frames b D' := fun g r hr x hx => hD x (h g r hr x hx)

@[simp] theorem writeSet_setPcW (v : BitVec 64) :
    writeSet (setPcW v) = [.cell .pcLo, .cell .pcHi] := rfl

@[simp] theorem writeSet_jumpW (t : BitVec 64) (n : Nat) :
    writeSet (jumpW t n) = [.cell .pcLo, .cell .pcHi] := rfl

@[simp] theorem writeSet_writeExecW (v : BitVec 64) :
    writeSet (writeExecW v) = [.cell .execLo, .cell .execHi] := rfl

@[simp] theorem writeSet_setExecW (v : BitVec 64) :
    writeSet (setExecW c v) = [.cell .execLo, .cell .execHi] := rfl

@[simp] theorem writeSet_setM0W (v : BitVec 32) : writeSet (setM0W v) = [.cell .m0] := rfl

@[simp] theorem writeSet_bits (x : Cell) (m v : BitVec 32) :
    writeSet [.bits x m v] = [.cell x] := rfl

theorem writeSgpr64W_sgpr (c : WaveConfig) (reg : Nat) (v : BitVec 64) :
    ∀ x ∈ writeSet (writeSgpr64W c reg v), SgprCell x := by
  intro x hx
  unfold writeSgpr64W at hx
  split at hx
  · simp only [Write.word, writeSet_cons, Write.locs, writeSet_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · simp at hx

/-! ## Branches and PC writes -/

theorem condBranch_frame (taken : Rd Bool) (simm16 size : Nat) :
    Frames (condBranch taken simm16 size) PcCell := by
  intro g r hr x hx
  simp only [condBranch, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  split at hr <;> simp only [Except.ok.injEq] at hr <;> subst hr
  · simpa [PcCell] using hx
  · simp at hx

theorem sSetpcB64Sop1_frame (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) :
    Frames (sSetpcB64Sop1 c ssrc0 size) PcCell := by
  intro g r hr x hx
  simp only [sSetpcB64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar64P_locs, PcCell] using hx

theorem sSwappcB64Sop1_frame (c : WaveConfig) (sdst ssrc0 : Opnd) (size : Nat) :
    Frames (sSwappcB64Sop1 c sdst ssrc0 size) fun x => PcCell x ∨ ScalarCell x := by
  intro g r hr x hx
  simp only [sSwappcB64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar64P_locs, writeSet_jumpW, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr (writeScalar64P_scalar c sdst _ g x hx)

theorem sCallB64Sopk_frame (c : WaveConfig) (sdst : Opnd) (simm16 size : Nat) :
    Frames (sCallB64Sopk c sdst simm16 size) fun x => PcCell x ∨ ScalarCell x := by
  intro g r hr x hx
  simp only [sCallB64Sopk, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, writeSet_jumpW, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inr (writeScalar64P_scalar c sdst _ g x hx)
  · exact .inl hx

theorem returnFromTrapP_frame (c : WaveConfig) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((returnFromTrapP c).run g).1, ExecCell x ∨ x = .cell .status := by
  intro x hx
  simp only [returnFromTrapP, Rd.run_bind, Rd.run_pure'] at hx
  simp only [writeSet_append, writeSet_ite, writeSet_setExecW, writeSet_nil, writeSet_bits,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · split at hx
    · exact .inl (by simpa [ExecCell] using hx)
    · simp at hx
  · exact .inr hx

theorem sRfeB64_frame (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) :
    Frames (sRfeB64 c ssrc0 size) fun x => PcCell x ∨ ExecCell x ∨ x = .cell .status := by
  intro g r hr x hx
  simp only [sRfeB64, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar64P_locs, writeSet_jumpW, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr (returnFromTrapP_frame c g x hx)

/-! ## The branch stack -/

theorem pushBranchStack_frame (c : WaveConfig) (mode : BitVec 32) (lanes resume : BitVec 64) :
    ∀ x ∈ writeSet (pushBranchStack c mode lanes resume).1, SgprCell x ∨ x = .cell .mode := by
  intro x hx
  unfold pushBranchStack at hx
  dsimp only at hx
  split at hx
  · simp at hx
  · split at hx
    · exact .inl (writeSgpr64W_sgpr c _ _ x hx)
    · simp only [writeSet_append, Write.word, writeSet_bits, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with (hx | hx) | hx
      · exact .inl (writeSgpr64W_sgpr c _ _ x hx)
      · exact .inl (writeSgpr64W_sgpr c _ _ x hx)
      · exact .inr hx

theorem cbranchForkP_frame (c : WaveConfig) (compare target next : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((cbranchForkP c compare target next).run g).1,
      ExecCell x ∨ SgprCell x ∨ x = .cell .mode := by
  intro x hx
  simp only [cbranchForkP, Rd.run_bind, run_ite, Rd.run_pure'] at hx
  split at hx
  · simp at hx
  · simp only [writeSet_append, writeSet_writeExecW, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · rcases pushBranchStack_frame c _ _ _ x hx with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact .inl hx

theorem cbranchJoinP_frame (c : WaveConfig) (savedCsp : BitVec 32) (next : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((cbranchJoinP c savedCsp next).run g).1, ExecCell x ∨ x = .cell .mode := by
  intro x hx
  simp only [cbranchJoinP, Rd.run_bind, run_ite, Rd.run_pure'] at hx
  split at hx
  · simp at hx
  · simp only [writeSet_append, Write.word, writeSet_bits, writeSet_writeExecW,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · exact .inr hx
    · exact .inl hx

theorem sCbranchGForkSop2_frame (c : WaveConfig) (ssrc0 ssrc1 : Opnd) (size : Nat) :
    Frames (sCbranchGForkSop2 c ssrc0 ssrc1 size)
      fun x => PcCell x ∨ ExecCell x ∨ SgprCell x ∨ x = .cell .mode := by
  intro g r hr x hx
  simp only [sCbranchGForkSop2, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar64P_locs, writeSet_jumpW, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inr (cbranchForkP_frame c _ _ _ g x hx)
  · exact .inl hx

theorem sCbranchIForkSopk_frame (c : WaveConfig) (sdst : Opnd) (simm16 size : Nat) :
    Frames (sCbranchIForkSopk c sdst simm16 size)
      fun x => PcCell x ∨ ExecCell x ∨ SgprCell x ∨ x = .cell .mode := by
  intro g r hr x hx
  simp only [sCbranchIForkSopk, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar64P_locs, writeSet_jumpW, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inr (cbranchForkP_frame c _ _ _ g x hx)
  · exact .inl hx

theorem sCbranchJoinSop1_frame (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) :
    Frames (sCbranchJoinSop1 c ssrc0 size) fun x => PcCell x ∨ ExecCell x ∨ x = .cell .mode := by
  intro g r hr x hx
  simp only [sCbranchJoinSop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar32P_locs, writeSet_jumpW, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inr (cbranchJoinP_frame c _ _ g x hx)
  · exact .inl hx

/-! ## Program control -/

/-- A body without writes. -/
theorem frames_nil {b : Body} (hb : ∀ g r, (ExceptT.run b).run g = .ok r → r.writes = [])
    (D : Loc → Prop) : Frames b D := by
  intro g r hr x hx
  rw [hb g r hr] at hx
  cases hx

theorem sEndpgm_frame (reason : EndReason) (D : Loc → Prop) : Frames (sEndpgm reason) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sSetkillSopp_frame (simm16 : Nat) (D : Loc → Prop) : Frames (sSetkillSopp simm16) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sWaitcntSopp_frame (simm16 : Nat) (D : Loc → Prop) : Frames (sWaitcntSopp simm16) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sSleepSopp_frame (simm16 : Nat) (D : Loc → Prop) : Frames (sSleepSopp simm16) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sWakeupSopp_frame (D : Loc → Prop) : Frames sWakeupSopp D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sBarrierSopp_frame (D : Loc → Prop) : Frames sBarrierSopp D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem emptyBody_frame (D : Loc → Prop) : Frames emptyBody D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem done_nil_frame (D : Loc → Prop) : Frames (done []) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sIcacheInvSopp_frame (D : Loc → Prop) : Frames sIcacheInvSopp D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sSendmsgSopp_frame (simm16 : Nat) (D : Loc → Prop) : Frames (sSendmsgSopp simm16) D :=
  frames_nil (fun g r hr => by
    simp only [sSendmsgSopp, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr; rfl) D

theorem sSetprioSopp_frame (simm16 : Nat) : Frames (sSetprioSopp simm16) (· = .cell .status) := by
  intro g r hr x hx
  simp only [sSetprioSopp, done, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [Write.locs] using hx

theorem sSethaltSopp_frame (simm16 : Nat) : Frames (sSethaltSopp simm16) (· = .cell .status) := by
  intro g r hr x hx
  simp only [sSethaltSopp, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [Write.locs] using hx

theorem sSendmsghaltSopp_frame (simm16 : Nat) :
    Frames (sSendmsghaltSopp simm16) (· = .cell .status) := by
  intro g r hr x hx
  simp only [sSendmsghaltSopp, sSendmsgSopp, run_bindX, run_liftRd, run_pureX,
    Except.ok.injEq] at hr
  subst hr
  simpa [Write.locs] using hx

theorem sSetGprIdxOffSopp_frame : Frames sSetGprIdxOffSopp (· = .cell .mode) := by
  intro g r hr x hx
  simp only [sSetGprIdxOffSopp, done, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [Write.locs] using hx

theorem sSetGprIdxModeSopp_frame (c : WaveConfig) (simm16 : Opnd) :
    Frames (sSetGprIdxModeSopp c simm16) (· = .cell .m0) := by
  intro g r hr x hx
  simp only [sSetGprIdxModeSopp, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar32P_locs] using hx

theorem sSetGprIdxIdxSop1_frame (c : WaveConfig) (ssrc0 : Opnd) :
    Frames (sSetGprIdxIdxSop1 c ssrc0) (· = .cell .m0) := by
  intro g r hr x hx
  simp only [sSetGprIdxIdxSop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar32P_locs] using hx

theorem sSetGprIdxOnSopc_frame (c : WaveConfig) (ssrc0 ssrc1 : Opnd) :
    Frames (sSetGprIdxOnSopc c ssrc0 ssrc1) fun x => x = .cell .m0 ∨ x = .cell .mode := by
  intro g r hr x hx
  simp only [sSetGprIdxOnSopc, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar32P_locs, Write.locs] using hx

theorem sSetvskipSopc_frame (c : WaveConfig) (ssrc0 ssrc1 : Opnd) :
    Frames (sSetvskipSopc c ssrc0 ssrc1) (· = .cell .mode) := by
  intro g r hr x hx
  simp only [sSetvskipSopc, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar32P_locs, Write.locs] using hx

/-! ## HWREG -/

theorem sGetregB32Sopk_frame (c : WaveConfig) (simm16 : Nat) (sdst : Opnd) :
    Frames (sGetregB32Sopk c simm16 sdst) ScalarCell := by
  intro g r hr x hx
  simp only [sGetregB32Sopk, run_bindX, run_liftRd] at hr
  split at hr
  · simp at hr
  · simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr
    exact writeScalar32P_scalar c sdst _ g x hx

theorem hwregDelta_frame {c : WaveConfig} (s t : WaveState c) :
    ∀ x ∈ writeSet (hwregDelta s t).1,
      x = .cell .mode ∨ x = .cell .status ∨ x = .cell .trapsts := by
  intro x hx
  simp only [hwregDelta, writeSet_append, writeSet_ite, writeSet_nil, Write.word, writeSet_bits,
    List.mem_append] at hx
  rcases hx with (hx | hx) | hx <;> split at hx <;> simp_all

theorem sSetreg_frame (c : WaveConfig) (simm16 : Nat) (src : Opnd) :
    Frames (sSetreg c simm16 src)
      fun x => x = .cell .mode ∨ x = .cell .status ∨ x = .cell .trapsts := by
  intro g r hr x hx
  simp only [sSetreg, run_bindX, run_liftRd] at hr
  split at hr
  · simp at hr
  · simp only [run_pureX, Except.ok.injEq] at hr
    subst hr
    simp only [writeSet_append, readScalar32P_locs, List.nil_append] at hx
    exact hwregDelta_frame _ _ x hx

/-! ## Cache maintenance and clocks -/

theorem sDcacheInv_frame (D : Loc → Prop) : Frames sDcacheInv D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sDcacheWb_frame (D : Loc → Prop) : Frames sDcacheWb D :=
  frames_nil (fun g r hr => by
    simp only [sDcacheWb, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr; rfl) D

theorem sDcacheDiscard_frame (c : WaveConfig) (i : Decode.DecodedInst) (lines : Nat)
    (D : Loc → Prop) : Frames (sDcacheDiscard c i lines) D :=
  frames_nil (fun g r hr => by
    simp only [sDcacheDiscard, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr; rfl) D

theorem bufferWbl2Mubuf_frame (D : Loc → Prop) : Frames bufferWbl2Mubuf D :=
  frames_nil (fun g r hr => by
    simp only [bufferWbl2Mubuf, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr; rfl) D

theorem bufferInvMubuf_frame (sc0 sc1 : Nat) (D : Loc → Prop) : Frames (bufferInvMubuf sc0 sc1) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

/-- `write_scalar_selector` writes only scalar cells. -/
theorem writeScalarSelectorP_scalar (c : WaveConfig) (sel : Nat) (v : BitVec 32)
    (g : Loc → BitVec 64) : ∀ x ∈ writeSet ((writeScalarSelectorP c sel v).run g), ScalarCell x := by
  intro x hx
  simp only [writeScalarSelectorP, Rd.run_bind] at hx
  split at hx
  · simp at hx
  · split at hx
    all_goals
      simp only [Rd.run_pure', writeSgprW, writeTtmpP, setM0W, Rd.run_bind, Write.word,
        writeSet_ite, writeSet_cons, writeSet_nil, Write.locs, List.cons_append,
        List.nil_append] at hx
    all_goals
      repeat' split at hx
    all_goals
      first
      | (simp at hx; done)
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
         subst hx
         first
         | exact True.intro
         | exact scalarCell_vccCell c _
         | exact scalarCell_flatScratchCell c _)

theorem sClockRead_frame (c : WaveConfig) (realtime : Bool) (sdata : Nat) :
    Frames (sClockRead c realtime sdata) ScalarCell := by
  intro g r hr x hx
  simp only [sClockRead, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact writeScalarSelectorP_scalar c _ _ g x hx
  · exact writeScalarSelectorP_scalar c _ _ g x hx

/-! ## Every form of the family table -/

/-- The cells a class of the family may write: its ExecSpec write set. -/
def declared (k : Nat) (x : Loc) : Prop :=
  match k with
  | 29 | 76 | 78 | 79 | 80 | 81 | 82 | 83 | 97 | 98 | 99 | 100 => PcCell x
  | 30 | 126 => PcCell x ∨ ScalarCell x
  | 31 | 170 => PcCell x ∨ ExecCell x ∨ x = .cell .status
  | 122 | 168 => PcCell x ∨ ExecCell x ∨ SgprCell x ∨ x = .cell .mode
  | 46 => PcCell x ∨ ExecCell x ∨ x = .cell .mode
  | 123 | 206 | 207 => ScalarCell x
  | 124 | 125 => x = .cell .mode ∨ x = .cell .status ∨ x = .cell .trapsts
  | 87 | 89 | 91 => x = .cell .status
  | 70 | 102 => x = .cell .mode
  | 48 | 103 => x = .cell .m0
  | 71 => x = .cell .m0 ∨ x = .cell .mode
  | _ => False

/-- No class declares a VGPR lane. -/
theorem not_declared_vgpr (k reg lane : Nat) : ¬ declared k (.cell (.vgpr reg lane)) := by
  unfold declared
  split <;> simp [PcCell, ExecCell, SgprCell, ScalarCell]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
open Families.Sctrl in
/-- Every form of the family table writes only its class's declared cells. -/
theorem table_frame {k : Nat} {f : Cdna4.Form} (hf : table k = some f) (c : WaveConfig)
    (i : Decode.DecodedInst) : Frames (f.callback c i) (declared k) := by
  unfold table at hf
  split at hf
  · rename_i f' hh
    simp only [Option.some.injEq] at hf
    subst hf
    unfold hand at hh
    split at hh <;> simp only [Option.some.injEq, reduceCtorEq] at hh <;> subst hh <;>
      dsimp only [Cdna4.Form.callback, mk, sopp, soppC]
    -- One goal per hand-written class, in the order of `hand`.
    · exact sSetpcB64Sop1_frame _ _ _
    · exact sSwappcB64Sop1_frame _ _ _ _
    · exact sRfeB64_frame _ _ _
    · exact sCbranchJoinSop1_frame _ _ _
    · exact sSetGprIdxIdxSop1_frame _ _
    · exact sSetvskipSopc_frame _ _ _
    · exact sSetGprIdxOnSopc_frame _ _ _
    · exact sEndpgm_frame _ _
    · exact condBranch_frame _ _ _
    · exact sWakeupSopp_frame _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact sBarrierSopp_frame _
    · exact sSetkillSopp_frame _ _
    · exact sWaitcntSopp_frame _ _
    · exact sSethaltSopp_frame _
    · exact sSleepSopp_frame _ _
    · exact sSetprioSopp_frame _
    · exact sSendmsgSopp_frame _ _
    · exact sSendmsghaltSopp_frame _
    · exact emptyBody_frame _
    · exact sIcacheInvSopp_frame _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact condBranch_frame _ _ _
    · exact sEndpgm_frame _ _
    · exact sSetGprIdxOffSopp_frame
    · exact sSetGprIdxModeSopp_frame _ _
    · exact sEndpgm_frame _ _
    · exact emptyBody_frame _
    · exact sCbranchIForkSopk_frame _ _ _ _
    · exact sGetregB32Sopk_frame _ _ _
    · exact sSetreg_frame _ _ _
    · exact sSetreg_frame _ _ _
    · exact sCallB64Sopk_frame _ _ _ _
    · exact sCbranchGForkSop2_frame _ _ _ _
    · exact sRfeB64_frame _ _ _
    · exact sDcacheInv_frame _
    · exact sDcacheWb_frame _
    · exact sDcacheInv_frame _
    · exact sDcacheWb_frame _
    · exact sClockRead_frame _ _ _
    · exact sClockRead_frame _ _ _
    · exact emptyBody_frame _
    · exact emptyBody_frame _
    · exact sDcacheDiscard_frame _ _ _ _
    · exact sDcacheDiscard_frame _ _ _ _
    · exact emptyBody_frame _
    · exact bufferWbl2Mubuf_frame _
    · exact bufferInvMubuf_frame _ _ _
  · simp only [generated, Option.map_eq_some_iff] at hf
    obtain ⟨⟨k', name, salu, b⟩, he, rfl⟩ := hf
    have hm := List.mem_of_find?_eq_some he
    simp only [Gen.Cdna4.Sctrl.forms, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    dsimp only [Cdna4.Form.callback, mk]
    rcases hm with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      exact done_nil_frame _

/-! ## The production table -/

open Families.Sctrl in
/-- A form of the family table belongs to a listed class. -/
theorem table_mem {k : Nat} {f : Cdna4.Form} (h : table k = some f) : k ∈ classes := by
  unfold table at h
  split at h
  · rename_i f' hh
    unfold hand at hh
    split at hh <;> first | (simp only [reduceCtorEq] at hh; done) | decide
  · simp only [generated, Option.map_eq_some_iff] at h
    obtain ⟨e, he, -⟩ := h
    have hm := List.mem_of_find?_eq_some he
    have hk := List.find?_some he
    simp only [Gen.Cdna4.Sctrl.forms, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp only [beq_iff_eq] at hk <;> subst hk <;> decide

/-- The family is one of `RjIsa.Exec.Table.families`. -/
theorem mem_families :
    (Families.Sctrl.table, Families.Sctrl.classes) ∈ Table.families ++ Table.memFamilies := by
  simp [Table.families]

/-- No class of the family has a pilot or SALU form. -/
theorem classes_free : Families.Sctrl.classes.all
    (fun k => (Cdna4.formsWith none k).isNone && (Families.Salu.table k).isNone) = true :=
  List.all_eq_true.2 fun _ hk => by
    simp only [Table.family_pilot mem_families hk,
      Table.family_none mem_families Salu.mem_families (by decide) hk, Option.isNone_none,
      Bool.and_self]

/-- A class of the family table has the same form in `RjIsa.Exec.Table.forms`. -/
theorem forms_of_sctrl {k : Nat} {f : Cdna4.Form} (h : Families.Sctrl.table k = some f) :
    Table.forms k = some f := by
  rw [Table.forms_of_family (t := Families.Sctrl.table) (by simp [Table.families])
    (table_mem h), h]

/-! ## The callback boundary -/

theorem restore_scc (st : BitVec 32) :
    (st &&& ~~~WaveState.bitMask 0) ||| ((if st.getLsbD 0 then 1#32 else 0#32) &&&
      WaveState.bitMask 0) = st := by
  rw [bitMask_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_and,
    BitVec.getLsbD_one]
  by_cases h0 : j = 0
  · subst h0
    cases st.getLsbD 0 <;> simp
  · cases st.getLsbD 0 <;> simp [h0, hj]

/-- `execute_instruction_locked` changes no cell its body does not write: the SCC restore
writes back the SCC it read. -/
theorem lockedX_unchanged (isValu isSalu : Bool) (dsts : List Opnd) (body : Body)
    (D : Loc → Prop) (s : WaveState c) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run (readLoc s) = .ok r' → ∀ x ∈ writeSet r'.writes, D x)
    (h : (ExceptT.run (Step.lockedX c isValu isSalu dsts body)).run (readLoc s) = .ok r)
    {x : Cell} (hx : ¬ D (.cell x)) : (applyWrites s r.writes).readCell x = s.readCell x := by
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX, run_ite,
    Rd.run_pure'] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact readCell_applyWrites (by simp [Write.locs])
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h
      subst h
      have hn : Loc.cell x ∉ writeSet r'.writes := fun hm => hx (hb r' hr' _ hm)
      have hc : (applyWrite s .clearError).readCell x = s.readCell x :=
        readCell_applyWrite (by simp [Write.locs])
      by_cases hp : (preserveSccP isSalu dsts).run (readLoc s) = true
      · simp only [hp, ↓reduceIte, writeSccW, sccP_run, applyWrites_append, applyWrites_cons,
          applyWrites_nil]
        by_cases hxs : x = .status
        · subst hxs
          show (WaveState.writeCell _ .status _).readCell .status = _
          rw [WaveState.readCell_writeCell_self _ (by trivial), readCell_applyWrites hn, hc]
          exact restore_scc _
        · rw [readCell_applyWrite (by simp [Write.locs, hxs]), readCell_applyWrites hn, hc]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [applyWrites_cons, readCell_applyWrites hn, hc]
    · cases h

/-- Slice factoring: an SCTRL class at the callback boundary of `Table.forms` runs as the slice
execution of its locked body. -/
theorem sctrl_eq_slice {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ r : Result, t = Step.afterBody (applyWrites s (execSlice (Step.lockedBody c f i).eff
      (project s (Step.lockedBody c f i).eff))) r := by
  obtain ⟨f', r, hf', ht⟩ := executeInstruction_eq_slice_table h
  rw [forms_of_sctrl hf, Option.some.injEq] at hf'
  subst hf'
  exact ⟨r, ht⟩

/-- At the callback boundary of `Table.forms`, an SCTRL class changes only its declared cells:
every other cell (SCC/STATUS, VCC, EXEC, M0, MODE, the PC, each VGPR lane) keeps its value. -/
theorem sctrl_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) {x : Cell}
    (hx : ¬ declared i.cls (.cell x)) : t.readCell x = s.readCell x := by
  unfold Step.executeInstruction at h
  rw [forms_of_sctrl hf] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i t' r hrun
    simp only [Outcome.done.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
    rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
    exact lockedX_unchanged _ _ _ _ _ s r (fun r' hr' => table_frame hf c i _ r' hr') hr hx

/-- SCC is unchanged unless the class declares STATUS. -/
theorem sctrl_scc_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al)
    (hx : ¬ declared i.cls (.cell .status)) : t.readScc = s.readScc :=
  congrArg (fun v => v.getLsbD 0) (sctrl_unchanged hf h hx)

/-- EXEC is unchanged unless the class declares it. -/
theorem sctrl_exec_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al)
    (hlo : ¬ declared i.cls (.cell .execLo)) (hhi : ¬ declared i.cls (.cell .execHi)) :
    t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi :=
  ⟨sctrl_unchanged hf h hlo, sctrl_unchanged hf h hhi⟩

/-- VCC is unchanged unless the class declares its cells. -/
theorem sctrl_vcc_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al)
    (hlo : ¬ declared i.cls (.cell (c.vccCell false)))
    (hhi : ¬ declared i.cls (.cell (c.vccCell true))) :
    t.readCell (c.vccCell false) = s.readCell (c.vccCell false) ∧
      t.readCell (c.vccCell true) = s.readCell (c.vccCell true) :=
  ⟨sctrl_unchanged hf h hlo, sctrl_unchanged hf h hhi⟩

/-- No SCTRL class writes a VGPR lane: every lane, inside or outside EXEC, keeps its value. -/
theorem sctrl_vgpr_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) (reg lane : Nat) :
    t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) :=
  sctrl_unchanged hf h (not_declared_vgpr _ _ _)

/-- A branch class changes no cell but the PC: SCC, VCC and EXEC included. -/
theorem branch_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Sctrl.table i.cls = some f)
    (hb : i.cls ∈ [76, 78, 79, 80, 81, 82, 83, 97, 98, 99, 100])
    (h : Step.executeInstruction c i s Table.forms = .done t e al) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) : t.readCell x = s.readCell x := by
  have hp : ¬ PcCell (.cell x) := by
    rintro (hc | hc) <;> cases hc
    · exact h1 rfl
    · exact h2 rfl
  refine sctrl_unchanged hf h ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> rw [hc] <;> exact hp

/-- Every listed class has a form. -/
theorem table_covers : ∀ k ∈ Families.Sctrl.classes, (Families.Sctrl.table k).isSome = true :=
  fun _ hk => Table.family_covers mem_families hk

/-- The V1 frame instantiated for every class of the family: its form exists, and its callback
writes only the class's declared cells. -/
theorem classes_frame : ∀ k ∈ Families.Sctrl.classes, ∃ f, Families.Sctrl.table k = some f ∧
    ∀ (c : WaveConfig) (i : Decode.DecodedInst), Frames (f.callback c i) (declared k) := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (table_covers k hk)
  exact ⟨f, hf, fun c i => table_frame hf c i⟩

end RjIsa.Exec.Sctrl
