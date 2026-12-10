-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5Scalar
import RjIsa.Verify.StateHwreg

/-!
# Lemmas about the cdna5 SCTRL and BARRIER families (p8-scalar)

V1 lemmas per glue shape for the forms of `RjIsa.Exec.Families.Cdna5.Sctrl.table` and the
SOP1/SOPP forms of the BARRIER family (`RjIsa.Exec.Families.Cdna5.Barrier.sopTable`; its DS
barrier-arrive section is p8-mem1's), instantiated for every form, at the cdna5 callback boundary
of `RjIsa.Verify.Cdna5Scalar` (`KFrame`, `executeInstruction5_unchanged`).

* Writes ⊆ the ExecSpec write set: every form changes only the cells its class declares
  (`declared5`; `sctrl_kframe`, `barrier_kframe`): the PC for a branch, `s_set_pc_i64` and
  `s_add_pc_i64`; the PC and the `sdst` cells for `s_swap_pc_i64` and `s_call_i64`; the PC, EXEC
  and STATUS for `s_rfe_i64`; the `sdst` cells for `s_get_shader_cycles_u64`,
  `s_sendmsg_rtn_*`, `s_getreg_b32` and `s_get_barrier_state`; STATUS for `s_sethalt`,
  `s_setprio`, `s_sendmsghalt` and `s_barrier_leave`; MODE for `s_set_vgpr_msb`; MODE, STATUS and
  TRAPSTS for `s_setreg*` (the HWREG write's `HwFrame`); no cell for the waits, sleeps, program
  end, messages, cache requests, empty bodies and the other barrier instructions (whose state is
  the sleep and barrier records, not storage words). Body kernels are framed per body
  (`Frames`), full kernels on the state (`hwFrame_readCell`, `readCell_runRead`, ...). Operand
  reads write nothing (`RjIsa.Verify.Cdna5Scalar`).
* SCC, VCC and EXEC unchanged unless declared: at the callback boundary every cell outside the
  declared set keeps its value (`sctrl_unchanged`, `barrier_unchanged`), STATUS included (the TTMP
  SCC rule writes back the SCC it read); EXEC is declared only by `s_rfe_i64`, VCC only through
  an `sdst`.
* Lanes outside the write mask unchanged: no SCTRL or BARRIER class writes a VGPR lane
  (`sctrl_vgpr_unchanged`, `barrier_vgpr_unchanged`).
* Slice factoring: an SCTRL class with a body kernel runs as the slice execution of its locked
  body (`sctrl_eq_slice`); the full kernels (`s_sendmsg_rtn_*`, `s_sleep*`, `s_getreg_b32`,
  `s_setreg*`, every SOP1/SOPP BARRIER class) change state outside the storage words or read CU
  state and are framed on the state instead.
* Coverage: every listed class has a form (`sctrl_covers`, `barrier_covers`), the form of
  `RjIsa.Exec.Table.forms5` (`forms5_of_sctrl`, `forms5_of_barrier`).
-/

namespace RjIsa.Verify.Cdna5ScalarCtrl

open RjIsa.Operand RjIsa.Exec RjIsa.Verify.Cdna5Scalar
open RjIsa.Exec.Sctrl (Frames frames_nil PcCell ExecCell restore_scc)
open RjIsa.Glue.Cdna5.ScalarCtrl

variable {c : WaveConfig}

/-! ## State frames -/

/-- A body run on the state changes no cell outside its frame. -/
theorem runBody_unchanged {b : Body} {D : Loc → Prop} (hb : Frames b D) {s t : WaveState c}
    {r : Result} (h : runBody b s = .ok (t, r)) {x : Cell} (hx : ¬ D (.cell x)) :
    t.readCell x = s.readCell x := by
  obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 h
  exact readCell_applyWrites fun hm => hx (hb _ r hr _ hm)

/-- An operand read run on the state (`runRead`) changes no cell when its reports write none. -/
theorem readCell_runRead {α : Type} (s : WaveState c) (p : Rd (α × List Write))
    (hp : writeSet (p.run (readLoc s)).2 = []) (x : Cell) :
    (runRead s p).2.readCell x = s.readCell x := by
  show (applyWrites s (p.run (readLoc s)).2).readCell x = s.readCell x
  exact readCell_applyWrites (by rw [hp]; simp)

@[simp] theorem readCell_withSleep (s : WaveState c) (sl : SleepState) (x : Cell) :
    ({ s with sleep := sl } : WaveState c).readCell x = s.readCell x := by
  cases x <;> rfl

@[simp] theorem readCell_withBarrier (s : WaveState c) (b : BarrierState) (x : Cell) :
    ({ s with barrier := b } : WaveState c).readCell x = s.readCell x := by
  cases x <;> rfl

/-- A HWREG write (`HwFrame`) changes no cell but MODE, STATUS and TRAPSTS. -/
theorem hwFrame_readCell {s t : WaveState c} (h : Hwreg.HwFrame s t) {x : Cell}
    (hx : ¬ (x = .mode ∨ x = .status ∨ x = .trapsts)) : t.readCell x = s.readCell x := by
  cases x <;>
    first
    | (exact absurd (.inl rfl) hx)
    | (exact absurd (.inr (.inl rfl)) hx)
    | (exact absurd (.inr (.inr rfl)) hx)
    | simp only [WaveState.readCell, h.sgpr, h.vgpr, h.exec, h.vcc, h.m0, h.pc, h.ttmp,
        h.scratch]

/-! ## PC bodies -/

theorem sSetPcI64Sop1_frame (c : WaveConfig) (ssrc0 : Operand.Cdna5.Opnd) (size : Nat) :
    Frames (sSetPcI64Sop1 c ssrc0 size) PcCell := by
  intro g r hr x hx
  simp only [sSetPcI64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar64P_locs5, PcCell] using hx

theorem sSwapPcI64Sop1_frame (c : WaveConfig) (sdst ssrc0 : Operand.Cdna5.Opnd) (size : Nat) :
    Frames (sSwapPcI64Sop1 c sdst ssrc0 size) fun x => PcCell x ∨ ScalarCell x := by
  intro g r hr x hx
  simp only [sSwapPcI64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar64P_locs5, Exec.Sctrl.writeSet_jumpW, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr (writeScalar64P_scalar5 c sdst _ g x hx)

theorem sAddPcI64Sop1_frame (c : WaveConfig) (ssrc0 : Operand.Cdna5.Opnd) :
    Frames (sAddPcI64Sop1 c ssrc0) PcCell := by
  intro g r hr x hx
  simp only [sAddPcI64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simpa [readScalar64P_locs5, PcCell] using hx

theorem sCallI64Sopk_frame (c : WaveConfig) (sdst : Operand.Cdna5.Opnd) (simm16 size : Nat) :
    Frames (sCallI64Sopk c sdst simm16 size) fun x => PcCell x ∨ ScalarCell x := by
  intro g r hr x hx
  simp only [sCallI64Sopk, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, Exec.Sctrl.writeSet_jumpW, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact .inr (writeScalar64P_scalar5 c sdst _ g x hx)
  · exact .inl hx

theorem branchIf_frame (take : Rd Bool) (simm16 size : Nat) :
    Frames (branchIf take simm16 size) PcCell := by
  intro g r hr x hx
  simp only [branchIf, done, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  split at hr <;> simp only [Except.ok.injEq] at hr <;> subst hr
  · simpa [PcCell] using hx
  · simp at hx

theorem sRfeI64Sop1_frame (c : WaveConfig) (ssrc0 : Operand.Cdna5.Opnd) (size : Nat) :
    Frames (sRfeI64Sop1 c ssrc0 size) fun x => PcCell x ∨ ExecCell x ∨ x = .cell .status := by
  intro g r hr x hx
  simp only [sRfeI64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  simp only [writeSet_append, readScalar64P_locs5, Exec.Sctrl.writeSet_jumpW, List.nil_append,
    List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact .inl (by simpa [PcCell] using hx)
  · split at hx
    · simp only [Write.word, Exec.writeSet_cons, Write.locs, Exec.writeSet_nil, List.append_nil,
        List.mem_singleton] at hx
      exact .inr (.inr hx)
    · simp at hx
  · rcases Exec.Sctrl.returnFromTrapP_frame c g x hx with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-! ## Messages, halts, clocks -/

theorem sGetShaderCyclesU64Sop1_frame (c : WaveConfig) (inp : Exec.Cdna5.CuInputs)
    (sdst : Operand.Cdna5.Opnd) : Frames (sGetShaderCyclesU64Sop1 c inp sdst) ScalarCell := by
  intro g r hr x hx
  simp only [sGetShaderCyclesU64Sop1, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
  subst hr
  exact writeScalar64P_scalar5 c sdst _ g x hx

theorem sSendmsgRtn_frame (c : WaveConfig) (inp : Exec.Cdna5.CuInputs) (dispatchId : BitVec 32)
    (sdst ssrc0 : Operand.Cdna5.Opnd) :
    Frames (sSendmsgRtn c inp dispatchId sdst ssrc0) ScalarCell := by
  intro g r hr x hx
  simp only [sSendmsgRtn, done, run_bindX, run_liftRd] at hr
  repeat' split at hr
  all_goals
    try simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    first
    | (cases hr; done)
    | (subst hr
       first
       | (simp [Write.locs] at hx; done)
       | exact writeScalar64P_scalar5 c sdst _ g x hx
       | exact writeScalar32P_scalar5 c sdst _ g x hx)

theorem sSethaltSopp_frame (simm16 : Nat) : Frames (sSethaltSopp simm16) (· = .cell .status) := by
  intro g r hr x hx
  simp only [sSethaltSopp, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  repeat' split at hr
  all_goals
    first
    | (cases hr; done)
    | (simp only [Except.ok.injEq] at hr
       subst hr
       first
       | (simp at hx; done)
       | simpa [Write.locs] using hx)

theorem sSetVgprMsbSopp_frame (simm16 : Nat) :
    Frames (Hand.Cdna5.sSetVgprMsbSopp simm16) (· = .cell .mode) := by
  intro g r hr x hx
  cases hr
  simpa [Write.locs] using hx

theorem sCodeEndSopp_frame (D : Loc → Prop) : Frames sCodeEndSopp D := by
  intro g r hr x hx
  cases hr
  simp [Write.locs] at hx

theorem sWaitSopp_frame (cls simm16 : Nat) (D : Loc → Prop) : Frames (sWaitSopp cls simm16) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem sDcacheInvSmem_frame (D : Loc → Prop) : Frames sDcacheInvSmem D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem globalInvVglobal_frame (words : Array (BitVec 32)) (D : Loc → Prop) :
    Frames (globalInvVglobal words) D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

theorem emptyBody_frame (D : Loc → Prop) : Frames emptyBody D :=
  frames_nil (fun g r hr => by cases hr; rfl) D

/-- Every generated `noop` body writes nothing. -/
theorem gen_frame (D : Loc → Prop) : ∀ e ∈ Gen.Cdna5.Sctrl.forms, Frames e.2.2.2 D := by
  intro e he
  simp only [Gen.Cdna5.Sctrl.forms, List.mem_cons, List.not_mem_nil, or_false] at he
  repeat' rcases he with rfl | he
  all_goals first
    | exact frames_nil (fun g r hr => by cases hr; rfl) D
    | exact absurd he id

/-! ## Full kernels -/

theorem sleepWithCredit_cells (s : WaveState c) (delay : BitVec 32) {t : WaveState c}
    {r : Result} (h : sleepWithCredit s delay = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  unfold sleepWithCredit at h
  split at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
  · rfl
  · simp

theorem sSleepVarSop1_cells (c : WaveConfig) (ssrc0 : Operand.Cdna5.Opnd) (s : WaveState c)
    {t : WaveState c} {r : Result} (h : sSleepVarSop1 c ssrc0 s = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  have h1 := readCell_runRead s (Operand.Cdna5.readScalar32P c ssrc0)
    (readScalar32P_locs5 c ssrc0 _) x
  unfold sSleepVarSop1 at h
  generalize runRead s (Operand.Cdna5.readScalar32P c ssrc0) = p at h h1
  obtain ⟨v, t1⟩ := p
  rw [sleepWithCredit_cells t1 _ h x]
  exact h1

theorem sGetregB32Sopk_cells (c : WaveConfig) (simm16 : Nat) (sdst : Operand.Cdna5.Opnd)
    (s : WaveState c) {t : WaveState c} {r : Result}
    (h : sGetregB32Sopk c simm16 sdst s = .ok (t, r)) {x : Cell} (hx : ¬ ScalarCell (.cell x)) :
    t.readCell x = s.readCell x := by
  unfold sGetregB32Sopk at h
  split at h
  · cases h
  · refine runBody_unchanged ?_ h hx
    intro g r hr y hy
    simp only [done, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr
    exact writeScalar32P_scalar5 c sdst _ g y hy

theorem sSetreg_cells (kind : HwregWriteKind) (c : WaveConfig) (simm16 : Nat)
    (src : Operand.Cdna5.Opnd) (s : WaveState c) {t : WaveState c} {r : Result}
    (h : Hand.Cdna5.sSetreg kind c simm16 src s = .ok (t, r)) {x : Cell}
    (hx : ¬ (Loc.cell x = .cell .mode ∨ Loc.cell x = .cell .status ∨
      Loc.cell x = .cell .trapsts)) : t.readCell x = s.readCell x := by
  have hx' : ¬ (x = .mode ∨ x = .status ∨ x = .trapsts) := by
    rintro (rfl | rfl | rfl)
    · exact hx (.inl rfl)
    · exact hx (.inr (.inl rfl))
    · exact hx (.inr (.inr rfl))
  have h1 := readCell_runRead s (Operand.Cdna5.readScalar32P c src)
    (readScalar32P_locs5 c src _) x
  unfold Hand.Cdna5.sSetreg Operand.Cdna5.readScalar32 at h
  generalize runRead s (Operand.Cdna5.readScalar32P c src) = p at h h1
  obtain ⟨v, s1⟩ := p
  dsimp only at h h1
  split at h
  · cases h
  · rename_i res t' hw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [hwFrame_readCell (Hwreg.writeField_hwFrame hw) hx']
    exact h1

/-! ## Barrier kernels -/

open Glue.Cdna5.ScalarBarrier

theorem readId_cells (c : WaveConfig) (o : Operand.Cdna5.Opnd) (s : WaveState c) (x : Cell) :
    (readId c o s).2.readCell x = s.readCell x := by
  have h1 := readCell_runRead s (Operand.Cdna5.readScalar32P c o) (readScalar32P_locs5 c o _) x
  unfold readId
  generalize runRead s (Operand.Cdna5.readScalar32P c o) = p at h1 ⊢
  obtain ⟨v, t⟩ := p
  exact h1

theorem machineGap_ne {α : Type} (w : String) (p : α) : (machineGap w : Except Gap α) ≠ .ok p := by
  simp [machineGap]

theorem unchanged_eq {s t : WaveState c} {r : Result} (h : unchanged s = .ok (t, r)) : t = s := by
  simp only [unchanged, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1.symm

/-- A barrier kernel that, after reading its id into `p`, either needs the machine or leaves the
state. -/
theorem idKernel_cells (s : WaveState c) (p : Int × WaveState c)
    (hp : ∀ x : Cell, p.2.readCell x = s.readCell x) (b : Bool) (w : String) {t : WaveState c}
    {r : Result} (h : (if b then machineGap w else unchanged p.2) = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  split at h
  · exact absurd h (machineGap_ne _ _)
  · rw [unchanged_eq h]
    exact hp x

theorem sBarrierSignalSop1_cells (c : WaveConfig) (o : Operand.Cdna5.Opnd) (s : WaveState c)
    {t : WaveState c} {r : Result} (h : sBarrierSignalSop1 c o s = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  have h1 := readId_cells c o s
  unfold sBarrierSignalSop1 at h
  generalize readId c o s = p at h h1
  obtain ⟨id, t1⟩ := p
  exact idKernel_cells s (id, t1) h1 _ _ h x

theorem sBarrierSignalIsfirstSop1_cells (c : WaveConfig) (o : Operand.Cdna5.Opnd)
    (s : WaveState c) {t : WaveState c} {r : Result}
    (h : sBarrierSignalIsfirstSop1 c o s = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  have h1 := readId_cells c o s
  unfold sBarrierSignalIsfirstSop1 at h
  generalize readId c o s = p at h h1
  obtain ⟨id, t1⟩ := p
  exact idKernel_cells s (id, t1) h1 _ _ h x

theorem sBarrierInitSop1_cells (c : WaveConfig) (o : Operand.Cdna5.Opnd) (s : WaveState c)
    {t : WaveState c} {r : Result} (h : sBarrierInitSop1 c o s = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  have h1 := readId_cells c o s
  unfold sBarrierInitSop1 at h
  generalize readId c o s = p at h h1
  obtain ⟨id, t1⟩ := p
  exact idKernel_cells s (id, t1) h1 _ _ h x

theorem sWakeupBarrierSop1_cells (c : WaveConfig) (o : Operand.Cdna5.Opnd) (s : WaveState c)
    {t : WaveState c} {r : Result} (h : sWakeupBarrierSop1 c o s = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  have h1 := readId_cells c o s
  unfold sWakeupBarrierSop1 at h
  generalize readId c o s = p at h h1
  obtain ⟨id, t1⟩ := p
  exact idKernel_cells s (id, t1) h1 _ _ h x

theorem sBarrierJoinSop1_cells (c : WaveConfig) (o : Operand.Cdna5.Opnd) (s : WaveState c)
    {t : WaveState c} {r : Result} (h : sBarrierJoinSop1 c o s = .ok (t, r)) (x : Cell) :
    t.readCell x = s.readCell x := by
  have h1 := readId_cells c o s x
  unfold sBarrierJoinSop1 at h
  generalize readId c o s = p at h h1
  obtain ⟨id, t1⟩ := p
  dsimp only at h h1
  split at h
  · rw [unchanged_eq h]
    exact h1
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1, readCell_withBarrier]
      exact h1
    · exact absurd h (machineGap_ne _ _)

theorem sGetBarrierStateSop1_cells (c : WaveConfig) (sdst o : Operand.Cdna5.Opnd)
    (s : WaveState c) {t : WaveState c} {r : Result}
    (h : sGetBarrierStateSop1 c sdst o s = .ok (t, r)) {x : Cell}
    (hx : ¬ ScalarCell (.cell x)) : t.readCell x = s.readCell x := by
  have h1 := readId_cells c o s x
  unfold sGetBarrierStateSop1 at h
  generalize readId c o s = p at h h1
  obtain ⟨id, t1⟩ := p
  dsimp only at h h1
  split at h
  · exact absurd h (machineGap_ne _ _)
  · rw [← h1]
    refine runBody_unchanged ?_ h hx
    intro g r hr y hy
    simp only [done, run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr
    subst hr
    exact writeScalar32P_scalar5 c sdst _ g y hy

theorem waitOnBit_cells (s : WaveState c) (bit : Fin 5) (x : Cell) :
    (waitOnBit s bit).1.readCell x = s.readCell x := by
  unfold waitOnBit
  split <;> simp

/-- A kernel result keeps every cell of `s`. -/
def Keeps (s : WaveState c) (k : Except Gap (WaveState c × Result)) : Prop :=
  ∀ t r, k = .ok (t, r) → ∀ x : Cell, t.readCell x = s.readCell x

theorem Keeps.ite {s : WaveState c} {p : Prop} [Decidable p]
    {a b : Except Gap (WaveState c × Result)} (ha : Keeps s a) (hb : Keeps s b) :
    Keeps s (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem keeps_unchanged (s : WaveState c) : Keeps s (unchanged s) := by
  intro t r h x
  rw [unchanged_eq h]

theorem keeps_machineGap (s : WaveState c) (w : String) : Keeps s (machineGap w) :=
  fun _ _ h => absurd h (machineGap_ne _ _)

theorem keeps_waitOnBit (s : WaveState c) (bit : Fin 5) : Keeps s (.ok (waitOnBit s bit)) := by
  intro t r h x
  simp only [Except.ok.injEq] at h
  have ht : t = (waitOnBit s bit).1 := by rw [h]
  rw [ht]
  exact waitOnBit_cells _ _ x

theorem sBarrierWaitSopp_cells (simm16 : Nat) (s : WaveState c) {t : WaveState c} {r : Result}
    (h : sBarrierWaitSopp simm16 s = .ok (t, r)) (x : Cell) : t.readCell x = s.readCell x := by
  have hk : Keeps s (sBarrierWaitSopp simm16 s) := by
    unfold sBarrierWaitSopp
    dsimp only
    repeat' apply Keeps.ite
    all_goals
      first
      | exact keeps_unchanged s
      | exact keeps_machineGap s _
      | exact keeps_waitOnBit s _
  exact hk t r h x

theorem done_writeSccW_frame (b : Bool) : Frames (done (writeSccW b)) (· = .cell .status) := by
  intro g r hr x hx
  cases hr
  simpa [writeSccW, Write.locs] using hx

theorem sBarrierLeaveSopp_cells (s : WaveState c) {t : WaveState c} {r : Result}
    (h : sBarrierLeaveSopp s = .ok (t, r)) {x : Cell} (hx : x ≠ .status) :
    t.readCell x = s.readCell x := by
  have hx' : ¬ (Loc.cell x = .cell .status) := fun h => hx (Loc.cell.inj h)
  unfold sBarrierLeaveSopp at h
  split at h
  · exact runBody_unchanged (done_writeSccW_frame false) h hx'
  · split at h
    · exact runBody_unchanged (done_writeSccW_frame true) h hx'
    · exact absurd h (machineGap_ne _ _)

/-! ## The declared cells -/

open Exec.Sctrl (SgprCell) in
/-- The cells a class of the SCTRL or BARRIER family may write: its ExecSpec write set. -/
def declared5 (k : Nat) (x : Loc) : Prop :=
  match k with
  | 62 | 65 | 152 | 153 | 154 | 155 | 156 | 157 | 158 => PcCell x
  | 63 | 188 => PcCell x ∨ ScalarCell x
  | 64 => PcCell x ∨ ExecCell x ∨ x = .cell .status
  | 7 | 66 | 67 | 185 | 70 => ScalarCell x
  | 138 | 162 | 164 | 150 => x = .cell .status
  | 142 => x = .cell .mode
  | 186 | 187 => x = .cell .mode ∨ x = .cell .status ∨ x = .cell .trapsts
  | _ => False

/-- No class declares a VGPR lane. -/
theorem not_declared5_vgpr (k reg lane : Nat) : ¬ declared5 k (.cell (.vgpr reg lane)) := by
  unfold declared5
  split <;> simp [PcCell, ExecCell, ScalarCell]

/-! ## Every SCTRL form -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
open Families.Cdna5.Sctrl in
/-- Every form of the SCTRL table changes only its class's declared cells. -/
theorem sctrl_kframe {k : Nat} {f : Cdna5.Form} (hf : table k = some f) :
    KFrame f (declared5 k) := by
  unfold table at hf
  split at hf
  · rename_i f' hh
    simp only [Option.some.injEq] at hf
    subst hf
    unfold hand at hh
    split at hh <;> simp only [Option.some.injEq, reduceCtorEq] at hh <;> subst hh
    -- One goal per hand-written class, in the order of `hand`.
    · exact bodyKFrame rfl fun c i => sGetShaderCyclesU64Sop1_frame c _ _
    · exact bodyKFrame rfl fun c i => sSetPcI64Sop1_frame c _ _
    · exact bodyKFrame rfl fun c i => sSwapPcI64Sop1_frame c _ _ _
    · exact bodyKFrame rfl fun c i => sRfeI64Sop1_frame c _ _
    · exact bodyKFrame rfl fun c i => sAddPcI64Sop1_frame c _
    · exact fullKFrame rfl fun c i s t r h x hx => runBody_unchanged (sSendmsgRtn_frame c _ _ _ _) h hx
    · exact fullKFrame rfl fun c i s t r h x hx => runBody_unchanged (sSendmsgRtn_frame c _ _ _ _) h hx
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
    · exact fullKFrame rfl fun c i s t r h x _ => sSleepVarSop1_cells c _ s h x
    · exact bodyKFrame rfl fun c i => sSethaltSopp_frame _
    · exact fullKFrame rfl fun c i s t r h x _ => sleepWithCredit_cells s _ h x
    · exact bodyKFrame rfl fun c i => sSetVgprMsbSopp_frame _
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
    · exact bodyKFrame rfl fun c i => sCodeEndSopp_frame _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => branchIf_frame _ _ _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sEndpgm_frame _ _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sEndpgm_frame _ _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sWakeupSopp_frame _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sSetprioSopp_frame _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sSendmsgSopp_frame _ _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sSendmsghaltSopp_frame _
    · exact bodyKFrame rfl fun c i => Exec.Sctrl.sIcacheInvSopp_frame _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => sWaitSopp_frame _ _ _
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
    · exact fullKFrame rfl fun c i s t r h x hx => sGetregB32Sopk_cells c _ _ s h hx
    · exact fullKFrame rfl fun c i s t r h x hx => sSetreg_cells _ c _ _ s h hx
    · exact fullKFrame rfl fun c i s t r h x hx => sSetreg_cells _ c _ _ s h hx
    · exact bodyKFrame rfl fun c i => sCallI64Sopk_frame c _ _ _
    · exact bodyKFrame rfl fun c i => sDcacheInvSmem_frame _
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
    · exact bodyKFrame rfl fun c i => globalInvVglobal_frame _ _
    · exact bodyKFrame rfl fun c i => emptyBody_frame _
  · simp only [Option.map_eq_some_iff] at hf
    obtain ⟨e, he, rfl⟩ := hf
    exact bodyKFrame rfl fun c i => gen_frame _ e (List.mem_of_find?_eq_some he)

open Families.Cdna5.Sctrl in
/-- A form of the SCTRL table belongs to a listed class. -/
theorem sctrl_table_mem {k : Nat} {f : Cdna5.Form} (h : table k = some f) : k ∈ classes := by
  unfold table at h
  split at h
  · rename_i f' hh
    unfold hand at hh
    split at hh <;>
      first | (simp only [reduceCtorEq] at hh; done) | exact List.mem_append_left _ (by decide)
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨e, he, -⟩ := h
    have hk := List.find?_some he
    simp only [beq_iff_eq] at hk
    subst hk
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_find?_eq_some he))

/-- The SCTRL family is one of `RjIsa.Exec.Table.families5`. -/
theorem sctrl_mem_families5 :
    (Families.Cdna5.Sctrl.table, Families.Cdna5.Sctrl.classes) ∈ Table.families5 := by
  simp [Table.families5]

/-- A class of the SCTRL table has the same form in `RjIsa.Exec.Table.forms5`. -/
theorem forms5_of_sctrl {k : Nat} {f : Cdna5.Form} (h : Families.Cdna5.Sctrl.table k = some f) :
    Table.forms5 k = some f := by
  rw [Table.forms5_of_family sctrl_mem_families5 (sctrl_table_mem h), h]

/-- Every listed SCTRL class has a form. -/
theorem sctrl_covers :
    ∀ k ∈ Families.Cdna5.Sctrl.classes, (Families.Cdna5.Sctrl.table k).isSome = true :=
  fun _ hk => Table.family_covers5 sctrl_mem_families5 hk

/-! ## Every BARRIER form -/

open Families.Cdna5.Barrier in
/-- Every SOP1/SOPP form of the BARRIER table changes only its class's declared cells. -/
theorem barrier_kframe {k : Nat} {f : Cdna5.Form} (hf : sopTable k = some f) :
    KFrame f (declared5 k) := by
  unfold sopTable at hf
  split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
  · exact fullKFrame rfl fun c i s t r h x _ => sBarrierSignalSop1_cells c _ s h x
  · exact fullKFrame rfl fun c i s t r h x _ => sBarrierSignalIsfirstSop1_cells c _ s h x
  · exact fullKFrame rfl fun c i s t r h x hx => sGetBarrierStateSop1_cells c _ _ s h hx
  · exact fullKFrame rfl fun c i s t r h x _ => sBarrierInitSop1_cells c _ s h x
  · exact fullKFrame rfl fun c i s t r h x _ => sBarrierJoinSop1_cells c _ s h x
  · exact fullKFrame rfl fun c i s t r h x _ => sWakeupBarrierSop1_cells c _ s h x
  · exact fullKFrame rfl fun c i s t r h x _ => sBarrierWaitSopp_cells _ s h x
  · exact fullKFrame rfl fun c i s t r h x hx =>
      sBarrierLeaveSopp_cells s h fun he => hx (by subst he; rfl)

open Families.Cdna5.Barrier in
/-- A SOP1/SOPP form is the family table's form of its class. -/
theorem barrier_table_of_sop {k : Nat} {f : Cdna5.Form} (h : sopTable k = some f) :
    table k = some f := by
  simp only [table, h]

open Families.Cdna5.Barrier in
/-- A SOP1/SOPP form belongs to a listed class. -/
theorem barrier_sop_mem {k : Nat} {f : Cdna5.Form} (h : sopTable k = some f) :
    k ∈ sopClasses := by
  unfold sopTable at h
  split at h <;> first | (simp only [reduceCtorEq] at h; done) | decide

/-- The BARRIER family is one of `RjIsa.Exec.Table.families5`. -/
theorem barrier_mem_families5 :
    (Families.Cdna5.Barrier.table, Families.Cdna5.Barrier.classes) ∈ Table.families5 := by
  simp [Table.families5]

/-- A SOP1/SOPP class of the BARRIER table has the same form in `RjIsa.Exec.Table.forms5`. -/
theorem forms5_of_barrier {k : Nat} {f : Cdna5.Form}
    (h : Families.Cdna5.Barrier.sopTable k = some f) : Table.forms5 k = some f := by
  rw [Table.forms5_of_family barrier_mem_families5
    (List.mem_append_left _ (barrier_sop_mem h)), barrier_table_of_sop h]

/-- Every listed SOP1/SOPP class has a form. -/
theorem barrier_covers :
    ∀ k ∈ Families.Cdna5.Barrier.sopClasses, (Families.Cdna5.Barrier.sopTable k).isSome = true := by
  decide

/-! ## The callback boundary -/

/-- At the callback boundary of `Table.forms5`, an SCTRL class changes only its declared cells:
every other cell (SCC/STATUS, VCC, EXEC, M0, MODE, the PC, each VGPR lane) keeps its value. -/
theorem sctrl_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna5.Form} (hf : Families.Cdna5.Sctrl.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) {x : Cell}
    (hx : ¬ declared5 i.cls (.cell x)) : t.readCell x = s.readCell x :=
  executeInstruction5_unchanged (forms5_of_sctrl hf) (sctrl_kframe hf) h hx

/-- At the callback boundary of `Table.forms5`, a BARRIER class changes only its declared cells:
`s_get_barrier_state` its `sdst`, `s_barrier_leave` SCC, the others no cell. -/
theorem barrier_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna5.Form} (hf : Families.Cdna5.Barrier.sopTable i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) {x : Cell}
    (hx : ¬ declared5 i.cls (.cell x)) : t.readCell x = s.readCell x :=
  executeInstruction5_unchanged (forms5_of_barrier hf) (barrier_kframe hf) h hx

/-- SCC is unchanged unless the SCTRL class declares STATUS. -/
theorem sctrl_scc_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Sctrl.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al)
    (hx : ¬ declared5 i.cls (.cell .status)) : t.readScc = s.readScc :=
  congrArg (fun v => v.getLsbD 0) (sctrl_unchanged hf h hx)

/-- EXEC is unchanged unless the SCTRL class declares it. -/
theorem sctrl_exec_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Sctrl.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al)
    (hlo : ¬ declared5 i.cls (.cell .execLo)) (hhi : ¬ declared5 i.cls (.cell .execHi)) :
    t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi :=
  ⟨sctrl_unchanged hf h hlo, sctrl_unchanged hf h hhi⟩

/-- VCC is unchanged unless the SCTRL class declares its cells. -/
theorem sctrl_vcc_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Sctrl.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al)
    (hlo : ¬ declared5 i.cls (.cell (c.vccCell false)))
    (hhi : ¬ declared5 i.cls (.cell (c.vccCell true))) :
    t.readCell (c.vccCell false) = s.readCell (c.vccCell false) ∧
      t.readCell (c.vccCell true) = s.readCell (c.vccCell true) :=
  ⟨sctrl_unchanged hf h hlo, sctrl_unchanged hf h hhi⟩

/-- No SCTRL class writes a VGPR lane. -/
theorem sctrl_vgpr_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Sctrl.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (reg lane : Nat) :
    t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) :=
  sctrl_unchanged hf h (not_declared5_vgpr _ _ _)

/-- No BARRIER class writes a VGPR lane. -/
theorem barrier_vgpr_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Barrier.sopTable i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (reg lane : Nat) :
    t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) :=
  barrier_unchanged hf h (not_declared5_vgpr _ _ _)

/-- A branch class changes no cell but the PC: SCC, VCC and EXEC included. -/
theorem branch_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna5.Form} (hf : Families.Cdna5.Sctrl.table i.cls = some f)
    (hb : i.cls ∈ [152, 153, 154, 155, 156, 157, 158])
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) : t.readCell x = s.readCell x := by
  have hp : ¬ PcCell (.cell x) := by
    rintro (hc | hc) <;> cases hc
    · exact h1 rfl
    · exact h2 rfl
  refine sctrl_unchanged hf h ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hc | hc | hc | hc | hc | hc | hc <;> rw [hc] <;> exact hp

/-- Slice factoring: an SCTRL class with a body kernel runs, at the callback boundary of
`Table.forms5`, as the slice execution of its locked body on the state with the error and the
hazard latch cleared (or, for `s_set_vgpr_msb` behind an armed latch, is dropped). -/
theorem sctrl_eq_slice {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna5.Form} {b : WaveConfig → Cdna5.Inst → Body}
    (hf : Families.Cdna5.Sctrl.table i.cls = some f) (hk : f.kernel = .body b)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) :
    ∃ r, (f.setVgprMsb = true ∧
        t = Step.afterBody s.clearExecError.clearSetregVgprMsbHazard r) ∨
      t = Step.afterBody (applyWrites s.clearExecError.clearSetregVgprMsbHazard
        (execSlice (Step.Cdna5.lockedBody f i (b c i)).eff
          (project s.clearExecError.clearSetregVgprMsbHazard
            (Step.Cdna5.lockedBody f i (b c i)).eff))) r := by
  obtain ⟨t', r, hl, rfl⟩ := executeInstruction5_done (forms5_of_sctrl hf) h
  rcases executeLocked_eq_slice hk hl with ⟨h1, h2, -⟩ | h1
  · exact ⟨r, .inl ⟨h1, by rw [h2]⟩⟩
  · exact ⟨r, .inr (by rw [h1])⟩

/-- The V1 frame instantiated for every class of the two families: its form exists and changes
only the class's declared cells. -/
theorem classes_kframe :
    (∀ k ∈ Families.Cdna5.Sctrl.classes, ∃ f, Families.Cdna5.Sctrl.table k = some f ∧
      KFrame f (declared5 k)) ∧
    (∀ k ∈ Families.Cdna5.Barrier.sopClasses, ∃ f, Families.Cdna5.Barrier.sopTable k = some f ∧
      KFrame f (declared5 k)) := by
  constructor
  · intro k hk
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (sctrl_covers k hk)
    exact ⟨f, hf, sctrl_kframe hf⟩
  · intro k hk
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (barrier_covers k hk)
    exact ⟨f, hf, barrier_kframe hf⟩

end RjIsa.Verify.Cdna5ScalarCtrl
