-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Salu
import RjIsa.Logic.WaveSctrl
import RjIsa.Logic.Cdna5.Auto.Wait

/-!
# Automated gfx1250 region proofs: a branch to the region's end, and EXEC-writing issues

Two issue shapes beyond the plain ALU step (`step_alu`):

* `S_CBRANCH_EXECZ` whose target is the region's end. Its body writes the PC when EXEC is zero
  (`branchIf`: `jumpW target size`, the common PC advance then lands on the target), else nothing.
  `issue_alu_pc` is `issue_alu` without its premise that the body writes no PC: the issue's PC is
  the written PC plus the size. `step_brz`: under `Ready` the step is `.next (brPost s n j)`,
  where `brPost` is `brTaken` (the plain issue of the jump, with the PC at the target) when EXEC
  is zero and the plain issue of nothing otherwise. Both keep `Ready` (`ready_brPost`).
* An issue whose writes may set EXEC (`XPlainW`: plain writes, or EXEC words) and which only
  removes lanes from EXEC (`Shrinks`): `step_aluX`, `ready_postX`. A CMPX commits its mask to
  EXEC this way (`Auto/Cmpx.lean`); its result lanes are a subset of EXEC.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa.Operand RjIsa.Exec RjIsa.Logic.WavePilot

variable {c : WaveConfig} {table : Nat → Option Cdna5.Form}

/-- **`issue_alu` with PC writes.** The body may write the PC: the issue's PC is the written PC
plus the size. -/
theorem issue_alu_pc {w : Array (BitVec 32)} {s : WaveState c} {d : Decode.Cdna5.DecodedInst}
    {n : Nat} {f : Cdna5.Form} {b : WaveConfig → Cdna5.Inst → Body} {r : Result}
    (hfam : c.family = .cdna5)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body b)
    (hub : d.cls ∉ RjIsa.Step.Cdna5.misalignedClasses) (hsz : d.words.size = n)
    (hr : (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) (hev : r.events = [])
    (hiss : Step.issuable (issuePost s r.writes n) = true) :
    RjIsa.Step.Cdna5.issueWords c w s table =
      .done { issuePost s r.writes n with
          pc := (applyWrites (issuePre s) r.writes).pc + BitVec.ofNat 64 (4 * n) }
        { writes := r.writes, step := Step.runnable { issuePost s r.writes n with
          pc := (applyWrites (issuePre s) r.writes).pc + BitVec.ofNat 64 (4 * n) } } r.allow := by
  have hwf : RjIsa.Step.Cdna5.wrongFamily c = none := by
    simp [RjIsa.Step.Cdna5.wrongFamily, hfam]
  have hrun : runBody (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d))) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  have herr : (applyWrites (issuePre s) r.writes).execError = none :=
    execError_applyWrites hnoerr rfl
  have hh : (applyWrites (issuePre s) r.writes).isHalted = false := by
    have := isHalted_of_issuable (s := issuePost s r.writes n) hiss
    simpa [issuePost, Step.raiseAluCauses, WaveState.isHalted] using this
  have hpend : (applyWrites (issuePre s) r.writes).trap.pendingAluCauses = 0 := by
    rw [trap_applyWrites]; rfl
  have hin : (applyWrites (issuePre s) r.writes).trap.inTrapHandler = s.trap.inTrapHandler := by
    rw [trap_applyWrites]; rfl
  have hub' := staticUb_nil (i := RjIsa.Step.Cdna5.instOfDecoded d) hub
  have hsz' : BitVec.ofNat 64 (4 * (RjIsa.Step.Cdna5.instOfDecoded d).words.size) =
      BitVec.ofNat 64 (4 * n) := by
    rw [show (RjIsa.Step.Cdna5.instOfDecoded d).words = d.words from rfl, hsz]
  have hcls : (RjIsa.Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  unfold RjIsa.Step.Cdna5.issueWords
  rw [hd]
  dsimp only
  unfold RjIsa.Step.Cdna5.issue
  rw [hwf, hcls, hf]
  simp only [htrap, hend, hind, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [RjIsa.Step.Cdna5.executeLocked_run _ _ _ (by simp [hmsb])]
  simp only [RjIsa.Step.Cdna5.runKernel, hk]
  have hpre : (({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c)).clearExecError.clearSetregVgprMsbHazard =
      issuePre s := rfl
  rw [hpre, hrun]
  dsimp only
  have key := finish_plain (s0 := ({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c))
    (size := BitVec.ofNat 64 (4 * (RjIsa.Step.Cdna5.instOfDecoded d).words.size)) herr hh hpend hin
    hc hev
  rw [hub', key, hsz']
  rfl

end RjIsa.Logic.Cdna5

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write Loc failed readLoc applyWrite applyWrites writeSet readCell_applyWrites
  readCell_applyWrite applyWrites_frame)
open RjIsa.Logic.WavePilot (PcLoc)
open RjIsa.Glue.Sctrl (jumpW branchTarget setPcW pcP)
open RjIsa.Glue.Cdna5.ScalarCtrl (branchIf branchCond)
open RjIsa.Operand (execMaskP)

/-! ## The branch -/

/-- The taken `S_CBRANCH_EXECZ` of `n` words with SIMM16 `j`: the plain issue of no writes, the
PC at the target. -/
def brTaken (s : WaveState cfg) (n j : Nat) : WaveState cfg :=
  { issuePost s [] n with pc := branchTarget s.pc j }

/-- The issue of `S_CBRANCH_EXECZ`: taken when EXEC is zero. -/
def brPost (s : WaveState cfg) (n j : Nat) : WaveState cfg :=
  if execOf s = 0 then brTaken s n j else issuePost s [] n

theorem pcP_run (s : WaveState cfg) : pcP.run (readLoc s) = s.pc := by
  simp only [pcP, Rd.run_bind, RjIsa.Operand.getCell_run, Rd.run_pure']
  exact (RjIsa.Logic.WavePilot.pc_eq_cells s).symm

/-- The body of `S_CBRANCH_EXECZ` (class 157) with SIMM16 `j` and size `z` bytes. -/
theorem branchIf_execz_run (s : WaveState cfg) (j z : Nat) :
    (ExceptT.run (branchIf (branchCond cfg 157) j z)).run
        (readLoc s) =
      .ok { writes := if execOf s = 0 then jumpW (branchTarget s.pc j) z else [] } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hcond : Rd.run (readLoc s) ((fun x => x == 0) <$> execMaskP cfg) = decide (execOf s = 0) := by
    simp only [Rd.run_map, hex]
    cases h : execOf s == 0 <;> simp_all
  simp only [branchIf, branchCond, run_bindX, run_liftRd, RjIsa.Exec.done, hcond]
  by_cases h : execOf s = 0
  · simp only [h, decide_true, ↓reduceIte, run_bindX, run_liftRd, pcP_run]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The issue of the jump: the plain issue of no writes with the PC at `v + 4n`. -/
theorem issuePost_jump (s : WaveState cfg) (v : BitVec 64) (n : Nat) :
    { issuePost s (setPcW v) n with
        pc := (applyWrites (issuePre s) (setPcW v)).pc + BitVec.ofNat 64 (4 * n) } =
      { issuePost s [] n with pc := v + BitVec.ofNat 64 (4 * n) } := by
  simp only [issuePost, RjIsa.Logic.WaveSctrl.applyWrites_setPcW, RjIsa.Operand.applyWrites_nil]
  rfl

theorem status_jump (u : WaveState cfg) (v : BitVec 64) (i : Nat) :
    (applyWrites u (setPcW v)).status.getLsbD i = u.status.getLsbD i := by
  rw [RjIsa.Logic.WaveSctrl.applyWrites_setPcW]

/-- **The step of `S_CBRANCH_EXECZ`** of `n` words with SIMM16 `j`: from a `Ready` state, taken
(`brTaken`) when EXEC is zero, else the plain issue of nothing. -/
theorem step_brz {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n j : Nat} (hp : PlainAlu d.cls = true) (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hsz : d.words.size = n)
    (hb : bodyRun d s =
      .ok { writes := if execOf s = 0 then jumpW (branchTarget s.pc j) (4 * n) else [] }) :
    (aluMachine cfg).step b code s = .next (brPost s n j) := by
  by_cases h0 : execOf s = 0
  · have hj : jumpW (branchTarget s.pc j) (4 * n) =
        setPcW (branchTarget s.pc j - BitVec.ofNat 64 (4 * n)) := rfl
    simp only [h0, ↓reduceIte, hj] at hb
    generalize hv : branchTarget s.pc j - BitVec.ofNat 64 (4 * n) = v at hb
    obtain ⟨hmem, hcv, hub, f, bd, hf, htrap, hend, hind, hmsb, hk⟩ := plainAlu_spec hp
    have hb' : (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
        (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s) =
        .ok { writes := setPcW v } := by
      have h := hb
      unfold bodyRun at h
      rw [hf] at h
      simp only [hk] at h
      exact h
    have hiss : Step.issuable (issuePost s (setPcW v) n) = true := by
      rw [issuable_issuePost n (status_jump _ _ _) (status_jump _ _ _) (status_jump _ _ _)]
      exact hr.iss
    have hi := issue_alu_pc (c := cfg) (table := Table.forms5)
      (r := { writes := setPcW v }) rfl hd hf htrap hend hind hmsb hk hub hsz hb' rfl rfl rfl hiss
    have ht : brPost s n j = { issuePost s [] n with pc := v + BitVec.ofNat 64 (4 * n) } := by
      simp only [brPost, h0, ↓reduceIte, brTaken, ← hv, BitVec.sub_add_cancel]
    rw [ht, ← issuePost_jump]
    have hiss' : Step.issuable { issuePost s (setPcW v) n with
        pc := (applyWrites (issuePre s) (setPcW v)).pc + BitVec.ofNat 64 (4 * n) } = true := hiss
    rw [Wave.machine_step hfetch]
    show aluStep cfg Table.forms5 w s = _
    have hpl : plainIssue cfg Table.forms5 w s { issuePost s (setPcW v) n with
        pc := (applyWrites (issuePre s) (setPcW v)).pc + BitVec.ofNat 64 (4 * n) } = true := by
      unfold plainIssue
      rw [show Machine.Cdna5.decode w = .ok (d, n) from hd, hi]
      have h1 := issuePost_sleep s (setPcW v) n
      have h2 := issuePost_cu s (setPcW v) n
      have h3 := issuePost_trap s (setPcW v) n
      simp only [hmem, hcv, Bool.not_false, Bool.and_true, h1, h2, h3, hr.pend,
        beq_self_eq_true]
      rfl
    unfold aluStep issueStep
    rw [hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hiss', bne_self_eq_false, hpl]
  · simp only [h0, ↓reduceIte] at hb
    have hok : BodyOk d s := BodyOk.of_run hb rfl rfl plainW_nil
    rw [step_alu hp hr hfetch hd hsz hok, writesOf_of_run hb]
    simp only [brPost, h0, ↓reduceIte]

/-! ## The state after the branch -/

theorem readCell_withPc (t : WaveState cfg) (p : BitVec 64) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : ({ t with pc := p } : WaveState cfg).readCell x = t.readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- A cell other than the PC keeps its value across the branch. -/
theorem readCell_brPost (s : WaveState cfg) (n j : Nat) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : (brPost s n j).readCell x = s.readCell x := by
  have h := readCell_issuePost_of s [] n (x := x) (by simp [writeSet]) h1 h2
  unfold brPost brTaken
  split
  · rw [readCell_withPc _ _ h1 h2, h]
  · exact h

theorem execOf_brPost (s : WaveState cfg) (n j : Nat) : execOf (brPost s n j) = execOf s := by
  rw [execOf_eq, execOf_eq, readCell_brPost s n j (by simp) (by simp),
    readCell_brPost s n j (by simp) (by simp)]

theorem wait_brPost (s : WaveState cfg) (n j : Nat) : (brPost s n j).wait = s.wait := by
  unfold brPost brTaken
  split
  · exact wait_issuePost s [] n
  · exact wait_issuePost s [] n

/-- The branch keeps `Ready`. -/
theorem ready_brPost {s : WaveState cfg} (n j : Nat) (hr : Ready s) : Ready (brPost s n j) := by
  have h0 : Ready (issuePost s [] n) := ready_post' n hr plainW_nil
  unfold brPost brTaken
  split
  · exact ⟨h0.iss, h0.bank, h0.wm, h0.pend⟩
  · exact h0

theorem brPost_of_ne {s : WaveState cfg} (n j : Nat) (h : execOf s ≠ 0) :
    brPost s n j = issuePost s [] n := by
  simp only [brPost, h, ↓reduceIte]

theorem brPost_of_eq {s : WaveState cfg} (n j : Nat) (h : execOf s = 0) :
    brPost s n j = brTaken s n j := by
  simp only [brPost, h, ↓reduceIte]

theorem pc_brTaken (s : WaveState cfg) (n j : Nat) : (brTaken s n j).pc = branchTarget s.pc j :=
  rfl

/-! ## Issues that write EXEC -/

/-- A write an EXEC-writing issue may perform: a plain write, or bits of EXEC. -/
def okWriteX : Write → Bool
  | .bits .execLo _ _ => true
  | .bits .execHi _ _ => true
  | w => okWrite w

/-- Every write is plain or writes EXEC. -/
def XPlainW (ws : List Write) : Prop := ∀ w ∈ ws, okWriteX w = true

theorem okWriteX_cases {w : Write} (h : okWriteX w = true) :
    okWrite w = true ∨ ∃ m v, w = .bits .execLo m v ∨ w = .bits .execHi m v := by
  cases w with
  | bits x m v =>
    cases x
    all_goals first
      | exact .inr ⟨m, v, .inl rfl⟩
      | exact .inr ⟨m, v, .inr rfl⟩
      | exact .inl h
  | error e => exact .inl h
  | clearError => exact .inl h

theorem xplainW_of_plainW {ws : List Write} (h : PlainW ws) : XPlainW ws := fun w hw => by
  have := h w hw
  cases w with
  | bits x m v =>
    cases x
    all_goals first | rfl | exact this
  | error e => exact this
  | clearError => exact this

theorem xplainW_nil : XPlainW [] := fun _ h => by cases h

theorem xplainW_cons {w : Write} {ws : List Write} (h : okWriteX w = true) (h' : XPlainW ws) :
    XPlainW (w :: ws) := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact h' x hx

theorem failed_of_xplainW {ws : List Write} (h : XPlainW ws) : failed ws = false := by
  unfold failed
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨w, hw, he⟩ := List.any_eq_true.1 ha
  rcases okWriteX_cases (h w hw) with hp | ⟨m, v, rfl | rfl⟩
  · have := failed_of_plainW (ws := [w]) (plainW_cons hp plainW_nil)
    simp [failed, he] at this
  · simp [Write.isError] at he
  · simp [Write.isError] at he

/-- An `XPlainW` write list does not write the cell `x` when neither `okWriteX` takes a write of
`x`. -/
theorem not_mem_of_xplainW {ws : List Write} (h : XPlainW ws) {x : Cell}
    (hx : ∀ m v, okWriteX (.bits x m v) = false) : Loc.cell x ∉ writeSet ws := by
  intro hm
  simp only [writeSet, List.mem_flatMap] at hm
  obtain ⟨w, hw, hl⟩ := hm
  cases w with
  | bits y m v =>
    simp only [Write.locs, List.mem_singleton, Loc.cell.injEq] at hl
    subst hl
    have := h _ hw
    rw [hx] at this
    cases this
  | _ => simp [Write.locs] at hl

theorem pc_not_mem_x {ws : List Write} (h : XPlainW ws) : ∀ x ∈ writeSet ws, ¬ PcLoc x := by
  intro x hx hp
  rcases hp with rfl | rfl
  · exact not_mem_of_xplainW h (x := .pcLo) (fun _ _ => by simp [okWriteX, okWrite]) hx
  · exact not_mem_of_xplainW h (x := .pcHi) (fun _ _ => by simp [okWriteX, okWrite]) hx

/-- `XPlainW` writes keep STATUS bits 5, 13 and 23. -/
theorem status_applyWrites_x {ws : List Write} (h : XPlainW ws) (u : WaveState cfg) {i : Nat}
    (hi : i = 5 ∨ i = 13 ∨ i = 23) :
    (applyWrites u ws).status.getLsbD i = u.status.getLsbD i := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    rw [RjIsa.Operand.applyWrites_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rcases okWriteX_cases (h w (List.mem_cons_self ..)) with hp | ⟨m, v, rfl | rfl⟩
    · have := status_applyWrites (ws := [w]) (plainW_cons hp plainW_nil) u hi
      simpa [RjIsa.Operand.applyWrites_cons] using this
    · show ((applyWrite u (.bits .execLo m v)).readCell .status).getLsbD i =
        (u.readCell .status).getLsbD i
      rw [readCell_applyWrite (by simp [Write.locs])]
    · show ((applyWrite u (.bits .execHi m v)).readCell .status).getLsbD i =
        (u.readCell .status).getLsbD i
      rw [readCell_applyWrite (by simp [Write.locs])]

theorem mode_post_x {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : XPlainW ws) :
    (issuePost s ws n).readCell .mode = s.readCell .mode :=
  readCell_issuePost_of s ws n
    (not_mem_of_xplainW hv (x := .mode) fun _ _ => by simp [okWriteX, okWrite]) (by simp) (by simp)

/-- EXEC only loses lanes from `s` to `t`. -/
def Shrinks (s t : WaveState cfg) : Prop :=
  ∀ l, (execOf t).getLsbD l = true → (execOf s).getLsbD l = true

/-- An `XPlainW` issue that only removes EXEC lanes keeps `Ready`. -/
theorem ready_postX {s : WaveState cfg} {ws : List Write} (n : Nat) (hr : Ready s)
    (hv : XPlainW ws) (hsh : Shrinks s (issuePost s ws n)) : Ready (issuePost s ws n) := by
  refine ⟨?_, ?_, fun l hl => ?_, ?_⟩
  · rw [issuable_issuePost n (status_applyWrites_x hv _ (.inl rfl))
      (status_applyWrites_x hv _ (.inr (.inl rfl))) (status_applyWrites_x hv _ (.inr (.inr rfl)))]
    exact hr.iss
  · have hm : (issuePost s ws n).mode = s.mode := mode_post_x n hv
    simp only [WaveState.vgprMsbMode, hm]
    exact hr.bank
  · rw [wm_post]
    exact hr.wm l (hsh l hl)
  · rw [issuePost_trap]
    exact hr.pend

/-- **The EXEC-writing ALU step**: `step_alu` for a body whose writes are `XPlainW`. -/
theorem step_aluX {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {r : Result} (hp : PlainAlu d.cls = true)
    (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hsz : d.words.size = n) (hrun : bodyRun d s = .ok r) (hc : r.causes = 0)
    (hev : r.events = []) (hpw : XPlainW r.writes) :
    (aluMachine cfg).step b code s = .next (issuePost s r.writes n) := by
  obtain ⟨hmem, hcv, hub, f, bd, hf, htrap, hend, hind, hmsb, hk⟩ := plainAlu_spec hp
  have hb : (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
      (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r := by
    have h := hrun
    unfold bodyRun at h
    rw [hf] at h
    simp only [hk] at h
    exact h
  have hpc := pc_not_mem_x hpw
  have hiss : Step.issuable (issuePost s r.writes n) = true := by
    rw [issuable_issuePost n (status_applyWrites_x hpw _ (.inl rfl))
      (status_applyWrites_x hpw _ (.inr (.inl rfl)))
      (status_applyWrites_x hpw _ (.inr (.inr rfl)))]
    exact hr.iss
  have hi := issue_alu (c := cfg) (table := Table.forms5) (r := r) rfl hd hf htrap
    hend hind hmsb hk hub hsz hb hc (failed_of_xplainW hpw) hev hpc hiss
  rw [Wave.machine_step hfetch]
  show aluStep cfg Table.forms5 w s = _
  have hpl : plainIssue cfg Table.forms5 w s (issuePost s r.writes n) = true := by
    unfold plainIssue
    rw [show Machine.Cdna5.decode w = .ok (d, n) from hd, hi]
    simp only [hmem, hcv, Bool.not_false, Bool.and_true, issuePost_sleep, issuePost_cu,
      issuePost_trap, hr.pend, beq_self_eq_true]
    rfl
  unfold aluStep issueStep
  rw [hi]
  simp only [Bool.false_eq_true, ↓reduceIte, hiss, bne_self_eq_false, hpl]

/-- The EXEC-writing issue at word `k`: from every `Ready` state there the step is the plain
issue of the `XPlainW` writes `W s`, which only remove EXEC lanes. -/
def InstOkX (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (W : WaveState cfg → List Write) : Prop :=
  k < code.size ∧ ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    XPlainW (W s) ∧ Shrinks s (issuePost s (W s) n) ∧
      (aluMachine cfg).step b code s = .next (issuePost s (W s) n)

theorem instOkX_of_body {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfg → List Write}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, Ready s → bodyRun d s = .ok { writes := W s })
    (hw : ∀ s : WaveState cfg, XPlainW (W s))
    (hsh : ∀ s : WaveState cfg, Ready s → Shrinks s (issuePost s (W s) n)) :
    InstOkX b code k n W :=
  ⟨hk, fun s hr hpc => ⟨hw s, hsh s hr,
    step_aluX hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz (hb s hr) rfl rfl
      (hw s)⟩⟩

/-! ## The branch at word `k` -/

/-- `S_CBRANCH_EXECZ` at word `k` of `n` words with SIMM16 `j`, whose target is the code's end. -/
def BrOk (b : BitVec 64) (code : Array (BitVec 32)) (k n j : Nat) : Prop :=
  k < code.size ∧
    BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * code.size) ∧
    ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
      (aluMachine cfg).step b code s = .next (brPost s n j)

theorem brOk_of {b : BitVec 64} {code : Array (BitVec 32)} {k n j : Nat}
    {d : Decode.Cdna5.DecodedInst}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (htgt : BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * code.size))
    (hb : ∀ s : WaveState cfg, bodyRun d s =
      .ok { writes := if execOf s = 0 then jumpW (branchTarget s.pc j) (4 * n) else [] }) :
    BrOk b code k n j :=
  ⟨hk, htgt, fun s hr hpc =>
    step_brz hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz (hb s)⟩

/-- The body of a decoded `S_CBRANCH_EXECZ` (class 157) of `n` words whose SIMM16 is `j`. -/
theorem bodyRun_brz {d : Decode.Cdna5.DecodedInst} {n j : Nat} (hc : d.cls = 157)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (hj : RjIsa.Exec.Families.Cdna5.Sctrl.simm (Step.Cdna5.instOfDecoded d) = j)
    (hz : (Step.Cdna5.instOfDecoded d).words.size = n) (s : WaveState cfg) :
    bodyRun d s =
      .ok { writes := if execOf s = 0 then jumpW (branchTarget s.pc j) (4 * n) else [] } := by
  have hf : Table.forms5 d.cls = some (RjIsa.Exec.Families.Cdna5.Sctrl.bodyForm "s_cbranch_execz"
      fun c i => branchIf (branchCond c 157) (RjIsa.Exec.Families.Cdna5.Sctrl.simm i)
        (RjIsa.Exec.Families.Cdna5.Sctrl.size i)) := by
    rw [hc]; rfl
  refine bodyRun_of_noTtmp hf rfl hn ?_
  have h := branchIf_execz_run s j (4 * n)
  simp only [RjIsa.Exec.Families.Cdna5.Sctrl.size, hz, hj]
  exact h

/-- The branch's target from word `k` is the code's end. -/
theorem brTarget_end {b : BitVec 64} {code : Array (BitVec 32)} {k n j : Nat}
    (h : BrOk b code k n j) {s : WaveState cfg} (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    branchTarget s.pc j = b + BitVec.ofNat 64 (4 * code.size) := by
  rw [← h.2.1, hpc]
  simp only [branchTarget]
  ac_rfl

end RjIsa.Logic.Cdna5.Auto
