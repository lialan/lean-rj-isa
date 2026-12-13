-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.Bodies

/-!
# Automated gfx1250 region proofs: the generic issue step

The hand-written gfx1250 case studies (`RjIsa.Logic.Examples.Cdna5`) prove one issue step per
instruction encoding through `step_of`, whose only instruction-specific premise is the run of the
locked body. This module states that step once for every class:

* `PlainAlu k`: the class's form is a body (not a full-state kernel) and the issue is a plain ALU
  issue: not a memory class, not a CU-value class, not a software trap, `s_code_end`, an indirect
  PC write or `S_SET_VGPR_MSB`, and not one of the classes with the shared static diagnostic. It is
  decided by evaluation (`decide`).
* `bodyRun d s`: the locked body of the decoded instruction on the state's read locations;
  `writesOf d s` its writes (none when it fails).
* `PlainW ws`: every write is an in-bounds storage word outside the PC, MODE and EXEC, and a STATUS
  write keeps bits 5, 13 and 23 (so SCC writes are allowed); no error report.
* `BodyOk d s`: the body yields a result without ALU causes or events whose writes are plain.
* `step_alu`: under `Ready`, at a fetched window that decodes to `d`, a `PlainAlu` class with a
  `BodyOk` body is a `next` step of `aluMachine` to `issuePost s (writesOf d s) n`.
* `ready_post'`: plain writes keep `Ready`.
* `cellAfter`, `readCell_issuePost_eq`: a cell after a plain issue, as a fold over the writes,
  which `simp` evaluates on a concrete write list.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write Loc failed readLoc applyWrite applyWrites writeSet readCell_applyWrites
  readCell_applyWrite applyWrites_frame word_update)
open RjIsa.Logic.WavePilot (PcLoc)

/-! ## Plain ALU classes -/

/-- The kernel is a body over the operand layer. -/
def kernelIsBody : Cdna5.Kernel → Bool
  | .body _ => true
  | .full _ => false

/-- A class whose issue is a plain ALU issue with a body kernel (module docstring). -/
def PlainAlu (k : Nat) : Bool :=
  !Machine.Cdna5.isMemClass k && !cuValueClass k && !(Step.Cdna5.misalignedClasses.contains k) &&
    match Table.forms5 k with
    | some f => !f.softwareTrap && !f.codeEnd && !f.indirectPc && !f.setVgprMsb &&
        kernelIsBody f.kernel
    | none => false

theorem plainAlu_spec {k : Nat} (h : PlainAlu k = true) :
    Machine.Cdna5.isMemClass k = false ∧ cuValueClass k = false ∧
      k ∉ Step.Cdna5.misalignedClasses ∧
      ∃ f bd, Table.forms5 k = some f ∧ f.softwareTrap = false ∧ f.codeEnd = false ∧
        f.indirectPc = false ∧ f.setVgprMsb = false ∧ f.kernel = .body bd := by
  unfold PlainAlu at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun hm => by simp [hm] at h3, ?_⟩
  split at h4
  · rename_i f hf
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h4
    obtain ⟨⟨⟨⟨ht, he⟩, hi⟩, hm⟩, hb⟩ := h4
    cases hk : f.kernel with
    | body bd => exact ⟨f, bd, hf, ht, he, hi, hm, hk⟩
    | full _ => rw [hk] at hb; cases hb
  · cases h4

/-! ## The body run and its writes -/

/-- The locked body of a decoded instruction on the read locations of `s`. -/
def bodyRun (d : Decode.Cdna5.DecodedInst) (s : WaveState cfg) : Except Gap Result :=
  match Table.forms5 d.cls with
  | some f =>
    match f.kernel with
    | .body bd => (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
        (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s)
    | .full _ => .error { reason := "full-state kernel" }
  | none => .error { reason := "no cdna5 form" }

/-- The body's writes (none when it fails). -/
def writesOf (d : Decode.Cdna5.DecodedInst) (s : WaveState cfg) : List Write :=
  match bodyRun d s with
  | .ok r => r.writes
  | .error _ => []

/-- A write a plain issue may perform: an in-bounds word outside the PC, MODE and EXEC; STATUS
only off bits 5, 13 and 23. -/
def okWrite : Write → Bool
  | .bits x m _ => decide (x.InBounds cfg) &&
    match x with
    | .pcLo | .pcHi | .mode | .execLo | .execHi => false
    | .status => !(m.getLsbD 5) && !(m.getLsbD 13) && !(m.getLsbD 23)
    | _ => true
  | _ => false

/-- Every write is plain. -/
def PlainW (ws : List Write) : Prop := ∀ w ∈ ws, okWrite w = true

/-- The body succeeds without ALU causes or events, and its writes are plain. -/
structure BodyOk (d : Decode.Cdna5.DecodedInst) (s : WaveState cfg) : Prop where
  run : ∃ r : Result, bodyRun d s = .ok r ∧ r.causes = 0 ∧ r.events = []
  plain : PlainW (writesOf d s)

theorem BodyOk.of_run {d : Decode.Cdna5.DecodedInst} {s : WaveState cfg} {r : Result}
    (h : bodyRun d s = .ok r) (hc : r.causes = 0) (he : r.events = []) (hp : PlainW r.writes) :
    BodyOk d s :=
  ⟨⟨r, h, hc, he⟩, by unfold writesOf; rw [h]; exact hp⟩

theorem writesOf_of_run {d : Decode.Cdna5.DecodedInst} {s : WaveState cfg} {r : Result}
    (h : bodyRun d s = .ok r) : writesOf d s = r.writes := by
  unfold writesOf; rw [h]

/-! ## Plain writes -/

theorem plainW_nil : PlainW [] := fun _ h => by cases h

theorem plainW_append {ws ws' : List Write} (h : PlainW ws) (h' : PlainW ws') :
    PlainW (ws ++ ws') := fun w hw => by
  rcases List.mem_append.1 hw with hw | hw
  · exact h w hw
  · exact h' w hw

theorem plainW_cons {w : Write} {ws : List Write} (h : okWrite w = true) (h' : PlainW ws) :
    PlainW (w :: ws) := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact h' x hx

theorem failed_of_plainW {ws : List Write} (h : PlainW ws) : failed ws = false := by
  unfold failed
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨w, hw, he⟩ := List.any_eq_true.1 ha
  have := h w hw
  cases w <;> simp_all [okWrite, Write.isError]

/-- A plain write list does not write the cell `x` when `okWrite` refuses every write of `x`. -/
theorem not_mem_of_plainW {ws : List Write} (h : PlainW ws) {x : Cell}
    (hx : ∀ m v, okWrite (.bits x m v) = false) : Loc.cell x ∉ writeSet ws := by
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

theorem pc_not_mem {ws : List Write} (h : PlainW ws) : ∀ x ∈ writeSet ws, ¬ PcLoc x := by
  intro x hx hp
  rcases hp with rfl | rfl
  · exact not_mem_of_plainW h (x := .pcLo) (fun _ _ => by simp [okWrite]) hx
  · exact not_mem_of_plainW h (x := .pcHi) (fun _ _ => by simp [okWrite]) hx

/-- Plain writes keep STATUS bits 5, 13 and 23. -/
theorem status_applyWrites {ws : List Write} (h : PlainW ws) (u : WaveState cfg) {i : Nat}
    (hi : i = 5 ∨ i = 13 ∨ i = 23) :
    (applyWrites u ws).status.getLsbD i = u.status.getLsbD i := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    rw [RjIsa.Operand.applyWrites_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hw := h w (List.mem_cons_self ..)
    cases w with
    | bits x m v =>
      by_cases hx : x = .status
      · subst hx
        simp only [okWrite, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hw
        obtain ⟨-, ⟨h5, h13⟩, h23⟩ := hw
        show ((u.writeCell .status ((u.readCell .status &&& ~~~m) ||| (v &&& m))).readCell
          .status).getLsbD i = (u.readCell .status).getLsbD i
        rw [WaveState.readCell_writeCell_self (x := .status) _ trivial]
        rcases hi with rfl | rfl | rfl <;>
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, h5, h13, h23] <;>
          simp
      · show ((applyWrite u (.bits x m v)).readCell .status).getLsbD i =
          (u.readCell .status).getLsbD i
        rw [readCell_applyWrite (by simp [Write.locs, Ne.symm hx])]
    | error e => simp [okWrite] at hw
    | clearError => simp [okWrite] at hw

/-! ## The issue step -/

/-- **The generic plain ALU step.** -/
theorem step_alu {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} (hp : PlainAlu d.cls = true) (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hsz : d.words.size = n) (hok : BodyOk d s) :
    (aluMachine cfg).step b code s = .next (issuePost s (writesOf d s) n) := by
  obtain ⟨hmem, hcv, hub, f, bd, hf, htrap, hend, hind, hmsb, hk⟩ := plainAlu_spec hp
  obtain ⟨r, hrun, hc, hev⟩ := hok.run
  have hb : (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
      (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r := by
    have h := hrun
    unfold bodyRun at h
    rw [hf] at h
    simp only [hk] at h
    exact h
  have hws : writesOf d s = r.writes := writesOf_of_run hrun
  have hpw : PlainW r.writes := hws ▸ hok.plain
  rw [hws]
  have hpc := pc_not_mem hpw
  have hiss : Step.issuable (issuePost s r.writes n) = true := by
    rw [issuable_issuePost n (status_applyWrites hpw _ (.inl rfl))
      (status_applyWrites hpw _ (.inr (.inl rfl))) (status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hr.iss
  have hi := issue_alu (c := cfg) (table := Table.forms5) (r := r) rfl hd hf htrap
    hend hind hmsb hk hub hsz hb hc (failed_of_plainW hpw) hev hpc hiss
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

/-! ## Readiness after a plain issue -/

theorem mode_post {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : PlainW ws) :
    (issuePost s ws n).readCell .mode = s.readCell .mode :=
  readCell_issuePost_of s ws n (not_mem_of_plainW hv (x := .mode) fun _ _ => by simp [okWrite])
    (by simp) (by simp)

theorem execLo_post {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : PlainW ws) :
    (issuePost s ws n).readCell .execLo = s.readCell .execLo :=
  readCell_issuePost_of s ws n (not_mem_of_plainW hv (x := .execLo) fun _ _ => by simp [okWrite])
    (by simp) (by simp)

theorem execHi_post {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : PlainW ws) :
    (issuePost s ws n).readCell .execHi = s.readCell .execHi :=
  readCell_issuePost_of s ws n (not_mem_of_plainW hv (x := .execHi) fun _ _ => by simp [okWrite])
    (by simp) (by simp)

theorem execOf_post' {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : PlainW ws) :
    execOf (issuePost s ws n) = execOf s := by
  rw [execOf_eq, execOf_eq, execLo_post n hv, execHi_post n hv]

theorem wm_post (s : WaveState cfg) (ws : List Write) (n : Nat) :
    (issuePost s ws n).vgprWriteMaskView = s.vgprWriteMaskView := by
  have hwm : (issuePost s ws n).vgprWriteMask = s.vgprWriteMask :=
    (applyWrites_frame (issuePre s) ws).2.1
  simp only [WaveState.vgprWriteMaskView, hwm]

/-- Plain writes keep `Ready`. -/
theorem ready_post' {s : WaveState cfg} {ws : List Write} (n : Nat) (hr : Ready s)
    (hv : PlainW ws) : Ready (issuePost s ws n) := by
  refine ⟨?_, ?_, fun l hl => ?_, ?_⟩
  · rw [issuable_issuePost n (status_applyWrites hv _ (.inl rfl))
      (status_applyWrites hv _ (.inr (.inl rfl))) (status_applyWrites hv _ (.inr (.inr rfl)))]
    exact hr.iss
  · have hm : (issuePost s ws n).mode = s.mode := mode_post n hv
    simp only [WaveState.vgprMsbMode, hm]
    exact hr.bank
  · rw [execOf_post' n hv] at hl
    rw [wm_post]
    exact hr.wm l hl
  · rw [issuePost_trap]
    exact hr.pend

/-! ## Cells after a plain issue -/

/-- The value of cell `x` after the writes `ws`, from the value `v`. -/
def cellAfter (x : Cell) : List Write → BitVec 32 → BitVec 32
  | [], v => v
  | .bits y m w :: ws, v =>
    cellAfter x ws (if y = x ∧ x.InBounds cfg then (v &&& ~~~m) ||| (w &&& m) else v)
  | _ :: ws, v => cellAfter x ws v

theorem readCell_applyWrites_eq (u : WaveState cfg) (ws : List Write) (x : Cell) :
    (applyWrites u ws).readCell x = cellAfter x ws (u.readCell x) := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    rw [RjIsa.Operand.applyWrites_cons, ih]
    cases w with
    | bits y m v =>
      simp only [cellAfter]
      congr 1
      by_cases hy : y = x
      · subst hy
        by_cases hb : y.InBounds cfg
        · simp only [true_and, hb, ↓reduceIte]
          exact WaveState.readCell_writeCell_self _ hb _
        · simp only [true_and, hb, ↓reduceIte]
          show (u.writeCell y _).readCell y = _
          rw [WaveState.writeCell_of_not_inBounds _ hb]
      · simp only [hy, false_and, ↓reduceIte]
        exact readCell_applyWrite (by
          simp only [Write.locs, List.mem_singleton, Loc.cell.injEq]
          exact fun h => hy h.symm)
    | error e => simp only [cellAfter]; congr 1
    | clearError => simp only [cellAfter]; congr 1

/-- A cell other than the PC after a plain issue. -/
theorem readCell_issuePost_eq (s : WaveState cfg) (ws : List Write) (n : Nat) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = cellAfter x ws (s.readCell x) := by
  rw [readCell_issuePost s ws n h1 h2, readCell_applyWrites_eq, readCell_issuePre]

@[simp] theorem cellAfter_nil (x : Cell) (v : BitVec 32) : cellAfter x [] v = v := rfl

@[simp] theorem cellAfter_cons_bits (x y : Cell) (m w : BitVec 32) (ws : List Write)
    (v : BitVec 32) :
    cellAfter x (.bits y m w :: ws) v =
      cellAfter x ws (if y = x ∧ x.InBounds cfg then (v &&& ~~~m) ||| (w &&& m) else v) := rfl

@[simp] theorem cellAfter_cons_word (x y : Cell) (w : BitVec 32) (ws : List Write) (v : BitVec 32) :
    cellAfter x (.word y w :: ws) v =
      cellAfter x ws (if y = x ∧ x.InBounds cfg then w else v) := by
  simp only [Write.word, cellAfter_cons_bits, word_update]

theorem cellAfter_append (x : Cell) (ws ws' : List Write) (v : BitVec 32) :
    cellAfter x (ws ++ ws') v = cellAfter x ws' (cellAfter x ws v) := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    cases w <;> simp only [List.cons_append, cellAfter, ih]

/-- Lane writes of VGPR `r` (`vWrites`) on a VGPR lane. -/
theorem cellAfter_vWrites_vgpr (r : Nat) (M : BitVec 64) (F : Nat → BitVec 32) (r' l : Nat)
    (hr : r < 1024) (v : BitVec 32) :
    ∀ ls : List Nat, ls.Nodup → cellAfter (.vgpr r' l) (vWrites r M F ls) v =
      if r = r' ∧ l ∈ ls ∧ l < 32 ∧ M.getLsbD l = true then F l else v
  | [], _ => by simp [vWrites]
  | k :: ls, hnd => by
    rw [List.nodup_cons] at hnd
    rw [vWrites_cons, cellAfter_append, cellAfter_vWrites_vgpr r M F r' l hr _ ls hnd.2]
    by_cases hk : M.getLsbD k = true
    · simp only [hk, ↓reduceIte, cellAfter_cons_word, cellAfter_nil]
      by_cases hkl : k = l
      · subst hkl
        by_cases hrr : r = r'
        · subst hrr
          by_cases hl : k < 32
          · have hin : (Cell.vgpr r k).InBounds cfg := ⟨by show r < 1024; omega, hl⟩
            simp [hin, hl, hk, hnd.1]
          · have hin : ¬ (Cell.vgpr r k).InBounds cfg := fun h => hl h.2
            simp [hin, hl]
        · simp [hrr]
      · have : ¬ (k = l) := hkl
        simp only [Cell.vgpr.injEq, this, and_false, false_and, ↓reduceIte, List.mem_cons]
        by_cases hc : r = r' ∧ l ∈ ls ∧ l < 32 ∧ M.getLsbD l = true
        · simp [hc]
        · simp only [hc, ↓reduceIte]
          rw [ite_eq_right]
          intro ⟨h1, h2, h3, h4⟩
          rcases h2 with h2 | h2
          · exact this h2.symm
          · exact hc ⟨h1, h2, h3, h4⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, cellAfter_nil, List.mem_cons]
      by_cases hc : r = r' ∧ l ∈ ls ∧ l < 32 ∧ M.getLsbD l = true
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, .inr hc.2.1, hc.2.2⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        intro ⟨h1, h2, h3, h4⟩
        rcases h2 with rfl | h2
        · exact hk h4
        · exact hc ⟨h1, h2, h3, h4⟩

/-- Lane writes of VGPR `r` over lanes 0-31 on a VGPR lane. -/
@[simp] theorem cellAfter_vWrites_range (r : Nat) (M : BitVec 64) (F : Nat → BitVec 32) (r' l : Nat)
    (hr : r < 1024) (v : BitVec 32) :
    cellAfter (.vgpr r' l) (vWrites r M F (List.range 32)) v =
      if r = r' ∧ l < 32 ∧ M.getLsbD l = true then F l else v := by
  rw [cellAfter_vWrites_vgpr r M F r' l hr v _ List.nodup_range]
  simp only [List.mem_range]
  by_cases h : r = r' ∧ l < 32 ∧ M.getLsbD l = true
  · rw [ite_eq_left ⟨h.1, h.2.1, h.2.1, h.2.2⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2⟩), ite_eq_right h]

/-- Lane writes of a VGPR leave every other cell. -/
theorem cellAfter_vWrites_other (r : Nat) (M : BitVec 64) (F : Nat → BitVec 32) {x : Cell}
    (hx : ∀ r' l, x ≠ .vgpr r' l) (v : BitVec 32) :
    ∀ ls : List Nat, cellAfter x (vWrites r M F ls) v = v
  | [] => rfl
  | k :: ls => by
    rw [vWrites_cons, cellAfter_append, cellAfter_vWrites_other r M F hx _ ls]
    by_cases hk : M.getLsbD k = true
    · simp only [hk, ↓reduceIte, cellAfter_cons_word, cellAfter_nil]
      rw [ite_eq_right]
      intro ⟨h, _⟩
      exact hx r k h.symm
    · simp [hk]

theorem okWrite_vgpr {r l : Nat} (hr : r < 1024) (hl : l < 32) (v : BitVec 32) :
    okWrite (.word (.vgpr r l) v) = true := by
  have hin : (Cell.vgpr r l).InBounds cfg := ⟨by show r < 1024; omega, hl⟩
  simp [okWrite, Write.word, hin]

theorem plainW_vWrites {r : Nat} (hr : r < 1024) (M : BitVec 64) (F : Nat → BitVec 32) :
    ∀ ls : List Nat, (∀ l ∈ ls, l < 32) → PlainW (vWrites r M F ls)
  | [], _ => plainW_nil
  | k :: ls, h => by
    rw [vWrites_cons]
    refine plainW_append ?_ (plainW_vWrites hr M F ls fun l hl => h l (List.mem_cons_of_mem _ hl))
    split
    · exact plainW_cons (okWrite_vgpr hr (h k (List.mem_cons_self ..)) _) plainW_nil
    · exact plainW_nil

theorem plainW_vWrites_range {r : Nat} (hr : r < 1024) (M : BitVec 64) (F : Nat → BitVec 32) :
    PlainW (vWrites r M F (List.range 32)) :=
  plainW_vWrites hr M F _ fun _ hl => List.mem_range.1 hl

end RjIsa.Logic.Cdna5.Auto
