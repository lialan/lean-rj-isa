-- SPDX-License-Identifier: MIT
import RjIsa.Logic.WaveAlu
import RjIsa.Machine.Cdna5.Isa

/-!
# The program logic on the cdna5 issue step (V3 for gfx1250)

`RjIsa.Logic.Wave.machine` takes the issue step as a parameter; this module instantiates it with
the gfx1250 issue boundary, `Step.Cdna5.issueWords` (decode with the gfx1250 features, then
`Step.Cdna5.issue` over a cdna5 class table, `Exec.Table.forms5` by default), exactly as
`RjIsa.Logic.WavePilot` and `RjIsa.Logic.WaveAlu` do for gfx950:

* `issueStep c table`: an issue that cancels the dispatch is a modeled `error`, one that halts
  the wave a `halt`, a trap-handler entry a `fault`, one after which the wave cannot issue at
  once a `stall`, a model gap a `gap`; every other issue continues (`next`);
* `machine c table`: the wave machine of a region over it (`Wave.machine c (issueStep c table)`);
* `aluStep c table`, `aluMachine c table`: the restriction to the issues the gfx1250 machine
  (`Machine.Isa.cdna5`) runs exactly alike (`plainIssue`): not a memory class
  (`Machine.Cdna5.isMemClass`), not a class whose body reads the CU values of
  `Inputs.cuValues` (`cuValueClass`: `s_get_shader_cycles_u64`, `s_sendmsg_rtn_b32`/`_b64`), no
  clock read, the sleep counter and the CU clock view kept, and no pending memory trap left for
  the next fetch. `Equiv.of_alu` carries an equivalence over `aluMachine` to `machine`, and
  `RjIsa.Logic.Cdna5.MachineLift` to the gfx1250 wave machine.

The plain ALU path (`issue_alu`): a covered class that is neither a software trap, an
`s_code_end` nor an indirect PC write, whose kernel is a body that yields writes without an error
report, ALU causes, events or PC writes, issues to `issuePost`: the writes on `issuePre` (the
error, the pending ALU causes and the setreg VGPR-MSB latch cleared, as `Step.Cdna5.issue` and
`executeLocked` clear them), then the PC advanced by the instruction size. The class must not be
an `S_SET_VGPR_MSB` that an armed latch drops (`hmsb`), and must not be one of the 16 classes of
the shared static diagnostic `Step.Cdna5.staticUb` (`hub`), so the issue reports no event.
-/

set_option maxRecDepth 10000

namespace RjIsa.Logic.Cdna5

open RjIsa.Operand RjIsa.Exec RjIsa.Logic.WavePilot

variable {c : WaveConfig}

/-- The cdna5 issue step over `table` as a machine step (module docstring). -/
def issueStep (c : WaveConfig) (table : Nat → Option Cdna5.Form) (w : Array (BitVec 32))
    (s : WaveState c) : Logic.Step (WaveState c) :=
  match RjIsa.Step.Cdna5.issueWords c w s table with
  | .done t fx _ =>
    if fx.cancelled then .error t
    else if fx.halted then .halt t
    else if fx.trapEntries != 0 then .fault t
    else if RjIsa.Step.issuable t then .next t
    else .stall t
  | .gap _ => .gap s

/-- The wave machine of a region on the cdna5 issue step (the cdna5 table by default). -/
abbrev machine (c : WaveConfig) (table : Nat → Option Cdna5.Form := Table.forms5) :
    Machine (Array (BitVec 32)) (WaveState c) (BitVec 64) :=
  Wave.machine c (issueStep c table)

/-- The classes whose bodies read CU values outside `CuView` (`Machine.Cdna5.withCuInputs`). -/
def cuValueClass (k : Nat) : Bool := k == 7 || k == 66 || k == 67

/-- The issue at `w` from `s` to `t` is one the gfx1250 wave machine runs alike (module
docstring). -/
def plainIssue (c : WaveConfig) (table : Nat → Option Cdna5.Form) (w : Array (BitVec 32))
    (s t : WaveState c) : Bool :=
  (match Machine.Cdna5.decode w with
   | .ok (d, _) => !Machine.Cdna5.isMemClass d.cls && !cuValueClass d.cls
   | .error _ => false) &&
  (match RjIsa.Step.Cdna5.issueWords c w s table with
   | .done _ fx _ => RjIsa.Step.clockReads fx.events == (0, 0)
   | .gap _ => false) &&
  t.sleep.cycles == s.sleep.cycles && t.cu.shaderCycles == s.cu.shaderCycles &&
  t.cu.realtime == s.cu.realtime && t.trap.pendingMemoryTrap == .none

/-- The issue step restricted to plain ALU issues: every other `next` is a `gap`. -/
def aluStep (c : WaveConfig) (table : Nat → Option Cdna5.Form) (w : Array (BitVec 32))
    (s : WaveState c) : Logic.Step (WaveState c) :=
  match issueStep c table w s with
  | .next t => if plainIssue c table w s t then .next t else .gap s
  | o => o

/-- The region machine of plain ALU issues (the cdna5 table by default). -/
abbrev aluMachine (c : WaveConfig) (table : Nat → Option Cdna5.Form := Table.forms5) :
    Machine (Array (BitVec 32)) (WaveState c) (BitVec 64) :=
  Wave.machine c (aluStep c table)

variable {table : Nat → Option Cdna5.Form}

theorem aluStep_next {w : Array (BitVec 32)} {s t : WaveState c}
    (h : aluStep c table w s = .next t) :
    issueStep c table w s = .next t ∧ plainIssue c table w s t = true := by
  unfold aluStep at h
  cases ht : issueStep c table w s with
  | next t' =>
    rw [ht] at h
    by_cases hp : plainIssue c table w s t' = true
    · simp only [hp, ↓reduceIte, Logic.Step.next.injEq] at h
      subst h
      exact ⟨rfl, hp⟩
    · simp [hp] at h
  | _ => rw [ht] at h; cases h

/-- The pieces of a plain issue. -/
theorem plainIssue_iff {w : Array (BitVec 32)} {s t : WaveState c}
    (h : plainIssue c table w s t = true) :
    (∃ d n, Machine.Cdna5.decode w = .ok (d, n) ∧ Machine.Cdna5.isMemClass d.cls = false ∧
        cuValueClass d.cls = false) ∧
      (∀ u fx al, RjIsa.Step.Cdna5.issueWords c w s table = .done u fx al →
        RjIsa.Step.clockReads fx.events = (0, 0)) ∧
      t.sleep.cycles = s.sleep.cycles ∧ t.cu.shaderCycles = s.cu.shaderCycles ∧
      t.cu.realtime = s.cu.realtime ∧ t.trap.pendingMemoryTrap = .none := by
  unfold plainIssue at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hi⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, fun u fx al he => ?_, h1, h2, h3, h4⟩
  · split at hd
    · rename_i d n hw
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hd
      exact ⟨d, n, hw, hd.1, hd.2⟩
    · cases hd
  · rw [he] at hi
    simpa using hi

/-- A `next` issue is a `done` issue that neither cancelled, halted nor entered the trap handler,
whose post-state can issue. -/
theorem issueStep_next {w : Array (BitVec 32)} {s t : WaveState c}
    (h : issueStep c table w s = .next t) :
    ∃ fx al, RjIsa.Step.Cdna5.issueWords c w s table = .done t fx al ∧ fx.cancelled = false ∧
      fx.halted = false ∧ fx.trapEntries = 0 ∧ RjIsa.Step.issuable t = true := by
  unfold issueStep at h
  split at h
  · rename_i t' fx al he
    by_cases h1 : fx.cancelled = true
    · simp [h1] at h
    · by_cases h2 : fx.halted = true
      · simp [h1, h2] at h
      · by_cases h3 : (fx.trapEntries != 0) = true
        · simp [h1, h2, h3] at h
        · by_cases h4 : RjIsa.Step.issuable t' = true
          · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Logic.Step.next.injEq] at h
            subst h
            exact ⟨fx, al, he, by simpa using h1, by simpa using h2, by simpa using h3, h4⟩
          · simp [h1, h2, h3, h4] at h
  · cases h

/-- A `next` of the restricted machine is a `next` of the issue machine. -/
theorem step_of_alu {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c}
    (h : (aluMachine c table).step b code s = .next t) :
    (machine c table).step b code s = .next t := by
  show (match Wave.fetch b code s.pc with
    | some w => issueStep c table w s
    | none => .gap s) = _
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at h
  split at h
  · exact (aluStep_next h).1
  · cases h

/-- A region run of the restricted machine is one of the issue machine. -/
theorem reach_of_alu {r : Region (Array (BitVec 32)) (WaveState c) (BitVec 64)}
    {s t : WaveState c} (h : r.Reach (aluMachine c table) s (.exit t)) :
    r.Reach (machine c table) s (.exit t) :=
  WaveAlu.reach_mono (fun _ _ hs => step_of_alu hs) h

/-- An equivalence over the restricted machine is one over the issue machine. -/
theorem Equiv.of_alu {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {r₁ r₂ : Region (Array (BitVec 32)) (WaveState c) (BitVec 64)}
    (h : Equiv (aluMachine c table) pre obs r₁ r₂) :
    Equiv (machine c table) pre obs r₁ r₂ := by
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s hs
  exact ⟨t₁, t₂, reach_of_alu h₁, reach_of_alu h₂, ho⟩

/-! ## The plain ALU path -/

/-- The state a locked body runs on at a cdna5 issue: the error, the pending ALU causes and the
setreg VGPR-MSB latch cleared. -/
def issuePre (s : WaveState c) : WaveState c :=
  (({ s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } } :
    WaveState c).clearExecError).clearSetregVgprMsbHazard

/-- The post-state of a successful plain ALU issue of `n` words. -/
def issuePost (s : WaveState c) (ws : List Write) (n : Nat) : WaveState c :=
  { Step.raiseAluCauses (applyWrites (issuePre s) ws) 0 with pc := s.pc + BitVec.ofNat 64 (4 * n) }

theorem readCell_issuePre (s : WaveState c) (x : Cell) : (issuePre s).readCell x = s.readCell x := by
  cases x <;> rfl

theorem readLoc_issuePre (s : WaveState c) : readLoc (issuePre s) = readLoc s := by
  funext l
  cases l with
  | cell x => exact congrArg (fun v => v.setWidth 64) (readCell_issuePre s x)
  | trapField f => cases f <;> rfl
  | cu f => cases f <;> rfl
  | _ => rfl

theorem issuePost_pc (s : WaveState c) (ws : List Write) (n : Nat) :
    (issuePost s ws n).pc = s.pc + BitVec.ofNat 64 (4 * n) := rfl

/-- A cell other than the PC after a plain issue: the writes applied to the pre-issue state. -/
theorem readCell_issuePost (s : WaveState c) (ws : List Write) (n : Nat) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = (applyWrites (issuePre s) ws).readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- A cell outside the writes and the PC keeps its value across a plain issue. -/
theorem readCell_issuePost_of (s : WaveState c) (ws : List Write) (n : Nat) {x : Cell}
    (hx : Loc.cell x ∉ writeSet ws) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = s.readCell x := by
  rw [readCell_issuePost s ws n h1 h2, readCell_applyWrites hx, readCell_issuePre]

/-- The sleep counter, the CU view and the trap state (but the pending ALU causes) are kept. -/
theorem issuePost_sleep (s : WaveState c) (ws : List Write) (n : Nat) :
    (issuePost s ws n).sleep = s.sleep :=
  WaveAlu.sleep_applyWrites (issuePre s) ws

theorem issuePost_cu (s : WaveState c) (ws : List Write) (n : Nat) :
    (issuePost s ws n).cu = s.cu :=
  cu_applyWrites (issuePre s) ws

theorem issuePost_trap (s : WaveState c) (ws : List Write) (n : Nat) :
    (issuePost s ws n).trap = { s.trap with pendingAluCauses := 0 } := by
  show (Step.raiseAluCauses (applyWrites (issuePre s) ws) 0).trap = _
  simp only [Step.raiseAluCauses, trap_applyWrites]
  simp [issuePre, WaveState.clearExecError, WaveState.clearSetregVgprMsbHazard]

/-- Issuability after a plain issue is decided by the run state, the trap flags and STATUS bits 5,
13 and 23 of the written state. -/
theorem issuable_issuePost {s : WaveState c} {ws : List Write} (n : Nat)
    (h5 : (applyWrites (issuePre s) ws).status.getLsbD 5 = s.status.getLsbD 5)
    (h13 : (applyWrites (issuePre s) ws).status.getLsbD 13 = s.status.getLsbD 13)
    (h23 : (applyWrites (issuePre s) ws).status.getLsbD 23 = s.status.getLsbD 23) :
    Step.issuable (issuePost s ws n) = Step.issuable s := by
  have ht := trap_applyWrites (issuePre s) ws
  refine issuable_congr (run_applyWrites (issuePre s) ws) ?_ ?_ ?_ ?_ h5 h13 h23 <;>
    simp only [issuePost, Step.raiseAluCauses, ht] <;> rfl

/-- No shared static diagnostic outside its 16 classes. -/
theorem staticUb_nil {i : Cdna5.Inst} (h : i.cls ∉ RjIsa.Step.Cdna5.misalignedClasses) :
    RjIsa.Step.Cdna5.staticUb i = [] := by
  cases hx : RjIsa.Step.Cdna5.staticUb i with
  | nil => rfl
  | cons e es => exact absurd (RjIsa.Step.Cdna5.staticUb_classes i (by simp [hx])) h

/-- The tail of a plain issue (`Step.Cdna5.finish`): no error, no halt, no pending ALU cause, no
event, the trap handler flag kept; the PC advances by the size. -/
theorem finish_plain {s0 t : WaveState c} {size : BitVec 64} {r : Result}
    (herr : t.execError = none) (hh : t.isHalted = false) (hpend : t.trap.pendingAluCauses = 0)
    (hin : t.trap.inTrapHandler = s0.trap.inTrapHandler) (hc : r.causes = 0)
    (hev : r.events = []) :
    RjIsa.Step.Cdna5.finish s0 size t r =
      .done { Step.raiseAluCauses t 0 with pc := t.pc + size }
        { writes := r.writes, step := Step.runnable { Step.raiseAluCauses t 0 with pc := t.pc + size } } r.allow := by
  have ha : Step.afterBody t r = Step.raiseAluCauses t 0 := by
    simp only [Step.afterBody, hc, hev]; rfl
  unfold RjIsa.Step.Cdna5.finish
  rw [ha]
  generalize hT : Step.raiseAluCauses t 0 = T
  have hT1 : T.execError = none := by rw [← hT]; exact herr
  have hT2 : T.isHalted = false := by rw [← hT]; exact hh
  have hT3 : T.trap.pendingAluCauses = 0 := by rw [← hT]; simp [Step.raiseAluCauses, hpend]
  have hT4 : T.trap.inTrapHandler = s0.trap.inTrapHandler := by rw [← hT]; exact hin
  have hT5 : T.pc = t.pc := by rw [← hT]; rfl
  have hz : ((0 : BitVec 32) &&& T.aluExceptionTrapEnables != 0) = false := by simp
  simp only [hT1, hT2, hT3, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hz,
    hT4, Bool.and_not_self, Bool.false_and, List.append_nil, hT5]
  rfl

/-- The plain ALU issue on a cdna5 wave (module docstring): the body's result `r` on the
pre-issue state has no error report, ALU causes, events or PC writes. -/
theorem issue_alu {w : Array (BitVec 32)} {s : WaveState c} {d : Decode.Cdna5.DecodedInst}
    {n : Nat} {f : Cdna5.Form} {b : WaveConfig → Cdna5.Inst → Body} {r : Result}
    (hfam : c.family = .cdna5)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body b)
    (hub : d.cls ∉ RjIsa.Step.Cdna5.misalignedClasses) (hsz : d.words.size = n)
    (hr : (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) (hev : r.events = [])
    (hpc : ∀ x ∈ writeSet r.writes, ¬ PcLoc x)
    (hiss : Step.issuable (issuePost s r.writes n) = true) :
    RjIsa.Step.Cdna5.issueWords c w s table =
      .done (issuePost s r.writes n) { writes := r.writes, step := Step.runnable (issuePost s r.writes n) } r.allow := by
  have hwf : RjIsa.Step.Cdna5.wrongFamily c = none := by
    simp [RjIsa.Step.Cdna5.wrongFamily, hfam]
  have hrun : runBody (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d))) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  have hp : (applyWrites (issuePre s) r.writes).pc = s.pc := pc_applyWrites_of hpc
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
  rw [hub', key, hsz', hp]
  rfl

end RjIsa.Logic.Cdna5
