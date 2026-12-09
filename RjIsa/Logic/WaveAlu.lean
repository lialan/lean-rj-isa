-- SPDX-License-Identifier: MIT
import RjIsa.Logic.WavePilot
import RjIsa.Machine.Issue

/-!
# Straight-line ALU issue steps

`aluStep c table` is the issue step of `RjIsa.Logic.WavePilot` restricted to the issues the wave
machine (`RjIsa.Machine`) runs exactly alike, a `gap` for every other `next`:

* the instruction is not a memory class (`RjIsa.Machine.isMemClass`): the machine issues it
  through `Step.issue` (`aluIssue`), not through the memory path, which `Step.issue` does not
  model (it drops the body's memory request);
* it reads no clock (`Step.clockReads` of its events is zero), so the machine's clock cursor
  does not move;
* it keeps the wave's sleep counter and the CU clock view (`WaveState.cu.shaderCycles`,
  `realtime`), so the machine issues the next instruction at once with the same clocks.

Every `next` of `aluStep` is a `next` of `WavePilot.issueStep` (`aluStep_next`), so a run of the
region machine `aluMachine` is a run of `WavePilot.machine` (`reach_of_alu`), and an equivalence
over `aluMachine` is one over `WavePilot.machine` (`Equiv.of_alu`). `RjIsa.Logic.MachineLift`
carries an equivalence over `aluMachine` to the wave machine.

`issue_alu_step` is `WavePilot.issue_alu` for `aluStep`: the same plain path (no error, no ALU
cause, no events, no PC write) of a class that is not a memory class.
-/

namespace RjIsa.Logic.WaveAlu

open RjIsa.Operand RjIsa.Exec RjIsa.Logic.WavePilot

variable {c : WaveConfig}

/-- The issue at `w` from `s` to `t` is one the wave machine runs alike (module docstring). -/
def plainIssue (c : WaveConfig) (table : Nat → Option Cdna4.Form) (w : Array (BitVec 32))
    (s t : WaveState c) : Bool :=
  (match Decode.decodeWindow w with
   | .ok (i, _) => !RjIsa.Machine.isMemClass i.cls
   | .error _ => false) &&
  (match RjIsa.Step.issue c w s table with
   | .done _ fx _ => RjIsa.Step.clockReads fx.events == (0, 0)
   | .gap _ => false) &&
  t.sleep.cycles == s.sleep.cycles && t.cu.shaderCycles == s.cu.shaderCycles &&
  t.cu.realtime == s.cu.realtime

/-- The issue step restricted to plain ALU issues: every other `next` is a `gap`. -/
def aluStep (c : WaveConfig) (table : Nat → Option Cdna4.Form) (w : Array (BitVec 32))
    (s : WaveState c) : Logic.Step (WaveState c) :=
  match issueStep c table w s with
  | .next t => if plainIssue c table w s t then .next t else .gap s
  | o => o

/-- The region machine of plain ALU issues (the production table by default). -/
abbrev aluMachine (c : WaveConfig) (table : Nat → Option Cdna4.Form := Table.forms) :
    Machine (Array (BitVec 32)) (WaveState c) (BitVec 64) :=
  Wave.machine c (aluStep c table)

variable {table : Nat → Option Cdna4.Form}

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
    (∃ i n, Decode.decodeWindow w = .ok (i, n) ∧ RjIsa.Machine.isMemClass i.cls = false) ∧
      (∀ u fx al, RjIsa.Step.issue c w s table = .done u fx al →
        RjIsa.Step.clockReads fx.events = (0, 0)) ∧
      t.sleep.cycles = s.sleep.cycles ∧ t.cu.shaderCycles = s.cu.shaderCycles ∧
      t.cu.realtime = s.cu.realtime := by
  unfold plainIssue at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd, hi⟩, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, fun u fx al he => ?_, h1, h2, h3⟩
  · split at hd
    · rename_i i n hw
      exact ⟨i, n, hw, by simpa using hd⟩
    · cases hd
  · rw [he] at hi
    simpa using hi

/-- A `next` of the restricted machine is a `next` of the issue machine. -/
theorem step_of_alu {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c}
    (h : (aluMachine c table).step b code s = .next t) :
    (WavePilot.machine c table).step b code s = .next t := by
  show (match Wave.fetch b code s.pc with
    | some w => issueStep c table w s
    | none => .gap s) = _
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at h
  split at h
  · exact (aluStep_next h).1
  · cases h

/-- A run that only takes steps another step function also takes reaches the same exit. -/
theorem reach_mono {σ : Type} {step₁ step₂ : σ → Logic.Step σ} {ex : σ → Bool}
    (h : ∀ s t, step₁ s = .next t → step₂ s = .next t) :
    ∀ {s t : σ}, Reach step₁ ex s (.exit t) → Reach step₂ ex s (.exit t) := by
  intro s t ⟨n, hn⟩
  induction n generalizing s with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    cases hs : ex s
    · rw [run_of_not_ex hs, runPlus_succ] at hn
      obtain ⟨u, hu, hr⟩ := Logic.Step.then_exit hn
      exact Reach.next hs (h _ _ hu) (ih hr)
    · exact ⟨0, by rw [run_of_ex hs] at hn ⊢; exact hn⟩

/-- A region run of the restricted machine is one of the issue machine. -/
theorem reach_of_alu {r : Region (Array (BitVec 32)) (WaveState c) (BitVec 64)}
    {s t : WaveState c} (h : r.Reach (aluMachine c table) s (.exit t)) :
    r.Reach (WavePilot.machine c table) s (.exit t) :=
  reach_mono (fun _ _ hs => step_of_alu hs) h

/-- An equivalence over the restricted machine is one over the issue machine. -/
theorem Equiv.of_alu {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {r₁ r₂ : Region (Array (BitVec 32)) (WaveState c) (BitVec 64)}
    (h : Equiv (aluMachine c table) pre obs r₁ r₂) :
    Equiv (WavePilot.machine c table) pre obs r₁ r₂ := by
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s hs
  exact ⟨t₁, t₂, reach_of_alu h₁, reach_of_alu h₂, ho⟩

/-! ## The plain issue path -/

/-- Writes keep the sleep state. -/
theorem sleep_applyWrites (s : WaveState c) (ws : List Write) :
    (applyWrites s ws).sleep = s.sleep := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    cases w with
    | bits x mask v => cases x <;> rfl
    | error e => rfl
    | clearError => rfl

/-- The clock reads of a finished issue tail are its body's. -/
theorem finish_clockReads {s t u : WaveState c} {size : BitVec 64} {r : Result} {fx : Effects}
    {al : List Allow} (h : RjIsa.Step.finish s size t r = .done u fx al) :
    RjIsa.Step.clockReads fx.events = RjIsa.Step.clockReads r.events := by
  unfold RjIsa.Step.finish at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h
        simp only [RjIsa.Step.clockReads, List.countP_append]
        split <;> simp

/-- The plain path's effects read no clock when its body has no events. -/
theorem issue_alu_done {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {r : Result}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD RjIsa.Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (RjIsa.Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hev : r.events = []) :
    ∀ u fx al, RjIsa.Step.issue c w s table = .done u fx al →
      RjIsa.Step.clockReads fx.events = (0, 0) := by
  intro u fx al h
  rw [issue_eq_execute hd hf htrap hind hskip, RjIsa.Step.execute] at h
  have hrun : runBody (RjIsa.Step.lockedBody c f i) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  rw [hrun] at h
  obtain ⟨fx', h', hev'⟩ := withStatic_done_events h
  rw [hev', clockReads_staticUb, finish_clockReads h', hev]
  rfl

/-- The plain ALU issue path on the restricted machine: `WavePilot.issue_alu` for a class that is
not a memory class. -/
theorem issue_alu_step {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {r : Result}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : RjIsa.Machine.isMemClass i.cls = false)
    (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD RjIsa.Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (RjIsa.Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) (hev : r.events = [])
    (hpc : ∀ x ∈ writeSet r.writes, ¬ PcLoc x)
    (hiss : RjIsa.Step.issuable (issuePost s r.writes n) = true) :
    aluStep c table w s = .next (issuePost s r.writes n) := by
  have hn := issue_alu hd hf htrap hind hskip hr hc hnoerr hev hpc hiss
  have hk := issue_alu_done hd hf htrap hind hskip hr hev
  obtain ⟨fx, al, hi, -, -⟩ := issueStep_next hn
  have hp : plainIssue c table w s (issuePost s r.writes n) = true := by
    have h1 : (issuePost s r.writes n).sleep = s.sleep :=
      sleep_applyWrites (issuePre s) r.writes
    have h2 : (issuePost s r.writes n).cu = s.cu := cu_applyWrites (issuePre s) r.writes
    unfold plainIssue
    rw [hd, hi]
    simp [hm, hk _ _ _ hi, h1, h2]
  unfold aluStep
  rw [hn]
  simp [hp]

/-- A `next` of the issue step on the plain path of a class that is not a memory class, whose body
has no events and whose post state keeps the sleep state and the CU view, is a `next` of
`aluStep`. For issues whose post state is not `issuePost` (the relative branches of
`RjIsa.Logic.WaveSctrl`). -/
theorem aluStep_of_issueStep {w : Array (BitVec 32)} {s t : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {r : Result}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : RjIsa.Machine.isMemClass i.cls = false)
    (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD RjIsa.Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (RjIsa.Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hev : r.events = []) (hn : issueStep c table w s = .next t)
    (hsl : t.sleep = s.sleep) (hcu : t.cu = s.cu) :
    aluStep c table w s = .next t := by
  have hk := issue_alu_done hd hf htrap hind hskip hr hev
  obtain ⟨fx, al, hi, -, -⟩ := issueStep_next hn
  have hp : plainIssue c table w s t = true := by
    unfold plainIssue
    rw [hd, hi]
    simp [hm, hk _ _ _ hi, hsl, hcu]
  unfold aluStep
  rw [hn]
  simp [hp]

end RjIsa.Logic.WaveAlu
