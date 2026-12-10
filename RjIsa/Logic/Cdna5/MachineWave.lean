-- SPDX-License-Identifier: MIT
import RjIsa.Logic.MachineWave
import RjIsa.Logic.Cdna5.Wave
import RjIsa.Verify.MachineCdna5Step

/-!
# The machine of an ISA bundle as a program-logic machine (V3/V4 for gfx1250)

`RjIsa.Logic.MachineWave.machine` is the gfx950 wave machine as a `RjIsa.Logic.Machine`. The
same construction works for any ISA bundle (`RjIsa.Machine.Isa`): `isaMachine I c table inp`
steps `I.step table inp` and classifies the result with `toLogic` (a gap is `gap`, a halted wave
`halt`, a fault cancel `fault`, an error or decode cancel `error`, a live step that entered the
trap handler `fault`, any other live step `next` while the wave is runnable and `stall`
otherwise). For gfx950 it is the existing machine (`isaMachine_cdna4`); `mmachine c table inp`
is the gfx1250 instance (`Isa.cdna5`). The program logic of `RjIsa.Logic.{Machine,Hoare,Equiv}`
(`Region`, `Reach`, `Hoare`, `Equiv`, the loop rules) applies to it unchanged.

Step lemmas of the gfx1250 machine, from the one-slot step lemmas of
`RjIsa.Verify.MachineCdna5Step`:

* `step_alu_cu`: the ALU and control path of `step()` moves the clock cursor by the issue's clock
  reads and installs the fetch's address space;
* `issueWords_withCuInputs`: a class that reads no CU value (`Logic.Cdna5.cuValueClass`) issues
  the same with any CU values in the table;
* `machine_step_issue`: every `Logic.Cdna5.issueStep … = .next t` of a class that is not a memory
  class and reads no CU value is a machine `next` with wave `t`, for a wave that can issue (no
  completions due, no retained request, RUNNING, not paused, not sleeping, no pending memory
  trap) at a fetched window; the issue sees the clocks the inputs stream (`withClocks`);
* `machine_step_halted`: a halted wave stays halted.
-/

namespace RjIsa.Logic.Cdna5

open RjIsa.Machine RjIsa.Exec RjIsa.Operand

variable {c : WaveConfig}

/-- The logic step of a `step()` from `st` that returned `r` (`MachineWave.toLogic` on the state
of any ISA). -/
def toLogic {P : Type} (st : StateOf P c) : StateOf P c × Status → Logic.Step (StateOf P c)
  | (_, .gap _) => .gap st
  | (u, .halted) => .halt u
  | (u, .cancelled true) => .fault u
  | (u, .cancelled false) => .error u
  | (u, .live) =>
    if u.slot.obs.trapEntries != st.slot.obs.trapEntries then .fault u
    else if RjIsa.Step.runnable u.slot.wave then .next u
    else .stall u

/-- The single-wave machine of the ISA `I` over `table` and `inp` (module docstring). -/
def isaMachine (I : Isa) (c : WaveConfig) (table : Nat → Option I.Form) (inp : Inputs) :
    Logic.Machine Unit (I.State c) (BitVec 64) where
  pc st := st.slot.wave.pc
  setPc st p := { st with slot := { st.slot with wave := { st.slot.wave with pc := p } } }
  step _ _ st := toLogic st (I.step table inp st)
  pc_setPc _ _ := rfl
  setPc_setPc _ _ _ := rfl

/-- The gfx1250 single-wave machine (the cdna5 table by default). -/
abbrev mmachine (c : WaveConfig) (table : Nat → Option Cdna5.Form := Table.forms5)
    (inp : Inputs := {}) : Logic.Machine Unit (Isa.cdna5.State c) (BitVec 64) :=
  isaMachine Isa.cdna5 c table inp

/-- On gfx950 the classification is `MachineWave.toLogic`. -/
theorem toLogic_cdna4 : @toLogic c Isa.cdna4.Pend = @MachineWave.toLogic c := by
  funext st r
  obtain ⟨u, s⟩ := r
  cases s with
  | cancelled f => cases f <;> rfl
  | _ => rfl

/-- On gfx950 the construction is the existing machine. -/
theorem isaMachine_cdna4 (table : Nat → Option Cdna4.Form) (inp : Inputs) :
    isaMachine Isa.cdna4 c table inp = MachineWave.machine c table inp := by
  simp only [isaMachine, MachineWave.machine, Isa.cdna4_step]
  congr 1
  funext _ _ st
  exact congrFun (congrFun toLogic_cdna4 st) _

variable {table : Nat → Option Cdna5.Form} {inp : Inputs} {st : Isa.cdna5.State c}
  {b : BitVec 64}

theorem mmachine_step :
    (mmachine c table inp).step b () st = toLogic st (Isa.cdna5.step table inp st) :=
  rfl

/-- Only the status of a step result decides its classification's shape. -/
theorem toLogic_of_snd {P : Type} {st : StateOf P c} {r : StateOf P c × Status} {s : Status}
    (h : r.2 = s) : toLogic st r = toLogic st (r.1, s) := by
  obtain ⟨u, s'⟩ := r
  cases h
  rfl

/-- A live step that leaves a runnable wave and enters no trap handler is `next`. -/
theorem toLogic_live {P : Type} {st u : StateOf P c}
    (ht : u.slot.obs.trapEntries = st.slot.obs.trapEntries)
    (hr : RjIsa.Step.runnable u.slot.wave = true) : toLogic st (u, .live) = .next u := by
  simp [toLogic, ht, hr]

/-- A `next` of the machine is the state `step()` left. -/
theorem toLogic_next {P : Type} {st u : StateOf P c} {r : StateOf P c × Status}
    (h : toLogic st r = .next u) : u = r.1 := by
  obtain ⟨v, s⟩ := r
  cases s with
  | live =>
    simp only [toLogic] at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h
  | halted => cases h
  | cancelled f => cases f <;> cases h
  | gap g => cases h

/-- A halted wave stays halted. -/
theorem machine_step_halted (h : st.slot.wave.isHalted = true) :
    ∃ u, (mmachine c table inp).step b () st = .halt u := by
  rw [mmachine_step]
  have hs : (Isa.cdna5.step table inp st).2 = .halted := by
    simp [Isa.step, h]
  rw [toLogic_of_snd hs]
  exact ⟨_, rfl⟩

/-- A class that reads no CU value issues the same with any CU values in the table. -/
theorem issueWords_withCuInputs {w : Array (BitVec 32)} {s : WaveState c}
    {d : Decode.Cdna5.DecodedInst} {k : Nat} (v : Option Cdna5.CuInputs)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hcv : cuValueClass d.cls = false) :
    RjIsa.Step.Cdna5.issueWords c w s (Machine.Cdna5.withCuInputs v table) =
      RjIsa.Step.Cdna5.issueWords c w s table := by
  have ht : Machine.Cdna5.withCuInputs v table d.cls = table d.cls := by
    cases v with
    | none => rfl
    | some v =>
      simp only [cuValueClass, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcv
      obtain ⟨⟨h7, h66⟩, h67⟩ := hcv
      simp only [Machine.Cdna5.withCuInputs]
  unfold RjIsa.Step.Cdna5.issueWords
  rw [hd]
  dsimp only
  unfold RjIsa.Step.Cdna5.issue
  rw [show (RjIsa.Step.Cdna5.instOfDecoded d).cls = d.cls from rfl, ht]

/-- The ALU and control path of `step()`: the wave issues through `Step.Cdna5.issueWords` with the
inputs' clocks and CU values; the step is live, keeps no request, counts the issue's trap
entries, moves the clock cursor by the reads and installs the fetch's address space. -/
theorem step_alu_cu {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {d : Decode.Cdna5.DecodedInst} {k : Nat} {t : WaveState c} {fx : Effects} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = false)
    (ha : RjIsa.Step.Cdna5.issueWords c w (withClocks inp st.cu.cursor st.slot.wave)
      (Machine.Cdna5.withCuInputs (inp.cuValues st.cu.steps st.slot.wave.ident) table) =
        .done t fx al)
    (hc : fx.cancelled = false) (hhalt : fx.halted = false)
    (hcr : RjIsa.Step.clockReads fx.events = (0, 0)) :
    (Isa.cdna5.step table inp st).1.slot.wave = t ∧ (Isa.cdna5.step table inp st).2 = .live ∧
      (Isa.cdna5.step table inp st).1.slot.retained = none ∧
      (Isa.cdna5.step table inp st).1.slot.obs.trapEntries =
        st.slot.obs.trapEntries + fx.trapEntries ∧
      (Isa.cdna5.step table inp st).1.cu.cursor = st.cu.cursor ∧
      (Isa.cdna5.step table inp st).1.cu.mem.vm = vm := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, Verify.MachineCdna5Step.preIssue_none st.slot hpend, hf, hd', hm, ha, hc,
    hhalt, hcr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  refine ⟨trivial, trivial, hret, ?_, trivial, trivial⟩
  split <;> rfl

/-- An ALU or control instruction the cdna5 issue step continues past
(`Logic.Cdna5.issueStep … = .next t`) is a machine `next` whose wave is `t`, for a wave that can
issue at a fetched window of a class that is neither a memory class nor reads a CU value. -/
theorem machine_step_issue {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {d : Decode.Cdna5.DecodedInst} {k : Nat} {t : WaveState c}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = false) (hcv : cuValueClass d.cls = false)
    (hcr : ∀ u fx al, RjIsa.Step.Cdna5.issueWords c w
      (withClocks inp st.cu.cursor st.slot.wave) table = .done u fx al →
        RjIsa.Step.clockReads fx.events = (0, 0))
    (hs : issueStep c table w (withClocks inp st.cu.cursor st.slot.wave) = .next t) :
    ∃ u, (mmachine c table inp).step b () st = .next u ∧ u.slot.wave = t ∧
      u.slot.retained = none ∧ u.cu.cursor = st.cu.cursor ∧ u.cu.mem.vm = vm := by
  obtain ⟨fx, al, hi, hc, hhalt, htr, hiss⟩ := issueStep_next hs
  have ha : RjIsa.Step.Cdna5.issueWords c w (withClocks inp st.cu.cursor st.slot.wave)
      (Machine.Cdna5.withCuInputs (inp.cuValues st.cu.steps st.slot.wave.ident) table) =
        .done t fx al := by
    rw [issueWords_withCuInputs _ hd hcv]; exact hi
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    step_alu_cu hh hrel hret hrun hp hsl hpend hf hd hm ha hc hhalt (hcr _ _ _ hi)
  refine ⟨(Isa.cdna5.step table inp st).1, ?_, h1, h3, h5, h6⟩
  rw [mmachine_step, toLogic_of_snd h2]
  rw [htr, Nat.add_zero] at h4
  exact toLogic_live h4 (by rw [h1]; exact MachineWave.runnable_of_issuable hiss)

end RjIsa.Logic.Cdna5
