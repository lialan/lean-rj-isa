-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Isa

/-!
# The one-slot cdna5 machine step is the cdna5 issue step

`Isa.step_issue`: the step of a slot that can issue (not halted, no completions this step, no
retained request, RUNNING, not paused, not sleeping) is the issue at the step's index, on any
ISA (`RjIsa.Verify.Machine.step_issue` for gfx950).

On gfx1250 (`Isa.cdna5`), for a wave with no pending memory trap whose window at PC fetches and
decodes to a class that is not a memory class, the step's wave is the one `Step.Cdna5.issue`
returns on the decoded instruction, run on the wave with the inputs' clocks (`withClocks`) and
the table with the inputs' CU values (`Machine.Cdna5.withCuInputs`); the step is live, keeps no
request and counts the issue's trap entries (`step_alu`). A gap of the issue is a gap of the step
(`step_alu_gap`). With no CU values (`Inputs.cuValues` `none`, the default) the table is the one
given (`withCuInputs_none`), so on `Exec.Table.forms5` (`Isa.cdna5.table`) the step's wave is the
one `Step.Cdna5.issue` on `Exec.Table.forms5` returns (`step_alu_forms5`). Memory classes:
`RjIsa.Mem.Cdna5.Issue` is not on this branch, so their issue is a gap (`step_mem_gap`).
-/

namespace RjIsa.Machine.Isa

variable {c : WaveConfig} {I : Isa} {table : Nat → Option I.Form} {inp : Inputs}
  {st : I.State c}

/-- The step of a wave that can issue: not halted, no completions this step, no retained request,
RUNNING, not paused and not sleeping. -/
theorem step_issue (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0) :
    I.step table inp st =
      match I.issue table inp st.cu.steps st.slot
          { st.cu with steps := st.cu.steps + 1, cycle := st.cu.cycle + 1 } with
      | .error g => (st, .gap g)
      | .ok (sl, cu, s) => ({ slot := sl, cu }, s) := by
  obtain ⟨⟨w, r, can, obs⟩, cu⟩ := st
  dsimp only at hh hrel hret hrun hp hsl
  subst hret
  have hu : updateWave (inp.barrier cu.steps) w = w := by simp [updateWave, hrun]
  simp only [step, hh, hrel, List.foldl_nil, Bool.false_eq_true, ↓reduceIte, tick,
    Status.isLive, Bool.not_true, hu, hrun, hp, hsl, beq_self_eq_true, Bool.not_false,
    Bool.and_self, bne_self_eq_false]
  rcases I.issue table inp cu.steps _ _ with g | ⟨sl, cu', s⟩ <;> rfl

end RjIsa.Machine.Isa

namespace RjIsa.Verify.MachineCdna5Step

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig} {table : Nat → Option Exec.Cdna5.Form} {inp : Inputs}
  {st : Isa.cdna5.State c}

/-- A slot with no pending memory trap goes on to the fetch. -/
theorem preIssue_none {P : Type} (sl : SlotOf P c) (h : sl.wave.trap.pendingMemoryTrap = .none) :
    Machine.Cdna5.preIssue sl = .ok (.inl sl) := by
  simp [Machine.Cdna5.preIssue, h]

/-- No CU values: the table as it is. -/
theorem withCuInputs_none (t : Nat → Option Exec.Cdna5.Form) :
    Machine.Cdna5.withCuInputs none t = t :=
  rfl

section
variable {w : Array (BitVec 32)} {ic : ICache} {vm : Vm} {d : Decode.Cdna5.DecodedInst} {k : Nat}
  {t : WaveState c} {fx : Effects} {al : List Allow}

/-- The issue of a window that decodes is `Step.Cdna5.issue` on the decoded instruction. -/
theorem issueWords_eq {s : WaveState c} {t' : Nat → Option Exec.Cdna5.Form}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k)) :
    Step.Cdna5.issueWords c w s t' = Step.Cdna5.issue c (Step.Cdna5.instOfDecoded d) s t' := by
  simp only [Step.Cdna5.issueWords, hd]

/-- The ALU and control path: a wave that can issue, with no pending memory trap, at a fetched
window of a class that is not a memory class, whose `Step.Cdna5.issue` (on the wave with the
inputs' clocks and the table with the inputs' CU values) neither cancels nor halts, leaves the
issued wave; the step is live, keeps no request and counts the issue's trap entries. -/
theorem step_alu
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = false)
    (ha : Step.Cdna5.issue c (Step.Cdna5.instOfDecoded d) (withClocks inp st.cu.cursor st.slot.wave)
      (Machine.Cdna5.withCuInputs (inp.cuValues st.cu.steps st.slot.wave.ident) table) =
        .done t fx al)
    (hc : fx.cancelled = false) (hhalt : fx.halted = false) :
    (Isa.cdna5.step table inp st).1.slot.wave = t ∧ (Isa.cdna5.step table inp st).2 = .live ∧
      (Isa.cdna5.step table inp st).1.slot.retained = none ∧
      (Isa.cdna5.step table inp st).1.slot.obs.trapEntries =
        st.slot.obs.trapEntries + fx.trapEntries := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, preIssue_none st.slot hpend, hf, hd', hm, issueWords_eq hd, ha, hc, hhalt,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, hret, ?_⟩
  split <;> rfl

/-- A gap of `Step.Cdna5.issue` on such a wave is a gap of the step, which leaves the state. -/
theorem step_alu_gap {g : Gap}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = false)
    (ha : Step.Cdna5.issue c (Step.Cdna5.instOfDecoded d) (withClocks inp st.cu.cursor st.slot.wave)
      (Machine.Cdna5.withCuInputs (inp.cuValues st.cu.steps st.slot.wave.ident) table) = .gap g) :
    Isa.cdna5.step table inp st = (st, .gap g) := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, preIssue_none st.slot hpend, hf, hd', hm, issueWords_eq hd, ha,
    Bool.false_eq_true, ↓reduceIte]

/-- `step_alu` on the cdna5 table (`Isa.cdna5.table` is `Exec.Table.forms5`) with no CU values:
the step's wave is the one `Step.Cdna5.issue` on `Exec.Table.forms5` returns. -/
theorem step_alu_forms5
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hcv : inp.cuValues st.cu.steps st.slot.wave.ident = none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = false)
    (ha : Step.Cdna5.issue c (Step.Cdna5.instOfDecoded d) (withClocks inp st.cu.cursor st.slot.wave)
      Exec.Table.forms5 = .done t fx al)
    (hc : fx.cancelled = false) (hhalt : fx.halted = false) :
    (Isa.cdna5.step Exec.Table.forms5 inp st).1.slot.wave = t ∧
      (Isa.cdna5.step Exec.Table.forms5 inp st).2 = .live ∧
      (Isa.cdna5.step Exec.Table.forms5 inp st).1.slot.retained = none ∧
      (Isa.cdna5.step Exec.Table.forms5 inp st).1.slot.obs.trapEntries =
        st.slot.obs.trapEntries + fx.trapEntries :=
  step_alu hh hrel hret hrun hp hsl hpend hf hd hm (by rw [hcv, withCuInputs_none]; exact ha) hc
    hhalt

/-- A memory class: the issue is a gap until `RjIsa.Mem.Cdna5.Issue` is on the branch. -/
theorem step_mem_gap
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = true) :
    (Isa.cdna5.step table inp st).2 =
      .gap { reason := "the cdna5 memory issue is not modeled on this branch" } := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, preIssue_none st.slot hpend, hf, hd', hm, ↓reduceIte]
  rfl

end

end RjIsa.Verify.MachineCdna5Step
