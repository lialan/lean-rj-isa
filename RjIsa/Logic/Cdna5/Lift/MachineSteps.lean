-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Prog

/-!
# gfx1250 issue and machine steps outside `PlainAlu`

`Auto.step_alu` covers the classes that pass `Auto.PlainAlu`. Three kinds of instruction in a
kernel prologue and epilogue do not:

* a class in `Step.Cdna5.misalignedClasses` whose encoding does not set
  `MISALIGNED_SCALAR_DATA` (for example `s_mov_b64` on an even SGPR pair): `issue_body` is
  `Logic.Cdna5.issue_alu` with the premise `Step.Cdna5.staticUb i = []` in place of "the class is
  not in the list";
* a class with a full-state kernel (`s_setreg_imm32_b32`): `issue_full` is the same issue for a
  kernel `.full k` whose result state `t` is given;
* `s_endpgm`: `issue_end` is the issue of a body whose one event is `end_`, from a wave whose wait
  counters are empty (`WaitCounters.empty`); the wave halts.

Bridges to the machines:

* `aluStep_of_done`: an issue that is `done` with plain effects (no cancel, halt, trap entry or
  clock read), that leaves an issuable wave with the sleep counter, the CU clocks and no pending
  memory trap, is a `next` step of `Logic.Cdna5.aluStep`; with `MemLift.machine_step_alu` it is
  a machine step that keeps the bytes, the layout and the script;
* `step_body`: `Auto.step_alu` for a body class outside `PlainAlu` only by `misalignedClasses`;
* `machine_step_end`: the machine step of a halting issue at a word of loaded code is `.halt u`;
  the bytes, the layout and the script of `u` are those of the state before;
* `lift_run_mem`: `Logic.Cdna5.lift_run` that also keeps the bytes, the layout, the script and
  `Idle` at the exit.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Machine
open RjIsa.Operand (Write Loc failed readLoc applyWrites writeSet)
open RjIsa.Logic.WavePilot (PcLoc)

variable {c : WaveConfig}

/-! ## Issue steps -/

/-- **A body issue of a class with a static-diagnostic check that does not fire.** As
`Logic.Cdna5.issue_alu`, with `Step.Cdna5.staticUb i = []` as a premise. -/
theorem issue_body {table : Nat → Option Cdna5.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {f : Cdna5.Form}
    {b : WaveConfig → Cdna5.Inst → Body} {r : Result}
    (hfam : c.family = .cdna5)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body b)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded d) = [])
    (hsz : d.words.size = n)
    (hr : (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) (hev : r.events = [])
    (hpc : ∀ x ∈ writeSet r.writes, ¬ PcLoc x)
    (hiss : RjIsa.Step.issuable (issuePost s r.writes n) = true) :
    RjIsa.Step.Cdna5.issueWords c w s table =
      .done (issuePost s r.writes n) { writes := r.writes, step := RjIsa.Step.runnable (issuePost s r.writes n) }
        r.allow := by
  have hwf : RjIsa.Step.Cdna5.wrongFamily c = none := by
    simp [RjIsa.Step.Cdna5.wrongFamily, hfam]
  have hrun : runBody (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d))) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  have hp : (applyWrites (issuePre s) r.writes).pc = s.pc := WavePilot.pc_applyWrites_of hpc
  have herr : (applyWrites (issuePre s) r.writes).execError = none :=
    WavePilot.execError_applyWrites hnoerr rfl
  have hh : (applyWrites (issuePre s) r.writes).isHalted = false := by
    have := WavePilot.isHalted_of_issuable (s := issuePost s r.writes n) hiss
    simpa [issuePost, RjIsa.Step.raiseAluCauses, WaveState.isHalted] using this
  have hpend : (applyWrites (issuePre s) r.writes).trap.pendingAluCauses = 0 := by
    rw [WavePilot.trap_applyWrites]; rfl
  have hin : (applyWrites (issuePre s) r.writes).trap.inTrapHandler = s.trap.inTrapHandler := by
    rw [WavePilot.trap_applyWrites]; rfl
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
  rw [hub, key, hsz', hp]
  rfl

/-- The state after a successful issue of `n` words whose kernel left `t`: the pending ALU causes
raised by nothing, the PC advanced from the instruction's. -/
def fullPost (s t : WaveState c) (n : Nat) : WaveState c :=
  { RjIsa.Step.raiseAluCauses t 0 with pc := s.pc + BitVec.ofNat 64 (4 * n) }

/-- **A full-state kernel issue.** The kernel `k` of the form runs on `issuePre s` (the error,
the pending ALU causes and the setreg latch cleared) and leaves `t` with the result `r`: no
causes, no events, no error, not halted, the PC and the trap-handler flag kept, and the TTMP SCC
rule off. The issue is `done` in `fullPost s t n`. -/
theorem issue_full {table : Nat → Option Cdna5.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {f : Cdna5.Form}
    {k : (c : WaveConfig) → Cdna5.Inst → WaveState c → Except Gap (WaveState c × Result)}
    {t : WaveState c} {r : Result}
    (hfam : c.family = .cdna5)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .full k)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded d) = [])
    (hsz : d.words.size = n)
    (hpres : (Operand.Cdna5.preserveSccP f.isSalu (RjIsa.Step.Cdna5.instOfDecoded d).dsts).run
      (readLoc s) = false)
    (hr : k c (RjIsa.Step.Cdna5.instOfDecoded d) (issuePre s) = .ok (t, r))
    (hc : r.causes = 0) (hev : r.events = []) (herr : t.execError = none)
    (hh : t.isHalted = false) (hpend : t.trap.pendingAluCauses = 0)
    (hin : t.trap.inTrapHandler = s.trap.inTrapHandler) (hpc : t.pc = s.pc) :
    RjIsa.Step.Cdna5.issueWords c w s table =
      .done (fullPost s t n) { writes := r.writes, step := RjIsa.Step.runnable (fullPost s t n) } r.allow := by
  have hwf : RjIsa.Step.Cdna5.wrongFamily c = none := by
    simp [RjIsa.Step.Cdna5.wrongFamily, hfam]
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
  have hpre : (({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c)).clearExecError.clearSetregVgprMsbHazard =
      issuePre s := rfl
  rw [hpre]
  have hpres' : (Operand.Cdna5.preserveSccP f.isSalu (RjIsa.Step.Cdna5.instOfDecoded d).dsts).run
      (readLoc (issuePre s)) = false := by rw [readLoc_issuePre]; exact hpres
  have hrk : RjIsa.Step.Cdna5.runKernel c f (RjIsa.Step.Cdna5.instOfDecoded d) (issuePre s) =
      .ok (t, r) := by
    simp only [RjIsa.Step.Cdna5.runKernel, hk, hr, hpres']
    rfl
  rw [hrk]
  dsimp only
  have hin' : t.trap.inTrapHandler = ({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c).trap.inTrapHandler := hin
  have key := finish_plain (s0 := ({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c))
    (size := BitVec.ofNat 64 (4 * (RjIsa.Step.Cdna5.instOfDecoded d).words.size)) herr hh hpend hin'
    hc hev
  rw [hub, key, hsz', hpc]
  rfl

/-- The wave after `s_endpgm` with empty counters: the error, the pending ALU causes and the setreg
latch cleared, the end reason recorded, halted. The PC stays at the instruction. -/
def endPost (s : WaveState c) (reason : EndReason) : WaveState c :=
  ({ RjIsa.Step.raiseAluCauses (issuePre s) 0 with endReason := reason } : WaveState c).setRunState
    .halted

/-- **The issue of an end of program** (`s_endpgm`): a body with no writes, no causes and the one
event `end_ reason`, from a wave whose ten wait counters are zero (`WaitCounters.empty`). The
issue is `done` in `endPost s reason`, with `halted` set. -/
theorem issue_end {table : Nat → Option Cdna5.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {f : Cdna5.Form}
    {b : WaveConfig → Cdna5.Inst → Body} {reason : EndReason} {r : Result}
    (hfam : c.family = .cdna5)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body b)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded d) = [])
    (hr : (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r)
    (hw : r.writes = []) (hc : r.causes = 0) (hev : r.events = [.end_ reason])
    (hempty : s.wait.empty = true) :
    ∃ fx, RjIsa.Step.Cdna5.issueWords c w s table = .done (endPost s reason) fx r.allow ∧
      fx.halted = true ∧ fx.cancelled = false ∧ fx.trapEntries = 0 ∧
      fx.events = [.end_ reason] := by
  have hwf : RjIsa.Step.Cdna5.wrongFamily c = none := by
    simp [RjIsa.Step.Cdna5.wrongFamily, hfam]
  have hrun : runBody (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d))) (issuePre s) = .ok (issuePre s, r) := by
    simp only [runBody, readLoc_issuePre, hr, hw]
    rfl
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
  have hwe : (issuePre s).wait.empty = true := hempty
  have hab : RjIsa.Step.afterBody (issuePre s) r = endPost s reason := by
    simp only [RjIsa.Step.afterBody, hc, hev, applyEvents_cons, applyEvents_nil, Event.apply,
      endPost]
    have : (RjIsa.Step.raiseAluCauses (issuePre s) 0).wait.empty = true := hwe
    simp only [this, ↓reduceIte]
  have herr : (endPost s reason).execError = none := rfl
  have hhl : (endPost s reason).isHalted = true := rfl
  unfold RjIsa.Step.Cdna5.finish
  simp only [hab, herr, hhl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hub]
  exact ⟨_, rfl, rfl, rfl, rfl, by simp [hev]⟩

/-! ## The restricted issue machine -/

/-- A `done` issue with plain effects is a `next` step of the restricted machine (`aluStep`). -/
theorem aluStep_of_done {table : Nat → Option Cdna5.Form} {w : Array (BitVec 32)}
    {s t : WaveState c} {d : Decode.Cdna5.DecodedInst} {n : Nat} {fx : Effects}
    {al : List Allow}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hm : Machine.Cdna5.isMemClass d.cls = false) (hcv : cuValueClass d.cls = false)
    (hi : RjIsa.Step.Cdna5.issueWords c w s table = .done t fx al)
    (hc : fx.cancelled = false) (hh : fx.halted = false) (htr : fx.trapEntries = 0)
    (hcr : RjIsa.Step.clockReads fx.events = (0, 0)) (hiss : RjIsa.Step.issuable t = true)
    (hsl : t.sleep.cycles = s.sleep.cycles) (hsc : t.cu.shaderCycles = s.cu.shaderCycles)
    (hrt : t.cu.realtime = s.cu.realtime) (hpt : t.trap.pendingMemoryTrap = .none) :
    aluStep c table w s = .next t := by
  have hpl : plainIssue c table w s t = true := by
    unfold plainIssue
    rw [show Machine.Cdna5.decode w = .ok (d, n) from hd, hi]
    simp [hm, hcv, hcr, hsl, hsc, hrt, hpt]
  unfold aluStep issueStep
  rw [hi]
  simp only [hc, hh, htr, hiss, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hpl]

/-! ## Code that stays loaded -/

/-- **Loaded code stays loaded when the code bytes stay.** The layout is kept and every byte on a
code page (`Layout.isCode`) keeps its value; data bytes may change (a store to a data page). The
code's own bytes are on code pages (`MachineLift.CodeLines`), so their words are kept. -/
theorem loaded_of_code_bytes {b : BitVec 64} {code : Array (BitVec 32)}
    {st u : Isa.cdna5.State c} (h : Loaded b code st)
    (hl : u.cu.mem.vm.layout = st.cu.mem.vm.layout)
    (hm : ∀ x, st.cu.mem.vm.layout.isCode x = true →
      u.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x) :
    Loaded b code u := by
  refine ⟨h.fit, fun k hk => ?_, ?_⟩
  · have hc : ∀ i < 4, st.cu.mem.vm.layout.isCode (b.toNat + 4 * k + i) = true := fun i hi =>
      (h.lines.2 _ (by simp only [MachineLift.lineOf]; omega)
        (by simp only [MachineLift.lineOf]; omega)).2
    have hw := h.words k hk
    show MachineLift.wordAt u.cu.mem.vm.mem _ = _
    change MachineLift.wordAt st.cu.mem.vm.mem _ = _ at hw
    rw [← hw]
    simp only [MachineLift.wordAt, MachineLift.getN_four, hm _ (hc 0 (by decide)),
      hm _ (hc 1 (by decide)), hm _ (hc 2 (by decide)), hm _ (hc 3 (by decide))]
  · show MachineLift.CodeLines u.cu.mem.vm.layout _ _
    rw [hl]; exact h.lines

/-! ## The machine step of an end of program -/

variable {table : Nat → Option Cdna5.Form} {inp : Inputs}

/-- The ALU path of `step()` for an issue that halts the wave: the step's status is `halted`, its
wave is the issue's, and the address space is the fetch's. -/
theorem step_alu_halt {st : Isa.cdna5.State c} {w : Array (BitVec 32)} {ic : ICache}
    {vm : Mem.Vm} {d : Decode.Cdna5.DecodedInst} {k : Nat} {t : WaveState c} {fx : Effects}
    {al : List Allow}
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
    (hc : fx.cancelled = false) (hhalt : fx.halted = true) :
    (Isa.cdna5.step table inp st).1.slot.wave = t ∧ (Isa.cdna5.step table inp st).2 = .halted ∧
      (Isa.cdna5.step table inp st).1.cu.mem.vm = vm := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, Verify.MachineCdna5Step.preIssue_none st.slot hpend, hf, hd', hm, ha, hc,
    hhalt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- **The machine step of `s_endpgm`.** At word `j` of code loaded at `b`, a wave that can issue
(idle, RUNNING, not paused) whose window decodes to a body class (not a memory or CU-value class)
with no writes, no causes and the one event `end_ reason`, and whose wait counters are empty,
halts: the step is `.halt u`, the wave of `u` is `endPost` of the issuing wave, and the bytes,
the layout and the script of the address space are kept. -/
theorem machine_step_end_log (b : BitVec 64) {code : Array (BitVec 32)} {j n : Nat}
    {st : Isa.cdna5.State c} {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} {reason : EndReason} {r : Result}
    (hfam : c.family = .cdna5)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hj : j < code.size) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * j)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract j code.size) =
      .ok (d, n))
    (hm : Machine.Cdna5.isMemClass d.cls = false) (hcv : cuValueClass d.cls = false)
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body bd)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded d) = [])
    (hr : ∀ s : WaveState c, (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f
      (RjIsa.Step.Cdna5.instOfDecoded d) (bd c (RjIsa.Step.Cdna5.instOfDecoded d)))).run
        (readLoc s) = .ok r)
    (hw : r.writes = []) (hc : r.causes = 0) (hev : r.events = [.end_ reason])
    (hempty : st.slot.wave.wait.empty = true) :
    ∃ u, (mmachine c table inp).step b () st = .halt u ∧
      u.slot.wave = endPost (withClocks inp st.cu.cursor st.slot.wave) reason ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script ∧
      Verify.AccessLog.LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  obtain ⟨ic', vm', hfe, hly, hmm⟩ := fetch_loaded hl hj
  have hlog := Verify.AccessLog.fetch_lines_log hl.fit hl.lines hj hfe
  rw [← hpc] at hfe
  have hdc := Decode.Cdna5.decode_consumed (Decode.Cdna5.decode_eq_some.mpr hd)
  have hwords : ∀ i (h : i < code.size),
      MachineLift.wordAt st.cu.mem.vm.mem (b.toNat + 4 * i) = code[i] := hl.words
  have hw' := MachineLift.window_take (b := b.toNat) (k := j) (n := n) rfl hwords
    (by have := hdc.2.1; simp only [Decode.Cdna5.maxWords] at this; omega) (by simp at hdc; omega)
  rw [← hpc] at hw'
  have hd' : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
      (window st.cu.mem.vm st.slot.wave.pc.toNat) = .ok (d, n) :=
    Decode.Cdna5.decodeWindow_congr hd hw'
  obtain ⟨fx, hi, hhalt, hcan, -, -⟩ := issue_end (table := table)
    (s := withClocks inp st.cu.cursor st.slot.wave) hfam hd' hf htrap hend hind hmsb hk hub
    (hr _) hw hc hev hempty
  rw [← issueWords_withCuInputs (inp.cuValues st.cu.steps st.slot.wave.ident) hd' hcv] at hi
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss; exact hiss.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss
    exact hiss.2
  have hh : st.slot.wave.isHalted = false := WavePilot.isHalted_of_issuable hiss
  obtain ⟨h1, h2, h3⟩ := step_alu_halt hh hrel hidle.ret hrun hp hidle.sleep hidle.pend hfe hd' hm
    hi hcan hhalt
  refine ⟨(Isa.cdna5.step table inp st).1, ?_, h1, by rw [h3]; exact hmm, by rw [h3]; exact hly,
    by rw [h3]; exact (Verify.MachineMem.sl_fetch hfe).1, by rw [h3]; exact hlog⟩
  rw [mmachine_step, toLogic_of_snd h2]
  rfl

/-- `machine_step_end_log` without the log. -/
theorem machine_step_end (b : BitVec 64) {code : Array (BitVec 32)} {j n : Nat}
    {st : Isa.cdna5.State c} {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} {reason : EndReason} {r : Result}
    (hfam : c.family = .cdna5)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hj : j < code.size) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * j)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract j code.size) =
      .ok (d, n))
    (hm : Machine.Cdna5.isMemClass d.cls = false) (hcv : cuValueClass d.cls = false)
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body bd)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded d) = [])
    (hr : ∀ s : WaveState c, (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f
      (RjIsa.Step.Cdna5.instOfDecoded d) (bd c (RjIsa.Step.Cdna5.instOfDecoded d)))).run
        (readLoc s) = .ok r)
    (hw : r.writes = []) (hc : r.causes = 0) (hev : r.events = [.end_ reason])
    (hempty : st.slot.wave.wait.empty = true) :
    ∃ u, (mmachine c table inp).step b () st = .halt u ∧
      u.slot.wave = endPost (withClocks inp st.cu.cursor st.slot.wave) reason ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script := by
  obtain ⟨u, h1, h2, h3, h4, h5, -⟩ := machine_step_end_log b hfam hrel hidle hl hiss hj hpc hd hm
    hcv hf htrap hend hind hmsb hk hub hr hw hc hev hempty
  exact ⟨u, h1, h2, h3, h4, h5⟩

/-! ## The restricted machine step of a body class (cdna5 case-study configuration) -/

section Cfg

open RjIsa.Logic.Examples.Cdna5 (Ready)
open RjIsa.Logic.Cdna5.Auto (BodyOk bodyRun writesOf PlainW)

-- Generic over the wave's register counts (`Gfx1250Regs`); the launch supplies its own.
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


/-- **The plain body step outside `PlainAlu`.** `Auto.step_alu` with the pieces of `PlainAlu` as
premises and `Step.Cdna5.staticUb i = []` in place of "not a misaligned class". -/
theorem step_body {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body}
    (hmem : Machine.Cdna5.isMemClass d.cls = false) (hcv : cuValueClass d.cls = false)
    (hf : Table.forms5 d.cls = some f) (htrap : f.softwareTrap = false)
    (hend : f.codeEnd = false) (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false)
    (hk : f.kernel = .body bd)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded d) = [])
    (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hsz : d.words.size = n) (hok : BodyOk d s) :
    (aluMachine cfg).step b code s = .next (issuePost s (writesOf d s) n) := by
  obtain ⟨r, hrun, hc, hev⟩ := hok.run
  have hb : (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (bd cfg (RjIsa.Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r := by
    have h := hrun
    unfold bodyRun at h
    rw [hf] at h
    simp only [hk] at h
    exact h
  have hws : writesOf d s = r.writes := Auto.writesOf_of_run hrun
  have hpw : PlainW r.writes := hws ▸ hok.plain
  rw [hws]
  have hpc := Auto.pc_not_mem hpw
  have hiss : RjIsa.Step.issuable (issuePost s r.writes n) = true := by
    rw [issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hr.iss
  have hi := issue_body (c := cfg) (table := Table.forms5) (r := r) rfl hd hf htrap
    hend hind hmsb hk hub hsz hb hc (Auto.failed_of_plainW hpw) hev hpc hiss
  rw [Wave.machine_step hfetch]
  show aluStep cfg Table.forms5 w s = _
  exact aluStep_of_done hd hmem hcv hi rfl rfl rfl rfl hiss
    (by rw [issuePost_sleep]) (by rw [issuePost_cu]) (by rw [issuePost_cu])
    (by rw [issuePost_trap]; exact hr.pend)

/-! ## Lifting a region run, with the memory -/

variable {inp : Inputs}

/-- **Lifting a region run with the memory.** `Logic.Cdna5.lift_run` for the cdna5 table, with
the facts a later region needs: the exit state is idle, and its bytes, layout and script are the
entry state's (so code loaded anywhere stays loaded, `Loaded.of_vm`). -/
theorem lift_run_mem_log (hrel : ∀ k, inp.releases k = []) {pre : WaveState cfg → Prop}
    {P : Isa.cdna5.State cfg → Prop} {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (fuel : Nat) {s t : WaveState cfg} {st : Isa.cdna5.State cfg},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine cfg Table.forms5))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine cfg Table.forms5)) fuel s =
          .exit t →
      withClocks inp st.cu.cursor st.slot.wave = s → RjIsa.Step.issuable s = true →
      Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size P).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧
        u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
        u.cu.mem.vm.script = st.cu.mem.vm.script ∧
        Verify.AccessLog.LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h hs _ hidle _
    have hex : (mregion b code.size P).exitTest (mmachine cfg Table.forms5 inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine cfg Table.forms5) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine cfg Table.forms5) s
    · simp [Logic.run, he] at h
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs, hidle, rfl, rfl, rfl,
        Verify.AccessLog.LogExt.refl _⟩
  | succ fuel ih =>
    intro s t st h hs hiss hidle hl
    have hex : (mregion b code.size P).exitTest (mmachine cfg Table.forms5 inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine cfg Table.forms5) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine cfg Table.forms5) s
    · rw [run_of_not_ex he, runPlus_succ] at h
      obtain ⟨s', hst, hr⟩ := Logic.Step.then_exit h
      have hiss' : RjIsa.Step.issuable s' = true := by
        change (match Wave.fetch b code s.pc with
          | some w => aluStep cfg Table.forms5 w s
          | none => .gap s) = _ at hst
        split at hst
        · obtain ⟨_, _, _, _, _, _, h⟩ := issueStep_next (aluStep_next hst).1
          exact h
        · cases hst
      obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8⟩ := MemLift.machine_step_alu hrel hst hs hiss hidle hl
      obtain ⟨v, hv, hvt, hvi, hvm, hvl, hvs, hvg⟩ := ih hr h2 hiss' h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt, hvi, hvm.trans h6, hvl.trans h5,
        hvs.trans h7, h8.trans hvg⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs, hidle, rfl, rfl, rfl,
        Verify.AccessLog.LogExt.refl _⟩

/-- `lift_run_mem_log` without the log. -/
theorem lift_run_mem (hrel : ∀ k, inp.releases k = []) {pre : WaveState cfg → Prop}
    {P : Isa.cdna5.State cfg → Prop} {b : BitVec 64} {code : Array (BitVec 32)}
    (fuel : Nat) {s t : WaveState cfg} {st : Isa.cdna5.State cfg}
    (h : run ((Wave.Region.ofRange b code pre).sys (aluMachine cfg Table.forms5))
      ((Wave.Region.ofRange b code pre).exitTest (aluMachine cfg Table.forms5)) fuel s = .exit t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, Reach ((mregion b code.size P).sys (mmachine cfg Table.forms5 inp))
        ((mregion b code.size P).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script := by
  obtain ⟨u, h1, h2, h3, h4, h5, h6, -⟩ := lift_run_mem_log (P := P) hrel fuel h hs hiss hidle hl
  exact ⟨u, h1, h2, h3, h4, h5, h6⟩

end Cfg

end RjIsa.Logic.Cdna5.Lift
