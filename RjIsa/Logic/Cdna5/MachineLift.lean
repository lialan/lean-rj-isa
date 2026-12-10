-- SPDX-License-Identifier: MIT
import RjIsa.Logic.MachineLift
import RjIsa.Logic.Cdna5.MachineWave
import RjIsa.Verify.DecodeCdna5

/-!
# Lifting straight-line ALU regions to the gfx1250 wave machine (V4 for gfx1250)

`RjIsa.Logic.MachineLift` for the gfx1250 machine (`Logic.Cdna5.mmachine`, the single-wave
machine of `Machine.Isa.cdna5`): an equivalence of two regions over the restricted cdna5 issue
machine (`Logic.Cdna5.aluMachine`) is one over the wave machine with the code as bytes in the
memory image, fetched through the instruction cache and the address space (`Equiv.lift`).

The fetch is the gfx950 machine's (`Machine.fetch` reads only the CU's instruction cache and
address space), so the code-in-memory conditions are `MachineLift.Loaded` on `cuView st` (the
gfx950 machine state with the same wave and CU). `Idle` adds to the gfx950 conditions that no
memory trap is pending (`Machine.Cdna5.preIssue` delivers a pending memory trap before the next
fetch). A plain ALU issue (`Logic.Cdna5.plainIssue`) leaves none pending, so a lifted region run
stays idle.

* `machine_step_alu`: one issue-level step `aluStep … = .next t` at a fetched window is one
  machine step (the window's first instruction is the issue-level window's: the gfx1250 decoder
  reads only the words it consumes, `Decode.Cdna5.decodeWindow_congr`);
* `machine_step_region`, `lift_run`: a loaded region's issue-level run is a machine run;
* `Equiv.lift`: the equivalence, under `MPre` (the issue-level precondition, `Idle`, both codes
  loaded), for inputs that complete no wait counter;
* `mpre_sat`: `MPre` is satisfiable (`imageState`: both codes in one flat executable code page).
-/

namespace RjIsa.Logic.Cdna5

open RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem

variable {c : WaveConfig}

/-- The gfx950 machine state with the wave and the CU of `st` (the fetch and the code lines read
only the CU). -/
def cuView (st : Isa.cdna5.State c) : Machine.State c :=
  { slot := { wave := st.slot.wave, retained := none, cancelled := st.slot.cancelled,
              obs := st.slot.obs },
    cu := st.cu }

/-- `code` is in the memory image at `b`, on code lines, with a 16-byte margin below `2^64`. -/
abbrev Loaded (b : BitVec 64) (code : Array (BitVec 32)) (st : Isa.cdna5.State c) : Prop :=
  MachineLift.Loaded b code (cuView st)

/-- Nothing but the issue is pending: no retained memory request, no sleep, no memory trap. -/
structure Idle (st : Isa.cdna5.State c) : Prop where
  ret : st.slot.retained = none
  sleep : st.slot.wave.sleep.cycles = 0
  pend : st.slot.wave.trap.pendingMemoryTrap = .none

/-- The machine fetch at a word of loaded code. -/
theorem fetch_loaded {b : BitVec 64} {code : Array (BitVec 32)} {st : Isa.cdna5.State c}
    (hl : Loaded b code st) {k : Nat} (hk : k < code.size) :
    ∃ ic' vm', fetch st.cu.icache st.cu.mem.vm (b.toNat + 4 * k) =
        .ok (window st.cu.mem.vm (b.toNat + 4 * k), ic', vm') ∧
      vm'.layout = st.cu.mem.vm.layout ∧ vm'.mem = st.cu.mem.vm.mem :=
  MachineLift.fetch_loaded hl hk

/-- Loaded code stays loaded when the layout and the bytes stay. -/
theorem Loaded.of_vm {b : BitVec 64} {code : Array (BitVec 32)} {st u : Isa.cdna5.State c}
    (h : Loaded b code st) (hl : u.cu.mem.vm.layout = st.cu.mem.vm.layout)
    (hm : u.cu.mem.vm.mem = st.cu.mem.vm.mem) : Loaded b code u :=
  MachineLift.Loaded.of_vm (st := cuView st) (u := cuView u) h hl hm

/-! ## One machine step -/

variable {table : Nat → Option Cdna5.Form} {inp : Inputs}

/-- A plain ALU issue at the fetched window is one machine step. -/
theorem machine_step_alu (b : BitVec 64) {st : Isa.cdna5.State c} {s t : WaveState c}
    {w w' : Array (BitVec 32)} {ic : ICache} {vm : Vm} {d : Decode.Cdna5.DecodedInst} {n : Nat}
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w', ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hw : w'.toList.take n = w.toList.take n)
    (ha : aluStep c table w s = .next t) :
    ∃ u, (mmachine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧ u.cu.mem.vm = vm := by
  obtain ⟨hn, hpl⟩ := aluStep_next ha
  obtain ⟨⟨d', n', hd', hm, hcv⟩, hcr, hsl, hsc, hrt, hpt⟩ := plainIssue_iff hpl
  have hd0 : Machine.Cdna5.decode w = .ok (d, n) := hd
  rw [hd0] at hd'
  cases hd'
  have hd'' : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w' = .ok (d, n) :=
    Decode.Cdna5.decodeWindow_congr hd hw
  have hiw : ∀ (s' : WaveState c),
      RjIsa.Step.Cdna5.issueWords c w' s' table = RjIsa.Step.Cdna5.issueWords c w s' table := by
    intro s'
    rw [Verify.MachineCdna5Step.issueWords_eq hd'', Verify.MachineCdna5Step.issueWords_eq hd]
  have hn' : issueStep c table w' (withClocks inp st.cu.cursor st.slot.wave) = .next t := by
    rw [hs]
    unfold issueStep at hn ⊢
    rw [hiw]
    exact hn
  have hiss0 : RjIsa.Step.issuable st.slot.wave = true := by
    rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hs]; exact hiss
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss0; exact hiss0.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss0
    exact hiss0.2
  have hh : st.slot.wave.isHalted = false := WavePilot.isHalted_of_issuable hiss0
  have hcr' : ∀ u fx al, RjIsa.Step.Cdna5.issueWords c w'
      (withClocks inp st.cu.cursor st.slot.wave) table = .done u fx al →
        RjIsa.Step.clockReads fx.events = (0, 0) := by
    intro u fx al h
    rw [hiw, hs] at h
    exact hcr u fx al h
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := machine_step_issue (b := b) hh hrel hidle.ret hrun hp
    hidle.sleep hidle.pend hf hd'' hm hcv hcr' hn'
  refine ⟨u, h1, ?_, ⟨h3, ?_, ?_⟩, h5⟩
  · rw [h2, h4]
    refine MachineLift.withClocks_self ?_ ?_
    · rw [hsc, ← hs]; rfl
    · rw [hrt, ← hs]; rfl
  · rw [h2, hsl, ← hs]; exact hidle.sleep
  · rw [h2]; exact hpt

/-! ## Region runs -/

/-- The machine region of `n` code words at `b`: entered at `b`, left at `b + 4n`; the code is
the memory image. -/
def mregion (b : BitVec 64) (n : Nat) (pre : Isa.cdna5.State c → Prop) :
    Region Unit (Isa.cdna5.State c) (BitVec 64) :=
  { code := (), base := b, entry := b, exits := [b + BitVec.ofNat 64 (4 * n)], pre }

/-- One issue-level step of a loaded region is one machine step. -/
theorem machine_step_region (hrel : ∀ k, inp.releases k = [])
    {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c} {st : Isa.cdna5.State c}
    (hst : (aluMachine c table).step b code s = .next t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (mmachine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧ Loaded b code u ∧
      RjIsa.Step.issuable t = true ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem := by
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at hst
  split at hst
  · rename_i w hw
    have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hl.fit
    obtain ⟨k, hk, hpc, rfl⟩ := MachineLift.fetch_pc hfit hw
    obtain ⟨hn, hpl⟩ := aluStep_next hst
    obtain ⟨⟨d, n, hd, -⟩, -⟩ := plainIssue_iff hpl
    obtain ⟨-, -, -, -, -, -, hiss'⟩ := issueStep_next hn
    have hd5 : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
        (code.extract k code.size) = .ok (d, n) := hd
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hs]; exact hpc
    obtain ⟨ic', vm', hf, hly, hmm⟩ := fetch_loaded hl hk
    rw [← hpc'] at hf
    have hdc := Decode.Cdna5.decode_consumed (Decode.Cdna5.decode_eq_some.mpr hd5)
    have hsz : (code.extract k code.size).size = code.size - k := by simp
    have hwords : ∀ j (h : j < code.size),
        MachineLift.wordAt st.cu.mem.vm.mem (b.toNat + 4 * j) = code[j] := hl.words
    have hw' := MachineLift.window_take (b := b.toNat) (k := k) (n := n) rfl hwords
      (by have := hdc.2.1; simp only [Decode.Cdna5.maxWords] at this; omega) (by omega)
    rw [← hpc'] at hw'
    obtain ⟨u, h1, h2, h3, h4⟩ := machine_step_alu b hs hiss (hrel _) hidle hf hd5 hw' hst
    exact ⟨u, h1, h2, h3, hl.of_vm (by rw [h4]; exact hly) (by rw [h4]; exact hmm), hiss',
      by rw [h4]; exact hly, by rw [h4]; exact hmm⟩
  · cases hst

/-- **Lifting a region run.** An issue-level run of a loaded region of plain ALU issues to its
exit is a machine run of the region to an exit whose wave, with the inputs' clocks, is the
issue-level exit state. -/
theorem lift_run (hrel : ∀ k, inp.releases k = []) {pre : WaveState c → Prop}
    {P : Isa.cdna5.State c → Prop} {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (fuel : Nat) {s t : WaveState c} {st : Isa.cdna5.State c},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine c table))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine c table)) fuel s = .exit t →
      withClocks inp st.cu.cursor st.slot.wave = s → RjIsa.Step.issuable s = true →
      Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (mmachine c table inp))
          ((mregion b code.size P).exitTest (mmachine c table inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h hs _ _ _
    have hex : (mregion b code.size P).exitTest (mmachine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · simp [run, he] at h
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩
  | succ fuel ih =>
    intro s t st h hs hiss hidle hl
    have hex : (mregion b code.size P).exitTest (mmachine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · rw [run_of_not_ex he, runPlus_succ] at h
      obtain ⟨s', hst, hr⟩ := Logic.Step.then_exit h
      obtain ⟨u, h1, h2, h3, h4, h5, -, -⟩ := machine_step_region hrel hst hs hiss hidle hl
      obtain ⟨v, hv, hvt⟩ := ih hr h2 h5 h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩

/-! ## Equivalence -/

/-- The machine precondition of two lifted regions: the issue-level precondition of the wave,
nothing pending, and both codes loaded. -/
def MPre (pre : WaveState c → Prop) (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64)
    (c₂ : Array (BitVec 32)) (st : Isa.cdna5.State c) : Prop :=
  pre st.slot.wave ∧ Idle st ∧ Loaded b₁ c₁ st ∧ Loaded b₂ c₂ st

/-- The machine observation: the issue-level observation of the wave. -/
def mobs {Ω : Type} (obs : WaveState c → Ω → Prop) (st : Isa.cdna5.State c) (ω : Ω) : Prop :=
  obs st.slot.wave ω

/-- Entering a machine region only sets the wave's PC. -/
theorem init_withClocks (b : BitVec 64) (n : Nat) (P : Isa.cdna5.State c → Prop)
    (st : Isa.cdna5.State c) :
    withClocks inp ((mregion b n P).init (mmachine c table inp) st).cu.cursor
        ((mregion b n P).init (mmachine c table inp) st).slot.wave =
      { withClocks inp st.cu.cursor st.slot.wave with pc := b } := rfl

/-- **Lifting an equivalence.** An equivalence of two regions of plain ALU issues over the
restricted cdna5 issue machine, at bases `b₁` and `b₂`, is an equivalence of the two regions
over the gfx1250 wave machine with both codes in memory, under `MPre`, for inputs that complete
no wait counter. The issue-level precondition and observation must not depend on the CU clock
view the inputs set (`withClocks`). -/
theorem Equiv.lift {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    (hrel : ∀ k, inp.releases k = [])
    (hpre : ∀ k w, pre w → pre (withClocks inp k w))
    (hiss : ∀ w, pre w → RjIsa.Step.issuable w = true)
    (hobs : ∀ k w ω, obs (withClocks inp k w) ω ↔ obs w ω)
    (hsat : ∃ st, MPre pre b₁ c₁ b₂ c₂ st)
    (h : Logic.Equiv (aluMachine c table) pre obs (Wave.Region.ofRange b₁ c₁ pre)
      (Wave.Region.ofRange b₂ c₂ pre)) :
    Logic.Equiv (mmachine c table inp) (MPre pre b₁ c₁ b₂ c₂) (mobs obs)
      (mregion b₁ c₁.size (MPre pre b₁ c₁ b₂ c₂)) (mregion b₂ c₂.size (MPre pre b₁ c₁ b₂ c₂)) := by
  refine ⟨hsat, fun st hst => ?_⟩
  obtain ⟨hp, hidle, hl₁, hl₂⟩ := hst
  have hw := hpre st.cu.cursor _ hp
  obtain ⟨t₁, t₂, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ho⟩ := h.2 _ hw
  obtain ⟨u₁, r₁, e₁⟩ := lift_run hrel (P := MPre pre b₁ c₁ b₂ c₂) n₁ h₁
    (init_withClocks b₁ c₁.size _ st) (by have h := hiss _ hw; exact h)
    ⟨hidle.1, hidle.2, hidle.3⟩ (hl₁.of_vm rfl rfl)
  obtain ⟨u₂, r₂, e₂⟩ := lift_run hrel (P := MPre pre b₁ c₁ b₂ c₂) n₂ h₂
    (init_withClocks b₂ c₂.size _ st) (by have h := hiss _ hw; exact h)
    ⟨hidle.1, hidle.2, hidle.3⟩ (hl₂.of_vm rfl rfl)
  refine ⟨u₁, u₂, r₁, r₂, fun ω => ?_⟩
  simp only [mobs]
  rw [← hobs u₁.cu.cursor u₁.slot.wave ω, e₁, ← hobs u₂.cu.cursor u₂.slot.wave ω, e₂]
  exact ho ω

/-! ## Satisfiability: a memory image with both codes -/

/-- The gfx1250 machine state with the wave `w`, idle, and the two codes in a flat executable
memory (`MachineLift.image`). -/
def imageState (w : WaveState c) (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64)
    (c₂ : Array (BitVec 32)) : Isa.cdna5.State c :=
  { slot := { wave := w },
    cu := { mem := { vm := { layout := MachineLift.flatLayout,
                             mem := { init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } },
                     lds := #[] } } }

/-- `MPre` is satisfiable when the issue-level precondition holds of a wave that is not sleeping
and has no pending memory trap, and the two codes fit in the address space without
overlapping. -/
theorem mpre_sat {pre : WaveState c → Prop} {w : WaveState c} (hw : pre w)
    (hsl : w.sleep.cycles = 0) (hpt : w.trap.pendingMemoryTrap = .none) {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)}
    (hf₁ : b₁.toNat + 4 * c₁.size + 16 ≤ 2 ^ 64) (hf₂ : b₂.toNat + 4 * c₂.size + 16 ≤ 2 ^ 64)
    (hd : b₁.toNat + 4 * c₁.size ≤ b₂.toNat ∨ b₂.toNat + 4 * c₂.size ≤ b₁.toNat) :
    ∃ st, MPre pre b₁ c₁ b₂ c₂ st := by
  refine ⟨imageState w b₁ c₁ b₂ c₂, hw, ⟨rfl, hsl, hpt⟩,
    ⟨hf₁, fun k hk => ?_, MachineLift.flatLayout_lines hf₁⟩,
    ⟨hf₂, fun k hk => ?_, MachineLift.flatLayout_lines hf₂⟩⟩
  · refine MachineLift.wordAt_of_bytes fun i hi => ?_
    show ({ init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } : Backing).get _ = _
    have hc : b₁.toNat ≤ b₁.toNat + 4 * k + i ∧ b₁.toNat + 4 * k + i < b₁.toNat + 4 * c₁.size := by
      omega
    rw [MachineLift.image_get, MachineLift.image, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have : b₁.toNat + 4 * k + i - b₁.toNat = 4 * k + i := by omega
    rw [this, MachineLift.codeByte_at c₁ hk hi]
  · refine MachineLift.wordAt_of_bytes fun i hi => ?_
    show ({ init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } : Backing).get _ = _
    have hn : ¬ (b₁.toNat ≤ b₂.toNat + 4 * k + i ∧
        b₂.toNat + 4 * k + i < b₁.toNat + 4 * c₁.size) := by omega
    have hc : b₂.toNat ≤ b₂.toNat + 4 * k + i ∧ b₂.toNat + 4 * k + i < b₂.toNat + 4 * c₂.size := by
      omega
    rw [MachineLift.image_get, MachineLift.image, ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have : b₂.toNat + 4 * k + i - b₂.toNat = 4 * k + i := by omega
    rw [this, MachineLift.codeByte_at c₂ hk hi]

end RjIsa.Logic.Cdna5
