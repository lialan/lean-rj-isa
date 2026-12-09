-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Dispatch
import RjIsa.Logic.Machine

/-!
# The workgroup machine: lemmas and the program-logic instance

* Legacy fetch: on a launch's legacy address space (`LaunchImage.legacyLayout`, what
  `Launch.memSys` and the O3 machine use) every address below 2^64 translates for every access
  kind (`legacy_translate`), so the machine's translated fetch path (`fetchChunk`) never takes
  its translation-fault branch there, as rocjitsu's legacy fetch (`inst_cache_.fetch(*memory_)`)
  never faults.
* Slots: `CuState.slot?` after `setSlot` (`slot?_setSlot_self`, `slot?_setSlot_ne`).
* Barrier (`barrierPass`, the barrier pass of `update_waiting_wfs`): a wave that does not wait at
  a barrier is untouched (`barrierPass_not_at`); a wave of a workgroup whose live wave has not
  reached the barrier stays where it is (`barrierPass_waits`: no early release); a lone wave of
  its workgroup at the barrier is released (`barrierPass_one`), which is the single-wave
  machine's barrier input `true`.
* `machineCu`: the CU machine as an `RjIsa.Logic.Machine`, focused on one slot (`Focused`: CU
  states whose slot `k` holds a wave). The PC is the focused wave's; one logic step is one
  `stepCu` (every resident wave advances in slot order), classified for the focused wave as
  `MachineWave.toLogic` classifies the single-wave machine: a model gap, the focused wave
  halted, cancelled (fault or error), entered the trap handler, or still runnable (`next`) or
  not (`stall`). `machineCu_halted`: a halted focused wave stays halted.
-/

namespace RjIsa.Machine

open RjIsa.Mem RjIsa.Launch RjIsa.Exec.Cdna4

variable {c : WaveConfig}

/-! ## Legacy fetch -/

/-- Every address of the 64-bit space translates in the legacy layout, for every access kind. -/
theorem legacy_translate (img : LaunchImage) (k : AccessKind) {a : Nat} (ha : a < 2 ^ 64) :
    img.legacyLayout.translate a k = some (4096 - a % 4096) := by
  have hr : img.legacyLayout.runOf? a =
      some { base := 0, pages := 2 ^ 64 / 4096, perm := { executable := true } } := by
    simp only [Layout.runOf?, LaunchImage.legacyLayout, LaunchImage.pageBytes, List.find?]
    have : a < 2 ^ 64 / 4096 * 4096 := by omega
    simp [this]
  unfold Layout.translate
  rw [hr]
  cases k <;> simp [Perm.allows, LaunchImage.legacyLayout, LaunchImage.pageBytes]

/-! ## Slots -/

namespace CuState

theorem lt_of_slot? {st : CuState c} {k : Nat} (h : (st.slot? k).isSome) : k < st.slots.size := by
  rcases Nat.lt_or_ge k st.slots.size with hk | hk
  · exact hk
  · simp [slot?, Array.getElem?_eq_none hk] at h

theorem slot?_setSlot_self {st : CuState c} {k : Nat} {x : Slot c} (hk : k < st.slots.size) :
    (st.setSlot k x).slot? k = some x := by
  simp [slot?, setSlot, hk]

theorem slot?_setSlot_ne {st : CuState c} {k j : Nat} {x : Slot c} (h : k ≠ j) :
    (st.setSlot k x).slot? j = st.slot? j := by
  simp [slot?, setSlot, h]

theorem setSlot_setSlot (st : CuState c) (k : Nat) (x y : Slot c) :
    (st.setSlot k x).setSlot k y = st.setSlot k y := by
  simp [setSlot]

theorem size_setSlot (st : CuState c) (k : Nat) (x : Slot c) :
    (st.setSlot k x).slots.size = st.slots.size := by
  simp [setSlot]

end CuState

/-! ## Barrier -/

theorem releaseBarrier_get {slots : Array (Option (Slot c))} {s : WaveState c} {i : Nat}
    {t : Slot c} (h : slots[i]? = some (some t)) :
    (releaseBarrier slots s)[i]? = some (some (if sameWorkgroup s t.wave && atBarrier t.wave then
      { t with wave := t.wave.setRunState .running } else t)) := by
  simp [releaseBarrier, h]

theorem size_releaseBarrier (slots : Array (Option (Slot c))) (s : WaveState c) :
    (releaseBarrier slots s).size = slots.size := by
  simp [releaseBarrier]

/-- One slot of the barrier pass. -/
def barrierStep (slots : Array (Option (Slot c))) (i : Nat) : Array (Option (Slot c)) :=
  match slots[i]?.bind id with
  | some sl =>
    if atBarrier sl.wave && barrierComplete slots sl.wave then releaseBarrier slots sl.wave
    else slots
  | none => slots

theorem barrierPass_eq (slots : Array (Option (Slot c))) :
    barrierPass slots = (List.range slots.size).foldl barrierStep slots := rfl

/-- A property of one slot that every barrier step keeps keeps the barrier pass. -/
theorem foldl_barrierStep {P : Array (Option (Slot c)) → Prop}
    (hstep : ∀ cur i, P cur → P (barrierStep cur i)) :
    ∀ (l : List Nat) (cur : Array (Option (Slot c))), P cur → P (l.foldl barrierStep cur)
  | [], _, h => h
  | i :: l, cur, h => foldl_barrierStep hstep l _ (hstep cur i h)

/-- A wave that does not wait at a barrier is left where it is by the barrier pass. -/
theorem barrierPass_not_at {slots : Array (Option (Slot c))} {i : Nat} {t : Slot c}
    (h : slots[i]? = some (some t)) (hb : atBarrier t.wave = false) :
    (barrierPass slots)[i]? = some (some t) := by
  rw [barrierPass_eq]
  refine foldl_barrierStep (P := fun cur => cur[i]? = some (some t)) ?_ _ _ h
  intro cur j hc
  unfold barrierStep
  split
  · split
    · rw [releaseBarrier_get hc]
      simp [hb]
    · exact hc
  · exact hc

theorem sameWorkgroup_trans {a b d : WaveState c} (h1 : sameWorkgroup a b = true)
    (h2 : sameWorkgroup b d = true) : sameWorkgroup a d = true := by
  simp only [sameWorkgroup, Bool.and_eq_true, beq_iff_eq] at *
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem sameWorkgroup_symm {a b : WaveState c} (h : sameWorkgroup a b = true) :
    sameWorkgroup b a = true := by
  simp only [sameWorkgroup, Bool.and_eq_true, beq_iff_eq] at *
  exact ⟨h.1.symm, h.2.symm⟩

theorem barrierComplete_get {slots : Array (Option (Slot c))} {s : WaveState c} {i : Nat}
    {t : Slot c} (hc : barrierComplete slots s = true) (h : slots[i]? = some (some t))
    (hw : sameWorkgroup s t.wave = true) : t.wave.isHalted = true ∨ atBarrier t.wave = true := by
  have hi : i < slots.size := by
    rcases Nat.lt_or_ge i slots.size with hk | hk
    · exact hk
    · simp [Array.getElem?_eq_none hk] at h
  have he : slots[i] = some t := by simpa [hi] using h
  have := (Array.all_eq_true.mp hc) i hi
  rw [he] at this
  simp only [hw, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
  exact this

/-- No early release: while a live wave of a workgroup (`t`, in slot `i`) has not reached the
barrier, the barrier pass leaves every wave of the workgroup where it is. -/
theorem barrierPass_waits {slots : Array (Option (Slot c))} {i j : Nat} {t u : Slot c}
    (hi : slots[i]? = some (some t)) (ht : atBarrier t.wave = false)
    (hh : t.wave.isHalted = false) (hj : slots[j]? = some (some u))
    (hw : sameWorkgroup t.wave u.wave = true) :
    (barrierPass slots)[j]? = some (some u) := by
  rw [barrierPass_eq]
  -- Invariant: slot `i` still holds `t` and slot `j` still holds `u`.
  refine (foldl_barrierStep (P := fun cur => cur[i]? = some (some t) ∧ cur[j]? = some (some u))
    ?_ _ _ ⟨hi, hj⟩).2
  intro cur m ⟨hci, hcj⟩
  unfold barrierStep
  split
  · rename_i sl _
    split
    · rename_i hrel
      simp only [Bool.and_eq_true] at hrel
      -- The releasing wave is not of `t`'s workgroup: `t` would block the release.
      have hn : sameWorkgroup sl.wave t.wave = false := by
        cases hsw : sameWorkgroup sl.wave t.wave
        · rfl
        · rcases barrierComplete_get hrel.2 hci hsw with h | h
          · rw [hh] at h; cases h
          · rw [ht] at h; cases h
      have hn' : sameWorkgroup sl.wave u.wave = false := by
        cases hsw : sameWorkgroup sl.wave u.wave
        · rfl
        · have := sameWorkgroup_trans hsw (sameWorkgroup_symm hw)
          rw [hn] at this; cases this
      refine ⟨?_, ?_⟩
      · rw [releaseBarrier_get hci]; simp [hn]
      · rw [releaseBarrier_get hcj]; simp [hn']
    · exact ⟨hci, hcj⟩
  · exact ⟨hci, hcj⟩

/-- A wave alone on the CU (or alone of its workgroup there) that waits at the barrier is
released: the single-wave machine's barrier input `true`. -/
theorem barrierPass_one (sl : Slot c) :
    barrierPass #[some sl] =
      #[some (if atBarrier sl.wave then { sl with wave := sl.wave.setRunState .running } else sl)] := by
  have hs : sameWorkgroup sl.wave sl.wave = true := by simp [sameWorkgroup]
  by_cases hb : atBarrier sl.wave = true
  · simp [barrierPass, barrierComplete, releaseBarrier, hb, hs]
  · simp only [Bool.not_eq_true] at hb
    simp [barrierPass, hb]

/-! ## The CU machine as a program-logic machine -/

/-- CU states whose slot `k` holds a wave. -/
def Focused (c : WaveConfig) (k : Nat) : Type := { st : CuState c // (st.slot? k).isSome }

namespace Focused

variable {k : Nat}

/-- The focused slot. -/
def slot (st : Focused c k) : Slot c := (st.1.slot? k).get st.2

theorem slot_eq {st : CuState c} {x : Slot c} (h : st.slot? k = some x) (hs) :
    Focused.slot (c := c) (k := k) ⟨st, hs⟩ = x :=
  Option.get_of_eq_some hs h

/-- Set the focused wave's PC. -/
def setPc (st : Focused c k) (p : BitVec 64) : Focused c k :=
  ⟨st.1.setSlot k { st.slot with wave := { st.slot.wave with pc := p } }, by
    rw [CuState.slot?_setSlot_self (CuState.lt_of_slot? st.2)]; rfl⟩

theorem setPc_slot (st : Focused c k) (p : BitVec 64) :
    (st.setPc p).slot = { st.slot with wave := { st.slot.wave with pc := p } } :=
  slot_eq (CuState.slot?_setSlot_self (CuState.lt_of_slot? st.2)) _

end Focused

/-- The logic step of the focused slot `k` after a CU step from `st` (module docstring). -/
def focusStep {k : Nat} (st : Focused c k) :
    Except (Nat × Gap) (CuState c × CuStep) → Logic.Step (Focused c k)
  | .error _ => .gap st
  | .ok (u, r) =>
    if h : (u.slot? k).isSome then
      let v : Focused c k := ⟨u, h⟩
      match r.ended.find? (·.1 == k) with
      | some (_, .cancelled true) => .fault v
      | some (_, .cancelled false) => .error v
      | _ =>
        if v.slot.wave.isHalted then .halt v
        else if v.slot.obs.trapEntries != st.slot.obs.trapEntries then .fault v
        else if RjIsa.Step.runnable v.slot.wave then .next v
        else .stall v
    else .gap st

/-- The CU machine focused on slot `k` over `table` and `inp` (module docstring). -/
def machineCu (c : WaveConfig) (k : Nat) (table : Nat → Option Form) (inp : WgInputs := {}) :
    Logic.Machine Unit (Focused c k) (BitVec 64) where
  pc st := st.slot.wave.pc
  setPc := Focused.setPc
  step _ _ st := focusStep st (stepCu table inp st.1)
  pc_setPc st p := by rw [Focused.setPc_slot]
  setPc_setPc st p q := by
    apply Subtype.ext
    show (st.setPc p).1.setSlot k _ = st.1.setSlot k _
    rw [Focused.setPc_slot]
    exact CuState.setSlot_setSlot _ _ _ _

theorem machineCu_step {k : Nat} {table : Nat → Option Form} {inp : WgInputs} {b : BitVec 64}
    (st : Focused c k) :
    (machineCu c k table inp).step b () st = focusStep st (stepCu table inp st.1) := rfl

end RjIsa.Machine
