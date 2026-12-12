-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Mem
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
import RjIsa.Logic.Cdna5.Auto.Tactic
import RjIsa.Logic.Cdna5.Auto.Cmpx

/-!
# Exported gfx1250 memory goals from generated machine-level programs

`memGoal_of`: a memory goal (`MemGoal`) holds when its precondition is satisfiable, MODE selects
VGPR-MSB bank 0, the two machine-level programs cover the codes (`MOk`), zero counters satisfy
the wait targets they install (`targetsOk_zero`), they write inside their footprints (`MFpOk`),
the accesses of each run from every `Ready` entry are among the goal's `acc` and meet the stores'
conditions (`MCond`), and the two runs' exit states agree on the compared live-out cells (`rs`,
`xs`; the contract's other live-outs lie outside both footprints) and on every byte, given that
the listed accesses do not wrap (`InBounds`, from `MemPre`). The
generated proofs (`tools/isadiff/auto5.py`, docs/auto.md) discharge each hypothesis by
evaluation or `lane_simp`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Export.Cdna5.Auto

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.Auto (lanesOf lanesOf_cover readCell_init)
open RjIsa.Logic.Cdna5.MemLift (DataAccess AccessOk Bytes MProg MOk TargetsOk MFpOk MInv mrun macc
  mrun_reach mrun_frame MCond readCell_withClocks)
open RjIsa.Logic.Export (Contract Footprint)
open RjIsa.Logic.Export.Cdna5 (MemPre MemObs MemGoal Pre ready_of_pre agree obs_iff)

/-- The bytes of two runs that each end at a branch to the end when their EXEC is zero: equal
when both branches are taken (`hTT`), both fall through (`hNN`), and never one without the
other (`hTN`, `hNT`). -/
theorem ite_snd_eq {α β : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] {a b c d : α × β}
    (hTT : c₁ → c₂ → a.2 = c.2) (hTN : c₁ → ¬ c₂ → False) (hNT : ¬ c₁ → c₂ → False)
    (hNN : ¬ c₁ → ¬ c₂ → b.2 = d.2) :
    (if c₁ then a else b).2 = (if c₂ then c else d).2 := by
  by_cases h₁ : c₁ <;> by_cases h₂ : c₂ <;> simp only [h₁, h₂, ↓reduceIte]
  · exact hTT h₁ h₂
  · exact (hTN h₁ h₂).elim
  · exact (hNT h₁ h₂).elim
  · exact hNN h₁ h₂

/-- Zero counters satisfy every wait target a program installs. -/
theorem targetsOk_zero : ∀ P : MProg, TargetsOk {} P
  | [] => trivial
  | i :: P => ⟨by cases i.target <;> simp only [Option.all_none, Option.all_some, Auto.satisfied_zero], targetsOk_zero P⟩

/-- Every access of `acc s M` ends below `2 ^ 64` (the first half of `AccessOk`, which `MemPre`
assumes of each listed access): the address terms of the listed accesses do not wrap. -/
def InBounds (acc : WaveState cfg → Bytes → List DataAccess) (s : WaveState cfg) (M : Bytes) :
    Prop :=
  ∀ kd a z, (⟨kd, a, z⟩ : DataAccess) ∈ acc s M → a.toNat + z ≤ 2 ^ 64

/-- **Exported gfx1250 memory goal from two generated machine-level programs.** The programs
cover the codes (`MOk`), install wait targets that zero counters satisfy, write inside their
footprints, their accesses from every `Ready` entry are listed by the goal, and their exit
states agree on the compared live-out cells and on the bytes (given that the listed accesses do
not wrap, `InBounds`). -/
theorem memGoal_of {k : Contract} {acc : WaveState cfg → Bytes → List DataAccess}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : MProg}
    {rs : List Nat} {xs : List Cell} {W₁ W₂ : Footprint}
    (hsat : ∃ st, MemPre k acc b₁ c₁ b₂ c₂ st)
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hs₁ : c₁.size < 2 ^ 32) (hs₂ : c₂.size < 2 ^ 32)
    (hp₁ : MOk b₁ c₁ 0 P₁) (hp₂ : MOk b₂ c₂ 0 P₂)
    (ht₁ : TargetsOk {} P₁) (ht₂ : TargetsOk {} P₂)
    (hclk : ∀ (inp : Machine.Inputs) c w M, acc (Machine.withClocks inp c w) M = acc w M)
    (hacc₁ : ∀ s M, Ready s → ∀ a ∈ macc P₁ ((region b₁ c₁).init (aluMachine cfg) s, M), a ∈ acc s M)
    (hacc₂ : ∀ s M, Ready s → ∀ a ∈ macc P₂ ((region b₂ c₂).init (aluMachine cfg) s, M), a ∈ acc s M)
    (hc₁ : ∀ s M, Ready s → MCond P₁ ((region b₁ c₁).init (aluMachine cfg) s, M))
    (hc₂ : ∀ s M, Ready s → MCond P₂ ((region b₂ c₂).init (aluMachine cfg) s, M))
    (hf₁ : MFpOk W₁ P₁) (hf₂ : MFpOk W₂ P₂)
    (hpc₁ : W₁ .pcLo = true ∧ W₁ .pcHi = true) (hpc₂ : W₂ .pcLo = true ∧ W₂ .pcHi = true)
    (hcs : ∀ s M, Ready s → InBounds acc s M → ∀ x ∈ lanesOf rs ++ xs,
      (mrun P₁ ((region b₁ c₁).init (aluMachine cfg) s, M)).1.readCell x =
        (mrun P₂ ((region b₂ c₂).init (aluMachine cfg) s, M)).1.readCell x)
    (hmem : ∀ s M, Ready s → InBounds acc s M →
      (mrun P₁ ((region b₁ c₁).init (aluMachine cfg) s, M)).2 = (mrun P₂ ((region b₂ c₂).init (aluMachine cfg) s, M)).2)
    (hok : k.liveOut.all (frameOkC W₁ W₂ rs xs) = true) :
    MemGoal k acc b₁ c₁ b₂ c₂ := by
  intro inp hrel
  refine ⟨hsat, fun st hst => ?_⟩
  obtain ⟨hpre, hidle, hl₁, hl₂, hsc, hacc⟩ := hst
  have hpre' : Pre k (Machine.withClocks inp st.cu.cursor st.slot.wave) :=
    ⟨hpre.mode, hpre.issuable, hpre.idle, hpre.noMemTrap, hpre.writeMask, hpre.exec, hpre.cons,
      hpre.masks⟩
  have hr : Ready (Machine.withClocks inp st.cu.cursor st.slot.wave) := ready_of_pre hb hpre'
  have hroom : ({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vscnt.toNat < 63 :=
    ⟨by decide, by decide, by decide⟩
  have hin : InBounds acc (Machine.withClocks inp st.cu.cursor st.slot.wave)
      st.cu.mem.vm.mem.get := fun kd a z h => by
    rw [hclk] at h
    exact (hacc _ h).1
  have hJ : ∀ (b : BitVec 64) (code : Array (BitVec 32)), Loaded b code st →
      MInv inp b code {} st.cu.mem.vm.layout
        ((mregion b code.size (MemPre k acc b₁ c₁ b₂ c₂)).init
          (mmachine cfg Table.forms5 inp) st)
        { Machine.withClocks inp st.cu.cursor st.slot.wave with pc := b }
        st.cu.mem.vm.mem.get := fun b code hl =>
    ⟨rfl, rfl, ready_init (b := b) (code := code) hr, hpre.idle, ⟨hidle.1, hidle.2, hidle.3⟩,
      hl.of_vm rfl rfl, hsc, rfl⟩
  have hok' : ∀ (P : MProg) (b : BitVec 64),
      (∀ a ∈ macc P ({ Machine.withClocks inp st.cu.cursor st.slot.wave with pc := b },
        st.cu.mem.vm.mem.get), a ∈ acc (Machine.withClocks inp st.cu.cursor st.slot.wave)
          st.cu.mem.vm.mem.get) →
      ∀ a ∈ macc P ({ Machine.withClocks inp st.cu.cursor st.slot.wave with pc := b },
        st.cu.mem.vm.mem.get), AccessOk st.cu.mem.vm.layout a := by
    intro P b h a ha
    have := h a ha
    rw [hclk] at this
    exact hacc a this
  obtain ⟨u₁, r₁, e₁, m₁⟩ := mrun_reach hrel hs₁ hroom (MemPre k acc b₁ c₁ b₂ c₂) P₁ 0 _ _ _ hp₁
    ht₁ (hJ b₁ c₁ hl₁) (by simp) (hc₁ _ _ hr) (hok' P₁ b₁ (hacc₁ _ _ hr))
  obtain ⟨u₂, r₂, e₂, m₂⟩ := mrun_reach hrel hs₂ hroom (MemPre k acc b₁ c₁ b₂ c₂) P₂ 0 _ _ _ hp₂
    ht₂ (hJ b₂ c₂ hl₂) (by simp) (hc₂ _ _ hr) (hok' P₂ b₂ (hacc₂ _ _ hr))
  refine ⟨u₁, u₂, r₁, r₂, fun ω => ?_⟩
  -- the cells
  have hc₁ : ∀ x, u₁.slot.wave.readCell x =
      (mrun P₁ ({ Machine.withClocks inp st.cu.cursor st.slot.wave with pc := b₁ },
        st.cu.mem.vm.mem.get)).1.readCell x := fun x => by
    rw [← e₁, readCell_withClocks]
  have hc₂ : ∀ x, u₂.slot.wave.readCell x =
      (mrun P₂ ({ Machine.withClocks inp st.cu.cursor st.slot.wave with pc := b₂ },
        st.cu.mem.vm.mem.get)).1.readCell x := fun x => by
    rw [← e₂, readCell_withClocks]
  have hfr₁ : ∀ x, W₁ x = false →
      u₁.slot.wave.readCell x = (Machine.withClocks inp st.cu.cursor st.slot.wave).readCell x :=
    fun x hx => by
      rw [hc₁, mrun_frame hpc₁ P₁ _ _ hf₁ x hx]
      exact readCell_init b₁ c₁ _ (ne_of_footprint hx hpc₁.1) (ne_of_footprint hx hpc₁.2)
  have hfr₂ : ∀ x, W₂ x = false →
      u₂.slot.wave.readCell x = (Machine.withClocks inp st.cu.cursor st.slot.wave).readCell x :=
    fun x hx => by
      rw [hc₂, mrun_frame hpc₂ P₂ _ _ hf₂ x hx]
      exact readCell_init b₂ c₂ _ (ne_of_footprint hx hpc₂.1) (ne_of_footprint hx hpc₂.2)
  have hagree : ∀ i ∈ k.liveOut, agree u₁.slot.wave u₂.slot.wave i := by
    intro i hi
    rw [List.all_eq_true] at hok
    refine agree_of_frameC hfr₁ hfr₂ (fun r hr' l hl => ?_) (fun x hx => ?_) (hok i hi)
    · rw [hc₁, hc₂]
      exact hcs _ _ hr hin _ (List.mem_append_left _ (lanesOf_cover rs r hr' l hl))
    · rw [hc₁, hc₂]
      exact hcs _ _ hr hin _ (List.mem_append_right _ hx)
  have hm : u₁.cu.mem.vm.mem.get = u₂.cu.mem.vm.mem.get := by
    rw [m₁, m₂]; exact hmem _ _ hr hin
  constructor
  · rintro ⟨ho, hb'⟩
    exact ⟨(obs_iff hagree ω.1).1 ho, fun a => by rw [← hm]; exact hb' a⟩
  · rintro ⟨ho, hb'⟩
    exact ⟨(obs_iff hagree ω.1).2 ho, fun a => by rw [hm]; exact hb' a⟩

end RjIsa.Logic.Export.Cdna5.Auto
