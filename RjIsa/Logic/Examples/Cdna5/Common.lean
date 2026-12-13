-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Wave
import RjIsa.Logic.Examples.V5.Common
import RjIsa.Verify.OperandCdna5

/-!
# V5 case studies on gfx1250: shared setup

The gfx1250 counterpart of `RjIsa.Logic.Examples.V5.Common`: the V5 theorems state that the
gfx1250 instruction sequence an AMDGPU codegen change emits before the change and the one it emits
after are equivalent (`RjIsa.Logic.Equiv`) on the cdna5 issue step (`Logic.Cdna5.machine` over
`RjIsa.Exec.Table.forms5`, `WaveConfig.gfx1250Full`: wave32, 1,024 VGPRs):

* the regions are the two encoded windows placed at the same base `b`
  (`Wave.Region.ofRange`); `equivAt` places them at two bases `b₁`, `b₂`;
* the precondition is `Ready`: the wave can issue, the VGPR-MSB bank selectors of MODE are 0 (the
  operand fields name the physical registers), every EXEC lane is in the VGPR write mask, and no
  memory trap is pending. EXEC, the write mask's other lanes and every register value are
  arbitrary;
* the observation is the values of the live-out cells (`obs`): lanes 0-31 of the returned
  VGPRs.

The runs are proved on `Logic.Cdna5.aluMachine` (plain ALU issues only, `step_of`); `equiv` over
`Logic.Cdna5.machine` follows by `Logic.Cdna5.Equiv.of_alu`, and `Logic.Cdna5.Equiv.lift` lifts
`equivAt` to the gfx1250 wave machine.

This file has the region and observation definitions, the exit arithmetic, the issue step of a
plain body whose writes are VGPR lanes (`step_of`), the VGPR-lane write lists (`vWrites`) and the
banked VGPR reads and writes at bank 0.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.Cdna5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.V5 (fetch_at pc_add)

/-- The gfx1250 wave of the case studies. -/
abbrev cfg : WaveConfig := WaveConfig.gfx1250Full

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


/-! ## Regions, precondition, observation -/

/-- EXEC as the VALU bodies read it. -/
def execOf (s : WaveState cfg) : BitVec 64 := (execMaskP cfg).run (readLoc s)

/-- The wave can issue, MODE's VGPR-MSB banks are 0, EXEC lies in the VGPR write mask and no
memory trap is pending. -/
structure Ready (s : WaveState cfg) : Prop where
  iss : Step.issuable s = true
  bank : s.vgprMsbMode = 0
  wm : ∀ l, (execOf s).getLsbD l = true → s.vgprWriteMaskView.getLsbD l = true
  pend : s.trap.pendingMemoryTrap = .none

/-- The region of `code` placed at `b`, under `Ready`. -/
def region (b : BitVec 64) (code : Array (BitVec 32)) :
    Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange b code Ready

/-- The observation: the values of the live-out cells `cs`. -/
def obs (cs : List Cell) (t : WaveState cfg) (ω : Cell → BitVec 32) : Prop :=
  ∀ x ∈ cs, t.readCell x = ω x

/-- Lanes 0-31 of VGPR `r`. -/
def lanes (r : Nat) : List Cell := (List.range 32).map (Cell.vgpr r)

theorem mem_lanes {r : Nat} {x : Cell} (h : x ∈ lanes r) : ∃ l < 32, x = .vgpr r l := by
  simp only [lanes, List.mem_map, List.mem_range] at h
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l, hl, rfl⟩

/-- A dispatched wave (MODE 0, running) is `Ready`. -/
theorem ready_sat : ∃ s : WaveState cfg, Ready s := by
  refine ⟨WaveState.dispatchRaw cfg default 0, ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, fun l hl => ?_, rfl⟩⟩
  have h1 : (WaveState.dispatchRaw cfg default 0).vgprWriteMaskView = (cfg).laneMask := by
    simp [WaveState.vgprWriteMaskView, WaveState.dispatchRaw]
  have hl' : ((RjIsa.Operand.execRawP).run (readLoc (WaveState.dispatchRaw cfg default 0)) &&&
      (cfg).laneMask).getLsbD l = true := hl
  rw [h1]
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at hl'
  exact hl'.2

/-- Entering a region keeps `Ready` (only the PC is set). -/
theorem ready_init {b : BitVec 64} {code : Array (BitVec 32)} {s : WaveState cfg} (h : Ready s) :
    Ready ((region b code).init (aluMachine cfg) s) :=
  ⟨h.1, h.2, h.3, h.4⟩

/-- Equivalence from the two runs of each `Ready` state agreeing on the live-out cells. -/
theorem equiv_of_runs (b₁ b₂ : BitVec 64) (c₁ c₂ : Array (BitVec 32)) (cs : List Cell)
    (h : ∀ s, Ready s → ∃ t₁ t₂, (region b₁ c₁).Reach (aluMachine cfg) s (.exit t₁) ∧
      (region b₂ c₂).Reach (aluMachine cfg) s (.exit t₂) ∧
      ∀ x ∈ cs, t₁.readCell x = t₂.readCell x) :
    Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂) := by
  refine equiv_of_rtotal ready_sat ?_
  rintro s₁ s₂ ⟨s, hs, rfl, rfl⟩
  obtain ⟨t₁, t₂, h₁, h₂, he⟩ := h s hs
  exact ⟨t₁, t₂, h₁, h₂, fun ω =>
    ⟨fun ho x hx => (he x hx).symm.trans (ho x hx), fun ho x hx => (he x hx).trans (ho x hx)⟩⟩

/-! ## Exit -/

/-- The exit test at word `k` of the region (`k` at most the code size). -/
theorem exitTest_at (b : BitVec 64) (code : Array (BitVec 32)) {s : WaveState cfg} (k : Nat)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) (hk : k ≤ code.size) (hs : code.size < 2 ^ 32) :
    (region b code).exitTest (aluMachine cfg) s = decide (k = code.size) := by
  show decide (s.pc ∈ [b + BitVec.ofNat 64 (4 * code.size)]) = _
  rw [hpc]
  simp only [List.mem_singleton, BitVec.add_right_inj]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rintro rfl; rfl

/-- One `next` step of the region at word `k < code.size`. -/
theorem reach_next {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState cfg}
    {o : Outcome (WaveState cfg)} (k : Nat) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k))
    (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hst : (aluMachine cfg).step b code s = .next t)
    (ht : Reach ((region b code).sys (aluMachine cfg))
      ((region b code).exitTest (aluMachine cfg)) t o) :
    Reach ((region b code).sys (aluMachine cfg))
      ((region b code).exitTest (aluMachine cfg)) s o := by
  refine Reach.next ?_ hst ht
  rw [exitTest_at b code k hpc (Nat.le_of_lt hk) hs]
  simp [Nat.ne_of_lt hk]

/-- The region's end. -/
theorem reach_end {b : BitVec 64} {code : Array (BitVec 32)} {s : WaveState cfg}
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * code.size)) (hs : code.size < 2 ^ 32) :
    Reach ((region b code).sys (aluMachine cfg)) ((region b code).exitTest (aluMachine cfg)) s
      (.exit s) :=
  Reach.of_ex (by rw [exitTest_at b code code.size hpc (Nat.le_refl _) hs]; simp)

theorem init_pc (b : BitVec 64) (code : Array (BitVec 32)) (s : WaveState cfg) :
    ((region b code).init (aluMachine cfg) s).pc = b + BitVec.ofNat 64 (4 * 0) := by
  show b = _
  simp

/-- The PC after an issue of `n` words at word `k`. -/
theorem post_pc (b : BitVec 64) {s : WaveState cfg} (ws : List Write) {k : Nat} (n : Nat)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    (issuePost s ws n).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
  rw [issuePost_pc, hpc, pc_add]

/-! ## VGPR lane writes -/

/-- The writes of VGPR `r` with `vals` on the lanes of `ls` in `m`. -/
def vWrites (r : Nat) (m : BitVec 64) (vals : Nat → BitVec 32) (ls : List Nat) : List Write :=
  ls.flatMap fun l => if m.getLsbD l then [.word (.vgpr r l) (vals l)] else []

theorem mem_writeSet_vWrites {r : Nat} {m : BitVec 64} {f : Nat → BitVec 32} {ls : List Nat}
    {x : Loc} (h : x ∈ writeSet (vWrites r m f ls)) :
    ∃ l ∈ ls, m.getLsbD l = true ∧ x = .cell (.vgpr r l) := by
  simp only [vWrites, writeSet, List.mem_flatMap] at h
  obtain ⟨w, ⟨l, hl, hw⟩, hx⟩ := h
  split at hw
  · rename_i hm
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [Write.word, Write.locs, List.mem_singleton] at hx
    exact ⟨l, hl, hm, hx⟩
  · simp at hw

theorem failed_vWrites (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32) (ls : List Nat) :
    failed (vWrites r m f ls) = false := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [vWrites, List.flatMap_cons] at ih ⊢
    split <;> simp_all [failed, Write.isError, Write.word]

theorem vWrites_cons (r : Nat) (m : BitVec 64) (vals : Nat → BitVec 32) (l : Nat) (ls : List Nat) :
    vWrites r m vals (l :: ls) =
      (if m.getLsbD l then [.word (.vgpr r l) (vals l)] else []) ++ vWrites r m vals ls := by
  simp [vWrites]

theorem vWrites_congr (r : Nat) (m : BitVec 64) (f f' : Nat → BitVec 32) (ls : List Nat)
    (h : ∀ l ∈ ls, m.getLsbD l = true → f l = f' l) : vWrites r m f ls = vWrites r m f' ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [vWrites_cons, vWrites_cons, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
    by_cases hl : m.getLsbD l = true
    · rw [h l (List.mem_cons_self ..) hl]
    · simp [hl]

/-- No lane of the mask: no writes. -/
theorem vWrites_zero (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32) (ls : List Nat)
    (h : ∀ l, m.getLsbD l = false) : vWrites r m f ls = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [vWrites_cons, ih, h l]; rfl

/-- A cell other than the written lanes of `r` keeps its value. -/
theorem readCell_vWrites_of (u : WaveState cfg) {r : Nat} {m : BitVec 64} {f : Nat → BitVec 32}
    {ls : List Nat} {x : Cell} (hx : ∀ l ∈ ls, m.getLsbD l = true → x ≠ .vgpr r l) :
    (applyWrites u (vWrites r m f ls)).readCell x = u.readCell x := by
  refine readCell_applyWrites fun h => ?_
  obtain ⟨l, hl, hm, he⟩ := mem_writeSet_vWrites h
  exact hx l hl hm (Loc.cell.inj he)

/-- A written lane reads its value. -/
theorem readCell_vWrites_self (u : WaveState cfg) (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32)
    (hr : r < (cfg).vgprBlock) :
    ∀ ls : List Nat, ls.Nodup → ∀ l ∈ ls, l < 32 → m.getLsbD l = true →
      (applyWrites u (vWrites r m f ls)).readCell (.vgpr r l) = f l
  | [], _, l, hl, _, _ => by cases hl
  | k :: ls, hnd, l, hl, h32, hm => by
    rw [List.nodup_cons] at hnd
    rw [vWrites_cons, applyWrites_append]
    by_cases hkl : k = l
    · subst hkl
      rw [readCell_vWrites_of]
      · simp only [hm, ↓reduceIte, applyWrites_cons, applyWrites_nil, applyWrite_word]
        exact WaveState.readCell_writeCell_self _
          (show Cell.InBounds cfg (.vgpr r k) from ⟨hr, by show k < 32; exact h32⟩) _
      · intro k' hk' _ hx
        simp only [Cell.vgpr.injEq, true_and] at hx
        exact hnd.1 (hx ▸ hk')
    · have hl' : l ∈ ls := by
        rcases List.mem_cons.1 hl with h | h
        · exact absurd h.symm hkl
        · exact h
      exact readCell_vWrites_self _ r m f hr ls hnd.2 l hl' h32 hm

/-- Lane `l < 32` of VGPR `r` after `vWrites` over the 32 lanes. -/
theorem readCell_vWrites (u : WaveState cfg) (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32)
    (hr : r < (cfg).vgprBlock) {l : Nat} (hl : l < 32) :
    (applyWrites u (vWrites r m f (List.range 32))).readCell (.vgpr r l) =
      if m.getLsbD l then f l else u.readCell (.vgpr r l) := by
  by_cases hm : m.getLsbD l = true
  · simp only [hm, ↓reduceIte]
    exact readCell_vWrites_self u r m f hr _ List.nodup_range l (List.mem_range.2 hl) hl hm
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine readCell_vWrites_of u fun k _ hk hx => ?_
    simp only [Cell.vgpr.injEq, true_and] at hx
    subst hx
    exact hm hk

end RjIsa.Logic.Examples.Cdna5
