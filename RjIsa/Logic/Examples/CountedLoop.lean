-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Pilot
import RjIsa.Logic.WaveSctrl

/-!
# A counted loop: `loop: s_add_u32 s0, s0, -1; s_cbranch_scc1 loop`

The two-instruction loop `code` (gfx950, `WaveConfig.gfx950Full`) placed at any `b`, run on the
production issue step (`RjIsa.Logic.WavePilot.machine`, table `RjIsa.Exec.Table.forms`).
`s_add_u32 s0, s0, -1` decrements `s0` with SCC the carry-out (set iff `s0` was not 0), and
`s_cbranch_scc1 loop` (`SIMM16 = -2`) jumps back while SCC is set.

* `step_add`, `step_br`: the step equations at `b` and `b + 4` (`issue_alu`, `issue_scc1`).
* `loop_total`: from every wave state that can issue, for every initial `s0`, the loop leaves at
  `b + 8` with `s0 = 0xFFFFFFFF` and SCC clear. The proof is the loop rule `total_loop` with the
  measure `s0` (one iteration runs both instructions and either returns to the head with a smaller
  `s0` or leaves): it covers every trip count, not a fuel-bounded unrolling.
-/

namespace RjIsa.Logic.Examples.CountedLoop

open RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Logic.WaveSctrl
open RjIsa.Logic.Examples.Pilot (cfg sSrc sDst fAdd fAdd_isValu fAdd_isSalu fAdd_vskip write_s0)

/-- `loop: s_add_u32 s0, s0, -1; s_cbranch_scc1 loop`. -/
def code : Array (BitVec 32) := #[0x8000C100#32, 0xBF85FFFE#32]

/-- The decoded `s_add_u32 s0, s0, -1` (class 127). -/
def iAdd : Decode.DecodedInst := { cls := 127, words := #[0x8000C100#32] }

/-- The decoded `s_cbranch_scc1 loop` (class 79). -/
def iBr : Decode.DecodedInst := { cls := 79, words := #[0xBF85FFFE#32] }

theorem forms_add : Table.forms iAdd.cls = some fAdd := Table.forms_of_pilot rfl

/-! ## Decoding and operands (evaluated) -/

set_option maxRecDepth 100000 in
theorem decode_add : Decode.decodeWindow (code.extract 0 2) = .ok (iAdd, 1) := by rfl
set_option maxRecDepth 100000 in
theorem decode_br : Decode.decodeWindow (code.extract 1 2) = .ok (iBr, 1) := by rfl

set_option maxRecDepth 100000 in
theorem callback_add :
    fAdd.callback cfg iAdd = Hand.Cdna4.sAddU32Sop2 cfg (sSrc 0) (sSrc 193) (sDst 0) := by rfl
set_option maxRecDepth 100000 in
theorem dsts_add : dstOperandsMeta iAdd = sDst 0 :: (dstOperandsMeta iAdd).tail := by rfl
set_option maxRecDepth 100000 in
theorem dsts_br : dstOperandsMeta iBr = [] := by rfl
set_option maxRecDepth 100000 in
theorem simm_br : Cdna4.fieldOf iBr "simm16" = 0xFFFE := by rfl

set_option maxRecDepth 100000 in
theorem read_s0 (g : Loc → BitVec 64) :
    (readScalar32P cfg (sSrc 0)).run g = ((g (.cell (.sgpr 0))).setWidth 32, []) := by rfl
set_option maxRecDepth 100000 in
theorem read_m1 (g : Loc → BitVec 64) :
    (readScalar32P cfg (sSrc 193)).run g = (0xFFFFFFFF#32, []) := by rfl

/-! ## Fetch -/

theorem fetch_add (b : BitVec 64) : Wave.fetch b code b = some (code.extract 0 2) := by
  simp [Wave.fetch, code]

theorem fetch_br (b : BitVec 64) : Wave.fetch b code (b + 4) = some (code.extract 1 2) := by
  have h : b + 4 - b = 4 := by bv_omega
  simp only [Wave.fetch, h]
  rfl

/-! ## `s_add_u32 s0, s0, -1` -/

theorem preserve_add (g : Loc → BitVec 64) :
    (preserveSccP true (dstOperandsMeta iAdd)).run g = false := by
  rw [dsts_add]
  simp [preserveSccP, sDst, Sel.ttmpFirst]

/-- The writes of `s_add_u32 s0, s0, -1` on `s`. -/
def addWrites (s : WaveState cfg) : List Write :=
  .clearError :: .word (.sgpr 0) (s.readCell (.sgpr 0) + 0xFFFFFFFF) ::
    writeSccW (BitVec.uaddOverflow (s.readCell (.sgpr 0)) 0xFFFFFFFF)

theorem body_add (s : WaveState cfg) :
    (ExceptT.run (Step.lockedBody cfg fAdd iAdd)).run (readLoc s) =
      .ok { writes := addWrites s } := by
  rw [Step.lockedBody, fAdd_isValu, fAdd_isSalu, callback_add]
  rw [lockedX_run _ _ _ _ _ _ (discard_salu cfg _ _) (preserve_add _)
    (sAddU32Sop2_spec cfg (sSrc 0) (sSrc 193) (sDst 0) _ (read_s0 _) (read_m1 _) rfl rfl)]
  simp [write_s0, addWrites]

theorem mem_writeSet_addWrites {s : WaveState cfg} {x : Loc} (h : x ∈ writeSet (addWrites s)) :
    x = .cell (.sgpr 0) ∨ x = .cell .status := by
  simpa [addWrites, writeSccW, Write.word, Write.locs] using h

/-- `s_add_u32` changes only SCC in STATUS. -/
theorem addWrites_status (u s : WaveState cfg) {i : Nat} (hi : i ≠ 0) :
    (applyWrites u (addWrites s)).status.getLsbD i = u.status.getLsbD i := by
  have h : (applyWrites u (addWrites s)).status =
      (u.status &&& ~~~WaveState.bitMask 0) |||
        ((if BitVec.uaddOverflow (s.readCell (.sgpr 0)) 0xFFFFFFFF then 1 else 0) &&&
          WaveState.bitMask 0) := rfl
  rw [h, bitMask_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_and, BitVec.getLsbD_one]
  by_cases hlt : i < 32
  · simp [hi, hlt]
  · simp [hi, BitVec.getLsbD_of_ge u.status i (by omega)]

theorem issuable_add (s : WaveState cfg) :
    Step.issuable (issuePost s (addWrites s) 1) = Step.issuable s :=
  issuable_issuePost 1 (addWrites_status _ _ (by decide)) (addWrites_status _ _ (by decide))
    (addWrites_status _ _ (by decide))

/-- Step equation: `s_add_u32 s0, s0, -1` at `b`. -/
theorem step_add {b : BitVec 64} {s : WaveState cfg} (hpc : s.pc = b)
    (hi : Step.issuable s = true) :
    (machine cfg).step b code s = .next (issuePost s (addWrites s) 1) := by
  rw [Wave.machine_step (by rw [hpc]; exact fetch_add b)]
  refine issue_alu decode_add forms_add rfl rfl (by simp [fAdd_vskip]) (body_add s) rfl rfl rfl
    (fun x hx => ?_) (by rw [issuable_add]; exact hi)
  rcases mem_writeSet_addWrites hx with rfl | rfl <;> simp [PcLoc]

theorem addWrites_sgpr0 (u s : WaveState cfg) :
    (applyWrites u (addWrites s)).readCell (.sgpr 0) = s.readCell (.sgpr 0) + 0xFFFFFFFF := by
  simp only [addWrites, writeSccW, applyWrites_cons, applyWrites_nil, applyWrite_word]
  rw [readCell_applyWrite (by simp [Write.locs])]
  exact WaveState.readCell_writeCell_self _ (by decide) _

theorem addWrites_scc (u s : WaveState cfg) :
    (applyWrites u (addWrites s)).readScc =
      BitVec.uaddOverflow (s.readCell (.sgpr 0)) 0xFFFFFFFF := by
  simp only [addWrites, writeSccW, applyWrites_cons, applyWrites_nil]
  exact readScc_applyWrite_writeScc _ _

/-! ## `s_cbranch_scc1 loop` -/

theorem preserve_br (g : Loc → BitVec 64) :
    (preserveSccP true (dstOperandsMeta iBr)).run g = false := by
  rw [dsts_br]
  rfl

/-- Step equation: `s_cbranch_scc1 loop` at `b + 4`, taken iff SCC is set. -/
theorem step_br {b : BitVec 64} {s : WaveState cfg} (hpc : s.pc = b + 4)
    (hi : Step.issuable s = true) :
    (machine cfg).step b code s = .next (branchPost s s.readScc 0xFFFE 1) := by
  rw [Wave.machine_step (by rw [hpc]; exact fetch_br b)]
  have h := issue_scc1 (c := cfg) decode_br rfl (preserve_br _) hi
  rwa [simm_br] at h

/-- The branch target: `b + 4 + 4 + 4 * (-2) = b`. -/
theorem target_br (b : BitVec 64) : Glue.Sctrl.branchTarget (b + 4) 0xFFFE = b := by
  have h : (BitVec.ofNat 16 0xFFFE).signExtend 64 * 4 = 0xFFFFFFFFFFFFFFF8#64 := by decide
  simp only [Glue.Sctrl.branchTarget, h]
  bv_omega

/-! ## Carry and measure -/

/-- Adding `-1` carries out iff the operand is not 0. -/
theorem uaddOverflow_m1 (x : BitVec 32) :
    BitVec.uaddOverflow x 0xFFFFFFFF = decide (x.toNat ≠ 0) := by
  simp only [BitVec.uaddOverflow]
  by_cases hx : x.toNat = 0 <;> simp [hx] <;> omega

/-- Adding `-1` to a nonzero word decrements it. -/
theorem toNat_add_m1 {x : BitVec 32} (hx : x.toNat ≠ 0) :
    (x + 0xFFFFFFFF).toNat = x.toNat - 1 := by
  have h : (0xFFFFFFFF : BitVec 32).toNat = 4294967295 := rfl
  have hlt := x.isLt
  rw [BitVec.toNat_add, h]
  omega

/-! ## The loop -/

/-- The loop at `b`, entered from any wave state that can issue. -/
def region (b : BitVec 64) : Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange b code fun s => Step.issuable s = true

theorem exitTest_eq (b : BitVec 64) (s : WaveState cfg) :
    (region b).exitTest (machine cfg) s = decide (s.pc = b + 8) := by
  show decide (s.pc ∈ [b + BitVec.ofNat 64 (4 * code.size)]) = _
  simp only [List.mem_singleton]
  rfl

/-- The loop head. -/
def head (b : BitVec 64) (s : WaveState cfg) : Bool := decide (s.pc = b)

/-- The invariant at the head: the wave can issue. -/
def Inv (s : WaveState cfg) : Prop := Step.issuable s = true

/-- The measure: `s0`. -/
def measure (s : WaveState cfg) : Nat := (s.readCell (.sgpr 0)).toNat

/-- The post-condition: the end of the loop with `s0 = -1`, SCC clear and the wave able to
issue. -/
def Post (b : BitVec 64) (t : WaveState cfg) : Prop :=
  t.pc = b + 8 ∧ t.readCell (.sgpr 0) = 0xFFFFFFFF ∧ t.readScc = false ∧ Step.issuable t = true

/-- One iteration: from the head, both instructions, back to the head with a smaller `s0` or out
of the loop. -/
theorem loop_body (b : BitVec 64) (k : Nat) :
    TotalPlus ((machine cfg).step b code) (fun s => (region b).exitTest (machine cfg) s || head b s)
      (fun s => Inv s ∧ head b s = true ∧ (region b).exitTest (machine cfg) s = false ∧
        measure s = k)
      (fun t => (Inv t ∧ head b t = true ∧ (region b).exitTest (machine cfg) t = false ∧
          measure t < k) ∨ ((region b).exitTest (machine cfg) t = true ∧ Post b t)) := by
  rintro s ⟨hI, hh, -, hk⟩
  have hpc : s.pc = b := by simpa [head] using hh
  let t₁ := issuePost s (addWrites s) 1
  have hpc₁ : t₁.pc = b + 4 := by subst hpc; rfl
  have hi₁ : Step.issuable t₁ = true := by rw [issuable_add]; exact hI
  have hs₁ : t₁.readCell (.sgpr 0) = s.readCell (.sgpr 0) + 0xFFFFFFFF := by
    rw [readCell_issuePost _ _ _ (by decide) (by decide), addWrites_sgpr0]
  have hc₁ : t₁.readScc = decide ((s.readCell (.sgpr 0)).toNat ≠ 0) := by
    show (t₁.readCell .status).getLsbD 0 = _
    rw [readCell_issuePost _ _ _ (by decide) (by decide)]
    exact (addWrites_scc _ _).trans (uaddOverflow_m1 _)
  let t₂ := branchPost t₁ t₁.readScc 0xFFFE 1
  have hex₁ : ((region b).exitTest (machine cfg) t₁ || head b t₁) = false := by
    simp [exitTest_eq, head, hpc₁]
  have hpost : ((region b).exitTest (machine cfg) t₂ || head b t₂) = true ∧
      ((Inv t₂ ∧ head b t₂ = true ∧ (region b).exitTest (machine cfg) t₂ = false ∧
          measure t₂ < k) ∨ ((region b).exitTest (machine cfg) t₂ = true ∧ Post b t₂)) := by
    by_cases hz : (s.readCell (.sgpr 0)).toNat = 0
    · -- `s0` was 0: SCC clear, the loop falls through to `b + 8`.
      have hpc₂ : t₂.pc = b + 8 := by
        simp only [t₂, branchPost_pc, hc₁, hz, hpc₁, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        bv_omega
      have hz' : s.readCell (.sgpr 0) = 0 := BitVec.eq_of_toNat_eq (by simp [hz])
      have hex : (region b).exitTest (machine cfg) t₂ = true := by simp [exitTest_eq, hpc₂]
      refine ⟨by simp [hex], .inr ⟨hex, hpc₂, ?_, ?_, ?_⟩⟩
      · rw [readCell_branchPost _ _ _ _ (by decide) (by decide), hs₁, hz'] <;> decide
      · rw [readScc_branchPost, hc₁, hz] <;> rfl
      · rw [issuable_branchPost]; exact hi₁
    · -- `s0` was not 0: SCC set, back to the head with `s0 - 1`.
      have hpc₂ : t₂.pc = b := by
        simp only [t₂, branchPost_pc, hc₁, hpc₁, ne_eq, hz, not_false_eq_true, decide_true,
          ↓reduceIte, target_br]
      have hh₂ : head b t₂ = true := by simp [head, hpc₂]
      refine ⟨by simp [hh₂], .inl ⟨by rw [Inv, issuable_branchPost]; exact hi₁, hh₂,
        by simp [exitTest_eq, hpc₂], ?_⟩⟩
      show (t₂.readCell (.sgpr 0)).toNat < k
      rw [readCell_branchPost _ _ _ _ (by decide) (by decide), hs₁, toNat_add_m1 hz]
      unfold measure at hk
      omega
  exact totalPlus_step (P := (· = s)) (R := (· = t₁))
    (fun _ h => by subst h; exact ⟨t₁, step_add hpc hI, rfl⟩)
    (total_step (R := (· = t₂)) (fun _ h => by subst h; exact ⟨hex₁, t₂, step_br hpc₁ hi₁, rfl⟩)
      (total_exit fun _ h => by subst h; exact hpost)) s rfl

/-- Total correctness of the loop for every trip count: from every wave state that can issue
the loop leaves at `b + 8` with `s0 = -1`, SCC clear and the wave able to issue. -/
theorem loop_total (b : BitVec 64) : (region b).Total (machine cfg) (Post b) := by
  rw [Region.total_iff]
  have hne : b ≠ b + 8 := by bv_omega
  refine total_conseq ?_ (total_loop (head b) Inv measure (fun s _ hh hex => ?_)
    (loop_body b)) fun _ h => h
  · rintro _ ⟨s₀, hs₀, rfl⟩
    exact ⟨hs₀, decide_eq_true rfl⟩
  · have h₁ : s.pc = b := by simpa [head] using hh
    have h₂ : s.pc = b + 8 := by simpa [exitTest_eq] using hex
    exact absurd (h₁.symm.trans h₂) hne

end RjIsa.Logic.Examples.CountedLoop
