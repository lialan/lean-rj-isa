-- SPDX-License-Identifier: MIT
import RjIsa.Logic.WavePilot

/-!
# A real region: `s_add_u32 s0, s1, s2; v_mov_b32 v0, s0`

The two-instruction region `code` (gfx950, `WaveConfig.gfx950Full`) placed at any `b`, run on the
production issue step (`RjIsa.Logic.WavePilot.machine`, table `RjIsa.Exec.Table.forms`).

* `addMov_total`: from any wave state with MODE.VSKIP and GPR indexing off, the region leaves
  normally at `b + 8` with `s0 = s1 + s2`, SCC the carry-out, and `s1 + s2` in lane `l` of `v0`
  for every lane of `EXEC & vgpr_write_mask` (`Post`).
* `addMov_modifies`: every step of the code changes only `s0`, STATUS, the PC and VGPR lanes of
  `EXEC & vgpr_write_mask`, from the pilot's per-form frame lemmas (`sAddU32Sop2_frame`,
  `vMovB32Vop1_frame`) through `issue_next_agree`.
* `addMov_frame`: the frame rule (`total_frame`) over `addMov_total` and `addMov_modifies`: every
  other location (other SGPRs, EXEC, M0, MODE, the inactive VGPR lanes, ...) keeps its value.

The symbolic-execution set (per-form step equations and their read-back lemmas):

* `step_add`, `step_mov`: the machine step at `b` and `b + 4`, as `issuePost` of explicit writes
  (`addWrites`, `movWrites`);
* `exitTest_eq`: the region's exit test;
* `issuePost_pc`, `readCell_issuePost`, `readCell_issuePost_of` (`RjIsa.Logic.WavePilot`) and
  `addWrites_sgpr0`, `addWrites_scc`, `readCell_v0Writes`, `mem_writeSet_movWrites`: reading a
  cell after an issue.

The step equations are concrete: they fix the encodings (`0x80000201`, `0x7E000200`) and are
proved by evaluating the decoder and the operand metadata (`decode_add`, `callback_add`, ...).
-/

namespace RjIsa.Logic.Examples.Pilot

open RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot

/-- The configuration of the example. -/
abbrev cfg : WaveConfig := WaveConfig.gfx950Full

/-- `s_add_u32 s0, s1, s2; v_mov_b32 v0, s0`. -/
def code : Array (BitVec 32) := #[0x80000201#32, 0x7E000200#32]

/-- The decoded `s_add_u32 s0, s1, s2` (class 127). -/
def iAdd : Decode.DecodedInst := { cls := 127, words := #[0x80000201#32] }

/-- The decoded `v_mov_b32 v0, s0` (class 265). -/
def iMov : Decode.DecodedInst := { cls := 265, words := #[0x7E000200#32] }

/-- A 32-bit scalar source operand. -/
def sSrc (ev : Nat) : Opnd := { type := .ssrc, size := 32, ev }

/-- A 32-bit scalar destination operand. -/
def sDst (ev : Nat) : Opnd := { type := .sdst, size := 32, ev }

/-- The `src0` operand of `v_mov_b32 v0, s0`. -/
def mSrc : Opnd := { type := .src, size := 32, ev := 0, role := .src0 }

/-- The `vdst` operand of `v_mov_b32 v0, s0`. -/
def vDst : Opnd := { type := .vgpr, size := 32, ev := 0, role := .dst }

/-- A placeholder form (never used: both classes are covered). -/
def fNone : Cdna4.Form :=
  { name := "", isValu := false, isSalu := false, vskip := false,
    body := fun _ _ _ _ => pure { writes := [] } }

/-- The table's form of class 127. -/
def fAdd : Cdna4.Form := Families.DppSdwa.compose 127 ((Cdna4.forms 127).getD fNone)

/-- The table's form of class 265 (its DPP/SDWA modifier path joined). -/
def fMov : Cdna4.Form := Families.DppSdwa.compose 265 ((Cdna4.forms 265).getD fNone)

theorem forms_add : Table.forms iAdd.cls = some fAdd := Table.forms_of_pilot rfl
theorem forms_mov : Table.forms iMov.cls = some fMov := Table.forms_of_pilot rfl
theorem fAdd_isValu : fAdd.isValu = false := rfl
theorem fAdd_isSalu : fAdd.isSalu = true := rfl
theorem fAdd_vskip : fAdd.vskip = false := rfl
theorem fMov_isValu : fMov.isValu = true := rfl
theorem fMov_isSalu : fMov.isSalu = false := rfl

/-! ## Decoding and operands (evaluated) -/

set_option maxRecDepth 100000 in
theorem decode_add : Decode.decodeWindow (code.extract 0 2) = .ok (iAdd, 1) := by rfl
set_option maxRecDepth 100000 in
theorem decode_mov : Decode.decodeWindow (code.extract 1 2) = .ok (iMov, 1) := by rfl

set_option maxRecDepth 100000 in
theorem callback_add :
    fAdd.callback cfg iAdd = Hand.Cdna4.sAddU32Sop2 cfg (sSrc 1) (sSrc 2) (sDst 0) := by rfl
set_option maxRecDepth 100000 in
theorem callback_mov : fMov.callback cfg iMov = Hand.Cdna4.vMovB32Vop1 cfg 0 vDst mSrc := by rfl
set_option maxRecDepth 100000 in
theorem dsts_add : dstOperandsMeta iAdd = sDst 0 :: (dstOperandsMeta iAdd).tail := by rfl
set_option maxRecDepth 100000 in
theorem dsts_mov : dstOperandsMeta iMov = [vDst] := by rfl

set_option maxRecDepth 100000 in
theorem read_s1 (g : Loc → BitVec 64) :
    (readScalar32P cfg (sSrc 1)).run g = ((g (.cell (.sgpr 1))).setWidth 32, []) := by rfl
set_option maxRecDepth 100000 in
theorem read_s2 (g : Loc → BitVec 64) :
    (readScalar32P cfg (sSrc 2)).run g = ((g (.cell (.sgpr 2))).setWidth 32, []) := by rfl
set_option maxRecDepth 100000 in
theorem write_s0 (g : Loc → BitVec 64) (v : BitVec 32) :
    (writeScalar32P cfg (sDst 0) v).run g = [.word (.sgpr 0) v] := by rfl
set_option maxRecDepth 100000 in
theorem read_lane_s0 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg mSrc l).run g = ((g (.cell (.sgpr 0))).setWidth 32, []) := by rfl
set_option maxRecDepth 100000 in
theorem flags_mov :
    RjArith.resolveAndValidate cfg.arithmeticFlags RjArith.semStrict = .ok 0x20000#64 := by rfl
set_option maxRecDepth 100000 in
theorem validate_mov : RjArith.validate 0x20000#64 0 = .ok () := by rfl

/-! ## Fetch -/

theorem fetch_add (b : BitVec 64) : Wave.fetch b code b = some (code.extract 0 2) := by
  simp [Wave.fetch, code]

theorem fetch_mov (b : BitVec 64) : Wave.fetch b code (b + 4) = some (code.extract 1 2) := by
  have h : b + 4 - b = 4 := by bv_omega
  simp only [Wave.fetch, h]
  rfl

/-- Only the two instruction addresses fetch. -/
theorem fetch_cases {b pc : BitVec 64} {w : Array (BitVec 32)}
    (h : Wave.fetch b code pc = some w) : w = code.extract 0 2 ∨ w = code.extract 1 2 := by
  simp only [Wave.fetch] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    have hs : code.size = 2 := rfl
    rw [hs] at hc ⊢
    have : (pc - b).toNat / 4 = 0 ∨ (pc - b).toNat / 4 = 1 := by omega
    rcases this with h0 | h1
    · exact .inl (by rw [h0])
    · exact .inr (by rw [h1])
  · cases h

/-! ## `s_add_u32 s0, s1, s2` -/

theorem preserve_add (g : Loc → BitVec 64) :
    (preserveSccP true (dstOperandsMeta iAdd)).run g = false := by
  rw [dsts_add]
  simp [preserveSccP, sDst, Sel.ttmpFirst]

theorem discard_add (g : Loc → BitVec 64) :
    (discardsValuResultP cfg false (dstOperandsMeta iAdd)).run g = false := by
  simp [discardsValuResultP]

/-- The writes of `s_add_u32 s0, s1, s2` on `s`. -/
def addWrites (s : WaveState cfg) : List Write :=
  .clearError :: .word (.sgpr 0) (s.readCell (.sgpr 1) + s.readCell (.sgpr 2)) ::
    writeSccW (BitVec.uaddOverflow (s.readCell (.sgpr 1)) (s.readCell (.sgpr 2)))

theorem body_add (s : WaveState cfg) :
    (ExceptT.run (Step.lockedBody cfg fAdd iAdd)).run (readLoc s) =
      .ok { writes := addWrites s } := by
  rw [Step.lockedBody, fAdd_isValu, fAdd_isSalu, callback_add]
  rw [lockedX_run _ _ _ _ _ _ (discard_add _) (preserve_add _)
    (sAddU32Sop2_spec cfg (sSrc 1) (sSrc 2) (sDst 0) _ (read_s1 _) (read_s2 _) rfl rfl)]
  simp [write_s0, addWrites]

theorem mem_writeSet_addWrites {s : WaveState cfg} {x : Loc} (h : x ∈ writeSet (addWrites s)) :
    x = .cell (.sgpr 0) ∨ x = .cell .status := by
  simpa [addWrites, writeSccW, Write.word, Write.locs] using h

/-- `s_add_u32` changes only SCC in STATUS. -/
theorem addWrites_status (u s : WaveState cfg) {i : Nat} (hi : i ≠ 0) :
    (applyWrites u (addWrites s)).status.getLsbD i = u.status.getLsbD i := by
  have h : (applyWrites u (addWrites s)).status =
      (u.status &&& ~~~WaveState.bitMask 0) |||
        ((if BitVec.uaddOverflow (s.readCell (.sgpr 1)) (s.readCell (.sgpr 2)) then 1 else 0) &&&
          WaveState.bitMask 0) := rfl
  rw [h, bitMask_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_and, BitVec.getLsbD_one]
  by_cases hlt : i < 32
  · simp [hi, hlt]
  · simp [hi, BitVec.getLsbD_of_ge u.status i (by omega)]

/-- The wave can issue after `s_add_u32` iff it could before. -/
theorem issuable_add (s : WaveState cfg) :
    Step.issuable (issuePost s (addWrites s) 1) = Step.issuable s :=
  issuable_issuePost 1 (addWrites_status _ _ (by decide)) (addWrites_status _ _ (by decide))
    (addWrites_status _ _ (by decide))

/-- Step equation: `s_add_u32 s0, s1, s2` at `b`. -/
theorem step_add {b : BitVec 64} {s : WaveState cfg} (hpc : s.pc = b)
    (hi : Step.issuable s = true) :
    (machine cfg).step b code s = .next (issuePost s (addWrites s) 1) := by
  rw [Wave.machine_step (by rw [hpc]; exact fetch_add b)]
  refine issue_alu decode_add forms_add rfl rfl (by simp [fAdd_vskip]) (body_add s) rfl rfl rfl
    (fun x hx => ?_) (by rw [issuable_add]; exact hi)
  rcases mem_writeSet_addWrites hx with rfl | rfl <;> simp [PcLoc]

theorem addWrites_sgpr0 (u s : WaveState cfg) :
    (applyWrites u (addWrites s)).readCell (.sgpr 0) = s.readCell (.sgpr 1) + s.readCell (.sgpr 2) := by
  simp only [addWrites, writeSccW, applyWrites_cons, applyWrites_nil, applyWrite_word]
  rw [readCell_applyWrite (by simp [Write.locs])]
  exact WaveState.readCell_writeCell_self _ (by decide) _

theorem addWrites_scc (u s : WaveState cfg) :
    (applyWrites u (addWrites s)).readScc =
      BitVec.uaddOverflow (s.readCell (.sgpr 1)) (s.readCell (.sgpr 2)) := by
  simp only [addWrites, writeSccW, applyWrites_cons, applyWrites_nil]
  exact readScc_applyWrite_writeScc _ _

/-! ## `v_mov_b32 v0, s0` -/

theorem executeUnary32_causes (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst src : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.executeUnary32 c name m flags mods dst src)).run g = .ok r) :
    r.causes = 0 := by
  simp only [Glue.executeUnary32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; rfl
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr; rfl
    · split at hr
      · rename_i out? _
        cases out? with
        | none => simp only [run_pureX, Except.ok.injEq] at hr; subst hr; rfl
        | some out =>
          simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr; rfl
      · cases hr

theorem executeUnary32_events (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst src : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.executeUnary32 c name m flags mods dst src)).run g = .ok r) :
    r.events = [] := by
  simp only [Glue.executeUnary32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; rfl
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr; rfl
    · split at hr
      · rename_i out? _
        cases out? with
        | none => simp only [run_pureX, Except.ok.injEq] at hr; subst hr; rfl
        | some out =>
          simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr; rfl
      · cases hr

/-- The locked `v_mov_b32 v0, s0` has no events. -/
theorem events_mov (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Step.lockedBody cfg fMov iMov)).run g = .ok r) : r.events = [] := by
  rw [Step.lockedBody, callback_mov] at hr
  refine lockedX_events _ _ _ _ g r (fun r' hr' => ?_) hr
  have hm0 : Hand.Cdna4.isModifierSrc0 0 = false := rfl
  simp only [Hand.Cdna4.vMovB32Vop1, hm0, Bool.false_eq_true, ↓reduceIte,
    Glue.executeMove32] at hr'
  exact executeUnary32_events _ _ _ _ _ _ _ _ r' hr'

theorem execMaskP_run_state (s : WaveState cfg) :
    (execMaskP cfg).run (readLoc s) = s.execMask := by
  simp [execMaskP, execRawP_run, WaveState.execMask, WaveState.execRaw]

theorem gprIdx_off {s : WaveState cfg} (h : s.gprIdxEn = false) (off : Nat) (role : VgprMsbRole) :
    (applyGprIdxP cfg off role).run (readLoc s) = off := by
  have hc : (cfg.family == IsaFamily.cdna2) = false := rfl
  rw [applyGprIdxP_run]
  simp [WaveState.applyGprIdx, h, hc]

theorem allocated_v0 {s : WaveState cfg} (h : s.gprIdxEn = false) :
    (dstAllocatedP cfg 1 vDst).run (readLoc s) = true := by
  have hv : vDst.decodedVgpr = some (0, 1) := rfl
  have hs : (vDst.size != 0) = true := rfl
  have hacc : decide (IsaFamily.accVgprOffset ≤ 0) = false := rfl
  simp only [dstAllocatedP, hv, hs, ↓reduceIte, hacc, Bool.false_eq_true, Rd.run_bind,
    gprIdx_off h, Rd.run_pure']
  rfl

theorem discard_mov {s : WaveState cfg} (h : s.gprIdxEn = false) :
    (discardsValuResultP cfg true (dstOperandsMeta iMov)).run (readLoc s) = false := by
  rw [dsts_mov]
  have hf : (cfg.family == .cdna1 || cfg.family == .cdna3 || cfg.family == .cdna4) = true := rfl
  simp only [discardsValuResultP, hf, Bool.true_and, ↓reduceIte, Rd.run_map,
    valuDestinationsAllocatedP, valuDestinationsAllocatedP.go, Rd.run_bind, List.length_singleton,
    allocated_v0 h, Rd.run_pure', Bool.not_true]

theorem preserve_mov (g : Loc → BitVec 64) :
    (preserveSccP false (dstOperandsMeta iMov)).run g = false := by
  rw [dsts_mov]
  simp [preserveSccP]

theorem writeLane_v0 {s : WaveState cfg} (h : s.gprIdxEn = false) (l : Nat) (v : BitVec 32) :
    (writeLane32P cfg vDst l v).run (readLoc s) =
      if s.vgprWriteMaskView.getLsbD l then [.word (.vgpr 0 l) v] else [] := by
  have hb : vDst.writeByteMask = 0xF := rfl
  have hv : resolvedVgprOffset vDst.type vDst.ev = some 0 := rfl
  have hr : validOperandVgprRange cfg 0 1 = true := rfl
  have ho : ownsVgpr cfg 0 1 = true := rfl
  have hrv : vDst.readsValue = true := rfl
  have hw : vDst.writable = true := rfl
  by_cases hl : s.vgprWriteMaskView.getLsbD l = true <;>
    simp only [writeLane32P, hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Rd.run_bind,
      simdVgprBaseP, Bool.false_and, hrv, Bool.not_true, hv, Rd.run_map, gprIdx_off h, hr,
      vgprWriteMaskP_run_state, hl, Bool.not_false, writeLaneExecP, hw, writeVgprP, ho,
      Bool.and_true, Rd.run_pure']

/-- Whole-word writes of `vals l` to lane `l` of `v0`, for the lanes of `ls` in `m`. -/
def v0Writes (m : BitVec 64) (vals : Nat → BitVec 32) (ls : List Nat) : List Write :=
  ls.flatMap fun l => if m.getLsbD l then [.word (.vgpr 0 l) (vals l)] else []

theorem v0Writes_cons (m : BitVec 64) (vals : Nat → BitVec 32) (l : Nat) (ls : List Nat) :
    v0Writes m vals (l :: ls) =
      (if m.getLsbD l then [.word (.vgpr 0 l) (vals l)] else []) ++ v0Writes m vals ls := by
  simp [v0Writes]

theorem writeLanesAux_v0 {s : WaveState cfg} (h : s.gprIdxEn = false) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (ls : List Nat) :
    (writeLanesAux cfg vDst lanes vals ls).run (readLoc s) =
      v0Writes (lanes &&& s.vgprWriteMaskView) vals ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [v0Writes_cons]
    by_cases hl : lanes.getLsbD l = true
    · simp only [writeLanesAux, hl, ↓reduceIte, Rd.run_bind, Rd.run_pure', ih, writeLane_v0 h,
        BitVec.getLsbD_and, Bool.true_and]
    · simp only [writeLanesAux, hl, Bool.false_eq_true, ↓reduceIte, Rd.run_bind, Rd.run_pure', ih,
        BitVec.getLsbD_and, Bool.false_and, List.nil_append]

theorem v0Writes_congr (m : BitVec 64) (f f' : Nat → BitVec 32) (ls : List Nat)
    (h : ∀ l ∈ ls, m.getLsbD l = true → f l = f' l) : v0Writes m f ls = v0Writes m f' ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [v0Writes_cons, v0Writes_cons, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
    by_cases hl : m.getLsbD l = true
    · rw [h l (List.mem_cons_self ..) hl]
    · simp [hl]

theorem v0Writes_eq_nil {m : BitVec 64} (hm : ∀ l, m.getLsbD l = false) (f : Nat → BitVec 32)
    (ls : List Nat) : v0Writes m f ls = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [v0Writes_cons, hm l, ih]; rfl

theorem failed_v0Writes (m : BitVec 64) (f : Nat → BitVec 32) (ls : List Nat) :
    failed (v0Writes m f ls) = false := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [v0Writes_cons]
    simp only [failed, List.any_append] at ih ⊢
    rw [ih]
    split <;> rfl

theorem mem_writeSet_v0Writes {m : BitVec 64} {f : Nat → BitVec 32} {ls : List Nat} {x : Loc}
    (h : x ∈ writeSet (v0Writes m f ls)) :
    ∃ l ∈ ls, m.getLsbD l = true ∧ x = .cell (.vgpr 0 l) := by
  induction ls with
  | nil => simp [v0Writes] at h
  | cons l ls ih =>
    rw [v0Writes_cons, writeSet_append, List.mem_append] at h
    rcases h with h | h
    · by_cases hl : m.getLsbD l = true
      · simp [hl, Write.word, Write.locs] at h
        exact ⟨l, List.mem_cons_self .., hl, h⟩
      · simp [hl] at h
    · obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, List.mem_cons_of_mem _ hk, h1, h2⟩

theorem readCell_v0Writes (u : WaveState cfg) (m : BitVec 64) (f : Nat → BitVec 32) :
    ∀ ls : List Nat, ls.Nodup → ∀ l ∈ ls, l < 64 → m.getLsbD l = true →
      (applyWrites u (v0Writes m f ls)).readCell (.vgpr 0 l) = f l
  | [], _, l, hl, _, _ => by cases hl
  | k :: ls, hnd, l, hl, h64, hm => by
    rw [List.nodup_cons] at hnd
    rw [v0Writes_cons, applyWrites_append]
    by_cases hkl : k = l
    · subst hkl
      rw [readCell_applyWrites]
      · simp only [hm, ↓reduceIte, applyWrites_cons, applyWrites_nil, applyWrite_word]
        exact WaveState.readCell_writeCell_self _
          (show Cell.InBounds cfg (.vgpr 0 k) from ⟨by decide, h64⟩) _
      · intro hx
        obtain ⟨k', hk', -, hx⟩ := mem_writeSet_v0Writes hx
        simp only [Loc.cell.injEq, Cell.vgpr.injEq, true_and] at hx
        exact hnd.1 (hx ▸ hk')
    · have hl' : l ∈ ls := by
        rcases List.mem_cons.1 hl with h | h
        · exact absurd h.symm hkl
        · exact h
      exact readCell_v0Writes _ m f ls hnd.2 l hl' h64 hm

theorem readLanes_s0 (g : Loc → BitVec 64) (lanes : BitVec 64) : ∀ ls : List Nat,
    ((Glue.readLanesP cfg mSrc lanes ls).run g).2 = [] ∧
      ∀ k ∈ ls, lanes.getLsbD k = true →
        ((Glue.readLanesP cfg mSrc lanes ls).run g).1 k = (g (.cell (.sgpr 0))).setWidth 32
  | [] => ⟨rfl, by simp⟩
  | l :: ls => by
    obtain ⟨ih1, ih2⟩ := readLanes_s0 g lanes ls
    by_cases hl : lanes.getLsbD l = true
    · simp only [Glue.readLanesP, Rd.run_bind, hl, ↓reduceIte, read_lane_s0, Rd.run_pure',
        ih1, List.nil_append, List.mem_cons]
      refine ⟨trivial, ?_⟩
      rintro k (rfl | hk) hkl
      · simp
      · by_cases hkl' : k = l
        · simp [hkl']
        · simp only [hkl', ↓reduceIte]; exact ih2 k hk hkl
    · simp only [Glue.readLanesP, Rd.run_bind, hl, Bool.false_eq_true, ↓reduceIte, Rd.run_pure',
        ih1, List.nil_append, List.mem_cons]
      refine ⟨trivial, ?_⟩
      rintro k (rfl | hk) hkl
      · exact absurd hkl hl
      · by_cases hkl' : k = l
        · subst hkl'; exact absurd hkl hl
        · simp only [hkl', ↓reduceIte]; exact ih2 k hk hkl

/-- The lanes `v_mov_b32` writes on `s`: EXEC and the VGPR write mask. -/
def active (s : WaveState cfg) : BitVec 64 := s.execMask &&& s.vgprWriteMaskView

/-- The writes of `v_mov_b32 v0, s0` on `s`. -/
def movWrites (s : WaveState cfg) : List Write :=
  .clearError :: v0Writes (active s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)

theorem body_mov {s : WaveState cfg} (h : s.gprIdxEn = false) :
    ∃ r, (ExceptT.run (Step.lockedBody cfg fMov iMov)).run (readLoc s) = .ok r ∧ r.causes = 0 ∧
      r.writes = movWrites s := by
  rw [Step.lockedBody, fMov_isValu, fMov_isSalu, callback_mov]
  have hd := discard_mov h
  have hp := preserve_mov (readLoc s)
  by_cases he : (execMaskP cfg).run (readLoc s) = 0
  · have hb : (ExceptT.run (Hand.Cdna4.vMovB32Vop1 cfg 0 vDst mSrc)).run (readLoc s) =
        .ok { writes := [] } := by
      simp [Hand.Cdna4.vMovB32Vop1, Hand.Cdna4.isModifierSrc0, Glue.executeMove32,
        Glue.executeUnary32, he]
    refine ⟨_, lockedX_run _ _ _ _ _ _ hd hp hb, rfl, ?_⟩
    rw [execMaskP_run_state] at he
    simp only [movWrites, active, he, List.cons.injEq, true_and]
    exact (v0Writes_eq_nil (fun l => by simp) _ _).symm
  · obtain ⟨hr1, hr2⟩ := readLanes_s0 (readLoc s) ((execMaskP cfg).run (readLoc s)) (List.range 64)
    have hread : (Glue.vectorInput32P cfg mSrc ((execMaskP cfg).run (readLoc s))).run (readLoc s) =
        (((Glue.readLanesP cfg mSrc ((execMaskP cfg).run (readLoc s)) (List.range 64)).run
          (readLoc s)).1, []) := by
      simp only [Glue.vectorInput32P, he, beq_iff_eq, ↓reduceIte]
      rw [← hr1]
    obtain ⟨r, hr, hw⟩ :=
      vMovB32Vop1_copies cfg 0 vDst mSrc (readLoc s) rfl he hread rfl flags_mov validate_mov
    refine ⟨_, lockedX_run _ _ _ _ _ _ hd hp hr, ?_, ?_⟩
    · have hm0 : Hand.Cdna4.isModifierSrc0 0 = false := rfl
      simp only [Hand.Cdna4.vMovB32Vop1, hm0, Bool.false_eq_true, ↓reduceIte,
        Glue.executeMove32] at hr
      exact executeUnary32_causes _ _ _ _ _ _ _ _ r hr
    · show Write.clearError :: r.writes = movWrites s
      rw [hw, List.nil_append, writeLanes32P, writeLanesAux_v0 h]
      rw [execMaskP_run_state] at hr2 ⊢
      refine congrArg (List.cons Write.clearError) (v0Writes_congr _ _ _ _ fun l hl hm => ?_)
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hm
      rw [hr2 l hl hm.1, readLoc_cell, setWidth_64_32]

theorem mem_writeSet_movWrites {s : WaveState cfg} {x : Loc} (h : x ∈ writeSet (movWrites s)) :
    ∃ l < 64, (active s).getLsbD l = true ∧ x = .cell (.vgpr 0 l) := by
  simp only [movWrites, Operand.writeSet_cons, Write.locs, List.nil_append] at h
  obtain ⟨l, hl, h1, h2⟩ := mem_writeSet_v0Writes h
  exact ⟨l, List.mem_range.1 hl, h1, h2⟩

/-- `v_mov_b32` keeps STATUS. -/
theorem movWrites_status (u s : WaveState cfg) : (applyWrites u (movWrites s)).status = u.status :=
  readCell_applyWrites (x := .status) fun hx => by
    obtain ⟨_, _, _, hx⟩ := mem_writeSet_movWrites hx
    cases hx

/-- The wave can issue after `v_mov_b32` iff it could before. -/
theorem issuable_mov (s : WaveState cfg) :
    Step.issuable (issuePost s (movWrites s) 1) = Step.issuable s := by
  refine issuable_issuePost 1 ?_ ?_ ?_ <;> rw [movWrites_status] <;> rfl

/-- Step equation: `v_mov_b32 v0, s0` at `b + 4`, with MODE.VSKIP and GPR indexing off. -/
theorem step_mov {b : BitVec 64} {s : WaveState cfg} (hpc : s.pc = b + 4)
    (hskip : s.mode.getLsbD Step.vskipBit = false) (h : s.gprIdxEn = false)
    (hi : Step.issuable s = true) :
    (machine cfg).step b code s = .next (issuePost s (movWrites s) 1) := by
  rw [Wave.machine_step (by rw [hpc]; exact fetch_mov b)]
  obtain ⟨r, hr, hc, hw⟩ := body_mov h
  rw [← hw]
  refine issue_alu decode_mov forms_mov rfl rfl (by simp [hskip]) hr hc ?_
    (events_mov _ r hr) ?_ (by rw [hw, issuable_mov]; exact hi)
  · rw [hw]
    have := failed_v0Writes (active s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)
    simp only [failed] at this
    simp [movWrites, failed, this, Write.isError]
  · intro x hx
    rw [hw] at hx
    obtain ⟨_, _, _, rfl⟩ := mem_writeSet_movWrites hx
    simp [PcLoc]

/-! ## The region -/

/-- The region of `code` at `b`, entered in `s₀`. -/
def region (b : BitVec 64) (s₀ : WaveState cfg) :
    Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange b code (· = s₀)

/-- MODE.VSKIP and GPR indexing off, and the wave can issue. -/
def Ready (s : WaveState cfg) : Prop :=
  s.mode.getLsbD Step.vskipBit = false ∧ s.gprIdxEn = false ∧ Step.issuable s = true

theorem exitTest_eq (b : BitVec 64) (s₀ s : WaveState cfg) :
    (region b s₀).exitTest (machine cfg) s = decide (s.pc = b + 8) := by
  show decide (s.pc ∈ [b + BitVec.ofNat 64 (4 * code.size)]) = _
  simp only [List.mem_singleton]
  rfl

/-- The post-condition: the PC at the end, `s0 = s1 + s2`, SCC the carry-out, and `s1 + s2` in
every lane of `v0` the move writes. -/
def Post (b : BitVec 64) (s₀ t : WaveState cfg) : Prop :=
  t.pc = b + 8 ∧
    t.readCell (.sgpr 0) = s₀.readCell (.sgpr 1) + s₀.readCell (.sgpr 2) ∧
    t.readScc = BitVec.uaddOverflow (s₀.readCell (.sgpr 1)) (s₀.readCell (.sgpr 2)) ∧
    ∀ l < 64, (active s₀).getLsbD l = true →
      t.readCell (.vgpr 0 l) = s₀.readCell (.sgpr 1) + s₀.readCell (.sgpr 2)

/-- Total correctness of the region. -/
theorem addMov_total (b : BitVec 64) (s₀ : WaveState cfg) (h : Ready s₀) :
    (region b s₀).Total (machine cfg) (Post b s₀) := by
  rw [Region.total_iff]
  let s₁ : WaveState cfg := { s₀ with pc := b }
  let t₁ := issuePost s₁ (addWrites s₁) 1
  let t₂ := issuePost t₁ (movWrites t₁) 1
  have hpc₁ : t₁.pc = b + 4 := rfl
  have hpc₂ : t₂.pc = b + 8 := by
    show b + BitVec.ofNat 64 (4 * 1) + BitVec.ofNat 64 (4 * 1) = b + 8
    bv_omega
  have hne₁ : b ≠ b + 8 := by bv_omega
  have hne₂ : b + 4 ≠ b + 8 := by bv_omega
  refine total_step (R := (· = t₁)) ?_ (total_step (R := (· = t₂)) ?_ (total_exit ?_))
  · rintro s ⟨_, rfl, rfl⟩
    refine ⟨?_, t₁, step_add rfl h.2.2, rfl⟩
    rw [exitTest_eq]
    exact decide_eq_false hne₁
  · rintro s rfl
    refine ⟨?_, t₂, step_mov hpc₁ h.1 h.2.1 (by rw [issuable_add]; exact h.2.2), rfl⟩
    rw [exitTest_eq, hpc₁]
    exact decide_eq_false hne₂
  · rintro s rfl
    have hs0 : t₁.readCell (.sgpr 0) = s₀.readCell (.sgpr 1) + s₀.readCell (.sgpr 2) := by
      rw [readCell_issuePost _ _ _ (by decide) (by decide), addWrites_sgpr0]
      rfl
    refine ⟨by rw [exitTest_eq, hpc₂]; simp, hpc₂, ?_, ?_, ?_⟩
    · rw [readCell_issuePost_of _ _ _ (fun hx => by
        obtain ⟨_, _, _, hx⟩ := mem_writeSet_movWrites hx; cases hx) (by decide) (by decide), hs0]
    · show (t₂.readCell .status).getLsbD 0 = _
      rw [readCell_issuePost_of _ _ _ (fun hx => by
        obtain ⟨_, _, _, hx⟩ := mem_writeSet_movWrites hx; cases hx) (by decide) (by decide)]
      show (t₁.readCell .status).getLsbD 0 = _
      rw [readCell_issuePost _ _ _ (by decide) (by decide)]
      exact addWrites_scc _ _
    · intro l hl hm
      rw [readCell_issuePost _ _ _ (by simp) (by simp)]
      show (applyWrites (applyWrite (issuePre t₁) .clearError) (v0Writes (active t₁) _ _)).readCell _ = _
      have hm' : (active t₁).getLsbD l = true := hm
      rw [readCell_v0Writes _ _ _ _ List.nodup_range l (List.mem_range.2 hl) hl hm', hs0]

/-! ## The frame -/

/-- The region's write footprint under the lanes `m`: `s0`, STATUS, the PC and the VGPR lanes in
`m`. -/
def Footprint (m : BitVec 64) (x : Loc) : Prop :=
  ((x = .cell (.sgpr 0) ∨ x = .cell .status) ∨ PcLoc x) ∨
    ∃ r l, x = .cell (.vgpr r l) ∧ m.getLsbD l = true

/-- `EXEC & vgpr_write_mask` as read through the operand layer. -/
def lanesP (s : WaveState cfg) : BitVec 64 :=
  (execMaskP cfg).run (readLoc s) &&& (vgprWriteMaskP cfg).run (readLoc s)

theorem lanesP_eq (s : WaveState cfg) : lanesP s = active s := by
  rw [lanesP, execMaskP_run_state, vgprWriteMaskP_run_state]
  rfl

/-- `EXEC & vgpr_write_mask` depends only on EXEC and the write mask. -/
theorem lanesP_agree {W : Loc → Prop} {s t : WaveState cfg} (h : Agree readLoc W s t)
    (hlo : ¬ W (.cell .execLo)) (hhi : ¬ W (.cell .execHi)) (hwm : ¬ W .vgprWriteMask) :
    lanesP s = lanesP t := by
  have he : (execMaskP cfg).trace (readLoc s) = [.cell .execLo, .cell .execHi] := rfl
  have hw : (vgprWriteMaskP cfg).trace (readLoc s) = [.vgprWriteMask] := rfl
  have h1 := (Rd.run_congr (execMaskP cfg) (g := readLoc s) (h := readLoc t) (by
    rw [he]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h _ hlo
    · exact h _ hhi)).1
  have h2 := (Rd.run_congr (vgprWriteMaskP cfg) (g := readLoc s) (h := readLoc t) (by
    rw [hw]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact h _ hwm)).1
  rw [lanesP, lanesP, h1, h2]

theorem footprint_exec {m : BitVec 64} :
    ¬ Footprint m (.cell .execLo) ∧ ¬ Footprint m (.cell .execHi) ∧
      ¬ Footprint m .vgprWriteMask := by
  simp [Footprint, PcLoc]

/-- Every step of the code from a state with lanes `m` stays at lanes `m` and writes only the
footprint. -/
theorem addMov_modifies (b m : BitVec 64) (ex : WaveState cfg → Bool) :
    Modifies ((machine cfg).step b code) ex (fun s => lanesP s = m) readLoc (Footprint m) := by
  intro s t hJ _ hst
  cases hf : Wave.fetch b code s.pc with
  | none => rw [Wave.machine_step_none hf] at hst; cases hst
  | some w =>
    rw [Wave.machine_step hf] at hst
    have hag : Agree readLoc (Footprint m) s t := by
      rcases fetch_cases hf with rfl | rfl
      · refine (issue_next_agree (fun x => x = .cell (.sgpr 0) ∨ x = .cell .status)
          decode_add forms_add rfl rfl ?_ (fun r hr => by rw [body_add] at hr; cases hr; rfl)
          hst).mono ?_
        · intro r hr x hx
          rw [callback_add] at hr
          rcases sAddU32Sop2_frame cfg _ _ _ _ r hr x hx with ⟨v, hv⟩ | hv
          · rw [write_s0] at hv
            exact .inl (by simpa [Write.word, Write.locs] using hv)
          · exact .inr hv
        · intro x hx
          rcases hx with (hx | hx) | hx
          · exact .inl (.inl hx)
          · exact .inl (.inl (.inr hx))
          · exact .inl (.inr hx)
      · refine (issue_next_agree (LaneCell cfg (readLoc s) ((execMaskP cfg).run (readLoc s)))
          decode_mov forms_mov rfl rfl ?_ (events_mov _) hst).mono ?_
        · intro r hr
          rw [callback_mov] at hr
          exact vMovB32Vop1_frame cfg _ _ _ _ r hr
        · intro x hx
          rcases hx with (⟨r, l, hx, h1, h2⟩ | hx) | hx
          · refine .inr ⟨r, l, hx, ?_⟩
            rw [← hJ, lanesP, BitVec.getLsbD_and, h1, vgprWriteMaskP_run]
            exact h2
          · exact .inl (.inl (.inr hx))
          · exact .inl (.inr hx)
    obtain ⟨h1, h2, h3⟩ := footprint_exec (m := m)
    exact ⟨(lanesP_agree hag h1 h2 h3).symm.trans hJ, hag⟩

/-- Total correctness with the frame: besides `Post`, every location outside the footprint keeps
its value from `s₀` (the frame rule over `addMov_total` and `addMov_modifies`). -/
theorem addMov_frame (b : BitVec 64) (s₀ : WaveState cfg) (h : Ready s₀) :
    (region b s₀).Total (machine cfg)
      (fun t => Post b s₀ t ∧ Agree readLoc (Footprint (active s₀)) s₀ t) := by
  have ht := (Region.total_iff _ _ _).1 (addMov_total b s₀ h)
  rw [Region.total_iff]
  have hfr := total_frame (F := fun t => Agree readLoc (Footprint (active s₀)) s₀ t) ht
    (addMov_modifies b (active s₀) _)
    (by rintro s ⟨_, rfl, rfl⟩; rw [lanesP_eq]; rfl)
    (fun _ _ hst hs => hs.trans hst)
  refine total_conseq ?_ hfr fun _ h => h
  rintro s ⟨_, rfl, rfl⟩
  exact ⟨⟨_, rfl, rfl⟩, (Wave.agree_setPc _ b).mono fun x hx => .inl (.inr hx)⟩

end RjIsa.Logic.Examples.Pilot
