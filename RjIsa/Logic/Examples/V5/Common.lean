-- SPDX-License-Identifier: MIT
import RjIsa.Verify.V5Glue
import RjIsa.Verify.V5Salu
import RjIsa.Verify.ExecVint
import RjIsa.Logic.Examples.Pilot
import RjIsa.Logic.WaveAlu

/-!
# V5 case studies: shared setup

The V5 theorems (`docs/v5.md`) state that the gfx950 instruction sequence an AMDGPU codegen change
emits before the change and the one it emits after are equivalent (`RjIsa.Logic.Equiv`) on the
production issue step (`WavePilot.machine` over `RjIsa.Exec.Table.forms`):

* the regions are the two encoded windows placed at the same base `b`
  (`Wave.Region.ofRange`); `equivAt` places them at two bases `b₁`, `b₂`;
* the precondition is `Ready`: MODE.VSKIP and GPR indexing off, and the wave can issue (running,
  not debug-paused). EXEC, the VGPR write mask and every register value are arbitrary;
* the observation is the values of the live-out cells (`obs`): the registers the original
  function returns. Temporaries one side writes and the other does not, and SCC (dead at the
  function's `s_setpc_b64` return), are not observed.

Both regions run to their end from every `Ready` state without a model gap or an execution error:
each step is a `next` issue (`step_of`), which `issue_alu_step` only gives for a covered class
that is not a memory class, whose body reports no error, raises no ALU cause, has no events and
writes no PC word, and whose post state can issue.

The runs are proved on `WaveAlu.aluMachine` (the production issue step on those plain ALU issues
only, `equivAt`); `equiv` over `WavePilot.machine` follows by `WaveAlu.Equiv.of_alu`, and
`RjIsa.Logic.Examples.Machine.V5` lifts `equivAt` to the wave machine (`MachineLift.Equiv.lift`).

This file has the region and observation definitions, the PC and fetch arithmetic, the generic
issue steps of the instruction shapes the case studies use (SALU, VALU binary, ternary and
conditional) and the read-back of the post-issue state.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu

/-! ## Regions, precondition, observation -/

/-- MODE.VSKIP and GPR indexing off, and the wave can issue. -/
structure Ready (s : WaveState cfg) : Prop where
  vskip : s.mode.getLsbD Step.vskipBit = false
  gpr : s.gprIdxEn = false
  iss : Step.issuable s = true

/-- The region of `code` placed at `b`, under `Ready`. -/
def region (b : BitVec 64) (code : Array (BitVec 32)) :
    Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange b code Ready

/-- The observation: the values of the live-out cells `cs`. -/
def obs (cs : List Cell) (t : WaveState cfg) (ω : Cell → BitVec 32) : Prop :=
  ∀ x ∈ cs, t.readCell x = ω x

/-- Every lane of VGPR `r`. -/
def lanes (r : Nat) : List Cell := (List.range 64).map (Cell.vgpr r)

theorem mem_lanes {r : Nat} {x : Cell} (h : x ∈ lanes r) : ∃ l < 64, x = .vgpr r l := by
  simp only [lanes, List.mem_map, List.mem_range] at h
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l, hl, rfl⟩

/-- A dispatched wave (MODE 0, running) is `Ready`. -/
theorem ready_sat : ∃ s : WaveState cfg, Ready s :=
  ⟨WaveState.dispatchRaw cfg default 0, by simp [WaveState.dispatchRaw],
    by simp [WaveState.dispatchRaw, WaveState.gprIdxEn], rfl⟩

/-- Entering a region keeps `Ready` (only the PC is set). -/
theorem ready_init {b : BitVec 64} {code : Array (BitVec 32)} {s : WaveState cfg} (h : Ready s) :
    Ready ((region b code).init (aluMachine cfg) s) :=
  ⟨h.1, h.2, h.3⟩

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

/-! ## PC, fetch and exit -/

theorem pc_add (b : BitVec 64) (k n : Nat) :
    b + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * n) = b + BitVec.ofNat 64 (4 * (k + n)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mul_add, Nat.add_mod (4 * k)]

theorem fetch_at (b : BitVec 64) (code : Array (BitVec 32)) (k : Nat) (hk : k < code.size)
    (hs : code.size < 2 ^ 32) :
    Wave.fetch b code (b + BitVec.ofNat 64 (4 * k)) = some (code.extract k code.size) := by
  have h1 : b + BitVec.ofNat 64 (4 * k) - b = BitVec.ofNat 64 (4 * k) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have h2 : (BitVec.ofNat 64 (4 * k)).toNat = 4 * k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Wave.fetch, h1, h2]
  have h3 : 4 * k % 4 = 0 := by omega
  have h4 : 4 * k / 4 = k := by omega
  simp [h3, h4, hk]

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

/-! ## Data writes -/

/-- Writes to data cells only (no MODE, EXEC or PC word) that keep every STATUS bit but SCC. -/
def DataW (ws : List Write) : Prop :=
  (∀ x, Loc.cell x ∈ writeSet ws → x ≠ .mode ∧ x ≠ .execLo ∧ x ≠ .execHi ∧ x ≠ .pcLo ∧
    x ≠ .pcHi) ∧
  ∀ (u : WaveState cfg) (i : Nat), i ≠ 0 → (applyWrites u ws).status.getLsbD i = u.status.getLsbD i

theorem keep_status {ws : List Write} (h : Loc.cell .status ∉ writeSet ws) (u : WaveState cfg)
    (i : Nat) : (applyWrites u ws).status.getLsbD i = u.status.getLsbD i :=
  congrArg (·.getLsbD i) (readCell_applyWrites (x := .status) h)

theorem DataW.append {ws ws' : List Write} (h : DataW ws) (h' : DataW ws') : DataW (ws ++ ws') := by
  refine ⟨fun x hx => ?_, fun u i hi => ?_⟩
  · simp only [writeSet, List.flatMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.1 x hx
    · exact h'.1 x hx
  · rw [applyWrites_append, h'.2 _ i hi, h.2 u i hi]

theorem dataW_word (x : Cell) (v : BitVec 32) (hx : x ≠ .mode ∧ x ≠ .execLo ∧ x ≠ .execHi ∧
    x ≠ .pcLo ∧ x ≠ .pcHi) (hs : x ≠ .status) : DataW [.word x v] := by
  refine ⟨fun y hy => ?_, fun u i _ => keep_status ?_ u i⟩
  · simp only [writeSet, Write.word, List.flatMap_cons, Write.locs, List.flatMap_nil,
      List.append_nil, List.mem_singleton, Loc.cell.injEq] at hy
    subst hy
    exact hx
  · simp [writeSet, Write.word, Write.locs, Ne.symm hs]

theorem dataW_sgpr (k : Nat) (v : BitVec 32) : DataW [.word (.sgpr k) v] :=
  dataW_word _ v (by simp) (by simp)

theorem dataW_scc (c : Bool) : DataW (writeSccW c) := by
  refine ⟨fun x hx => ?_, fun u i hi => ?_⟩
  · simp only [writeSccW, writeSet, List.flatMap_cons, Write.locs, List.flatMap_nil,
      List.append_nil, List.mem_singleton, Loc.cell.injEq] at hx
    subst hx
    simp
  · have h : (applyWrites u (writeSccW c)).status =
        (u.status &&& ~~~WaveState.bitMask 0) ||| ((if c then 1 else 0) &&& WaveState.bitMask 0) :=
      rfl
    rw [h, bitMask_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_and, BitVec.getLsbD_one]
    by_cases hlt : i < 32
    · simp [hi, hlt]
    · simp [hi, BitVec.getLsbD_of_ge u.status i (by omega)]

theorem dataW_vcc (v : BitVec 64) : DataW (setVccRawW cfg v) := by
  have e1 : cfg.vccCell false = .vccLo := rfl
  have e2 : cfg.vccCell true = .vccHi := rfl
  refine ⟨fun x hx => ?_, fun u i _ => keep_status ?_ u i⟩
  · simp only [setVccRawW, writeSet, Write.word, List.flatMap_cons, Write.locs,
      List.flatMap_nil, List.append_nil, List.singleton_append, List.mem_cons,
      Loc.cell.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · simp [setVccRawW, writeSet, Write.word, Write.locs, e1, e2]

theorem dataW_vWrites (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32) (ls : List Nat) :
    DataW (vWrites r m f ls) := by
  refine ⟨fun x hx => ?_, fun u i _ => keep_status (fun hx => ?_) u i⟩
  · obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites hx
    simp only [Loc.cell.injEq] at he
    subst he
    simp
  · obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites hx
    simp at he

theorem dataW_nil : DataW ([] : List Write) :=
  ⟨fun _ hx => by simp [writeSet] at hx, fun _ _ _ => rfl⟩

/-- The state an issue's writes apply to: the error and pending causes cleared. -/
abbrev pre (s : WaveState cfg) : WaveState cfg := applyWrite (issuePre s) .clearError

theorem pre_read (s : WaveState cfg) (x : Cell) : (pre s).readCell x = s.readCell x := by
  rw [readCell_applyWrite (by simp [Write.locs]), readCell_issuePre]

/-- Data writes leave the wave issuable iff it was. -/
theorem post_iss {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) :
    Step.issuable (issuePost s (.clearError :: ws) n) = Step.issuable s := by
  have hb : ∀ i, i ≠ 0 → (applyWrites (issuePre s) (.clearError :: ws)).status.getLsbD i =
      s.status.getLsbD i := fun i hi => by
    rw [applyWrites_cons, h.2 _ i hi]
    exact congrArg (·.getLsbD i) (pre_read s .status)
  exact issuable_issuePost n (hb 5 (by decide)) (hb 13 (by decide)) (hb 23 (by decide))

/-- Data writes, after the error clear, write no PC word. -/
theorem noPc {ws : List Write} (h : DataW ws) : ∀ x ∈ writeSet (.clearError :: ws), ¬ PcLoc x := by
  intro x hx hp
  rw [Operand.writeSet_cons, List.mem_append] at hx
  rcases hx with hx | hx
  · rcases hp with rfl | rfl <;> simp [Write.locs] at hx
  · rcases hp with rfl | rfl
    · exact (h.1 _ hx).2.2.2.1 rfl
    · exact (h.1 _ hx).2.2.2.2 rfl

/-! ## The issue step -/

/-- A covered class at a fetched window, neither a software trap nor an indirect PC write, whose
locked body runs the data writes `ws` without an error report. -/
theorem step_of {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {ws : List Write}
    (hi : Step.issuable s = true)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (i, n))
    (hmem : RjIsa.Machine.isMemClass i.cls = false)
    (hf : Table.forms i.cls = some f) (htrap : f.softwareTrap = false)
    (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false)
    (hdisc : (discardsValuResultP cfg f.isValu (dstOperandsMeta i)).run (readLoc s) = false)
    (hpres : (preserveSccP f.isSalu (dstOperandsMeta i)).run (readLoc s) = false)
    (hb : (ExceptT.run (f.callback cfg i)).run (readLoc s) = .ok { writes := ws })
    (hnf : failed ws = false) (hdw : DataW ws) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError :: ws) n) := by
  rw [Wave.machine_step hfetch]
  have hr : (ExceptT.run (Step.lockedBody cfg f i)).run (readLoc s) =
      .ok { writes := .clearError :: ws } := lockedX_run _ _ _ _ _ _ hdisc hpres hb
  exact issue_alu_step hd hmem hf htrap hind hskip hr rfl
    (by simpa [failed, Write.isError] using hnf) rfl
    (noPc hdw) (by rw [post_iss n hdw]; exact hi)

theorem discard_salu (ds : List Opnd) (g : Loc → BitVec 64) :
    (discardsValuResultP cfg false ds).run g = false := rfl

theorem preserve_valu (ds : List Opnd) (g : Loc → BitVec 64) :
    (preserveSccP false ds).run g = false := by
  cases ds <;> rfl

/-- A SALU class whose first destination is no TTMP selector does not preserve SCC. -/
theorem preserve_salu {ds : List Opnd} (g : Loc → BitVec 64)
    (h : (ds.head?.map fun d => decide (Sel.ttmpFirst ≤ d.ev ∧ d.ev ≤ Sel.ttmpLast)).getD false =
      false) :
    (preserveSccP true ds).run g = false := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some, decide_eq_false_iff_not,
      not_and, Nat.not_le] at h
    simp only [preserveSccP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Rd.run_bind]
    by_cases h1 : Sel.ttmpFirst ≤ d.ev
    · have h2 := h h1
      have h3 : decide (d.ev ≤ Sel.ttmpLast) = false := by simp; omega
      simp [h3]
    · have h3 : decide (Sel.ttmpFirst ≤ d.ev) = false := by simp; omega
      simp [h3]

/-- A whole-word VGPR destination `r` (the facts the VALU glue and the allocation check need). -/
structure VDst (o : Opnd) (r : Nat) : Prop where
  bm : o.writeByteMask = 0xF
  rv : o.readsValue = true
  off : resolvedVgprOffset o.type o.ev = some r
  range : validOperandVgprRange cfg r 1 = true
  wr : o.writable = true
  own : ownsVgpr cfg r 1 = true
  dec : o.decodedVgpr = some (r, 1)
  size : (o.size != 0) = true
  acc : decide (IsaFamily.accVgprOffset ≤ r) = false
  bank : (cfg.vgprBank false).contains r 1 = true
  lt : r < cfg.vgprBlock

/-- A VGPR source `r` read lane by lane. -/
structure VSrc (o : Opnd) (r : Nat) : Prop where
  del : o.delegate = none
  rv : o.readsValue = true
  off : resolvedVgprOffset o.type o.ev = some r
  remap : remappedValuSource cfg o r 1 = none
  range : validOperandVgprRange cfg r 1 = true
  own : ownsVgpr cfg r 1 = true

theorem VSrc.read {o : Opnd} {r : Nat} (h : VSrc o r) {s : WaveState cfg}
    (hg : s.gprIdxEn = false) (l : Nat) :
    (readLane32P cfg o l).run (readLoc s) = (s.readCell (.vgpr r l), []) :=
  readLane_vgpr hg o l h.del h.rv h.off h.remap h.range h.own

theorem discard_vdst {s : WaveState cfg} (hg : s.gprIdxEn = false) {o : Opnd} {r : Nat}
    (h : VDst o r) : (discardsValuResultP cfg true [o]).run (readLoc s) = false := by
  have hf : (cfg.family == .cdna1 || cfg.family == .cdna3 || cfg.family == .cdna4) = true := rfl
  simp only [discardsValuResultP, hf, Bool.true_and, ↓reduceIte, Rd.run_map,
    valuDestinationsAllocatedP, valuDestinationsAllocatedP.go, Rd.run_bind,
    dstAllocatedP, h.dec, h.size, h.acc, Bool.false_eq_true, Examples.Pilot.gprIdx_off hg,
    Rd.run_pure', h.bank, Bool.not_true]

/-! ## Instruction shapes -/

/-- A SALU class: its locked body is the callback. -/
theorem step_salu {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {ws : List Write} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (i, n))
    (hf : Table.forms i.cls = some f) (hvalu : f.isValu = false) (hsalu : f.isSalu = true)
    (hvs : f.vskip = false)
    (hpre : ((dstOperandsMeta i).head?.map fun d =>
      decide (Sel.ttmpFirst ≤ d.ev ∧ d.ev ≤ Sel.ttmpLast)).getD false = false)
    (hb : (ExceptT.run (f.callback cfg i)).run (readLoc s) = .ok { writes := ws })
    (hnf : failed ws = false) (hdw : DataW ws) (htrap : f.softwareTrap = false := by rfl)
    (hind : f.indirectPc = false := by rfl)
    (hmem : RjIsa.Machine.isMemClass i.cls = false := by rfl) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError :: ws) n) :=
  step_of hr.3 hfetch hd hmem hf htrap hind (by simp [hvs]) (by rw [hvalu]; exact discard_salu _ _)
    (by rw [hsalu]; exact preserve_salu _ hpre) hb hnf hdw

/-- A VALU binary class (`execute_binary32`) on a whole-word VGPR destination. -/
theorem step_binary {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (i, n))
    (hf : Table.forms i.cls = some f) (hvalu : f.isValu = true) (hsalu : f.isSalu = false)
    (name : String) (m : RjArith.Mirror) (dst a a' : Opnd) {r : Nat}
    (hcb : f.callback cfg i = Glue.executeBinary32 cfg name m cfg.arithmeticFlags 0 dst a a')
    (hds : dstOperandsMeta i = [dst]) (hdst : VDst dst r) (fa fb F : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg a' l).run (readLoc s) = (fb l, []))
    (hm : LanesSpec2 m 0 fa fb F) (htrap : f.softwareTrap = false := by rfl)
    (hind : f.indirectPc = false := by rfl)
    (hmem : RjIsa.Machine.isMemClass i.cls = false := by rfl) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64)) n) :=
  step_of hr.3 hfetch hd hmem hf htrap hind (by simp [hr.1])
    (by rw [hvalu, hds]; exact discard_vdst hr.2 hdst)
    (by rw [hsalu]; exact preserve_valu _ _)
    (hcb ▸ executeBinary32_spec hr.2 name m _ 0 dst a a' hdst.bm hdst.rv hdst.off
      hdst.range hdst.wr hdst.own fa fb F ha hb hm)
    (failed_vWrites _ _ _ _) (dataW_vWrites _ _ _ _)

/-- A VALU ternary class (`execute_ternary32`, whole source words) on a whole-word VGPR
destination. -/
theorem step_ternary {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (i, n))
    (hf : Table.forms i.cls = some f) (hvalu : f.isValu = true) (hsalu : f.isSalu = false)
    (name : String) (m : RjArith.Mirror) (mods : BitVec 64) (dst a a' a'' : Opnd) {r : Nat}
    (hcb : f.callback cfg i =
      Glue.executeTernary32 cfg name m cfg.arithmeticFlags mods dst a a' a'' 0xF 0xF 0)
    (hds : dstOperandsMeta i = [dst]) (hdst : VDst dst r) (fa fb fc F : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg a' l).run (readLoc s) = (fb l, []))
    (hc : ∀ l, (readLane32P cfg a'' l).run (readLoc s) = (fc l, []))
    (hm : LanesSpec3 m mods fa fb fc F) (htrap : f.softwareTrap = false := by rfl)
    (hind : f.indirectPc = false := by rfl)
    (hmem : RjIsa.Machine.isMemClass i.cls = false := by rfl) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64)) n) :=
  step_of hr.3 hfetch hd hmem hf htrap hind (by simp [hr.1])
    (by rw [hvalu, hds]; exact discard_vdst hr.2 hdst)
    (by rw [hsalu]; exact preserve_valu _ _)
    (hcb ▸ executeTernary32_spec hr.2 name m mods dst a a' a'' hdst.bm hdst.rv
      hdst.off hdst.range hdst.wr hdst.own fa fb fc F ha hb hc hm)
    (failed_vWrites _ _ _ _) (dataW_vWrites _ _ _ _)

theorem vccMaskP_run (s : WaveState cfg) : (vccMaskP cfg).run (readLoc s) = s.vccMask := by
  simp [vccMaskP, Rd.run_map, vccRawP_run, WaveState.vccMask]

/-- `V_CNDMASK_B32` (VOP2, condition VCC) on a whole-word VGPR destination: B where VCC is set,
A elsewhere. -/
theorem step_cndmask {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (i, n))
    (hf : Table.forms i.cls = some f) (hvalu : f.isValu = true) (hsalu : f.isSalu = false)
    (dst a a' : Opnd) {r : Nat}
    (hcb : f.callback cfg i = do
      let exec ← liftRd (execMaskP cfg)
      if exec == 0 then return { writes := [] }
      let (cv, rs) ← liftRd (Hand.Cdna4.Vint.condRead cfg [] [] .vcc)
      Glue.executeConditional cfg "rj_arith_v_cndmask_b32_w64"
        RjArith.Api.rj_arith_v_cndmask_b32_w64 cfg.arithmeticFlags 0 dst a a' cv rs)
    (hds : dstOperandsMeta i = [dst]) (hdst : VDst dst r) (fa fb : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg a' l).run (readLoc s) = (fb l, []))
    (htrap : f.softwareTrap = false := by rfl) (hind : f.indirectPc = false := by rfl)
    (hmem : RjIsa.Machine.isMemClass i.cls = false := by rfl) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites r (s.execMask &&& s.vgprWriteMaskView)
        (fun l => if s.vccMask.getLsbD l then fb l else fa l) (List.range 64)) n) := by
  refine step_of hr.3 hfetch hd hmem hf htrap hind (by simp [hr.1])
    (by rw [hvalu, hds]; exact discard_vdst hr.2 hdst)
    (by rw [hsalu]; exact preserve_valu _ _) ?_ (failed_vWrites _ _ _ _) (dataW_vWrites _ _ _ _)
  rw [hcb]
  by_cases he : s.execMask = 0
  · simp only [run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state, he, beq_self_eq_true,
      ↓reduceIte, run_pureX]
    rw [zero_and64, vWrites_zero]
  · have he' : (s.execMask == 0) = false := by simpa using he
    simp only [run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state, he', Bool.false_eq_true,
      ↓reduceIte, Hand.Cdna4.Vint.condRead, Rd.run_bind, vccMaskP_run, Rd.run_pure']
    exact executeConditional_spec hr.2 _ _ dst a a' hdst.bm hdst.rv hdst.off hdst.range hdst.wr
      hdst.own s.vccMask fa fb _ ha hb (cndmask_lanes s.vccMask fa fb)

/-! ## The post-issue state -/

theorem post_cell {s : WaveState cfg} {ws : List Write} {n : Nat} {x : Cell}
    (hx : Loc.cell x ∉ writeSet ws) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s (.clearError :: ws) n).readCell x = s.readCell x :=
  readCell_issuePost_of s _ n (by simpa [Write.locs] using hx) h1 h2

/-- A post-issue cell other than the PC: the writes applied to the state. -/
theorem post_read {s : WaveState cfg} (ws : List Write) (n : Nat) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) :
    (issuePost s (.clearError :: ws) n).readCell x = (applyWrites (pre s) ws).readCell x := by
  rw [readCell_issuePost s _ n h1 h2, applyWrites_cons]

theorem post_mode {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) :
    (issuePost s (.clearError :: ws) n).mode = s.mode := by
  show (issuePost s (.clearError :: ws) n).readCell .mode = s.readCell .mode
  exact post_cell (fun hx => (h.1 _ hx).1 rfl) (by decide) (by decide)

theorem post_exec {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) :
    (issuePost s (.clearError :: ws) n).exec = s.exec := by
  have hlo : (issuePost s (.clearError :: ws) n).readCell .execLo = s.readCell .execLo :=
    post_cell (fun hx => (h.1 _ hx).2.1 rfl) (by decide) (by decide)
  have hhi : (issuePost s (.clearError :: ws) n).readCell .execHi = s.readCell .execHi :=
    post_cell (fun hx => (h.1 _ hx).2.2.1 rfl) (by decide) (by decide)
  rw [← pack_hi_lo (issuePost s (.clearError :: ws) n).exec, ← pack_hi_lo s.exec]
  exact congr (congrArg pack hhi) hlo

theorem post_wm (s : WaveState cfg) (ws : List Write) (n : Nat) :
    (issuePost s ws n).vgprWriteMask = s.vgprWriteMask :=
  (applyWrites_frame (issuePre s) ws).2.1

theorem post_pc (b : BitVec 64) {s : WaveState cfg} (ws : List Write) {k : Nat} (n : Nat)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    (issuePost s ws n).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
  rw [issuePost_pc, hpc, pc_add]

theorem post_ready {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) (hr : Ready s) :
    Ready (issuePost s (.clearError :: ws) n) := by
  have hm := post_mode n h (s := s)
  refine ⟨by rw [hm]; exact hr.1, ?_, by rw [post_iss n h]; exact hr.3⟩
  have := hr.2
  simp only [WaveState.gprIdxEn] at this ⊢
  rw [hm]
  exact this

theorem post_execMask {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) :
    (issuePost s (.clearError :: ws) n).execMask = s.execMask := by
  simp only [WaveState.execMask, post_exec n h]

theorem post_wmView (s : WaveState cfg) (ws : List Write) (n : Nat) :
    (issuePost s ws n).vgprWriteMaskView = s.vgprWriteMaskView := by
  simp only [WaveState.vgprWriteMaskView, post_wm]

/-- `EXEC & vgpr_write_mask` after a data-cell issue. -/
theorem post_active {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) :
    (issuePost s (.clearError :: ws) n).execMask &&&
        (issuePost s (.clearError :: ws) n).vgprWriteMaskView =
      s.execMask &&& s.vgprWriteMaskView := by
  rw [post_execMask n h, post_wmView]

/-- The word one write stores, when no later write touches it. -/
theorem post_word {s : WaveState cfg} (x : Cell) (v : BitVec 32) (ws : List Write) (n : Nat)
    (hb : x.InBounds cfg) (hx : Loc.cell x ∉ writeSet ws) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s (.clearError :: .word x v :: ws) n).readCell x = v := by
  rw [post_read _ n h1 h2, applyWrites_cons, readCell_applyWrites hx, applyWrite_word]
  exact WaveState.readCell_writeCell_self _ hb _

theorem post_scc {s : WaveState cfg} (ws : List Write) (c : Bool) (n : Nat) :
    (issuePost s (.clearError :: (ws ++ writeSccW c)) n).readScc = c := by
  show ((issuePost s (.clearError :: (ws ++ writeSccW c)) n).readCell .status).getLsbD 0 = c
  rw [post_read _ n (by decide) (by decide), applyWrites_append]
  exact readScc_applyWrite_writeScc _ c

theorem post_vccMask {s : WaveState cfg} (v : BitVec 64) (n : Nat) :
    (issuePost s (.clearError :: setVccRawW cfg v) n).vccMask = v := by
  have hlo : (issuePost s (.clearError :: setVccRawW cfg v) n).readCell .vccLo =
      ((pre s).setVccRaw v).readCell .vccLo := by
    rw [post_read _ n (by decide) (by decide), applyWrites_setVccRawW]
  have hhi : (issuePost s (.clearError :: setVccRawW cfg v) n).readCell .vccHi =
      ((pre s).setVccRaw v).readCell .vccHi := by
    rw [post_read _ n (by decide) (by decide), applyWrites_setVccRawW]
  have hraw : (issuePost s (.clearError :: setVccRawW cfg v) n).vccRaw =
      ((pre s).setVccRaw v).vccRaw := by
    simp only [WaveState.vccRaw]
    exact congr (congrArg pack hhi) hlo
  simp only [WaveState.vccMask, hraw, WaveState.vccRaw_setVccRaw]
  exact BitVec.and_allOnes

/-- VGPR `r` lane `l` after an issue that writes `F` on the lanes of `m`. -/
theorem post_vgpr {s : WaveState cfg} (r : Nat) (m : BitVec 64) (F : Nat → BitVec 32) (n : Nat)
    (hr : r < cfg.vgprBlock) {l : Nat} (hl : l < 64) :
    (issuePost s (.clearError :: vWrites r m F (List.range 64)) n).readCell (.vgpr r l) =
      if m.getLsbD l then F l else s.readCell (.vgpr r l) := by
  rw [post_read _ n (by simp) (by simp), readCell_vWrites _ r m F hr hl, pre_read]

/-- Another cell after a VGPR `r` issue. -/
theorem post_vgpr_other {s : WaveState cfg} {r : Nat} {m : BitVec 64} {F : Nat → BitVec 32}
    {n : Nat} {x : Cell} (hx : ∀ l, x ≠ .vgpr r l) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s (.clearError :: vWrites r m F (List.range 64)) n).readCell x = s.readCell x :=
  post_cell (fun h => by
    obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
    exact hx l (Loc.cell.inj he)) h1 h2

end RjIsa.Logic.Examples.V5
