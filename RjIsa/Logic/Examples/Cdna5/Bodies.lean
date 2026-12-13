-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.Perm
import RjIsa.Logic.CfgDecide

/-!
# V5 case studies on gfx1250: bodies and issue steps

The locked bodies of `v_mov_b32_e32 v0, s0` (`body_mov`), `s_delay_alu` (`body_delay`) and
`v_permlane16_b32`/`v_permlanex16_b32 v0, v0, s1, s2` (`body_perm`) on a `Ready` wave, and their
issue steps on `Logic.Cdna5.aluMachine` (`step_of`; `ready_post`: VGPR-lane writes keep `Ready`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.Cdna5

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP execRawP vgprWriteMaskP readLoc applyWrites writeSet
  getCell_run readLoc_applyWrites readCell_applyWrites applyWrites_frame)
open RjIsa.Logic.WavePilot (PcLoc)

/-! ## EXEC on a wave32 -/

theorem execOf_eq (s : WaveState cfg) :
    execOf s = pack (s.readCell .execHi) (s.readCell .execLo) &&& (cfg).laneMask := by
  simp only [execOf, execMaskP, execRawP, Rd.run_map, Rd.run_bind, getCell_run, Rd.run_pure']

theorem execOf_lt (s : WaveState cfg) : (execOf s).toNat < 2 ^ 32 := by
  rw [execOf_eq, BitVec.toNat_and, WaveConfig.gfx1250With_laneMask]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem execOf_ge (s : WaveState cfg) {l : Nat} (hl : 32 ≤ l) : (execOf s).getLsbD l = false := by
  rw [execOf_eq, BitVec.getLsbD_and]
  have : (cfg).laneMask.getLsbD l = false := by
    by_cases h64 : l < 64
    · have key : ∀ k < 64, 32 ≤ k → (cfg).laneMask.getLsbD k = false := by cfg_decide
      exact key l h64 hl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  rw [this, Bool.and_false]

theorem setWidth_ne {e : BitVec 64} (he : e.toNat < 2 ^ 32) (h0 : e ≠ 0) : e.setWidth 32 ≠ 0#32 := by
  intro h
  apply h0
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt he] at this
  simpa using this

theorem setWidth_getLsbD {e : BitVec 64} {l : Nat} (hl : l < 32) :
    (e.setWidth 32).getLsbD l = e.getLsbD l := by
  simp [hl]

/-! ## Glue helpers -/

theorem bm15 : ((15 : BitVec 4) == 15) = true := rfl

theorem failed_nil : failed ([] : List Write) = false := rfl

theorem srcInput32BytesP_F (src : Src) (e : BitVec 64) (g : RjIsa.Operand.Loc → BitVec 64) :
    (srcInput32BytesP cfg src e 15).run g = (srcInput32P cfg src e).run g := by
  simp [srcInput32BytesP]

theorem callMirror_ok {name : String} {m : RjArith.Mirror} {f : RjArith.Frame} {o : RjArith.MirrorOut}
    (h : m f = .ok o) (g : RjIsa.Operand.Loc → BitVec 64) :
    (ExceptT.run (callMirror name m f)).run g = .ok (some o) := by
  simp [callMirror, h]

/-- A non-SALU locked body is its body (no TTMP SCC restore). -/
theorem lockedBody_run {f : Cdna5.Form} (hs : f.isSalu = false) (i : Cdna5.Inst) (body : Body)
    {g : RjIsa.Operand.Loc → BitVec 64} {r : Result} (h : (ExceptT.run body).run g = .ok r) :
    (ExceptT.run (Step.Cdna5.lockedBody f i body)).run g = .ok r := by
  simp only [Step.Cdna5.lockedBody, hs, run_bindX, run_liftRd,
    RjIsa.Verify.Cdna5Wmma.preserveSccP_valu5, Bool.false_eq_true, ↓reduceIte, run_pureX,
    List.append_nil, h]

theorem writeLanes32P_vD0 {s : WaveState cfg} (hb : s.vgprMsbMode = 0) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    (writeLanes32P cfg vD0 lanes vals).run (readLoc s) =
      vWrites 0 (lanes &&& s.vgprWriteMaskView) vals (List.range 32) :=
  writeLanesAux_vD0 hb lanes vals _

theorem writeLanesBytesP_vD0 {s : WaveState cfg} (hb : s.vgprMsbMode = 0) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    (Glue.Cdna5.writeLanesBytesP cfg vD0 lanes vals 15).run (readLoc s) =
      vWrites 0 (lanes &&& s.vgprWriteMaskView) vals (List.range 32) := by
  simp only [Glue.Cdna5.writeLanesBytesP, show ((15 : BitVec 4) == 0xF) = true from rfl,
    Bool.true_or, ↓reduceIte]
  exact writeLanes32P_vD0 hb lanes vals

/-! ## `v_mov_b32_e32 v0, s0` -/

section
variable {s : WaveState cfg}

theorem Ready.wmEq (h : Ready s) : execOf s &&& s.vgprWriteMaskView = execOf s := by
  apply BitVec.eq_of_getLsbD_eq
  intro l _
  rw [BitVec.getLsbD_and]
  cases he : (execOf s).getLsbD l
  · rfl
  · simp [h.wm l he]

/-- The writes of the move: `s0` on the lanes of `EXEC & vgpr_write_mask` of `v0`. -/
def movWrites (s : WaveState cfg) : List Write :=
  vWrites 0 (execOf s &&& s.vgprWriteMaskView) (fun _ => s.readCell (.sgpr 0)) (List.range 32)

/-- `execute_unary32` of the move: `s0` on the lanes of `EXEC & vgpr_write_mask`. -/
theorem exec_mov (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s) :
    (ExceptT.run (Glue.Cdna5.executeUnary32 cfg "rj_arith_v_mov_b32_w32"
      RjArith.Api.rj_arith_v_mov_b32_w32 (cfg).arithmeticFlags 0 vD0 { o := sS0 } 0xF 0xF)).run
        (readLoc s) = .ok { writes := movWrites s } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : movWrites s = [] := vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold Glue.Cdna5.executeUnary32
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_of sS0 (readLoc s) (fun _ => s.readCell (.sgpr 0))
      (readLane_sS0 s) (execOf s)
    generalize hva : (srcInput32P cfg { o := sS0 } (execOf s)).run (readLoc s) = va at hw1 hw2
    obtain ⟨va, wa⟩ := va
    simp only at hw1 hw2
    subst hw1
    generalize hD : (Glue.Cdna5.bulkWritableP cfg vD0 1).run (readLoc s) = D
    have hx : (if D then execOf s &&& s.vgprWriteMaskView else execOf s) = execOf s := by
      cases D <;> simp [hwm]
    have hm := mov_mirror (execOf s) zeroLanes va (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    unfold Glue.Cdna5.executeUnary32 Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, srcInput32BytesP_F,
      hva, failed_nil, hD, RjIsa.Operand.vgprWriteMaskP_run_state, hx, Bool.not_false,
      Rd.run_pure', run_pureX, bm15, Bool.true_and, Bool.true_or, Option.getD_none]
    rw [callMirror_ok hm]
    have hws : (if D = true then writeLanes32P cfg vD0 (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => (vgprOf32 va)[i])) "d")
      else Glue.Cdna5.writeLanesBytesP cfg vD0 (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => (vgprOf32 va)[i])) "d") 15).run (readLoc s) = movWrites s := by
      have hv : vWrites 0 (execOf s &&& s.vgprWriteMaskView)
          (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
            (vgprOf32 zeroLanes) fun i => (vgprOf32 va)[i])) "d") (List.range 32) = movWrites s := by
        rw [movWrites]
        apply vWrites_congr
        intro l hl hm
        have hl' : l < 32 := List.mem_range.mp hl
        have he : (execOf s).getLsbD l = true := by
          rw [BitVec.getLsbD_and] at hm
          exact (Bool.and_eq_true _ _ ▸ hm).1
        rw [outLane_out1, lane_mapExec _ _ _ hl', setWidth_getLsbD hl', he, ← hw2 l hl' he]
        simp [vgprOf32]
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vD0 hb]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vD0 hb]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

/-- The move's form. -/
abbrev fMov : Cdna5.Form := Vint.specForm Families.Cdna5.Gen.VintAlu.c292

theorem forms_mov : Table.forms5 dMov.cls = some fMov := by rfl

/-- The locked body of the move on a `Ready` wave. -/
theorem body_mov (h : Ready s) :
    (ExceptT.run (Step.Cdna5.lockedBody fMov (Step.Cdna5.instOfDecoded dMov)
      (Vint.specBody Families.Cdna5.Gen.VintAlu.c292 cfg (Step.Cdna5.instOfDecoded dMov)))).run
        (readLoc s) = .ok { writes := movWrites s } := by
  apply lockedBody_run rfl
  rw [RjIsa.Verify.Cdna5Vint.specBody_off_modifier _ _ _ rfl, srcs_mov, dsts_mov]
  exact exec_mov h.bank h.wmEq

/-! ## `s_delay_alu` -/

/-- The delay's form. -/
abbrev fDelay : Cdna5.Form :=
  Families.Cdna5.Sctrl.bodyForm "s_delay_alu" fun _ _ => Glue.Cdna5.ScalarCtrl.emptyBody

theorem forms_delay : Table.forms5 dDelay.cls = some fDelay := by rfl

theorem dsts_delay : (Step.Cdna5.instOfDecoded dDelay).dsts = [] := by rfl

/-- The locked body of the delay: no writes. -/
theorem body_delay (g : RjIsa.Operand.Loc → BitVec 64) :
    (ExceptT.run (Step.Cdna5.lockedBody fDelay (Step.Cdna5.instOfDecoded dDelay)
      Glue.Cdna5.ScalarCtrl.emptyBody)).run g = .ok { writes := [] } := by
  simp only [Step.Cdna5.lockedBody, dsts_delay, run_bindX, run_liftRd]
  rfl
end

/-! ## The issue step -/

/-- A VGPR-only write list. -/
def VgprW (ws : List Write) : Prop := ∀ x ∈ writeSet ws, ∃ r l, x = .cell (.vgpr r l)

theorem vgprW_vWrites (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32) (ls : List Nat) :
    VgprW (vWrites r m f ls) := fun _ hx => by
  obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites hx
  exact ⟨r, l, he⟩

theorem vgprW_nil : VgprW [] := fun _ hx => by simp [writeSet] at hx

/-- A covered ALU class at a fetched window, neither a trap, a code end, an indirect PC write nor
an `S_SET_VGPR_MSB`, whose locked body runs the VGPR writes `ws`. -/
theorem step_of {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} {ws : List Write} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hmem : Machine.Cdna5.isMemClass d.cls = false) (hcv : cuValueClass d.cls = false)
    (hf : Table.forms5 d.cls = some f) (htrap : f.softwareTrap = false)
    (hend : f.codeEnd = false) (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false)
    (hk : f.kernel = .body bd) (hub : d.cls ∉ Step.Cdna5.misalignedClasses)
    (hsz : d.words.size = n)
    (hb : (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
      (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok { writes := ws })
    (hv : VgprW ws) (hnf : failed ws = false) :
    (aluMachine cfg).step b code s = .next (issuePost s ws n) := by
  have hpc : ∀ x ∈ writeSet ws, ¬ PcLoc x := by
    intro x hx hp
    obtain ⟨r, l, rfl⟩ := hv x hx
    rcases hp with h | h <;> cases h
  have hst : RjIsa.Operand.Loc.cell .status ∉ writeSet ws := fun hx => by
    obtain ⟨r, l, h⟩ := hv _ hx
    cases h
  have hstat : (applyWrites (issuePre s) ws).status = s.status :=
    (readCell_applyWrites (x := .status) hst).trans (readCell_issuePre s .status)
  have hiss : Step.issuable (issuePost s ws n) = true := by
    rw [issuable_issuePost n (by rw [hstat]) (by rw [hstat]) (by rw [hstat])]
    exact hr.iss
  have hi := issue_alu (c := cfg) (table := Table.forms5) (r := { writes := ws }) rfl hd hf htrap
    hend hind hmsb hk hub hsz hb rfl hnf rfl hpc hiss
  rw [Wave.machine_step hfetch]
  show aluStep cfg Table.forms5 w s = _
  have hpl : plainIssue cfg Table.forms5 w s (issuePost s ws n) = true := by
    unfold plainIssue
    rw [show Machine.Cdna5.decode w = .ok (d, n) from hd, hi]
    simp only [hmem, hcv, Bool.not_false, Bool.and_true, issuePost_sleep, issuePost_cu,
      issuePost_trap, hr.pend, beq_self_eq_true]
    rfl
  unfold aluStep issueStep
  rw [hi]
  simp only [Bool.false_eq_true, ↓reduceIte, hiss, bne_self_eq_false, hpl]

/-- A cell other than a VGPR and the PC keeps its value across VGPR-only writes. -/
theorem post_other {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : VgprW ws) {x : Cell}
    (hx : ∀ r l, x ≠ .vgpr r l) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = s.readCell x :=
  readCell_issuePost_of s ws n (fun hm => by
    obtain ⟨r, l, he⟩ := hv _ hm
    exact hx r l (RjIsa.Operand.Loc.cell.inj he)) h1 h2

theorem execOf_post {s : WaveState cfg} {ws : List Write} (n : Nat) (hv : VgprW ws) :
    execOf (issuePost s ws n) = execOf s := by
  rw [execOf_eq, execOf_eq, post_other n hv (x := .execHi) (fun _ _ => by simp) (by simp) (by simp),
    post_other n hv (x := .execLo) (fun _ _ => by simp) (by simp) (by simp)]

/-- Lane `l < 32` of `v0` after the writes `vWrites 0 m f`. -/
theorem post_v0 (s : WaveState cfg) (m : BitVec 64) (f : Nat → BitVec 32) (n : Nat) {l : Nat}
    (hl : l < 32) :
    (issuePost s (vWrites 0 m f (List.range 32)) n).readCell (.vgpr 0 l) =
      if m.getLsbD l then f l else s.readCell (.vgpr 0 l) := by
  rw [readCell_issuePost _ _ _ (by simp) (by simp), readCell_vWrites _ 0 m f (by cfg_decide) hl,
    readCell_issuePre]

/-- VGPR-only writes keep `Ready`. -/
theorem ready_post {s : WaveState cfg} {ws : List Write} (n : Nat) (hr : Ready s) (hv : VgprW ws) :
    Ready (issuePost s ws n) := by
  have hst : RjIsa.Operand.Loc.cell .status ∉ writeSet ws := fun hx => by
    obtain ⟨r, l, h⟩ := hv _ hx
    cases h
  have hstat : (applyWrites (issuePre s) ws).status = s.status :=
    (readCell_applyWrites (x := .status) hst).trans (readCell_issuePre s .status)
  have hmode : (issuePost s ws n).mode = s.mode :=
    post_other n hv (x := .mode) (fun _ _ => by simp) (by simp) (by simp)
  have hwm : (issuePost s ws n).vgprWriteMask = s.vgprWriteMask :=
    (applyWrites_frame (issuePre s) ws).2.1
  refine ⟨?_, ?_, fun l hl => ?_, ?_⟩
  · rw [issuable_issuePost n (by rw [hstat]) (by rw [hstat]) (by rw [hstat])]
    exact hr.iss
  · simp only [WaveState.vgprMsbMode, hmode]
    exact hr.bank
  · rw [execOf_post n hv] at hl
    simp only [WaveState.vgprWriteMaskView, hwm]
    exact hr.wm l hl
  · rw [issuePost_trap]
    exact hr.pend

theorem step_mov {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (dMov, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (movWrites s) 1) :=
  step_of (bd := Vint.specBody Families.Cdna5.Gen.VintAlu.c292) hr hfetch hd rfl rfl forms_mov
    rfl rfl rfl rfl rfl (by decide) rfl (body_mov hr) (vgprW_vWrites _ _ _ _)
    (failed_vWrites _ _ _ _)

theorem step_delay {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (dDelay, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s [] 1) :=
  step_of (bd := fun _ _ => Glue.Cdna5.ScalarCtrl.emptyBody) hr hfetch hd rfl rfl forms_delay
    rfl rfl rfl rfl rfl (by decide) rfl (body_delay _) vgprW_nil rfl

end RjIsa.Logic.Examples.Cdna5
