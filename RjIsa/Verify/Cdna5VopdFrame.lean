-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Base
import RjIsa.Verify.Cdna5Vopd
import RjIsa.Verify.ExecVfp

/-!
# V1 write frame of the cdna5 VOPD family

`Glue.Cdna5.Vopd.pair` (the body of the single class `VOPD`, VOPDXY and VOPD3, 32- and 64-bit
slots) writes only `VopdCell c g exec`: VGPR words of lanes in `EXEC & vgpr_write_mask`
(`LaneCell`) and TRAPSTS. The slot reads (`vectorInput32P`, the VOPD `vectorInput64P`, the
`v_dual_cndmask_b32` condition from VCC or an SGPR pair) write nothing; each commit
(`writeLanes32P` or the per-lane `writeLane64P` loop) writes lanes of `exec &&& wm`; the merged
FP status goes to TRAPSTS. At the callback boundary of `Table.forms5` this gives
`vopd_unchanged`, `vopd_inactive`, `vopd_scalar_unchanged` and `vopd_scc_vcc_exec` through
`Cdna5V1.boundary_unchanged`.
-/

namespace RjIsa.Verify.Cdna5VopdFrame

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vopd
open RjIsa.Exec.VfpVerify (FrameOKW FrameOK NoLocs FrameOK.nil)
open RjIsa.Verify.Cdna5V1
open RjIsa.Verify.Cdna5Wmma (readLane64P_locs5)

variable {c : WaveConfig}

theorem vectorInput64P_go_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd) (exec : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((Glue.Cdna5.Vopd.vectorInput64P.go c o exec ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    simp only [Glue.Cdna5.Vopd.vectorInput64P.go, Rd.run_bind, Rd.run_pure', run_ite, snd_ite,
      writeSet_ite, writeSet_append, vectorInput64P_go_locs c o exec g ls, List.append_nil,
      readLane64P_locs5, Exec.writeSet_nil, ite_self]

theorem vectorInput64P_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd) (exec : BitVec 64)
    (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.Vopd.vectorInput64P c o exec).run g).2 = [] := by
  unfold Glue.Cdna5.Vopd.vectorInput64P
  split
  · rfl
  · exact vectorInput64P_go_locs c o exec g _

instance (o : Operand.Cdna5.Opnd) (exec : BitVec 64) :
    NoLocs (Operand.Cdna5.vectorInput32P c o exec) := ⟨vectorInput32P_locs5 c o exec⟩
instance (o : Operand.Cdna5.Opnd) (exec : BitVec 64) :
    NoLocs (Glue.Cdna5.Vopd.vectorInput64P c o exec) := ⟨vectorInput64P_locs c o exec⟩

theorem call_writes {name : String} {m : RjArith.Mirror} {flags mods exec : BitVec 64}
    {status : BitVec 32} {ops : List (String × RjArith.Operand)} {reads : List Write}
    {g : Loc → BitVec 64} {a : List Write × Option RjArith.MirrorOut}
    (h : (ExceptT.run (call name m flags mods exec status ops reads)).run g = .ok a) :
    a.1 = reads := by
  unfold call at h
  simp only [run_bindX] at h
  split at h
  · simp only [run_pureX, Except.ok.injEq] at h
    rw [← h]
  · cases h

theorem call_frame {g : Loc → BitVec 64} {P : Loc → Prop} {name : String} {m : RjArith.Mirror}
    {flags mods exec : BitVec 64} {status : BitVec 32} {ops : List (String × RjArith.Operand)}
    {reads : List Write} (hr : ∀ x ∈ writeSet reads, P x) :
    FrameOKW g P (call name m flags mods exec status ops reads) Prod.fst := by
  intro a ha
  rw [call_writes ha]
  exact hr

theorem cnd_locs (c : WaveConfig) (s : Slot) (g : Loc → BitVec 64) :
    writeSet ((if s.usesVcc then (fun m => (m, ([] : List Write))) <$> vccMaskP c
      else Operand.Cdna5.readWaveMaskScalarP c s.src2).run g).2 = [] := by
  split
  · simp only [Rd.run_map]; rfl
  · exact readWaveMaskScalarP_locs5 c s.src2 g

theorem runSlot_frame (c : WaveConfig) (s : Slot) (exec : BitVec 64) (status : BitVec 32)
    (g : Loc → BitVec 64) :
    FrameOKW g (fun _ => False) (Glue.Cdna5.Vopd.runSlot c s exec status) Prod.fst := by
  unfold Glue.Cdna5.Vopd.runSlot
  apply FrameOKW.bind_liftRd
  dsimp only
  repeat' first
    | with_reducible apply FrameOKW.ite
    | (with_reducible apply FrameOKW.bind_read; intro _ _ _)
    | (with_reducible refine FrameOKW.bind_read' (cnd_locs c s g) ?_; intro _ _ _)
    | (with_reducible apply call_frame; simp_all [writeSet_append])
    | (with_reducible apply FrameOKW.pure; simp [writeSet, Write.locs])
    | (with_reducible dsimp only)

theorem runSlot_locs (c : WaveConfig) (s : Slot) (exec : BitVec 64) (status : BitVec 32)
    (g : Loc → BitVec 64) {a : List Write × Option RjArith.MirrorOut}
    (h : (ExceptT.run (Glue.Cdna5.Vopd.runSlot c s exec status)).run g = .ok a) :
    writeSet a.1 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact runSlot_frame c s exec status g a h

/-! ## Commit and the dual-issue body -/

theorem bind_run {α β : Type} {g : Loc → BitVec 64} {P : Loc → Prop} {ws : β → List Write}
    {x : BodyM α} {f : α → BodyM β}
    (h : ∀ a, (ExceptT.run x).run g = .ok a → FrameOKW g P (f a) ws) :
    FrameOKW g P (x >>= f) ws := by
  intro r hr
  rw [run_bindX] at hr
  split at hr
  · next a ha => exact h a ha r hr
  · cases hr

theorem ws_error (e : ExecError) : writeSet [Write.error e] = [] := rfl

theorem ws_ite_error {q : Prop} [Decidable q] (e : ExecError) :
    writeSet (if q then [] else [Write.error e]) = [] := by
  split <;> rfl

theorem commit_go_frame (c : WaveConfig) (s : Slot) (mask : BitVec 64) (out : RjArith.MirrorOut)
    (g : Loc → BitVec 64) :
    ∀ ls, ∀ x ∈ writeSet ((Glue.Cdna5.Vopd.commit.go c s mask out ls).run g), LaneCell c g mask x
  | [] => by
    intro x hx
    simp [Glue.Cdna5.Vopd.commit.go, Rd.run_pure'] at hx
  | l :: ls => by
    intro x hx
    simp only [Glue.Cdna5.Vopd.commit.go] at hx
    split at hx
    · next hl =>
      simp only [Rd.run_bind, Rd.run_pure', writeSet_append, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [writeSet, List.mem_flatMap] at hx
        obtain ⟨w, hw, hxw⟩ := hx
        obtain ⟨r, rfl, hm⟩ := writeLane64P_lane5 g s.dst l _ w hw x hxw
        exact ⟨r, l, rfl, hl, hm⟩
      · exact commit_go_frame c s mask out g ls x hx
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hx
      exact commit_go_frame c s mask out g ls x hx

/-- A slot commit writes only VGPR words of lanes in `mask` and the VGPR write mask (32-bit:
`writeLanes32P`; 64-bit: one `writeLane64P` per lane of `mask`). -/
theorem commit_frame (c : WaveConfig) (s : Slot) (mask : BitVec 64) (out : RjArith.MirrorOut)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((Glue.Cdna5.Vopd.commit c s mask out).run g), LaneCell c g mask x := by
  unfold Glue.Cdna5.Vopd.commit
  split
  · exact commit_go_frame c s mask out g _
  · exact writeLanes32P_frame5 c s.dst mask _ g

/-- The VOPD write frame on `g` with EXEC mask `exec`: a VGPR word of a lane in `exec` and the
VGPR write mask, or TRAPSTS (the FP status both slots raised). -/
def VopdCell (c : WaveConfig) (g : Loc → BitVec 64) (exec : BitVec 64) (x : Loc) : Prop :=
  LaneCell c g exec x ∨ x = .cell .trapsts

theorem commit_mem {s : Slot} {exec wm : BitVec 64} {out : RjArith.MirrorOut}
    {g : Loc → BitVec 64} {x : Loc}
    (hx : x ∈ writeSet ((Glue.Cdna5.Vopd.commit c s (exec &&& wm) out).run g)) :
    VopdCell c g exec x :=
  Or.inl (laneCell_and_left (commit_frame c s _ out g x hx))

/-- `execute_dual_pair`: the slot reads write nothing, both commits write only lanes of
`exec &&& vgpr_write_mask`, and the status merge writes only TRAPSTS. -/
theorem dualPair_frame (c : WaveConfig) (words : Array (BitVec 32)) (exec : BitVec 64)
    (g : Loc → BitVec 64) :
    FrameOK g (VopdCell c g exec) (Glue.Cdna5.Vopd.dualPair c words exec) := by
  unfold Glue.Cdna5.Vopd.dualPair
  generalize Glue.Cdna5.Vopd.slots words = p
  obtain ⟨sx, sy⟩ := p
  dsimp only
  apply FrameOKW.bind_liftRd
  apply FrameOKW.ite
  · exact FrameOKW.pure (by simp)
  apply bind_run
  rintro ⟨wx, ox⟩ hrx
  have hwx := runSlot_locs c sx exec 0 g hrx
  rcases ox with _ | outX <;> dsimp only
  · exact FrameOKW.pure (by simp only [writeSet_append, hwx, ws_ite_error]; simp)
  apply bind_run
  rintro ⟨wy, oy⟩ hry
  have hwy := runSlot_locs c sy exec _ g hry
  rcases oy with _ | outY <;> dsimp only
  · exact FrameOKW.pure (by simp only [writeSet_append, hwx, hwy, ws_ite_error]; simp)
  apply FrameOKW.ite
  · exact FrameOKW.pure (by simp only [writeSet_append, hwx, hwy]; simp)
  apply FrameOKW.bind_liftRd
  apply FrameOKW.ite
  · refine FrameOKW.pure fun x hx => ?_
    simp only [writeSet_append, hwx, hwy, List.nil_append] at hx
    exact commit_mem hx
  apply FrameOKW.bind_liftRd
  apply FrameOKW.ite
  · refine FrameOKW.pure fun x hx => ?_
    simp only [writeSet_append, hwx, hwy, List.nil_append, List.mem_append] at hx
    rcases hx with hx | hx <;> exact commit_mem hx
  · refine FrameOKW.pure fun x hx => ?_
    simp only [writeSet_append, hwx, hwy, List.nil_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact commit_mem hx
    · exact commit_mem hx
    · exact Or.inr (VfpVerify.trapsts_mem hx)

/-- The VOPD body (`pair`): wave64 writes only an error; wave32 runs `dualPair` with the EXEC
mask it reads. -/
theorem pair_frame (c : WaveConfig) (words : Array (BitVec 32)) (g : Loc → BitVec 64) :
    FrameOK g (VopdCell c g ((execMaskP c).run g)) (Glue.Cdna5.Vopd.pair c words) := by
  unfold Glue.Cdna5.Vopd.pair
  apply FrameOKW.ite
  · exact FrameOKW.pure (by simp only [ws_error]; simp)
  apply FrameOKW.bind_liftRd
  try dsimp only
  apply bind_run
  intro r hr
  exact FrameOKW.pure (dualPair_frame c words _ g r hr)

/-- The family's body (`Hand.Cdna5.vopd`). -/
theorem vopd_frame (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) :
    FrameOK g (VopdCell c g ((execMaskP c).run g)) (Hand.Cdna5.vopd c i.words) :=
  pair_frame c i.words g

/-- The V1 frame for every class of the family (one class, `VOPD`). -/
theorem classes_frame : ∀ k ∈ Families.Cdna5.Vopd.classes, ∃ f b,
    Families.Cdna5.Vopd.table k = some f ∧ f.kernel = .body b ∧
    ∀ (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run (b c i)).run g = .ok r →
        ∀ x ∈ writeSet r.writes, VopdCell c g ((execMaskP c).run g) x := by
  intro k hk
  have h0 : k = 0 := by simpa [Families.Cdna5.Vopd.classes] using hk
  subst h0
  exact ⟨_, _, rfl, rfl, fun c i g => vopd_frame c i g⟩

/-! ## The callback boundary of `Table.forms5` -/

/-- At the callback boundary, a VOPD class changes only VGPR words of lanes in EXEC and the VGPR
write mask, and TRAPSTS: every other cell keeps its value. -/
theorem vopd_unchanged {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    (hk : i.cls ∈ Families.Cdna5.Vopd.classes) (hf : Families.Cdna5.Vopd.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ¬ VopdCell c (readLoc s) s.execMask (.cell x)) : t.readCell x = s.readCell x := by
  have hf5 : Table.forms5 i.cls = some f := by
    rw [Table.forms5_of_family (t := Families.Cdna5.Vopd.table) (by simp [Table.families5]) hk, hf]
  have h0 : i.cls = 0 := by simpa [Families.Cdna5.Vopd.classes] using hk
  rw [h0] at hf
  simp only [Families.Cdna5.Vopd.table, Option.some.injEq] at hf
  subst hf
  rw [← Vint.execMaskP_readLoc] at hx
  exact boundary_unchanged (b := fun c i => Hand.Cdna5.vopd c i.words) hf5 rfl rfl rfl _
    (fun r hr => vopd_frame c i (readLoc s) r hr) h hx

/-- At the callback boundary, a lane outside `EXEC & vgpr_write_mask` keeps every VGPR. -/
theorem vopd_inactive {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    (hk : i.cls ∈ Families.Cdna5.Vopd.classes) (hf : Families.Cdna5.Vopd.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {l : Nat}
    (hl : (s.execMask &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l = false) (reg : Nat) :
    t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  refine vopd_unchanged hk hf h ?_
  rintro (⟨reg', l', hx, he, hm⟩ | hx)
  · simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    rw [vgprWriteMaskP_run, BitVec.getLsbD_and, he, hm] at hl
    cases hl
  · cases hx

/-- At the callback boundary, every cell other than a VGPR word and TRAPSTS keeps its value. -/
theorem vopd_scalar_unchanged {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Form} (hk : i.cls ∈ Families.Cdna5.Vopd.classes)
    (hf : Families.Cdna5.Vopd.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ∀ r l, x ≠ .vgpr r l) (ht : x ≠ .trapsts) : t.readCell x = s.readCell x :=
  vopd_unchanged hk hf h (by
    rintro (⟨r, l, hxx, -⟩ | hxx)
    · simp only [Loc.cell.injEq] at hxx
      exact hx r l hxx
    · simp only [Loc.cell.injEq] at hxx
      exact ht hxx)

/-- SCC (STATUS), VCC and EXEC are unchanged at the callback boundary: `v_dual_cndmask_b32`
only reads VCC (or its SGPR pair) and no slot writes a scalar. -/
theorem vopd_scc_vcc_exec {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Form} (hk : i.cls ∈ Families.Cdna5.Vopd.classes)
    (hf : Families.Cdna5.Vopd.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    t.readCell .status = s.readCell .status ∧
      (∀ hi, t.readCell (c.vccCell hi) = s.readCell (c.vccCell hi)) ∧
      t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi := by
  refine ⟨vopd_scalar_unchanged hk hf h (by intro r l hx; cases hx) (by intro hx; cases hx),
    fun hi => vopd_scalar_unchanged hk hf h ?_ ?_,
    vopd_scalar_unchanged hk hf h (by intro r l hx; cases hx) (by intro hx; cases hx),
    vopd_scalar_unchanged hk hf h (by intro r l hx; cases hx) (by intro hx; cases hx)⟩
  · intro r l hx
    unfold WaveConfig.vccCell at hx
    split at hx
    · cases hx
    · split at hx <;> cases hx
  · intro hx
    unfold WaveConfig.vccCell at hx
    split at hx
    · cases hx
    · split at hx <;> cases hx

end RjIsa.Verify.Cdna5VopdFrame
