-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Pilot

/-!
# Glue facts for the V5 case studies (gfx950)

Functional specs of the operand layer and of the glue shapes the V5 regions run
(`RjIsa.Logic.Examples.V5`), on `WaveConfig.gfx950Full` with GPR indexing off. They extend the
pilot's specs (`RjIsa.Verify.ExecPilot`, `RjIsa.Logic.Examples.Pilot`) from `v0` and `s0` to any
VGPR, SGPR or inline-constant operand.

* Operands: a VGPR source reads its cell in every lane (`readLane_vgpr`); a source whose lane read
  is uniform reads the same value through the VALU input loop (`vectorInput32P_uniform`); a VGPR
  destination writes the lanes of `lanes & vgpr_write_mask` (`writeLanes_vgpr`, as `vWrites`), and
  a state after `vWrites` reads back lane by lane (`readCell_vWrites`).
-/

namespace RjIsa.Verify.V5

open RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot

/-- The configuration of the case studies. -/
abbrev cfg : WaveConfig := WaveConfig.gfx950Full

/-! ## Operands -/

/-- A VGPR source (any VALU source type naming a VGPR) reads its cell in every lane. -/
theorem readLane_vgpr {s : WaveState cfg} (hg : s.gprIdxEn = false) (o : Opnd) {r : Nat}
    (l : Nat) (hdel : o.delegate = none) (hrv : o.readsValue = true)
    (hv : resolvedVgprOffset o.type o.ev = some r)
    (hrm : remappedValuSource cfg o r 1 = none) (hvr : validOperandVgprRange cfg r 1 = true)
    (ho : ownsVgpr cfg r 1 = true) :
    (readLane32P cfg o l).run (readLoc s) = (s.readCell (.vgpr r l), []) := by
  simp only [readLane32P, simdVgprBaseP, hdel, Option.isSome_none, Bool.and_false, hrv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
    Rd.run_bind, Rd.run_map, Examples.Pilot.gprIdx_off hg, hrm, hvr, readLaneExecP, noW,
    readVgprP, ho, getCell_run]

/-- The VALU input loop over a source whose lane read is `f l` without writes. -/
theorem readLanesP_uniform (o : Opnd) (g : Loc → BitVec 64) (f : Nat → BitVec 32)
    (h : ∀ l, (readLane32P cfg o l).run g = (f l, [])) (lanes : BitVec 64) : ∀ ls : List Nat,
    ((Glue.readLanesP cfg o lanes ls).run g).2 = [] ∧
      ∀ k ∈ ls, lanes.getLsbD k = true → ((Glue.readLanesP cfg o lanes ls).run g).1 k = f k
  | [] => ⟨rfl, by simp⟩
  | l :: ls => by
    obtain ⟨ih1, ih2⟩ := readLanesP_uniform o g f h lanes ls
    by_cases hl : lanes.getLsbD l = true
    · simp only [Glue.readLanesP, Rd.run_bind, hl, ↓reduceIte, h, Rd.run_pure', ih1,
        List.nil_append, List.mem_cons]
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

/-- `VectorInput32` over a source whose lane read is `f l` without writes: no writes, and `f l` in
every lane of the mask. -/
theorem vectorInput32P_uniform (o : Opnd) (g : Loc → BitVec 64) (f : Nat → BitVec 32)
    (h : ∀ l, (readLane32P cfg o l).run g = (f l, [])) (exec : BitVec 64) :
    ∃ v, (Glue.vectorInput32P cfg o exec).run g = (v, []) ∧
      ∀ k < 64, exec.getLsbD k = true → v k = f k := by
  by_cases he : exec = 0
  · refine ⟨fun _ => 0, by simp [Glue.vectorInput32P, he], ?_⟩
    intro k _ hk
    simp [he] at hk
  · obtain ⟨h1, h2⟩ := readLanesP_uniform o g f h exec (List.range 64)
    refine ⟨((Glue.readLanesP cfg o exec (List.range 64)).run g).1, ?_, ?_⟩
    · have he' : (exec == 0) = false := by simpa using he
      simp only [Glue.vectorInput32P, he', Bool.false_eq_true, ↓reduceIte]
      rw [← h1]
    · intro k hk hl
      exact h2 k (List.mem_range.2 hk) hl

/-- Whole-word writes of `vals l` to lane `l` of VGPR `r`, for the lanes of `ls` in `m`. -/
def vWrites (r : Nat) (m : BitVec 64) (vals : Nat → BitVec 32) (ls : List Nat) : List Write :=
  ls.flatMap fun l => if m.getLsbD l then [.word (.vgpr r l) (vals l)] else []

theorem vWrites_cons (r : Nat) (m : BitVec 64) (vals : Nat → BitVec 32) (l : Nat) (ls : List Nat) :
    vWrites r m vals (l :: ls) =
      (if m.getLsbD l then [.word (.vgpr r l) (vals l)] else []) ++ vWrites r m vals ls := by
  simp [vWrites]

/-- A whole-word VGPR destination writes its cell in a lane of the VGPR write mask. -/
theorem writeLane_vgpr {s : WaveState cfg} (hg : s.gprIdxEn = false) (o : Opnd) {r : Nat}
    (hb : o.writeByteMask = 0xF) (hrv : o.readsValue = true)
    (hv : resolvedVgprOffset o.type o.ev = some r) (hvr : validOperandVgprRange cfg r 1 = true)
    (hw : o.writable = true) (ho : ownsVgpr cfg r 1 = true) (l : Nat) (v : BitVec 32) :
    (writeLane32P cfg o l v).run (readLoc s) =
      if s.vgprWriteMaskView.getLsbD l then [.word (.vgpr r l) v] else [] := by
  by_cases hl : s.vgprWriteMaskView.getLsbD l = true <;>
    simp only [writeLane32P, hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Rd.run_bind,
      simdVgprBaseP, Bool.false_and, hrv, Bool.not_true, hv, Rd.run_map,
      Examples.Pilot.gprIdx_off hg, hvr,
      vgprWriteMaskP_run_state, hl, Bool.not_false, writeLaneExecP, hw, writeVgprP, ho,
      Bool.and_true, Rd.run_pure']

/-- The lane loop of a whole-word VGPR destination. -/
theorem writeLanesAux_vgpr {s : WaveState cfg} (hg : s.gprIdxEn = false) (o : Opnd) {r : Nat}
    (hb : o.writeByteMask = 0xF) (hrv : o.readsValue = true)
    (hv : resolvedVgprOffset o.type o.ev = some r) (hvr : validOperandVgprRange cfg r 1 = true)
    (hw : o.writable = true) (ho : ownsVgpr cfg r 1 = true) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (ls : List Nat) :
    (writeLanesAux cfg o lanes vals ls).run (readLoc s) =
      vWrites r (lanes &&& s.vgprWriteMaskView) vals ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [vWrites_cons]
    by_cases hl : lanes.getLsbD l = true
    · simp only [writeLanesAux, hl, ↓reduceIte, Rd.run_bind, Rd.run_pure', ih,
        writeLane_vgpr hg o hb hrv hv hvr hw ho, BitVec.getLsbD_and, Bool.true_and]
    · simp only [writeLanesAux, hl, Bool.false_eq_true, ↓reduceIte, Rd.run_bind, Rd.run_pure', ih,
        BitVec.getLsbD_and, Bool.false_and, List.nil_append]

/-- `writeLanes32P` on a whole-word VGPR destination. -/
theorem writeLanes_vgpr {s : WaveState cfg} (hg : s.gprIdxEn = false) (o : Opnd) {r : Nat}
    (hb : o.writeByteMask = 0xF) (hrv : o.readsValue = true)
    (hv : resolvedVgprOffset o.type o.ev = some r) (hvr : validOperandVgprRange cfg r 1 = true)
    (hw : o.writable = true) (ho : ownsVgpr cfg r 1 = true) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    (writeLanes32P cfg o lanes vals).run (readLoc s) =
      vWrites r (lanes &&& s.vgprWriteMaskView) vals (List.range 64) :=
  writeLanesAux_vgpr hg o hb hrv hv hvr hw ho lanes vals _

theorem vWrites_congr (r : Nat) (m : BitVec 64) (f f' : Nat → BitVec 32) (ls : List Nat)
    (h : ∀ l ∈ ls, m.getLsbD l = true → f l = f' l) : vWrites r m f ls = vWrites r m f' ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [vWrites_cons, vWrites_cons, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
    by_cases hl : m.getLsbD l = true
    · rw [h l (List.mem_cons_self ..) hl]
    · simp [hl]

theorem failed_vWrites (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32) (ls : List Nat) :
    failed (vWrites r m f ls) = false := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [vWrites_cons]
    simp only [failed, List.any_append] at ih ⊢
    rw [ih]
    split <;> rfl

theorem mem_writeSet_vWrites {r : Nat} {m : BitVec 64} {f : Nat → BitVec 32} {ls : List Nat}
    {x : Loc} (h : x ∈ writeSet (vWrites r m f ls)) :
    ∃ l ∈ ls, m.getLsbD l = true ∧ x = .cell (.vgpr r l) := by
  induction ls with
  | nil => simp [vWrites] at h
  | cons l ls ih =>
    rw [vWrites_cons, writeSet_append, List.mem_append] at h
    rcases h with h | h
    · by_cases hl : m.getLsbD l = true
      · simp [hl, Write.word, Write.locs] at h
        exact ⟨l, List.mem_cons_self .., hl, h⟩
      · simp [hl] at h
    · obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, List.mem_cons_of_mem _ hk, h1, h2⟩

/-- A cell other than the written lanes of `r` keeps its value. -/
theorem readCell_vWrites_of (u : WaveState cfg) {r : Nat} {m : BitVec 64} {f : Nat → BitVec 32}
    {ls : List Nat} {x : Cell} (hx : ∀ l ∈ ls, m.getLsbD l = true → x ≠ .vgpr r l) :
    (applyWrites u (vWrites r m f ls)).readCell x = u.readCell x := by
  refine readCell_applyWrites fun h => ?_
  obtain ⟨l, hl, hm, he⟩ := mem_writeSet_vWrites h
  exact hx l hl hm (Loc.cell.inj he)

/-- A written lane reads its value. -/
theorem readCell_vWrites_self (u : WaveState cfg) (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32)
    (hr : r < cfg.vgprBlock) :
    ∀ ls : List Nat, ls.Nodup → ∀ l ∈ ls, l < 64 → m.getLsbD l = true →
      (applyWrites u (vWrites r m f ls)).readCell (.vgpr r l) = f l
  | [], _, l, hl, _, _ => by cases hl
  | k :: ls, hnd, l, hl, h64, hm => by
    rw [List.nodup_cons] at hnd
    rw [vWrites_cons, applyWrites_append]
    by_cases hkl : k = l
    · subst hkl
      rw [readCell_vWrites_of]
      · simp only [hm, ↓reduceIte, applyWrites_cons, applyWrites_nil, applyWrite_word]
        exact WaveState.readCell_writeCell_self _
          (show Cell.InBounds cfg (.vgpr r k) from ⟨hr, h64⟩) _
      · intro k' hk' _ hx
        simp only [Cell.vgpr.injEq, true_and] at hx
        exact hnd.1 (hx ▸ hk')
    · have hl' : l ∈ ls := by
        rcases List.mem_cons.1 hl with h | h
        · exact absurd h.symm hkl
        · exact h
      exact readCell_vWrites_self _ r m f hr ls hnd.2 l hl' h64 hm

/-- Lane `l < 64` of VGPR `r` after `vWrites` over all lanes. -/
theorem readCell_vWrites (u : WaveState cfg) (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32)
    (hr : r < cfg.vgprBlock) {l : Nat} (hl : l < 64) :
    (applyWrites u (vWrites r m f (List.range 64))).readCell (.vgpr r l) =
      if m.getLsbD l then f l else u.readCell (.vgpr r l) := by
  by_cases hm : m.getLsbD l = true
  · simp only [hm, ↓reduceIte]
    exact readCell_vWrites_self u r m f hr _ List.nodup_range l (List.mem_range.2 hl) hl hm
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine readCell_vWrites_of u fun k _ hk hx => ?_
    simp only [Cell.vgpr.injEq, true_and] at hx
    subst hx
    exact hm hk

/-! ## Wave64 kernels without DPP -/

section Kernels

open RjArith

theorem half_getElem (a : Vgpr 64) (h : Nat) (i : Fin 32) : (a.half h)[i] = a.lane (32 * h + i.val) := by
  simp [Vgpr.half]

theorem execHalf_getLsbD (e : BitVec 64) (h : Nat) (i : Fin 32) :
    (execHalf e h).getLsbD i.val = e.getLsbD (32 * h + i.val) := by
  simp [execHalf, i.isLt]

/-- A Wave64 template whose half runs lift the per-lane function `F` (lane `32 h + i` in half `h`)
over the half's EXEC: the template lifts `F` over the wave's EXEC. -/
theorem wave64Halves_lift (exec mode : BitVec 64) (d : Vgpr 64) (F : Nat → BitVec 32)
    (run : Nat → BitVec 64 → BitVec 32 → Except RjError (Vgpr 32))
    (hm : ∀ h, Dpp.halfWaveFlags mode h = mode)
    (hrun : ∀ h e, h < 2 → run h mode e =
      .ok (Vgpr.mapExec e (d.half h) fun i => F (32 * h + i.val))) :
    Dpp.wave64Halves exec mode d run Vgpr.ofHalves = .ok (Vgpr.mapExec exec d fun i => F i.val) := by
  unfold Dpp.wave64Halves
  rw [hrun 0 0 (by decide)]
  by_cases he : exec = 0
  · subst he
    simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, pure, Except.pure,
      Vgpr.mapExec_zero]
  · have he' : (exec == 0) = false := by simpa using he
    simp only [bind, Except.bind, he', Bool.false_eq_true, ↓reduceIte, hm,
      hrun 0 _ (by decide), hrun 1 _ (by decide), pure, Except.pure, Except.ok.injEq]
    apply Vector.ext
    intro i hi
    simp only [Vgpr.ofHalves, Vgpr.mapExec, Vgpr.half, Vgpr.lane, execHalf,
      Vector.getElem_ofFn, BitVec.getElem_extractLsb']
    by_cases h : i < 32
    · simp [h, hi]
    · have h1 : i - 32 < 32 := by omega
      have h2 : 32 * 1 + (i - 32) = i := by omega
      simp [h, h1, h2, hi]

/-- Lane `l < 64` of an EXEC lifting. -/
theorem lane_mapExec (exec : BitVec 64) (d : Vgpr 64) (F : Fin 64 → BitVec 32) {l : Nat}
    (hl : l < 64) :
    (Vgpr.mapExec exec d F).lane l = if exec.getLsbD l then F ⟨l, hl⟩ else d.lane l := by
  simp [Vgpr.mapExec, Vgpr.lane, hl]

theorem boolean_half (op : Int.BooleanOp) (flags mode : BitVec 64) (d a b : Vgpr 64) (h : Nat)
    (e : BitVec 32) (hdpp : mode >>> 32 = 0)
    (hv : validate flags (mode &&& ~~~op.known false) = .ok ()) :
    Int.boolean op false flags mode e (d.half h) (a.half h) (b.half h) =
      .ok (Vgpr.mapExec e (d.half h) fun i =>
        op.apply (a.lane (32 * h + i.val)) (if op.readsB then b.lane (32 * h + i.val) else 0)) := by
  rw [Int.boolean_b32_lift _ _ _ _ _ _ _ hdpp hv]
  simp only [half_getElem]

/-- `boolean_wave64` without DPP: the EXEC lifting of the operation. -/
theorem booleanWave64_lift (op : Int.BooleanOp) (flags mode exec : BitVec 64) (d a b : Vgpr 64)
    (hdpp : mode >>> 32 = 0) (hm : ∀ h, Dpp.halfWaveFlags mode h = mode)
    (hv : validate flags (mode &&& ~~~op.known false) = .ok ()) :
    Int.booleanWave64 op false flags mode exec d a b =
      .ok (Vgpr.mapExec exec d fun i =>
        op.apply (a.lane i.val) (if op.readsB then b.lane i.val else 0)) :=
  wave64Halves_lift exec mode d (fun l => op.apply (a.lane l) (if op.readsB then b.lane l else 0))
    _ hm fun h e _ => boolean_half op flags mode d a b h e hdpp hv

theorem shift32_lift (op : Int.ShiftOp) (flags mode : BitVec 64) (exec : BitVec 32)
    (d a b : Vgpr 32) (hdpp : mode >>> 32 = 0)
    (hv : validate flags (mode &&& ~~~aluClamp) = .ok ()) :
    Int.shift32 op flags mode exec d a b =
      .ok (Vgpr.mapExec exec d fun i => Int.shiftLane32 op a[i] b[i]) := by
  unfold Int.shift32
  rw [Dpp.dispatch_noDpp _ _ _ _ hdpp]
  simp only [hv]
  by_cases he : exec = 0
  · subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · simp only [he, beq_iff_eq]
    rfl

/-- `shift_wave64<32>` without DPP: the EXEC lifting of the shift. -/
theorem shift32Wave64_lift (op : Int.ShiftOp) (flags mode exec : BitVec 64) (d a b : Vgpr 64)
    (hdpp : mode >>> 32 = 0) (hm : ∀ h, Dpp.halfWaveFlags mode h = mode)
    (hv : validate flags (mode &&& ~~~aluClamp) = .ok ()) :
    Int.shift32Wave64 op flags mode exec d a b =
      .ok (Vgpr.mapExec exec d fun i => Int.shiftLane32 op (a.lane i.val) (b.lane i.val)) :=
  wave64Halves_lift exec mode d (fun l => Int.shiftLane32 op (a.lane l) (b.lane l)) _ hm
    fun h e _ => by rw [shift32_lift _ _ _ _ _ _ _ hdpp hv]; simp only [half_getElem]

theorem bitop3Wave64_lift (flags mode exec : BitVec 64) (d a b c : Vgpr 64)
    (hdpp : mode >>> 32 = 0) (hm : ∀ h, Dpp.halfWaveFlags mode h = mode)
    (hv : validate flags (mode &&& ~~~(Int.bitop3TableMask ||| aluClamp ||| 0)) = .ok ()) :
    Int.bitop3Wave64 false flags mode exec d a b c =
      .ok (Vgpr.mapExec exec d fun i =>
        Int.truthTable (a.lane i.val) (b.lane i.val) (c.lane i.val) (mode.setWidth 8)) :=
  wave64Halves_lift exec mode d
    (fun l => Int.truthTable (a.lane l) (b.lane l) (c.lane l) (mode.setWidth 8)) _ hm
    fun h e _ => by rw [Int.bitop3_b32_lift _ _ _ _ _ _ _ hdpp hv]; simp only [half_getElem]

theorem bitfield_lift (op : Int.BitfieldOp) (flags mode : BitVec 64) (exec : BitVec 32)
    (d a b c : Vgpr 32) (hdpp : mode >>> 32 = 0) (hal : op.isAlign = false)
    (hv : validate flags (mode &&& ~~~(aluClamp ||| 0)) = .ok ()) :
    Int.bitfield op flags mode exec d a b c =
      .ok (Vgpr.mapExec exec d fun i => Int.bitfieldLane op a[i]
        (if op.readsB then b[i] else 0) (if op.readsC then c[i] else 0)) := by
  unfold Int.bitfield
  rw [Dpp.dispatch_noDpp _ _ _ _ hdpp]
  simp only [hal, Bool.false_eq_true, ↓reduceIte, hv, Bool.false_and, BitVec.ushiftRight_zero]
  by_cases he : exec = 0
  · subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · simp only [he, beq_iff_eq]
    rfl

theorem bitfieldWave64_lift (op : Int.BitfieldOp) (flags mode exec : BitVec 64)
    (d a b c : Vgpr 64) (hdpp : mode >>> 32 = 0) (hm : ∀ h, Dpp.halfWaveFlags mode h = mode)
    (hal : op.isAlign = false) (hv : validate flags (mode &&& ~~~(aluClamp ||| 0)) = .ok ()) :
    Int.bitfieldWave64 op flags mode exec d a b c =
      .ok (Vgpr.mapExec exec d fun i => Int.bitfieldLane op (a.lane i.val)
        (if op.readsB then b.lane i.val else 0) (if op.readsC then c.lane i.val else 0)) :=
  wave64Halves_lift exec mode d
    (fun l => Int.bitfieldLane op (a.lane l) (if op.readsB then b.lane l else 0)
      (if op.readsC then c.lane l else 0)) _ hm
    fun h e _ => by rw [bitfield_lift _ _ _ _ _ _ _ _ hdpp hal hv]; simp only [half_getElem]

/-- `cndmask` B32 without modifiers selects B where the condition bit is set. -/
theorem cndmaskWord_plain (cond : Bool) (old a b : BitVec 32) :
    Lane.cndmaskWord false 0 cond old a b = if cond then b else a := by
  have h : (4294967295#32) = BitVec.allOnes 32 := by decide
  cases cond <;> simp [Lane.cndmaskWord] <;> rw [h, BitVec.and_allOnes]

theorem zero_and64 (x : BitVec 64) : (0 : BitVec 64) &&& x = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

theorem cndmask_half (flags : BitVec 64) (d a b : Vgpr 64) (cond : BitVec 64) (h : Nat)
    (e : BitVec 32) (hv : validate flags 0 = .ok ()) :
    Lane.cndmask false flags 0 e (d.half h) (a.half h) (b.half h) (execHalf cond h) =
      .ok (Vgpr.mapExec e (d.half h) fun i =>
        if cond.getLsbD (32 * h + i.val) then b.lane (32 * h + i.val) else a.lane (32 * h + i.val)) := by
  rw [Lane.cndmask_b32_lift _ _ _ _ _ _ _ (by exact BitVec.zero_ushiftRight)
    (by rw [zero_and64]; exact hv)]
  refine congrArg Except.ok ?_
  apply Vector.ext
  intro i hi
  simp only [Vgpr.mapExec, Vector.getElem_ofFn, cndmaskWord_plain, half_getElem]
  rw [execHalf_getLsbD cond h ⟨i, hi⟩]

theorem cndmaskWave64_lift (flags exec cond : BitVec 64) (d a b : Vgpr 64)
    (hv : validate flags 0 = .ok ()) :
    Lane.cndmaskWave64 false flags 0 exec d a b cond =
      .ok (Vgpr.mapExec exec d fun i => if cond.getLsbD i.val then b.lane i.val else a.lane i.val) := by
  unfold Lane.cndmaskWave64
  exact wave64Halves_lift exec 0 d (fun l => if cond.getLsbD l then b.lane l else a.lane l) _
    (fun h => Exec.halfWaveFlags_zero h) fun h e _ => cndmask_half flags d a b cond h e hv

end Kernels


/-! ## Glue shapes -/

theorem vWrites_zero (r : Nat) (f : Nat → BitVec 32) (ls : List Nat) :
    vWrites r 0 f ls = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [vWrites_cons, ih]; simp

theorem lane_vgprOf (f : Nat → BitVec 32) {l : Nat} (hl : l < 64) : (vgprOf f).lane l = f l := by
  simp [vgprOf, RjArith.Vgpr.lane, hl]

/-- `execute_binary32` with sources read lane-uniformly (`fa`, `fb`) on a whole-word VGPR
destination `r`: if the entry, run on any EXEC `e` with inputs that agree with `fa` and `fb` on
`e`, lifts `F` over `e`, the destination receives `F` on `EXEC & vgpr_write_mask`. -/
theorem executeBinary32_spec {s : WaveState cfg} (hg : s.gprIdxEn = false) (name : String)
    (m : RjArith.Mirror) (flags mods : BitVec 64) (dst a b : Opnd) {r : Nat}
    (hbm : dst.writeByteMask = 0xF) (hrv : dst.readsValue = true)
    (hv : resolvedVgprOffset dst.type dst.ev = some r) (hvr : validOperandVgprRange cfg r 1 = true)
    (hw : dst.writable = true) (ho : ownsVgpr cfg r 1 = true) (fa fb F : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg b l).run (readLoc s) = (fb l, []))
    (hm : ∀ (e : BitVec 64) (va vb : Nat → BitVec 32),
      (∀ k < 64, e.getLsbD k = true → va k = fa k ∧ vb k = fb k) →
      ∃ v : RjArith.Vgpr 64, m (kernelFrame flags mods e [("d", .ofVgprs (zeroVgprs 1)),
          ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb))]) = .ok (RjArith.Lane.out1 "d" v) ∧
        ∀ k < 64, e.getLsbD k = true → v.lane k = F k) :
    (ExceptT.run (Glue.executeBinary32 cfg name m flags mods dst a b)).run (readLoc s) =
      .ok { writes := vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64) } := by
  obtain ⟨va, hva, hva'⟩ := vectorInput32P_uniform a (readLoc s) fa ha s.execMask
  obtain ⟨vb, hvb, hvb'⟩ := vectorInput32P_uniform b (readLoc s) fb hb s.execMask
  by_cases he : s.execMask = 0
  · simp only [Glue.executeBinary32, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state,
      he, beq_self_eq_true, ↓reduceIte, run_pureX]
    rw [zero_and64, vWrites_zero]
  · have he' : (s.execMask == 0) = false := by simpa using he
    simp only [Glue.executeBinary32, Glue.vector32ResultP, run_bindX, run_liftRd,
      Examples.Pilot.execMaskP_run_state, he', Bool.false_eq_true, ↓reduceIte, hva, hvb]
    simp only [failed, List.append_nil, List.any_nil, Bool.true_and, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, run_bindX, run_liftRd, run_pureX, vgprWriteMaskP_run_state,
      Option.getD_none, List.nil_append]
    have hlanes : ∀ (e : BitVec 64), (∀ k, (s.execMask &&& s.vgprWriteMaskView).getLsbD k = true →
        e.getLsbD k = true) → (∀ k, e.getLsbD k = true → s.execMask.getLsbD k = true) →
        ∃ out, m (kernelFrame flags mods e [("d", .ofVgprs (zeroVgprs 1)),
          ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb))]) = .ok out ∧
          (Glue.writeLanesBytesP cfg dst s.execMask (outLane out "d") 15).run (readLoc s) =
            vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64) := by
      intro e hsub hsup
      obtain ⟨v, hmv, hF⟩ := hm e va vb fun k hk hek =>
        ⟨hva' k hk (hsup k hek), hvb' k hk (hsup k hek)⟩
      refine ⟨_, hmv, ?_⟩
      simp only [Glue.writeLanesBytesP, beq_self_eq_true, ↓reduceIte]
      rw [writeLanes_vgpr hg dst hbm hrv hv hvr hw ho]
      refine vWrites_congr _ _ _ _ _ fun l hl hml => ?_
      rw [outLane_out1]
      exact hF l (List.mem_range.1 hl) (hsub l hml)
    cases hd : (Glue.bulkWritableP cfg dst 1).run (readLoc s)
    · obtain ⟨out, hmo, hws⟩ := hlanes s.execMask
        (fun k hk => by simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hk; exact hk.1)
        fun k hk => hk
      simp only [Bool.false_eq_true, ↓reduceIte, callMirror, hmo, run_pureX, run_bindX,
        run_liftRd, hws]
    · obtain ⟨out, hmo, hws⟩ := hlanes (s.execMask &&& s.vgprWriteMaskView) (fun k hk => hk)
        fun k hk => by simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hk; exact hk.1
      simp only [↓reduceIte, callMirror, hmo, run_pureX, run_bindX, run_liftRd, hws]

/-! ## Mirrors on the glue's kernel frames -/

section Mirrors

open RjArith

/-- The one-register zero destination the glue passes. -/
theorem zeroVgprs_one : Exec.zeroVgprs 1 = #v[vgprOf fun _ => 0] := rfl

theorem or_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Api.rj_arith_v_or_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.booleanWave64 .or false flags mods exec (vgprOf fun _ => 0) a b) := by
  frame_simp [Api.rj_arith_v_or_b32_w64, Exec.kernelFrame, zeroVgprs_one]

theorem and_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Api.rj_arith_v_and_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.booleanWave64 .and false flags mods exec (vgprOf fun _ => 0) a b) := by
  frame_simp [Api.rj_arith_v_and_b32_w64, Exec.kernelFrame, zeroVgprs_one]

theorem xor_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Api.rj_arith_v_xor_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.booleanWave64 .xor false flags mods exec (vgprOf fun _ => 0) a b) := by
  frame_simp [Api.rj_arith_v_xor_b32_w64, Exec.kernelFrame, zeroVgprs_one]

theorem lshrrev_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Api.rj_arith_v_lshrrev_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.shift32Wave64 .logicalRight flags mods exec (vgprOf fun _ => 0) a b) := by
  frame_simp [Api.rj_arith_v_lshrrev_b32_w64, Exec.kernelFrame, zeroVgprs_one]

theorem bitop3_frame (flags mods exec : BitVec 64) (a b c : Vgpr 64) :
    Api.rj_arith_v_bitop3_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b), ("c", .ofVgpr c)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.bitop3Wave64 false flags mods exec (vgprOf fun _ => 0) a b c) := by
  frame_simp [Api.rj_arith_v_bitop3_b32_w64, Exec.kernelFrame, zeroVgprs_one]

theorem bfi_frame (flags mods exec : BitVec 64) (a b c : Vgpr 64) :
    Api.rj_arith_v_bfi_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b), ("c", .ofVgpr c)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.bitfieldWave64 .insert flags mods exec (vgprOf fun _ => 0) a b c) := by
  frame_simp [Api.rj_arith_v_bfi_b32_w64, Exec.kernelFrame, zeroVgprs_one]

theorem cndmask_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) (cond : BitVec 64) :
    Api.rj_arith_v_cndmask_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b),
       ("condition", .ofWord cond)]) =
      Lane.out1 "d" <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Lane.cndmaskWave64 false flags mods exec (vgprOf fun _ => 0) a b cond) := by
  frame_simp [Api.rj_arith_v_cndmask_b32_w64, Exec.kernelFrame, zeroVgprs_one]

end Mirrors

/-! ## Entry results lane by lane -/

section Lanes

open RjArith

/-- What the glue shapes ask of an entry with sources `a`, `b`: on any EXEC `e` and inputs that
agree with `fa`, `fb` on `e`, the entry returns `d` holding `F` on `e`. -/
def LanesSpec2 (m : Mirror) (mods : BitVec 64) (fa fb F : Nat → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (va vb : Nat → BitVec 32),
    (∀ k < 64, e.getLsbD k = true → va k = fa k ∧ vb k = fb k) →
    ∃ v : Vgpr 64, m (kernelFrame cfg.arithmeticFlags mods e [("d", .ofVgprs (zeroVgprs 1)),
        ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb))]) = .ok (Lane.out1 "d" v) ∧
      ∀ k < 64, e.getLsbD k = true → v.lane k = F k

/-- As `LanesSpec2` for three sources. -/
def LanesSpec3 (m : Mirror) (mods : BitVec 64) (fa fb fc F : Nat → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (va vb vc : Nat → BitVec 32),
    (∀ k < 64, e.getLsbD k = true → va k = fa k ∧ vb k = fb k ∧ vc k = fc k) →
    ∃ v : Vgpr 64, m (kernelFrame cfg.arithmeticFlags mods e [("d", .ofVgprs (zeroVgprs 1)),
        ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("c", .ofVgpr (vgprOf vc))]) =
        .ok (Lane.out1 "d" v) ∧
      ∀ k < 64, e.getLsbD k = true → v.lane k = F k

theorem flags_cfg : resolveAndValidate cfg.arithmeticFlags semStrict = .ok 0x20000#64 :=
  Examples.Pilot.flags_mov

theorem validate_zero : validate 0x20000#64 0 = .ok () := Examples.Pilot.validate_mov

/-- A Wave64 boolean entry (`AND`, `OR`, `XOR`) without modifiers. -/
theorem boolean_lanes (op : Int.BooleanOp) (hB : op.readsB = true) (m : Mirror)
    (hf : ∀ exec a b, m (kernelFrame cfg.arithmeticFlags 0 exec [("d", .ofVgprs (zeroVgprs 1)),
        ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate cfg.arithmeticFlags semStrict >>= fun flags =>
        Int.booleanWave64 op false flags 0 exec (vgprOf fun _ => 0) a b))
    (fa fb : Nat → BitVec 32) : LanesSpec2 m 0 fa fb fun k => op.apply (fa k) (fb k) := by
  intro e va vb h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    op.apply ((vgprOf va).lane i.val) (if op.readsB then (vgprOf vb).lane i.val else 0), ?_,
    fun k hk hek => ?_⟩
  · rw [hf, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.booleanWave64 op false 0x20000#64 0 e _ _ _ = _
    rw [booleanWave64_lift _ _ _ _ _ _ _ (by exact BitVec.zero_ushiftRight)
      (fun h => Exec.halfWaveFlags_zero h) (by rw [zero_and64]; exact validate_zero)]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, hB, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2]

theorem or_lanes (fa fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_or_b32_w64 0 fa fb fun k => fa k ||| fb k :=
  boolean_lanes .or rfl _ (fun _ _ _ => or_frame _ _ _ _ _) fa fb

theorem and_lanes (fa fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_and_b32_w64 0 fa fb fun k => fa k &&& fb k :=
  boolean_lanes .and rfl _ (fun _ _ _ => and_frame _ _ _ _ _) fa fb

theorem xor_lanes (fa fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_xor_b32_w64 0 fa fb fun k => fa k ^^^ fb k :=
  boolean_lanes .xor rfl _ (fun _ _ _ => xor_frame _ _ _ _ _) fa fb

/-- `V_LSHRREV_B32`: B shifted right by `A & 31`. -/
theorem lshrrev_lanes (fa fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_lshrrev_b32_w64 0 fa fb fun k => fb k >>> (fa k &&& 31) := by
  intro e va vb h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    Int.shiftLane32 .logicalRight ((vgprOf va).lane i.val) ((vgprOf vb).lane i.val), ?_,
    fun k hk hek => ?_⟩
  · rw [lshrrev_frame, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.shift32Wave64 .logicalRight 0x20000#64 0 e _ _ _ = _
    rw [shift32Wave64_lift _ _ _ _ _ _ _ (by exact BitVec.zero_ushiftRight)
      (fun h => Exec.halfWaveFlags_zero h) (by rw [zero_and64]; exact validate_zero)]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2,
      Int.shiftLane32]

/-- `V_BITOP3_B32` with modifier word `mods` (the truth table in its low byte, no DPP). -/
theorem bitop3_lanes (mods : BitVec 64) (hdpp : mods >>> 32 = 0)
    (hm : ∀ h, Dpp.halfWaveFlags mods h = mods)
    (hv : validate 0x20000#64 (mods &&& ~~~(Int.bitop3TableMask ||| aluClamp ||| 0)) = .ok ())
    (fa fb fc : Nat → BitVec 32) :
    LanesSpec3 Api.rj_arith_v_bitop3_b32_w64 mods fa fb fc
      fun k => Int.truthTable (fa k) (fb k) (fc k) (mods.setWidth 8) := by
  intro e va vb vc h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    Int.truthTable ((vgprOf va).lane i.val) ((vgprOf vb).lane i.val) ((vgprOf vc).lane i.val)
      (mods.setWidth 8), ?_, fun k hk hek => ?_⟩
  · rw [bitop3_frame, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.bitop3Wave64 false 0x20000#64 mods e _ _ _ _ = _
    rw [bitop3Wave64_lift _ _ _ _ _ _ _ hdpp hm hv]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2.1,
      (h k hk hek).2.2]

/-- `V_BFI_B32` without modifiers: `(A & B) | (~A & C)`. -/
theorem bfi_lanes (fa fb fc : Nat → BitVec 32) :
    LanesSpec3 Api.rj_arith_v_bfi_b32_w64 0 fa fb fc
      fun k => (fa k &&& fb k) ||| (~~~fa k &&& fc k) := by
  intro e va vb vc h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    Int.bitfieldLane .insert ((vgprOf va).lane i.val)
      (if Int.BitfieldOp.readsB .insert then (vgprOf vb).lane i.val else 0)
      (if Int.BitfieldOp.readsC .insert then (vgprOf vc).lane i.val else 0), ?_,
    fun k hk hek => ?_⟩
  · rw [bfi_frame, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.bitfieldWave64 .insert 0x20000#64 0 e _ _ _ _ = _
    rw [bitfieldWave64_lift _ _ _ _ _ _ _ _ (by exact BitVec.zero_ushiftRight)
      (fun h => Exec.halfWaveFlags_zero h) rfl (by rw [zero_and64]; exact validate_zero)]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2.1,
      (h k hk hek).2.2, Int.bitfieldLane, Int.BitfieldOp.readsB, Int.BitfieldOp.readsC]

end Lanes


/-! ## Ternary and conditional glue shapes -/

theorem and_self_right (x y : BitVec 64) : x &&& y &&& y = x &&& y := by
  rw [BitVec.and_assoc, BitVec.and_self]

theorem and_sub_left {x y : BitVec 64} {k : Nat} (hk : (x &&& y).getLsbD k = true) :
    x.getLsbD k = true := by
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hk; exact hk.1

/-- `execute_ternary32` with full source bytes and no byte count, over sources read
lane-uniformly, on a whole-word VGPR destination `r`. -/
theorem executeTernary32_spec {s : WaveState cfg} (hg : s.gprIdxEn = false) (name : String)
    (m : RjArith.Mirror) (mods : BitVec 64) (dst a b cc : Opnd) {r : Nat}
    (hbm : dst.writeByteMask = 0xF) (hrv : dst.readsValue = true)
    (hv : resolvedVgprOffset dst.type dst.ev = some r) (hvr : validOperandVgprRange cfg r 1 = true)
    (hw : dst.writable = true) (ho : ownsVgpr cfg r 1 = true) (fa fb fc F : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg b l).run (readLoc s) = (fb l, []))
    (hc : ∀ l, (readLane32P cfg cc l).run (readLoc s) = (fc l, []))
    (hm : LanesSpec3 m mods fa fb fc F) :
    (ExceptT.run (Glue.executeTernary32 cfg name m cfg.arithmeticFlags mods dst a b cc 0xF 0xF
        0)).run (readLoc s) =
      .ok { writes := vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64) } := by
  obtain ⟨va, hva, hva'⟩ := vectorInput32P_uniform a (readLoc s) fa ha s.execMask
  obtain ⟨vb, hvb, hvb'⟩ := vectorInput32P_uniform b (readLoc s) fb hb s.execMask
  obtain ⟨vc, hvc, hvc'⟩ := vectorInput32P_uniform cc (readLoc s) fc hc s.execMask
  have hbytes : ∀ o (v : Nat → BitVec 32),
      (Glue.vectorInput32P cfg o s.execMask).run (readLoc s) = (v, []) →
      (Glue.vectorInput32BytesP cfg o s.execMask 0xF).run (readLoc s) = (v, []) := by
    intro o v h
    simp only [Glue.vectorInput32BytesP, Rd.run_bind, h, bne_self_eq_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Rd.run_pure']
  by_cases he : s.execMask = 0
  · simp only [Glue.executeTernary32, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state,
      vgprWriteMaskP_run_state, he, beq_self_eq_true, ↓reduceIte, run_pureX]
    rw [zero_and64, vWrites_zero]
  · have he' : (s.execMask == 0) = false := by simpa using he
    simp only [Glue.executeTernary32, Glue.vector32ResultP, run_bindX, run_liftRd,
      Examples.Pilot.execMaskP_run_state, vgprWriteMaskP_run_state, he', Bool.false_eq_true,
      ↓reduceIte, hbytes _ _ hva, hbytes _ _ hvb, hvc, beq_self_eq_true]
    simp only [failed, List.append_nil, List.any_nil, Bool.true_and, ↓reduceIte,
      Bool.false_eq_true, run_bindX, run_liftRd, run_pureX, vgprWriteMaskP_run_state,
      Option.getD_none, List.nil_append]
    have hlanes : ∀ (e : BitVec 64), (∀ k, (s.execMask &&& s.vgprWriteMaskView).getLsbD k = true →
        e.getLsbD k = true) → (∀ k, e.getLsbD k = true → s.execMask.getLsbD k = true) →
        ∃ out, m (kernelFrame cfg.arithmeticFlags mods e [("d", .ofVgprs (zeroVgprs 1)),
          ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("c", .ofVgpr (vgprOf vc))]) =
            .ok out ∧
          (Glue.writeLanesBytesP cfg dst (s.execMask &&& s.vgprWriteMaskView) (outLane out "d")
            15).run (readLoc s) =
            vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64) := by
      intro e hsub hsup
      obtain ⟨v, hmv, hF⟩ := hm e va vb vc fun k hk hek =>
        ⟨hva' k hk (hsup k hek), hvb' k hk (hsup k hek), hvc' k hk (hsup k hek)⟩
      refine ⟨_, hmv, ?_⟩
      simp only [Glue.writeLanesBytesP, beq_self_eq_true, ↓reduceIte]
      rw [writeLanes_vgpr hg dst hbm hrv hv hvr hw ho, and_self_right]
      refine vWrites_congr _ _ _ _ _ fun l hl hml => ?_
      rw [outLane_out1]
      exact hF l (List.mem_range.1 hl) (hsub l hml)
    cases hd : (Glue.bulkWritableP cfg dst 1).run (readLoc s)
    · obtain ⟨out, hmo, hws⟩ := hlanes (s.execMask &&& s.vgprWriteMaskView) (fun k hk => hk)
        fun k hk => and_sub_left hk
      simp only [Bool.false_eq_true, ↓reduceIte, callMirror, hmo, run_pureX, run_bindX,
        run_liftRd, hws]
    · obtain ⟨out, hmo, hws⟩ := hlanes (s.execMask &&& s.vgprWriteMaskView &&& s.vgprWriteMaskView)
        (fun k hk => by rw [and_self_right]; exact hk)
        fun k hk => and_sub_left (by rw [and_self_right] at hk; exact hk)
      simp only [↓reduceIte, callMirror, hmo, run_pureX, run_bindX, run_liftRd, hws]

/-- As `LanesSpec3` for `V_CNDMASK`: on EXEC `e`, A agrees with `fa` where the condition is
clear and B with `fb` where it is set. -/
def CndSpec (m : RjArith.Mirror) (cond : BitVec 64) (fa fb F : Nat → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (va vb : Nat → BitVec 32),
    (∀ k < 64, e.getLsbD k = true →
      (cond.getLsbD k = false → va k = fa k) ∧ (cond.getLsbD k = true → vb k = fb k)) →
    ∃ v : RjArith.Vgpr 64, m (kernelFrame cfg.arithmeticFlags 0 e [("d", .ofVgprs (zeroVgprs 1)),
        ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("condition", .ofWord cond)]) =
        .ok (RjArith.Lane.out1 "d" v) ∧
      ∀ k < 64, e.getLsbD k = true → v.lane k = F k

/-- `V_CNDMASK_B32` without modifiers: B where the condition bit is set, A elsewhere. -/
theorem cndmask_lanes (cond : BitVec 64) (fa fb : Nat → BitVec 32) :
    CndSpec RjArith.Api.rj_arith_v_cndmask_b32_w64 cond fa fb
      fun k => if cond.getLsbD k then fb k else fa k := by
  intro e va vb h
  refine ⟨RjArith.Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    if cond.getLsbD i.val then (vgprOf vb).lane i.val else (vgprOf va).lane i.val, ?_,
    fun k hk hek => ?_⟩
  · rw [cndmask_frame, flags_cfg]
    show RjArith.Lane.out1 "d" <$> RjArith.Lane.cndmaskWave64 false 0x20000#64 0 e _ _ _ _ = _
    rw [cndmaskWave64_lift _ _ _ _ _ _ validate_zero]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk]
    cases hc : cond.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (h k hk hek).1 hc
    · simp only [↓reduceIte]; exact (h k hk hek).2 hc

/-- `execute_conditional` on condition `cond` without reads, over sources read lane-uniformly,
on a whole-word VGPR destination `r`. -/
theorem executeConditional_spec {s : WaveState cfg} (hg : s.gprIdxEn = false) (name : String)
    (m : RjArith.Mirror) (dst a b : Opnd) {r : Nat}
    (hbm : dst.writeByteMask = 0xF) (hrv : dst.readsValue = true)
    (hv : resolvedVgprOffset dst.type dst.ev = some r) (hvr : validOperandVgprRange cfg r 1 = true)
    (hw : dst.writable = true) (ho : ownsVgpr cfg r 1 = true) (cond : BitVec 64)
    (fa fb F : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg b l).run (readLoc s) = (fb l, []))
    (hm : CndSpec m cond fa fb F) :
    (ExceptT.run (Glue.executeConditional cfg name m cfg.arithmeticFlags 0 dst a b cond [])).run
        (readLoc s) =
      .ok { writes := vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64) } := by
  obtain ⟨va, hva, hva'⟩ := vectorInput32P_uniform a (readLoc s) fa ha (s.execMask &&& ~~~cond)
  obtain ⟨vb, hvb, hvb'⟩ := vectorInput32P_uniform b (readLoc s) fb hb (s.execMask &&& cond)
  by_cases he : s.execMask = 0
  · simp only [Glue.executeConditional, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state,
      he, beq_self_eq_true, ↓reduceIte, run_pureX]
    rw [zero_and64, vWrites_zero]
  · have he' : (s.execMask == 0) = false := by simpa using he
    simp only [Glue.executeConditional, Glue.vector32ResultP, run_bindX, run_liftRd,
      Examples.Pilot.execMaskP_run_state, vgprWriteMaskP_run_state, he', Bool.false_eq_true,
      ↓reduceIte, hva, hvb, beq_self_eq_true]
    simp only [failed, List.append_nil, List.any_nil, Bool.true_and, ↓reduceIte,
      Bool.false_eq_true, run_bindX, run_liftRd, run_pureX, vgprWriteMaskP_run_state,
      Option.getD_none, List.nil_append]
    have hlanes : ∀ (e : BitVec 64), (∀ k, (s.execMask &&& s.vgprWriteMaskView).getLsbD k = true →
        e.getLsbD k = true) → (∀ k, e.getLsbD k = true → s.execMask.getLsbD k = true) →
        ∃ out, m (kernelFrame cfg.arithmeticFlags 0 e [("d", .ofVgprs (zeroVgprs 1)),
          ("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("condition", .ofWord cond)]) =
            .ok out ∧
          (Glue.writeLanesBytesP cfg dst (s.execMask &&& s.vgprWriteMaskView) (outLane out "d")
            15).run (readLoc s) =
            vWrites r (s.execMask &&& s.vgprWriteMaskView) F (List.range 64) := by
      intro e hsub hsup
      obtain ⟨v, hmv, hF⟩ := hm e va vb fun k hk hek =>
        ⟨fun hc => hva' k hk
          (by rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hsup k hek, hc]; simp [hk]),
         fun hc => hvb' k hk (by simp [BitVec.getLsbD_and, hsup k hek, hc])⟩
      refine ⟨_, hmv, ?_⟩
      simp only [Glue.writeLanesBytesP, beq_self_eq_true, ↓reduceIte]
      rw [writeLanes_vgpr hg dst hbm hrv hv hvr hw ho, and_self_right]
      refine vWrites_congr _ _ _ _ _ fun l hl hml => ?_
      rw [outLane_out1]
      exact hF l (List.mem_range.1 hl) (hsub l hml)
    cases hd : (Glue.bulkWritableP cfg dst 1).run (readLoc s)
    · obtain ⟨out, hmo, hws⟩ := hlanes (s.execMask &&& s.vgprWriteMaskView) (fun k hk => hk)
        fun k hk => and_sub_left hk
      simp only [Bool.false_eq_true, ↓reduceIte, callMirror, hmo, run_pureX, run_bindX,
        run_liftRd, hws]
    · obtain ⟨out, hmo, hws⟩ := hlanes (s.execMask &&& s.vgprWriteMaskView &&& s.vgprWriteMaskView)
        (fun k hk => by rw [and_self_right]; exact hk)
        fun k hk => and_sub_left (by rw [and_self_right] at hk; exact hk)
      simp only [↓reduceIte, callMirror, hmo, run_pureX, run_bindX, run_liftRd, hws]

end RjIsa.Verify.V5
