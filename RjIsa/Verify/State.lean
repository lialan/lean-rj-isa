-- SPDX-License-Identifier: MIT
import RjIsa.State.Access

/-!
# Lemmas about the wave state

Read-after-write and frame lemmas for every accessor of `RjIsa.State.Access`, the wave32
upper-half rules for EXEC, VCC and VGPR lanes, the gfx942 VCC/FLAT_SCRATCH aliasing, and
preservation of `WaveState.Valid` by every writer (the base case of the V1 invariant).

The storage lemmas reduce to two facts about cells: a write to an in-bounds cell is read back
(`readCell_writeCell_self`) and a write to one cell leaves every other cell alone
(`readCell_writeCell_ne`).
-/

namespace RjIsa

/-! ## Words -/

theorem getLsbD_loMask64 (i : Nat) : loMask64.getLsbD i = decide (i < 32) := by
  rw [loMask64, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 32
  · simp [h, show i < 64 by omega]
  · simp [h]

theorem getLsbD_pack (h l : BitVec 32) (i : Nat) :
    (pack h l).getLsbD i =
      if i < 32 then l.getLsbD i else (decide (i < 64) && h.getLsbD (i - 32)) := by
  rw [pack, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · have hl : l.getLsbD i = false := BitVec.getLsbD_of_ge l i (by omega)
    by_cases h64 : i < 64
    · simp [hi, hl, h64, show i - 32 < 64 by omega]
    · simp [hi, hl, h64]

theorem getLsbD_lo32 (x : BitVec 64) (i : Nat) :
    (lo32 x).getLsbD i = (decide (i < 32) && x.getLsbD i) := by
  rw [lo32, BitVec.getLsbD_extractLsb']; simp

theorem getLsbD_hi32 (x : BitVec 64) (i : Nat) :
    (hi32 x).getLsbD i = (decide (i < 32) && x.getLsbD (32 + i)) := by
  rw [hi32, BitVec.getLsbD_extractLsb']

@[simp] theorem lo32_pack (h l : BitVec 32) : lo32 (pack h l) = l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lo32, getLsbD_pack]
  simp [hi]

@[simp] theorem hi32_pack (h l : BitVec 32) : hi32 (pack h l) = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_hi32, getLsbD_pack]
  simp [hi, show 32 + i < 64 by omega]

@[simp] theorem pack_hi_lo (x : BitVec 64) : pack (hi32 x) (lo32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_pack, getLsbD_hi32, getLsbD_lo32]
  by_cases h : i < 32
  · simp [h]
  · simp [h, hi, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem setLo_eq (x : BitVec 64) (v : BitVec 32) : setLo x v = pack (hi32 x) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_pack, setLo, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_loMask64, BitVec.getLsbD_setWidth, getLsbD_hi32]
  by_cases h : i < 32
  · simp [h, hi]
  · have hv : v.getLsbD i = false := BitVec.getLsbD_of_ge v i (by omega)
    simp [h, hi, hv, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem setHi_eq (x : BitVec 64) (v : BitVec 32) : setHi x v = pack v (lo32 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_pack, setHi, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    getLsbD_loMask64, BitVec.getLsbD_setWidth, getLsbD_lo32]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show i - 32 < 64 by omega]

@[simp] theorem lo32_setLo (x : BitVec 64) (v : BitVec 32) : lo32 (setLo x v) = v := by
  rw [setLo_eq, lo32_pack]

@[simp] theorem hi32_setLo (x : BitVec 64) (v : BitVec 32) : hi32 (setLo x v) = hi32 x := by
  rw [setLo_eq, hi32_pack]

@[simp] theorem lo32_setHi (x : BitVec 64) (v : BitVec 32) : lo32 (setHi x v) = lo32 x := by
  rw [setHi_eq, lo32_pack]

@[simp] theorem hi32_setHi (x : BitVec 64) (v : BitVec 32) : hi32 (setHi x v) = v := by
  rw [setHi_eq, hi32_pack]

/-- Writing both words of a pair in turn stores the pair. -/
@[simp] theorem setHi_setLo (x v : BitVec 64) : setHi (setLo x (lo32 v)) (hi32 v) = v := by
  rw [setHi_eq, lo32_setLo, pack_hi_lo]

/-- The bits under the mask of a masked update are the new value's. -/
theorem maskedUpdate_and_mask {w : Nat} (x v m : BitVec w) :
    ((x &&& ~~~m) ||| (v &&& m)) &&& m = v &&& m := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases x[i] <;> cases v[i] <;> cases m[i] <;> rfl

/-- The bits outside the mask of a masked update are the old value's. -/
theorem maskedUpdate_and_not_mask {w : Nat} (x v m : BitVec w) :
    ((x &&& ~~~m) ||| (v &&& m)) &&& ~~~m = x &&& ~~~m := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases x[i] <;> cases v[i] <;> cases m[i] <;> rfl

theorem getLsbD_fieldMask32 (lo w i : Nat) :
    (fieldMask32 lo w).getLsbD i = decide (lo ≤ i ∧ i < lo + w ∧ i < 32) := by
  rw [fieldMask32, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : lo ≤ i ∧ i < lo + w ∧ i < 32
  · simp [h, show i < 32 by omega, show ¬ i < lo by omega, show i - lo < 32 by omega,
      show i - lo < w by omega]
  · simp only [h, decide_false]
    by_cases h1 : i < 32 <;> by_cases h2 : i < lo <;> simp [h1, h2] <;> omega

/-- The upstream constants, as `fieldMask32`. -/
example : WaveState.modeCspMask = 7#32 <<< 29 := by decide
example : WaveState.vgprMsbModeMask = 0xFF#32 <<< 12 := by decide
example : WaveState.bitMask 13 = 1#32 <<< 13 := by decide
example : fieldMask32 0 3 = 7#32 := by decide

@[simp] theorem WaveSize.getLsbD_laneMask (w : WaveSize) (i : Nat) :
    w.laneMask.getLsbD i = decide (i < w.lanes) := by
  cases w
  · simp only [WaveSize.laneMask, WaveSize.lanes, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes]
    by_cases h : i < 32
    · simp [h, show i < 64 by omega]
    · simp [h]
  · simp only [WaveSize.laneMask, WaveSize.lanes, BitVec.getLsbD_allOnes]
    rfl

theorem WaveSize.laneMask_w32 : WaveSize.w32.laneMask = loMask64 := rfl

/-! ## Total vector access -/

theorem vget_setIfInBounds {α : Type} {n : Nat} (v : Vector α n) (i j : Nat) (x d : α) :
    vget (v.setIfInBounds i x) j d = if i = j ∧ i < n then x else vget v j d := by
  unfold vget
  by_cases hj : j < n
  · by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hj, hij]
  · simp only [hj, dite_false]
    split
    · omega
    · rfl

theorem vget_of_ge {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (d : α) (h : n ≤ i) :
    vget v i d = d := by
  unfold vget; simp [show ¬ i < n by omega]

theorem setIfInBounds_of_ge {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (x : α) (h : n ≤ i) :
    v.setIfInBounds i x = v := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_setIfInBounds]
  simp [show i ≠ j by omega]

theorem setIfInBounds_vget {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (d : α) :
    v.setIfInBounds i (vget v i d) = v := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_setIfInBounds]
  split
  · subst_vars; simp [vget, hj]
  · rfl

theorem lane_eq_vget {n : Nat} (a : RjArith.Vgpr n) (i : Nat) : a.lane i = vget a i 0 := rfl

namespace WaveState

variable {c : WaveConfig} (s : WaveState c)

/-! ## Cells -/

theorem readCell_vgpr_writeCell_vgpr (r l r' l' : Nat) (v : BitVec 32) :
    (s.writeCell (.vgpr r l) v).readCell (.vgpr r' l') =
      if r = r' ∧ l = l' ∧ r < c.vgprBlock ∧ l < c.vgprLanes then v
      else s.readCell (.vgpr r' l') := by
  simp only [readCell, writeCell, lane_eq_vget, vget_setIfInBounds]
  by_cases hr : r = r'
  · subst hr
    by_cases hrb : r < c.vgprBlock
    · by_cases hl : l = l'
      · subst hl
        by_cases hlb : l < c.vgprLanes <;> simp [hrb, hlb, vget_setIfInBounds]
      · simp [hrb, hl, vget_setIfInBounds]
    · simp [hrb]
  · simp [hr]

theorem readCell_writeCell_self {x : Cell} (h : x.InBounds c) (v : BitVec 32) :
    (s.writeCell x v).readCell x = v := by
  cases x with
  | vgpr r l =>
    rw [readCell_vgpr_writeCell_vgpr]
    simp only [Cell.InBounds] at h
    simp [h.1, h.2]
  | _ => simp_all [Cell.InBounds, readCell, writeCell, vget_setIfInBounds]

theorem readCell_writeCell_ne {x y : Cell} (h : x ≠ y) (v : BitVec 32) :
    (s.writeCell x v).readCell y = s.readCell y := by
  cases x <;> cases y <;>
    first
    | (rw [readCell_vgpr_writeCell_vgpr]; simp only [ne_eq, Cell.vgpr.injEq] at h
       split
       · rename_i hc; exact absurd ⟨hc.1, hc.2.1⟩ h
       · rfl)
    | simp_all [readCell, writeCell, vget_setIfInBounds]

theorem writeCell_of_not_inBounds {x : Cell} (h : ¬ x.InBounds c) (v : BitVec 32) :
    s.writeCell x v = s := by
  cases x with
  | sgpr i =>
    simp only [Cell.InBounds, Nat.not_lt] at h
    simp [writeCell, setIfInBounds_of_ge _ _ _ h]
  | vgpr r l =>
    simp only [Cell.InBounds, Classical.not_and_iff_not_or_not, Nat.not_lt] at h
    rcases h with h | h
    · simp [writeCell, setIfInBounds_of_ge _ _ _ h]
    · simp [writeCell, setIfInBounds_of_ge _ _ _ h, setIfInBounds_vget]
  | ttmp i =>
    simp only [Cell.InBounds, Nat.not_lt] at h
    simp [writeCell, setIfInBounds_of_ge _ _ _ h]
  | _ => simp [Cell.InBounds] at h

theorem readCell_of_not_inBounds {x : Cell} (h : ¬ x.InBounds c) : s.readCell x = 0 := by
  cases x with
  | sgpr i => simp only [Cell.InBounds, Nat.not_lt] at h; simp [readCell, vget_of_ge _ _ _ h]
  | vgpr r l =>
    simp only [Cell.InBounds, Classical.not_and_iff_not_or_not, Nat.not_lt] at h
    rcases h with h | h
    · simp only [readCell, lane_eq_vget]
      rw [vget_of_ge _ _ _ h]
      unfold vget zeroVgpr
      split <;> simp
    · simp [readCell, lane_eq_vget, vget_of_ge _ _ _ h]
  | ttmp i => simp only [Cell.InBounds, Nat.not_lt] at h; simp [readCell, vget_of_ge _ _ _ h]
  | _ => simp [Cell.InBounds] at h

/-- `writeCell` changes only register storage. -/
@[simp] theorem writeCell_vgprWriteMask (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).vgprWriteMask = s.vgprWriteMask := by cases x <;> rfl
@[simp] theorem writeCell_wait (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).wait = s.wait := by cases x <;> rfl
@[simp] theorem writeCell_run (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).run = s.run := by cases x <;> rfl
@[simp] theorem writeCell_ident (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).ident = s.ident := by cases x <;> rfl
@[simp] theorem writeCell_trap (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).trap = s.trap := by cases x <;> rfl
@[simp] theorem writeCell_execError (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).execError = s.execError := by cases x <;> rfl
@[simp] theorem writeCell_lds (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).lds = s.lds := by cases x <;> rfl
@[simp] theorem writeCell_ext (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).ext = s.ext := by cases x <;> rfl

/-! ## Validity -/

/-- `Valid` depends only on the write mask, the wait counters, the run state and the identity. -/
theorem Valid.of_eq {s t : WaveState c} (h : s.Valid) (h1 : t.vgprWriteMask = s.vgprWriteMask)
    (h2 : t.wait = s.wait) (h3 : t.run = s.run) (h4 : t.ident = s.ident) : t.Valid :=
  ⟨h1 ▸ h.writeMask, h2 ▸ h.wait, h3 ▸ h.run, h4 ▸ h.ident⟩

theorem Valid.writeCell {s : WaveState c} (h : s.Valid) (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).Valid :=
  h.of_eq (by simp) (by simp) (by simp) (by simp)

/-! ## SGPRs -/

theorem readSgpr_writeSgpr_self {i : Nat} (h : i < c.sgprBlock) (v : BitVec 32) :
    (s.writeSgpr i v).readSgpr i = v :=
  readCell_writeCell_self s (x := .sgpr i) h v

theorem readSgpr_writeSgpr_ne {i j : Nat} (h : i ≠ j) (v : BitVec 32) :
    (s.writeSgpr i v).readSgpr j = s.readSgpr j :=
  readCell_writeCell_ne s (by simpa using h) v

theorem readCell_writeSgpr {x : Cell} {i : Nat} (h : x ≠ .sgpr i) (v : BitVec 32) :
    (s.writeSgpr i v).readCell x = s.readCell x :=
  readCell_writeCell_ne s (Ne.symm h) v

theorem writeSgpr_of_ge {i : Nat} (h : c.sgprBlock ≤ i) (v : BitVec 32) : s.writeSgpr i v = s :=
  writeCell_of_not_inBounds s (x := .sgpr i) (by simp [Cell.InBounds]; omega) v

theorem readSgpr_of_ge {i : Nat} (h : c.sgprBlock ≤ i) : s.readSgpr i = 0 :=
  readCell_of_not_inBounds s (x := .sgpr i) (by simp [Cell.InBounds]; omega)

theorem readSgpr64_writeSgpr64 {i : Nat} (h : i + 2 ≤ c.sgprBlock) (v : BitVec 64) :
    (s.writeSgpr64 i v).readSgpr64 i = v := by
  simp only [readSgpr64, writeSgpr64, h, ↓reduceIte]
  rw [readSgpr_writeSgpr_self _ (by omega), readSgpr_writeSgpr_ne _ (by omega),
    readSgpr_writeSgpr_self _ (by omega), pack_hi_lo]

theorem readCell_writeSgpr64 {x : Cell} {i : Nat} (h1 : x ≠ .sgpr i) (h2 : x ≠ .sgpr (i + 1))
    (v : BitVec 64) : (s.writeSgpr64 i v).readCell x = s.readCell x := by
  unfold writeSgpr64
  split
  · rw [readCell_writeSgpr _ h2, readCell_writeSgpr _ h1]
  · rfl

theorem writeSgpr64_of_lt {i : Nat} (h : c.sgprBlock < i + 2) (v : BitVec 64) :
    s.writeSgpr64 i v = s := by
  simp [writeSgpr64, show ¬ i + 2 ≤ c.sgprBlock by omega]

theorem Valid.writeSgpr {s : WaveState c} (h : s.Valid) (i : Nat) (v : BitVec 32) :
    (s.writeSgpr i v).Valid := h.writeCell _ _

theorem Valid.writeSgpr64 {s : WaveState c} (h : s.Valid) (i : Nat) (v : BitVec 64) :
    (s.writeSgpr64 i v).Valid := by
  unfold WaveState.writeSgpr64
  split
  · exact (h.writeSgpr _ _).writeSgpr _ _
  · exact h

/-! ## VGPRs -/

/-- The general read-after-write of an instruction's VGPR write: a lane changes exactly when it
is in the register written, in storage, and committed by `vgprCommitMask`. -/
theorem readVgprLane_writeVgpr (r r' l : Nat) (lanes : BitVec 64) (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeVgpr r lanes v).readVgprLane r' l =
      if r = r' ∧ r < c.vgprBlock ∧ l < c.vgprLanes ∧ (s.vgprCommitMask lanes).getLsbD l = true
      then vget v l 0 else s.readVgprLane r' l := by
  simp only [readVgprLane, readCell, writeVgpr, readVgpr, lane_eq_vget, vget_setIfInBounds]
  by_cases hr : r = r'
  · subst hr
    by_cases hrb : r < c.vgprBlock
    · by_cases hl : l < c.vgprLanes
      · simp only [vget, hl, hrb, dite_true, and_self, true_and, ↓reduceIte,
          Vector.getElem_ofFn]
        cases (s.vgprCommitMask lanes).getLsbD l <;> simp
      · simp [hrb, hl, vget]
    · simp [hrb]
  · simp [hr]

theorem readVgprLane_writeVgpr_ne {r r' : Nat} (h : r ≠ r') (l : Nat) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeVgpr r lanes v).readVgprLane r' l = s.readVgprLane r' l := by
  rw [readVgprLane_writeVgpr]; simp [h]

/-- Lanes outside the commit mask (EXEC-masked, DPP-masked or past the wave) are not written. -/
theorem readVgprLane_writeVgpr_masked {l : Nat} {lanes : BitVec 64}
    (h : (s.vgprCommitMask lanes).getLsbD l = false) (r r' : Nat)
    (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeVgpr r lanes v).readVgprLane r' l = s.readVgprLane r' l := by
  rw [readVgprLane_writeVgpr]; simp [h]

theorem readVgprLane_writeVgpr_self {r l : Nat} {lanes : BitVec 64} (hr : r < c.vgprBlock)
    (hl : l < c.vgprLanes) (h : (s.vgprCommitMask lanes).getLsbD l = true)
    (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeVgpr r lanes v).readVgprLane r l = v[l] := by
  rw [readVgprLane_writeVgpr]; simp [hr, hl, h, vget]

theorem getLsbD_vgprCommitMask (lanes : BitVec 64) (l : Nat) :
    (s.vgprCommitMask lanes).getLsbD l =
      (lanes.getLsbD l && s.vgprWriteMask.getLsbD l && decide (l < c.lanes)) := by
  simp [vgprCommitMask, BitVec.getLsbD_and, WaveConfig.laneMask, WaveConfig.lanes]

/-- Wave32: lanes 32 and up of a 64-lane VGPR file are never written by an instruction. -/
theorem readVgprLane_writeVgpr_w32_upper (hw : c.waveSize = .w32) {l : Nat} (hl : 32 ≤ l)
    (r r' : Nat) (lanes : BitVec 64) (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeVgpr r lanes v).readVgprLane r' l = s.readVgprLane r' l := by
  apply readVgprLane_writeVgpr_masked
  rw [getLsbD_vgprCommitMask]
  simp [WaveConfig.lanes, hw, WaveSize.lanes, show ¬ l < 32 by omega]

theorem readCell_writeVgpr {x : Cell} (h : ∀ r l, x ≠ .vgpr r l) (r : Nat) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) : (s.writeVgpr r lanes v).readCell x = s.readCell x := by
  cases x <;> first | rfl | exact absurd rfl (h _ _)

theorem writeVgpr_of_ge {r : Nat} (h : c.vgprBlock ≤ r) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) : s.writeVgpr r lanes v = s := by
  simp [writeVgpr, setIfInBounds_of_ge _ _ _ h]

theorem readVgprLane_writeVgprLane (r l r' l' : Nat) (v : BitVec 32) :
    (s.writeVgprLane r l v).readVgprLane r' l' =
      if r = r' ∧ l = l' ∧ r < c.vgprBlock ∧ l < c.vgprLanes ∧
          (s.vgprWriteMask &&& c.laneMask).getLsbD l = true
      then v else s.readVgprLane r' l' := by
  unfold writeVgprLane readVgprLane
  split
  · rename_i hm
    rw [readCell_vgpr_writeCell_vgpr]
    simp only [hm, and_true]
  · rename_i hm
    split
    · rename_i h; exact absurd h.2.2.2.2 hm
    · rfl

theorem readVgprLane_setVgprLaneRaw (r l r' l' : Nat) (v : BitVec 32) :
    (s.setVgprLaneRaw r l v).readVgprLane r' l' =
      if r = r' ∧ l = l' ∧ r < c.vgprBlock ∧ l < c.vgprLanes then v
      else s.readVgprLane r' l' :=
  readCell_vgpr_writeCell_vgpr s r l r' l' v

theorem Valid.writeVgpr {s : WaveState c} (h : s.Valid) (r : Nat) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) : (s.writeVgpr r lanes v).Valid :=
  h.of_eq rfl rfl rfl rfl

theorem Valid.writeVgprLane {s : WaveState c} (h : s.Valid) (r l : Nat) (v : BitVec 32) :
    (s.writeVgprLane r l v).Valid := by
  unfold WaveState.writeVgprLane; split
  · exact h.writeCell _ _
  · exact h

theorem Valid.setVgprLaneRaw {s : WaveState c} (h : s.Valid) (r l : Nat) (v : BitVec 32) :
    (s.setVgprLaneRaw r l v).Valid := h.writeCell _ _

/-! ## AccVGPRs -/

theorem readAgprLane_eq (n l : Nat) : s.readAgprLane n l = s.readVgprLane (256 + n) l := rfl

theorem writeAgpr_eq (n : Nat) (lanes : BitVec 64) (v : RjArith.Vgpr c.vgprLanes) :
    s.writeAgpr n lanes v = s.writeVgpr (256 + n) lanes v := rfl

theorem readAgprLane_writeAgpr_self {n l : Nat} {lanes : BitVec 64}
    (hn : 256 + n < c.vgprBlock) (hl : l < c.vgprLanes)
    (h : (s.vgprCommitMask lanes).getLsbD l = true) (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeAgpr n lanes v).readAgprLane n l = v[l] :=
  readVgprLane_writeVgpr_self s hn hl h v

theorem readAgprLane_writeAgpr_ne {n n' : Nat} (h : n ≠ n') (l : Nat) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeAgpr n lanes v).readAgprLane n' l = s.readAgprLane n' l :=
  readVgprLane_writeVgpr_ne s (by simp [accVgprIndex, IsaFamily.accVgprOffset]; omega) l lanes v

/-- A write of an architectural VGPR (`v0`-`v255`) never changes an AccVGPR. -/
theorem readAgprLane_writeVgpr_arch {r : Nat} (hr : r < 256) (n l : Nat) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeVgpr r lanes v).readAgprLane n l = s.readAgprLane n l :=
  readVgprLane_writeVgpr_ne s (by simp [accVgprIndex, IsaFamily.accVgprOffset]; omega) l lanes v

/-- A write of an AccVGPR never changes an architectural VGPR. -/
theorem readVgprLane_writeAgpr_arch {r : Nat} (hr : r < 256) (n l : Nat) (lanes : BitVec 64)
    (v : RjArith.Vgpr c.vgprLanes) :
    (s.writeAgpr n lanes v).readVgprLane r l = s.readVgprLane r l :=
  readVgprLane_writeVgpr_ne s (by simp [accVgprIndex, IsaFamily.accVgprOffset]; omega) l lanes v

end WaveState

/-! ## Special-register cells -/

namespace WaveConfig

theorem sgprAliasEnd_ge (c : WaveConfig) : 16 ≤ c.sgprAliasEnd := by
  unfold sgprAliasEnd; omega

theorem sgprAliasEnd_le (c : WaveConfig) : c.sgprAliasEnd ≤ 108 := by
  unfold sgprAliasEnd; omega

theorem sgprBlock_of_aliases {c : WaveConfig} (h : c.family.aliasesSpecialSgprs = true) :
    c.sgprBlock = 112 := by
  simp only [WaveConfig.sgprBlock, Arch.sgprBlock]
  simp only [WaveConfig.family] at h
  revert h
  cases c.arch.family <;> simp [IsaFamily.aliasesSpecialSgprs, IsaFamily.sgprBlock]

theorem vccCell_inBounds (c : WaveConfig) (b : Bool) : (c.vccCell b).InBounds c := by
  unfold vccCell
  split
  · rename_i h
    simp only [Cell.InBounds, sgprBlock_of_aliases h]
    have := c.sgprAliasEnd_le
    cases b <;> simp <;> omega
  · split <;> simp [Cell.InBounds]

theorem flatScratchCell_inBounds (c : WaveConfig) (b : Bool) :
    (c.flatScratchCell b).InBounds c := by
  unfold flatScratchCell
  split
  · rename_i h
    simp only [Cell.InBounds, sgprBlock_of_aliases h]
    have := c.sgprAliasEnd_le
    cases b <;> simp <;> omega
  · split <;> simp [Cell.InBounds]

theorem vccCell_lo_ne_hi (c : WaveConfig) : c.vccCell false ≠ c.vccCell true := by
  unfold vccCell; split <;> simp

theorem flatScratchCell_lo_ne_hi (c : WaveConfig) :
    c.flatScratchCell false ≠ c.flatScratchCell true := by
  unfold flatScratchCell; split <;> simp

theorem vccCell_ne_flatScratchCell (c : WaveConfig) (b b' : Bool) :
    c.vccCell b ≠ c.flatScratchCell b' := by
  unfold vccCell flatScratchCell
  split
  · have := c.sgprAliasEnd_ge
    cases b <;> cases b' <;> simp <;> omega
  · cases b <;> cases b' <;> simp

/-- gfx942: VCC is SGPR pair `alias_end - 2`. -/
theorem vccCell_cdna3 {c : WaveConfig} (h : c.family = .cdna3) (b : Bool) :
    c.vccCell b = .sgpr (c.sgprAliasEnd - 2 + b.toNat) := by
  simp [vccCell, h, IsaFamily.aliasesSpecialSgprs]

/-- gfx942: FLAT_SCRATCH is SGPR pair `alias_end - 6`. -/
theorem flatScratchCell_cdna3 {c : WaveConfig} (h : c.family = .cdna3) (b : Bool) :
    c.flatScratchCell b = .sgpr (c.sgprAliasEnd - 6 + b.toNat) := by
  simp [flatScratchCell, h, IsaFamily.aliasesSpecialSgprs]

/-- gfx950 does not alias VCC or FLAT_SCRATCH into SGPRs. -/
theorem gfx950_not_aliased {c : WaveConfig} (h : c.arch = .gfx950) :
    c.family.aliasesSpecialSgprs = false := by
  simp [WaveConfig.family, h, Arch.family, IsaFamily.aliasesSpecialSgprs]

theorem laneMask_w32 {c : WaveConfig} (hw : c.waveSize = .w32) : c.laneMask = loMask64 := by
  simp only [WaveConfig.laneMask, hw]; rfl

theorem laneMask_w64 {c : WaveConfig} (hw : c.waveSize = .w64) :
    c.laneMask = BitVec.allOnes 64 := by
  simp only [WaveConfig.laneMask, hw]; rfl

end WaveConfig

theorem hi32_maskedUpdate_loMask (x v : BitVec 64) : hi32 (maskedUpdate x v loMask64) = hi32 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_hi32, getLsbD_hi32]
  simp only [maskedUpdate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_loMask64]
  simp [show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega]

theorem maskedUpdate_allOnes (x v : BitVec 64) : maskedUpdate x v (BitVec.allOnes 64) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [maskedUpdate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> cases v.getLsbD i <;> rfl

namespace WaveState

variable {c : WaveConfig} (s : WaveState c)

/-! ## EXEC -/

@[simp] theorem execMask_setExec (v : BitVec 64) : (s.setExec v).execMask = v &&& c.laneMask :=
  maskedUpdate_and_mask s.exec v c.laneMask

/-- `set_exec` keeps the non-lane bits (wave32 EXEC_HI). -/
theorem execRaw_setExec_nonlane (v : BitVec 64) :
    (s.setExec v).execRaw &&& ~~~c.laneMask = s.execRaw &&& ~~~c.laneMask :=
  maskedUpdate_and_not_mask s.exec v c.laneMask

theorem hi32_execRaw_setExec_w32 (hw : c.waveSize = .w32) (v : BitVec 64) :
    hi32 (s.setExec v).execRaw = hi32 s.execRaw := by
  simp only [execRaw, setExec, WaveConfig.laneMask_w32 hw]
  exact hi32_maskedUpdate_loMask _ _

theorem execRaw_setExec_w64 (hw : c.waveSize = .w64) (v : BitVec 64) :
    (s.setExec v).execRaw = v := by
  simp only [execRaw, setExec, WaveConfig.laneMask_w64 hw]
  exact maskedUpdate_allOnes _ _

@[simp] theorem execRaw_writeExec (v : BitVec 64) : (s.writeExec v).execRaw = v := rfl

@[simp] theorem execRaw_setExecRaw (v : BitVec 64) : (s.setExecRaw v).execRaw = v := rfl

theorem execRaw_writeExecLo (v : BitVec 32) :
    (s.writeExecLo v).execRaw = pack (hi32 s.execRaw) v := setLo_eq _ _

theorem execRaw_writeExecHi (v : BitVec 32) :
    (s.writeExecHi v).execRaw = pack v (lo32 s.execRaw) := setHi_eq _ _

/-- Wave32: writing EXEC_HI (scalar scratch) does not change the active lanes. -/
theorem execMask_writeExecHi_w32 (hw : c.waveSize = .w32) (v : BitVec 32) :
    (s.writeExecHi v).execMask = s.execMask := by
  simp only [execMask, writeExecHi, writeCell, WaveConfig.laneMask_w32 hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [setHi, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, getLsbD_loMask64]
  by_cases h : i < 32 <;> simp [h]

theorem readCell_setExec {x : Cell} (h1 : x ≠ .execLo) (h2 : x ≠ .execHi) (v : BitVec 64) :
    (s.setExec v).readCell x = s.readCell x := by
  cases x <;> simp_all [readCell, setExec]

theorem readCell_writeExec {x : Cell} (h1 : x ≠ .execLo) (h2 : x ≠ .execHi) (v : BitVec 64) :
    (s.writeExec v).readCell x = s.readCell x := by
  cases x <;> simp_all [readCell, writeExec]

theorem readCell_writeExecLo {x : Cell} (h : x ≠ .execLo) (v : BitVec 32) :
    (s.writeExecLo v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

theorem readCell_writeExecHi {x : Cell} (h : x ≠ .execHi) (v : BitVec 32) :
    (s.writeExecHi v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

theorem Valid.setExec {s : WaveState c} (h : s.Valid) (v : BitVec 64) : (s.setExec v).Valid :=
  h.of_eq rfl rfl rfl rfl
theorem Valid.writeExec {s : WaveState c} (h : s.Valid) (v : BitVec 64) :
    (s.writeExec v).Valid := h.of_eq rfl rfl rfl rfl
theorem Valid.setExecRaw {s : WaveState c} (h : s.Valid) (v : BitVec 64) :
    (s.setExecRaw v).Valid := h.of_eq rfl rfl rfl rfl
theorem Valid.writeExecLo {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.writeExecLo v).Valid := h.writeCell _ _
theorem Valid.writeExecHi {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.writeExecHi v).Valid := h.writeCell _ _

/-! ## VCC -/

@[simp] theorem vccRaw_setVccRaw (v : BitVec 64) : (s.setVccRaw v).vccRaw = v := by
  unfold vccRaw setVccRaw
  rw [readCell_writeCell_self _ (c.vccCell_inBounds true),
    readCell_writeCell_ne _ (c.vccCell_lo_ne_hi).symm,
    readCell_writeCell_self _ (c.vccCell_inBounds false), pack_hi_lo]

theorem readCell_setVccRaw {x : Cell} (h1 : x ≠ c.vccCell false) (h2 : x ≠ c.vccCell true)
    (v : BitVec 64) : (s.setVccRaw v).readCell x = s.readCell x := by
  unfold setVccRaw
  rw [readCell_writeCell_ne _ (Ne.symm h2), readCell_writeCell_ne _ (Ne.symm h1)]

@[simp] theorem vccMask_setVcc (v : BitVec 64) : (s.setVcc v).vccMask = v &&& c.laneMask := by
  unfold vccMask setVcc
  split <;> rw [vccRaw_setVccRaw]
  exact maskedUpdate_and_mask _ _ _

theorem vccRaw_setVcc_w64 (hw : c.waveSize = .w64) (v : BitVec 64) :
    (s.setVcc v).vccRaw = v := by
  simp only [setVcc, hw, vccRaw_setVccRaw]

/-- Wave32: a lane-mask VCC write keeps VCC_HI. -/
theorem hi32_vccRaw_setVcc_w32 (hw : c.waveSize = .w32) (v : BitVec 64) :
    hi32 (s.setVcc v).vccRaw = hi32 s.vccRaw := by
  simp only [setVcc, hw, vccRaw_setVccRaw, WaveConfig.laneMask_w32 hw]
  exact hi32_maskedUpdate_loMask _ _

theorem vccRaw_setVcc_nonlane (v : BitVec 64) :
    (s.setVcc v).vccRaw &&& ~~~c.laneMask = s.vccRaw &&& ~~~c.laneMask := by
  unfold setVcc
  split
  · rename_i hw
    rw [vccRaw_setVccRaw, WaveConfig.laneMask_w64 hw]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · rw [vccRaw_setVccRaw]; exact maskedUpdate_and_not_mask _ _ _

/-- On gfx942 VCC is read from SGPRs `alias_end - 2` and `alias_end - 1`. -/
theorem vccRaw_cdna3 (h : c.family = .cdna3) : s.vccRaw = s.readSgpr64 (c.sgprAliasEnd - 2) := by
  simp [vccRaw, readSgpr64, readSgpr, WaveConfig.vccCell_cdna3 h]

/-- Elsewhere VCC is the wave-owned pair. -/
theorem vccRaw_of_not_aliased (h : c.family.aliasesSpecialSgprs = false) : s.vccRaw = s.vcc := by
  simp [vccRaw, WaveConfig.vccCell, h, readCell]

theorem Valid.setVccRaw {s : WaveState c} (h : s.Valid) (v : BitVec 64) : (s.setVccRaw v).Valid :=
  (h.writeCell _ _).writeCell _ _
theorem Valid.setVcc {s : WaveState c} (h : s.Valid) (v : BitVec 64) : (s.setVcc v).Valid :=
  h.setVccRaw _

/-! ## FLAT_SCRATCH -/

@[simp] theorem flatScratch_setFlatScratch (v : BitVec 64) :
    (s.setFlatScratch v).flatScratch = v := by
  unfold flatScratch setFlatScratch
  rw [readCell_writeCell_self _ (c.flatScratchCell_inBounds true),
    readCell_writeCell_ne _ (c.flatScratchCell_lo_ne_hi).symm,
    readCell_writeCell_self _ (c.flatScratchCell_inBounds false), pack_hi_lo]

theorem readCell_setFlatScratch {x : Cell} (h1 : x ≠ c.flatScratchCell false)
    (h2 : x ≠ c.flatScratchCell true) (v : BitVec 64) :
    (s.setFlatScratch v).readCell x = s.readCell x := by
  unfold setFlatScratch
  rw [readCell_writeCell_ne _ (Ne.symm h2), readCell_writeCell_ne _ (Ne.symm h1)]

theorem vccRaw_setFlatScratch (v : BitVec 64) : (s.setFlatScratch v).vccRaw = s.vccRaw := by
  unfold vccRaw
  rw [readCell_setFlatScratch _ (c.vccCell_ne_flatScratchCell _ _)
      (c.vccCell_ne_flatScratchCell _ _),
    readCell_setFlatScratch _ (c.vccCell_ne_flatScratchCell _ _)
      (c.vccCell_ne_flatScratchCell _ _)]

theorem flatScratch_setVccRaw (v : BitVec 64) : (s.setVccRaw v).flatScratch = s.flatScratch := by
  unfold flatScratch
  rw [readCell_setVccRaw _ (c.vccCell_ne_flatScratchCell _ _).symm
      (c.vccCell_ne_flatScratchCell _ _).symm,
    readCell_setVccRaw _ (c.vccCell_ne_flatScratchCell _ _).symm
      (c.vccCell_ne_flatScratchCell _ _).symm]

/-- On gfx942 FLAT_SCRATCH is read from SGPRs `alias_end - 6` and `alias_end - 5`. -/
theorem flatScratch_cdna3 (h : c.family = .cdna3) :
    s.flatScratch = s.readSgpr64 (c.sgprAliasEnd - 6) := by
  simp [flatScratch, readSgpr64, readSgpr, WaveConfig.flatScratchCell_cdna3 h]

theorem flatScratch_of_not_aliased (h : c.family.aliasesSpecialSgprs = false) :
    s.flatScratch = s.scratch.flatScratch := by
  simp [flatScratch, WaveConfig.flatScratchCell, h, readCell]

theorem Valid.setFlatScratch {s : WaveState c} (h : s.Valid) (v : BitVec 64) :
    (s.setFlatScratch v).Valid := (h.writeCell _ _).writeCell _ _

/-! ## M0, PC -/

@[simp] theorem readM0_setM0 (v : BitVec 32) : (s.setM0 v).readM0 = v := rfl

theorem readCell_setM0 {x : Cell} (h : x ≠ .m0) (v : BitVec 32) :
    (s.setM0 v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

theorem Valid.setM0 {s : WaveState c} (h : s.Valid) (v : BitVec 32) : (s.setM0 v).Valid :=
  h.writeCell _ _

@[simp] theorem pc_setPc (v : BitVec 64) : (s.setPc v).pc = v := rfl

theorem readCell_setPc {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) (v : BitVec 64) :
    (s.setPc v).readCell x = s.readCell x := by
  cases x <;> simp_all [readCell, setPc]

theorem Valid.setPc {s : WaveState c} (h : s.Valid) (v : BitVec 64) : (s.setPc v).Valid :=
  h.of_eq rfl rfl rfl rfl

/-! ## STATUS and SCC -/

@[simp] theorem statusRaw_setStatusRaw (v : BitVec 32) : (s.setStatusRaw v).statusRaw = v := rfl

theorem readCell_setStatusRaw {x : Cell} (h : x ≠ .status) (v : BitVec 32) :
    (s.setStatusRaw v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

example : bitMask 0 = 1#32 := by decide

@[simp] theorem readScc_writeScc (b : Bool) : (s.writeScc b).readScc = b := by
  cases b <;> simp [readScc, writeScc, setStatusRaw, writeCell, bitMask, getLsbD_fieldMask32]

/-- `write_scc` changes only STATUS bit 0. -/
theorem getLsbD_status_writeScc {i : Nat} (h : i ≠ 0) (b : Bool) :
    (s.writeScc b).status.getLsbD i = s.status.getLsbD i := by
  have hb : (bitMask 0).getLsbD i = false := by
    simp only [bitMask, getLsbD_fieldMask32, decide_eq_false_iff_not]; omega
  by_cases hi : i < 32
  · cases b <;> simp only [writeScc, setStatusRaw, writeCell, Bool.false_eq_true,
      eq_self_iff_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hb, hi, decide_true, Bool.or_false, Bool.not_false, Bool.and_true]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

@[simp] theorem statusHalt_setStatusHalt (b : Bool) : (s.setStatusHalt b).statusHalt = b := by
  cases b <;> simp [statusHalt, setStatusHalt, setStatusRaw, writeCell, bitMask,
    getLsbD_fieldMask32, statusHaltBit]

theorem getLsbD_status_setStatusHalt {i : Nat} (h : i ≠ statusHaltBit) (b : Bool) :
    (s.setStatusHalt b).status.getLsbD i = s.status.getLsbD i := by
  have hb : (bitMask statusHaltBit).getLsbD i = false := by
    simp only [statusHaltBit] at h
    simp only [bitMask, getLsbD_fieldMask32, statusHaltBit, decide_eq_false_iff_not]; omega
  by_cases hi : i < 32
  · cases b <;> simp only [setStatusHalt, setStatusRaw, writeCell, Bool.false_eq_true,
      eq_self_iff_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hb, hi, decide_true, Bool.or_false, Bool.not_false, Bool.and_true]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

theorem Valid.setStatusRaw {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.setStatusRaw v).Valid := h.writeCell _ _
theorem Valid.writeScc {s : WaveState c} (h : s.Valid) (b : Bool) : (s.writeScc b).Valid := by
  unfold WaveState.writeScc WaveState.setStatusRaw; exact h.writeCell _ _
theorem Valid.setStatusHalt {s : WaveState c} (h : s.Valid) (b : Bool) :
    (s.setStatusHalt b).Valid := by
  unfold WaveState.setStatusHalt WaveState.setStatusRaw; exact h.writeCell _ _

/-! ## MODE -/

@[simp] theorem modeRaw_setModeRaw (v : BitVec 32) : (s.setModeRaw v).modeRaw = v := rfl

theorem readCell_setModeRaw {x : Cell} (h : x ≠ .mode) (v : BitVec 32) :
    (s.setModeRaw v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

theorem setFpRoundMode_mask (v : BitVec 32) :
    (s.setFpRoundMode v).mode &&& modeFpRoundMask = v &&& modeFpRoundMask :=
  maskedUpdate_and_mask _ _ _

theorem setFpRoundMode_frame (v : BitVec 32) :
    (s.setFpRoundMode v).mode &&& ~~~modeFpRoundMask = s.mode &&& ~~~modeFpRoundMask :=
  maskedUpdate_and_not_mask _ _ _

theorem fpRoundModeF32_setFpRoundMode (v : BitVec 32) :
    (s.setFpRoundMode v).fpRoundModeF32 = v &&& 3#32 := by
  have h3 : (3#32 : BitVec 32) = modeFpRoundMask &&& 3#32 := by decide
  unfold fpRoundModeF32
  rw [h3, ← BitVec.and_assoc, setFpRoundMode_mask, BitVec.and_assoc]

theorem setFpDenormMode_mask (v : BitVec 32) :
    (s.setFpDenormMode v).mode &&& modeFpDenormMask = (v <<< 4) &&& modeFpDenormMask :=
  maskedUpdate_and_mask _ _ _

theorem setFpDenormMode_frame (v : BitVec 32) :
    (s.setFpDenormMode v).mode &&& ~~~modeFpDenormMask = s.mode &&& ~~~modeFpDenormMask :=
  maskedUpdate_and_not_mask _ _ _

theorem condStackPtr_setCondStackPtr (csp : BitVec 32) :
    (s.setCondStackPtr csp).condStackPtr = csp &&& fieldMask32 0 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [condStackPtr, setCondStackPtr, setModeRaw, writeCell, modeCspMask, modeCspShift,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, getLsbD_fieldMask32]
  by_cases h : i < 3
  · simp [h, hi, show 29 + i < 32 by omega]
  · simp [h, show ¬ 29 + i < 32 by omega]

theorem setCondStackPtr_frame (csp : BitVec 32) :
    (s.setCondStackPtr csp).mode &&& ~~~modeCspMask = s.mode &&& ~~~modeCspMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [setCondStackPtr, setModeRaw, writeCell, modeCspMask, modeCspShift,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    getLsbD_fieldMask32]
  by_cases h : 29 ≤ i
  · simp [h, hi]
  · simp [h, show i < 29 by omega]

theorem modeLayoutToSetVgprMsb_setVgprMsbToModeLayout (v : BitVec 8) :
    modeLayoutToSetVgprMsb (setVgprMsbToModeLayout v) = v := by
  unfold modeLayoutToSetVgprMsb setVgprMsbToModeLayout
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> subst h <;> simp

@[simp] theorem vgprMsbMode_setVgprMsbMode (v : BitVec 8) :
    (s.setVgprMsbMode v).vgprMsbMode = v := by
  have hb : (((s.mode &&& ~~~vgprMsbModeMask) |||
      ((setVgprMsbToModeLayout v).setWidth 32 <<< vgprMsbModeShift)) >>> vgprMsbModeShift).setWidth 8
      = setVgprMsbToModeLayout v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, vgprMsbModeMask,
      vgprMsbModeShift, getLsbD_fieldMask32]
    simp [hi, show 12 + i < 32 by omega, show i < 32 by omega, show 12 + i < 20 by omega,
      show ¬ 12 + i < 12 by omega]
  simp only [vgprMsbMode, setVgprMsbMode, writeCell]
  rw [hb, modeLayoutToSetVgprMsb_setVgprMsbToModeLayout]

theorem setVgprMsbMode_frame (v : BitVec 8) :
    (s.setVgprMsbMode v).mode &&& ~~~vgprMsbModeMask = s.mode &&& ~~~vgprMsbModeMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [setVgprMsbMode, writeCell, vgprMsbModeMask, vgprMsbModeShift, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    getLsbD_fieldMask32]
  by_cases h1 : 12 ≤ i
  · by_cases h2 : i < 20
    · simp [h1, h2, hi]
    · have hR : (setVgprMsbToModeLayout v).getLsbD (i - 12) = false :=
        BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h1, h2, hi, hR]
  · simp [h1, show i < 12 by omega]

theorem Valid.setModeRaw {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.setModeRaw v).Valid := h.writeCell _ _
theorem Valid.setVgprMsbMode {s : WaveState c} (h : s.Valid) (v : BitVec 8) :
    (s.setVgprMsbMode v).Valid := h.writeCell _ _
theorem Valid.setCondStackPtr {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.setCondStackPtr v).Valid := by
  unfold WaveState.setCondStackPtr WaveState.setModeRaw; exact h.writeCell _ _
theorem Valid.setFpRoundMode {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.setFpRoundMode v).Valid := by
  unfold WaveState.setFpRoundMode WaveState.setModeRaw; exact h.writeCell _ _
theorem Valid.setFpDenormMode {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.setFpDenormMode v).Valid := by
  unfold WaveState.setFpDenormMode WaveState.setModeRaw; exact h.writeCell _ _

/-! ## TRAPSTS and TTMPs -/

@[simp] theorem trapstsRaw_setTrapsts (v : BitVec 32) : (s.setTrapsts v).trapstsRaw = v := rfl

theorem readCell_setTrapsts {x : Cell} (h : x ≠ .trapsts) (v : BitVec 32) :
    (s.setTrapsts v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

theorem getLsbD_trapsts_latchMemoryViolation (i : Nat) :
    s.latchMemoryViolation.trapsts.getLsbD i = (s.trapsts.getLsbD i || decide (i = 8)) := by
  simp only [latchMemoryViolation, setTrapsts, writeCell, bitMask, BitVec.getLsbD_or,
    getLsbD_fieldMask32]
  by_cases h : i = 8
  · simp [h]
  · simp [h]; omega

theorem readTtmp_setTtmp_self {i : Nat} (h : i < 16) (v : BitVec 32) :
    (s.setTtmp i v).readTtmp i = v :=
  readCell_writeCell_self s (x := .ttmp i) h v

theorem readTtmp_setTtmp_ne {i j : Nat} (h : i ≠ j) (v : BitVec 32) :
    (s.setTtmp i v).readTtmp j = s.readTtmp j :=
  readCell_writeCell_ne s (by simpa using h) v

theorem readCell_setTtmp {x : Cell} {i : Nat} (h : x ≠ .ttmp i) (v : BitVec 32) :
    (s.setTtmp i v).readCell x = s.readCell x := readCell_writeCell_ne s (Ne.symm h) v

theorem readTtmp_of_ge {i : Nat} (h : 16 ≤ i) : s.readTtmp i = 0 :=
  readCell_of_not_inBounds s (x := .ttmp i) (by simp [Cell.InBounds]; omega)

theorem setTtmp_of_ge {i : Nat} (h : 16 ≤ i) (v : BitVec 32) : s.setTtmp i v = s :=
  writeCell_of_not_inBounds s (x := .ttmp i) (by simp [Cell.InBounds]; omega) v

theorem Valid.setTrapsts {s : WaveState c} (h : s.Valid) (v : BitVec 32) :
    (s.setTrapsts v).Valid := h.writeCell _ _
theorem Valid.latchMemoryViolation {s : WaveState c} (h : s.Valid) :
    s.latchMemoryViolation.Valid := by
  unfold WaveState.latchMemoryViolation WaveState.setTrapsts; exact h.writeCell _ _
theorem Valid.setTtmp {s : WaveState c} (h : s.Valid) (i : Nat) (v : BitVec 32) :
    (s.setTtmp i v).Valid := h.writeCell _ _

/-! ## Trap handler entry and exit -/

@[simp] theorem inTrapHandler_setInTrapHandler (v : Bool) :
    (s.setInTrapHandler v).trap.inTrapHandler = v := by
  unfold setInTrapHandler
  split
  · rename_i h; simpa using h
  · rfl

/-- Entering the handler sets STATUS.PRIV. -/
theorem priv_setInTrapHandler_true (h : s.trap.inTrapHandler = false) :
    (s.setInTrapHandler true).status.getLsbD statusPrivBit = true := by
  unfold setInTrapHandler
  simp [h, bitMask, getLsbD_fieldMask32, statusPrivBit]

/-- Leaving the handler applies a debugger-edited EXEC to the active lanes. -/
theorem execMask_setInTrapHandler_false (h1 : s.trap.inTrapHandler = true)
    (h2 : s.trap.resumeExecEdited = true) :
    (s.setInTrapHandler false).execMask = s.trap.savedExec &&& c.laneMask := by
  unfold setInTrapHandler
  simp only [h1, h2, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.and_self]
  exact execMask_setExec s _

theorem shaderCanWriteTtmp_setInTrapHandler_true :
    (s.setInTrapHandler true).shaderCanWriteTtmp = true := by
  simp [shaderCanWriteTtmp]

@[simp] theorem inTrapHandler_returnFromTrap : s.returnFromTrap.trap.inTrapHandler = false := by
  simp [returnFromTrap, setStatusRaw, writeCell]

theorem priv_returnFromTrap : s.returnFromTrap.status.getLsbD statusPrivBit = false := by
  simp [returnFromTrap, setStatusRaw, writeCell, bitMask, getLsbD_fieldMask32, statusPrivBit]

theorem setInTrapHandler_sgpr (v : Bool) : (s.setInTrapHandler v).sgpr = s.sgpr := by
  unfold setInTrapHandler; split
  · rfl
  · dsimp only; split <;> rfl

theorem setInTrapHandler_vgpr (v : Bool) : (s.setInTrapHandler v).vgpr = s.vgpr := by
  unfold setInTrapHandler; split
  · rfl
  · dsimp only; split <;> rfl

theorem Valid.setInTrapHandler {s : WaveState c} (h : s.Valid) (v : Bool) :
    (s.setInTrapHandler v).Valid := by
  unfold WaveState.setInTrapHandler
  split
  · exact h
  · apply h.of_eq <;> (dsimp only; split <;> rfl)

theorem Valid.returnFromTrap {s : WaveState c} (h : s.Valid) : s.returnFromTrap.Valid := by
  unfold WaveState.returnFromTrap WaveState.setStatusRaw
  exact (h.setInTrapHandler false).writeCell _ _

/-! ## Run state, errors, write mask -/

@[simp] theorem run_setRunState (r : RunState) : (s.setRunState r).run = r := rfl

theorem Valid.setRunState {s : WaveState c} (h : s.Valid) {r : RunState}
    (hr : r.reachableOn c.family = true) : (s.setRunState r).Valid :=
  ⟨h.writeMask, h.wait, hr, h.ident⟩

@[simp] theorem execError_reportExecError (e : ExecError) :
    (s.reportExecError e).execError = some e := rfl

@[simp] theorem execError_clearExecError : s.clearExecError.execError = none := rfl

theorem Valid.reportExecError {s : WaveState c} (h : s.Valid) (e : ExecError) :
    (s.reportExecError e).Valid := h.of_eq rfl rfl rfl rfl
theorem Valid.clearExecError {s : WaveState c} (h : s.Valid) : s.clearExecError.Valid :=
  h.of_eq rfl rfl rfl rfl

@[simp] theorem vgprWriteMaskView_setVgprWriteMask (v : BitVec 64) :
    (s.setVgprWriteMask v).vgprWriteMaskView = v &&& c.laneMask := by
  simp [vgprWriteMaskView, setVgprWriteMask, BitVec.and_assoc]

/-- With a valid state the stored write mask is already the lane-masked view. -/
theorem Valid.vgprWriteMaskView_eq {s : WaveState c} (h : s.Valid) :
    s.vgprWriteMaskView = s.vgprWriteMask := by
  have hw := h.writeMask
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => x.getLsbD i) hw
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at this
  simp only [vgprWriteMaskView, BitVec.getLsbD_and]
  cases hm : s.vgprWriteMask.getLsbD i <;> cases hl : c.laneMask.getLsbD i <;> simp_all

theorem Valid.setVgprWriteMask {s : WaveState c} (h : s.Valid) (v : BitVec 64) :
    (s.setVgprWriteMask v).Valid where
  writeMask := by
    show (v &&& c.laneMask) &&& ~~~c.laneMask = 0
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases v.getLsbD i <;> cases c.laneMask.getLsbD i <;> simp
  wait := h.wait
  run := h.run
  ident := h.ident

/-! ## Dispatch -/

theorem nextGeneration_ne_zero (g : BitVec 64) : nextGeneration g ≠ 0 := by
  unfold nextGeneration
  split
  · decide
  · assumption

/-- A dispatched wave is valid. -/
theorem dispatch_valid (c : ValidConfig) (ident : WaveIdent) (h : ident.Placed c.1.arch)
    (pc : BitVec 64) (scratch : ScratchState) :
    (WaveState.dispatch c ident pc scratch).Valid where
  writeMask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [WaveState.dispatch, dispatchRaw, BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases c.1.laneMask.getLsbD i <;> simp
  wait := by show WaitCounters.Valid {}; decide
  run := rfl
  ident := ⟨h, nextGeneration_ne_zero _⟩

theorem dispatch_execMask (c : ValidConfig) (ident : WaveIdent) (pc : BitVec 64)
    (scratch : ScratchState) :
    (WaveState.dispatch c ident pc scratch).execMask = c.1.laneMask := by
  simp [WaveState.dispatch, dispatchRaw, execMask]

theorem dispatch_readSgpr (c : ValidConfig) (ident : WaveIdent) (pc : BitVec 64)
    (scratch : ScratchState) (i : Nat) : (WaveState.dispatch c ident pc scratch).readSgpr i = 0 := by
  simp only [WaveState.dispatch, dispatchRaw, readSgpr, readCell, vget]
  split <;> simp

theorem dispatch_readVgprLane (c : ValidConfig) (ident : WaveIdent) (pc : BitVec 64)
    (scratch : ScratchState) (r l : Nat) :
    (WaveState.dispatch c ident pc scratch).readVgprLane r l = 0 := by
  simp only [WaveState.dispatch, dispatchRaw, readVgprLane, readCell, lane_eq_vget, vget,
    zeroVgpr]
  split <;> (try split) <;> simp

end WaveState

end RjIsa
