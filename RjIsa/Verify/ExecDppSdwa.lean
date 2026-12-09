-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Exec.Table

/-!
# Lemmas about the DPP/SDWA modifier paths (U-DPPSDWA)

* Composition: a class's form with its modifier path joined (`Families.DppSdwa.compose`) runs the
  class's own body on every encoding whose `src0` does not select the modifier path
  (`compose_lockedBody`, `executeInstruction_compose`); the class's base lemmas therefore restate
  with the precondition `modifierPath i = false`.
-/

namespace RjIsa.Exec.DppSdwa

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Families.DppSdwa RjIsa.Glue.DppSdwa

/-- Joining a modifier path keeps a form's flags. -/
theorem compose_flags (cls : Nat) (f : Cdna4.Form) :
    (compose cls f).isValu = f.isValu ∧ (compose cls f).isSalu = f.isSalu ∧
      (compose cls f).vskip = f.vskip ∧ (compose cls f).name = f.name := by
  unfold compose
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Off the modifier path the joined form runs the class's own body. -/
theorem compose_callback {c : WaveConfig} {f : Cdna4.Form} {i : Decode.DecodedInst}
    (hm : modifierPath i = false) : (compose i.cls f).callback c i = f.callback c i := by
  unfold modifierPath at hm
  unfold compose Cdna4.Form.callback
  split
  · rfl
  · rename_i m h
    rw [h] at hm
    simp only [hm, Bool.false_eq_true, ↓reduceIte]

theorem compose_lockedBody {c : WaveConfig} {f : Cdna4.Form} {i : Decode.DecodedInst}
    (hm : modifierPath i = false) :
    Step.lockedBody c (compose i.cls f) i = Step.lockedBody c f i := by
  obtain ⟨h1, h2, -, -⟩ := compose_flags i.cls f
  simp only [Step.lockedBody, h1, h2, compose_callback hm]

/-- Off the modifier path a table with the modifier paths joined executes as the table. -/
theorem executeInstruction_compose {c : WaveConfig} {i : Decode.DecodedInst} {s : WaveState c}
    {t : Nat → Option Cdna4.Form} (hm : modifierPath i = false) :
    Step.executeInstruction c i s (fun k => (t k).map (compose k)) =
      Step.executeInstruction c i s t := by
  unfold Step.executeInstruction
  dsimp only
  cases t i.cls with
  | none => rfl
  | some f => simp only [Option.map_some, compose_lockedBody hm]

/-- Off the modifier path, pointwise: a table whose entry at the instruction's class is another
table's entry with the modifier path joined executes as that table (for a family table whose
production lookup is a hypothesis, as the U-VFP boundary lemmas take it). -/
theorem executeInstruction_compose_at {c : WaveConfig} {i : Decode.DecodedInst}
    {s : WaveState c} {t t' : Nat → Option Cdna4.Form}
    (ht : t' i.cls = (t i.cls).map (compose i.cls)) (hm : modifierPath i = false) :
    Step.executeInstruction c i s t' = Step.executeInstruction c i s t := by
  unfold Step.executeInstruction
  rw [ht]
  cases t i.cls with
  | none => rfl
  | some f => simp only [Option.map_some, compose_lockedBody hm]

/-! ## The modifier path -/

/-- On the modifier path (its `src0` selects it) the joined form runs the modifier body. -/
theorem compose_callback_modifier {c : WaveConfig} {f : Cdna4.Form} {i : Decode.DecodedInst}
    {m : ModifierForm} (ht : table i.cls = some m) (hs : m.sel (i.get "src0") = true) :
    (compose i.cls f).callback c i = m.body c i (srcOperandsMeta i) (dstOperandsMeta i) := by
  unfold compose Cdna4.Form.callback
  rw [ht]
  simp only [hs, ↓reduceIte]

/-- On the modifier path the locked body is the modifier body under the class's lock. -/
theorem compose_lockedBody_modifier {c : WaveConfig} {f : Cdna4.Form} {i : Decode.DecodedInst}
    {m : ModifierForm} (ht : table i.cls = some m) (hs : m.sel (i.get "src0") = true) :
    Step.lockedBody c (compose i.cls f) i =
      Step.lockedX c f.isValu f.isSalu (dstOperandsMeta i)
        (m.body c i (srcOperandsMeta i) (dstOperandsMeta i)) := by
  obtain ⟨h1, h2, -, -⟩ := compose_flags i.cls f
  simp only [Step.lockedBody, h1, h2, compose_callback_modifier ht hs]

/-- Slice factoring at the callback boundary of any table: the post-state is the slice execution
of the locked body of the instruction's form (`exec_eq_slice`), with the reported ALU causes
raised and the events applied (`Step.afterBody`). -/
theorem executeInstruction_eq_slice {c : WaveConfig} {i : Decode.DecodedInst} {s t : WaveState c}
    {e : Effects} {al : List Allow} {tb : Nat → Option Cdna4.Form}
    (h : Step.executeInstruction c i s tb = .done t e al) :
    ∃ (f : Cdna4.Form) (r : Result), tb i.cls = some f ∧
      t = Step.afterBody (applyWrites s (execSlice (Step.lockedBody c f i).eff
        (project s (Step.lockedBody c f i).eff))) r := by
  unfold Step.executeInstruction at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i t' r hrun
      simp only [Outcome.done.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      obtain ⟨hr, -⟩ := runBody_ok_iff.1 hrun
      have := runBody_eq_slice hr
      rw [hrun, Except.ok.injEq, Prod.mk.injEq] at this
      exact ⟨f, r, hf, by rw [this.1]⟩

/-- Slice factoring on the modifier path: an instruction whose `src0` selects its class's
modifier path executes as the slice execution of the modifier body under the class's lock. -/
theorem modifier_executeInstruction_eq_slice {c : WaveConfig} {i : Decode.DecodedInst}
    {s t : WaveState c} {e : Effects} {al : List Allow} {f : Cdna4.Form} {m : ModifierForm}
    (hf : Table.forms i.cls = some (compose i.cls f)) (ht : table i.cls = some m)
    (hs : m.sel (i.get "src0") = true)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ r : Result, t = Step.afterBody (applyWrites s (execSlice
      (Step.lockedX c f.isValu f.isSalu (dstOperandsMeta i)
        (m.body c i (srcOperandsMeta i) (dstOperandsMeta i))).eff
      (project s (Step.lockedX c f.isValu f.isSalu (dstOperandsMeta i)
        (m.body c i (srcOperandsMeta i) (dstOperandsMeta i))).eff))) r := by
  obtain ⟨f', r, hf', rfl⟩ := executeInstruction_eq_slice h
  rw [hf] at hf'
  cases hf'
  exact ⟨r, by rw [compose_lockedBody_modifier ht hs]⟩

/-! ## The DPP write-mask scope -/

/-- The valuation a `ScopedVgprWriteMask` bound to `m` shows its body. -/
def narrowG (x : Loc) (m : BitVec 64) (g : Loc → BitVec 64) : Loc → BitVec 64 :=
  fun y => if y = x then g y &&& m else g y

theorem narrowLoc_run {α : Type} (x : Loc) (m : BitVec 64) (rd : Rd α) (g : Loc → BitVec 64) :
    (narrowLoc x m rd).run g = rd.run (narrowG x m g) := by
  induction rd with
  | pure a => rfl
  | get y k ih =>
    simp only [narrowLoc, Rd.run]
    exact ih _

theorem withWm_run (m : BitVec 64) (b : Body) (g : Loc → BitVec 64) :
    (ExceptT.run (withWm m b)).run g = (ExceptT.run b).run (narrowG .vgprWriteMask m g) := by
  simp only [withWm, ExceptT.run_mk, narrowLoc_run]

theorem execMaskP_narrowG (c : WaveConfig) (m : BitVec 64) (g : Loc → BitVec 64) :
    (execMaskP c).run (narrowG .vgprWriteMask m g) = (execMaskP c).run g := by
  rfl

/-- A lane cell under the write-mask scope bound to `m` is a lane cell of `lanes & m`. -/
theorem LaneCell.narrow {c : WaveConfig} {g : Loc → BitVec 64} {lanes m : BitVec 64} {x : Loc}
    (h : LaneCell c (narrowG .vgprWriteMask m g) lanes x) : LaneCell c g (lanes &&& m) x := by
  obtain ⟨r, l, rfl, h1, h2⟩ := h
  simp only [narrowG, ↓reduceIte, BitVec.getLsbD_and, Bool.and_eq_true] at h2
  exact ⟨r, l, rfl, by simp [BitVec.getLsbD_and, h1, h2.1.2],
    by simp [BitVec.getLsbD_and, h2.1.1, h2.2]⟩

/-- Lanes outside `EXEC & m` are unchanged: a body whose lane writes stay in EXEC and the VGPR
write mask, run under the write-mask scope bound to `m` (`withWm`, the DPP
`ScopedVgprWriteMask` of `EXEC & row_bank_mask & source_write_mask`), writes only lanes of
`EXEC & m` that the VGPR write mask enables. -/
theorem withWm_lanes {c : WaveConfig} (m : BitVec 64) (b : Body) (Q : Loc → Prop)
    (g : Loc → BitVec 64) (r : Result)
    (hb : ∀ g' r', (ExceptT.run b).run g' = .ok r' →
      ∀ x ∈ writeSet r'.writes, LaneCell c g' ((execMaskP c).run g') x ∨ Q x)
    (h : (ExceptT.run (withWm m b)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g &&& m) x ∨ Q x := by
  rw [withWm_run] at h
  intro x hx
  rcases hb _ r h x hx with h' | h'
  · rw [execMaskP_narrowG] at h'
    exact .inl (LaneCell.narrow h')
  · exact .inr h'

/-- A body after staging writes `pre`: only `pre` (a failed staging), or `pre` and the body's
writes. -/
theorem withPre_writes (pre : List Write) (b : Body) (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (withPre pre b)).run g = .ok r) :
    r.writes = pre ∨ ∃ r', (ExceptT.run b).run g = .ok r' ∧ r.writes = pre ++ r'.writes := by
  simp only [withPre, run_bindX, runX_ite, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact .inl rfl
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      exact .inr ⟨r', hr', rfl⟩
    · cases h

/-! ## SDWA destination placement -/

/-- The bits `dst_sel` selects (a byte or a word; `sel` not DWORD). -/
def selField (sel : Nat) : BitVec 32 :=
  let (shift, width) := if sel ≤ 3 then (sel * 8, 8) else ((sel % 2) * 16, 16)
  BitVec.ofNat 32 (2 ^ width - 1) <<< shift

private theorem placed_outside (r f old : BitVec 32) (s : Nat) :
    ((old &&& ~~~(f <<< s)) ||| ((r &&& f) <<< s)) &&& ~~~(f <<< s) = old &&& ~~~(f <<< s) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  by_cases h : i < s <;> simp [h] <;> cases old[i] <;> cases r[i - s] <;> cases f[i - s] <;> simp

private theorem placed_zero (r f : BitVec 32) (s : Nat) :
    (0 ||| ((r &&& f) <<< s)) &&& ~~~(f <<< s) = 0 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  by_cases h : i < s <;> simp [h] <;> cases r[i - s] <;> cases f[i - s] <;> simp

/-- `UNUSED_PRESERVE`: outside the selected byte or word the placed word is the old word. -/
theorem dstMerge_preserve (r old : BitVec 32) {sel : Nat} (h : sel ≠ 6) :
    dstMerge r old sel 2 &&& ~~~selField sel = old &&& ~~~selField sel := by
  have h' : (sel == 6) = false := by simp [h]
  unfold dstMerge selField
  by_cases hs : sel ≤ 3 <;>
    simp only [h', hs, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] <;>
    exact placed_outside _ _ _ _

/-- `UNUSED_PAD`: outside the selected byte or word the placed word is zero. -/
theorem dstMerge_pad (r old : BitVec 32) {sel : Nat} (h : sel ≠ 6) :
    dstMerge r old sel 0 &&& ~~~selField sel = 0 := by
  have h' : (sel == 6) = false := by simp [h]
  unfold dstMerge selField
  by_cases hs : sel ≤ 3 <;>
    simp only [h', hs, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_and] <;>
    exact placed_zero _ _ _

/-- The written byte mask of `sdwa::write_lane`: the selected bytes under `UNUSED_PRESERVE`
(the others keep the destination's bytes), all four bytes otherwise. -/
theorem dstByteMask_preserve {sel : Nat} (h : sel ≠ 6) : dstByteMask sel 2 = srcByteMask sel := by
  simp [dstByteMask, h]

theorem dstByteMask_full {sel unused : Nat} (h : unused ≠ 2) : dstByteMask sel unused = 0xF := by
  simp [dstByteMask, h]

/-- Each byte or word selection's written byte mask covers exactly its selected bits. -/
theorem byteBitMask_srcByteMask : ∀ sel < 6, byteBitMask (srcByteMask sel) = selField sel := by
  decide

/-- `sdwa::write_lane` of a VGPR destination writes lane `lane` of one VGPR: the placed word
(`sdwa_dst_merge` with old 0) under the bits of `sdwa_dst_byte_mask`. -/
theorem sdwaWriteLaneP_bits (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lane : Nat)
    (v : BitVec 32) (g : Loc → BitVec 64) (ho : o.isVgpr = true) :
    ∀ wr ∈ (sdwaWriteLaneP c w o lane v).run g, ∃ b, wr = .bits (.vgpr b lane)
      (byteBitMask (dstByteMask w.dstSel w.dstUnused)) (dstMerge v 0 w.dstSel w.dstUnused) := by
  intro wr hwr
  simp only [sdwaWriteLaneP, ho, ↓reduceIte, writeLaneMaskedP, Rd.run_bind] at hwr
  split at hwr
  · simp at hwr
  · split at hwr
    · simp at hwr
    · simp only [Rd.run_bind, vgprWriteMaskP_run] at hwr
      split at hwr
      · exact ⟨_, List.mem_singleton.1 hwr⟩
      · simp at hwr

/-- `UNUSED_PRESERVE` (a byte or word `dst_sel`): an SDWA lane write of a VGPR changes only the
selected bits, to the placed result. -/
theorem sdwa_preserve (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lane : Nat) (v : BitVec 32)
    (g : Loc → BitVec 64) (ho : o.isVgpr = true) (hs : w.dstSel < 6) (hu : w.dstUnused = 2) :
    ∀ wr ∈ (sdwaWriteLaneP c w o lane v).run g, ∃ b, wr = .bits (.vgpr b lane)
      (selField w.dstSel) (dstMerge v 0 w.dstSel 2) := by
  intro wr hwr
  obtain ⟨b, rfl⟩ := sdwaWriteLaneP_bits c w o lane v g ho wr hwr
  refine ⟨b, ?_⟩
  rw [hu, dstByteMask_preserve (by omega), byteBitMask_srcByteMask _ hs]

/-- `UNUSED_PAD` (a byte or word `dst_sel`): an SDWA lane write of a VGPR writes the whole word,
zero outside the selected bits. -/
theorem sdwa_pad (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lane : Nat) (v : BitVec 32)
    (g : Loc → BitVec 64) (ho : o.isVgpr = true) (hs : w.dstSel < 6) (hu : w.dstUnused = 0) :
    ∀ wr ∈ (sdwaWriteLaneP c w o lane v).run g, ∃ b u, wr = .bits (.vgpr b lane) (BitVec.allOnes 32) u ∧
      u &&& ~~~selField w.dstSel = 0 := by
  intro wr hwr
  obtain ⟨b, rfl⟩ := sdwaWriteLaneP_bits c w o lane v g ho wr hwr
  refine ⟨b, _, ?_, dstMerge_pad v 0 (by omega)⟩
  have hf : byteBitMask 0xF = BitVec.allOnes 32 := by decide
  rw [hu, dstByteMask_full (unused := 0) (by decide), hf]

end RjIsa.Exec.DppSdwa
