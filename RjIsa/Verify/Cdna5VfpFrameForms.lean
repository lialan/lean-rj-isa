-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5VfpFrame
import RjIsa.Exec.Families.Cdna5.Vfp

/-!
# Frames of the cdna5 VFP family (V1, p8-v1)

`buckets_frame`: every form of `Families.Cdna5.Vfp.buckets` (394 classes in 21 buckets) is a VALU
body form (not SALU, not `S_SET_VGPR_MSB`) whose body writes only VGPR words of lanes in
`EXEC & vgpr_write_mask`, TRAPSTS and the store of its declared scalar destination (`VfpFrame5`
with `scalarDst5`). Each bucket's theorem (`bucket9_frame`, ..., `bucket39_frame`) instantiates
`kernelOf_frame` for every form and proves the generated tail's frame with `vfp5_form`, without
naming the tail: a default-transparency step opens it, and the glue helpers stay folded (local
`irreducible`) so that each closes by its frame lemma (`RjIsa.Verify.Cdna5VfpFrame`). The gfx1251
packed FP64/U64 classes (1251-1258) are model gaps (`packedF64`, `packedU64`): their frame holds
because their bodies never succeed.

`bucket_frame`, `table_frame` and `classes_frame` follow; `forms5_eq_table` puts the family table
under `Table.forms5`. At the callback boundary of `Table.forms5` (`Cdna5V1.boundary_unchanged`,
`Cdna5Wmma.boundary_slice`):

* `vfp_unchanged`: a cell outside the frame on the pre-state keeps its value;
* `vfp_inactive`: a lane outside `EXEC & vgpr_write_mask` keeps its value in every VGPR;
* `vfp_status_unchanged`: SCC (STATUS) is unchanged by every VFP class;
* `vfp_scalar_unchanged`, `vfp_scc_vcc_exec`: without a declared scalar destination, no cell other
  than VGPR words and TRAPSTS changes, in particular not SCC, VCC or EXEC;
* `vfp_eq_slice`: the post-state is the slice execution of the locked body.
-/

namespace RjIsa.Verify.Cdna5VfpFrame

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.VfpVerify RjIsa.Glue.Cdna5.Vfp
open RjIsa.Exec.Families.Cdna5.Vfp (bucket)

section Buckets

-- The glue helpers stay folded while a generated tail is unfolded against their frame lemmas.
attribute [local irreducible] floatConversion unary32 binary32 ternary32 floatUnary32
  exponentSdwa cdnaIntegralUnary floatUnary64 floatBinary64 float64Word floatPack floatBinary32
  floatFma32 mixedFma mixedBf16 packedBf16 floatUnary16 floatBinary16 floatTernary64
  floatTernary32 floatTernary16 packedBinary16 packedFma16 packedFma32 packedBinary32 fmac64
  literalFma64 widen32ToPair bytePack pseudoScalar wideScaledWidenByte wideScaledNarrow division
  packedF64 packedU64 kernelOf RjIsa.Exec.Vfp.noOp RjIsa.Exec.Hand.Cdna4.Vfp.rejectUnsupported

theorem bucket9_frame : FormsFrame5 scalarDst5 (bucket 9) := by vfp5_bucket
theorem bucket10_frame : FormsFrame5 scalarDst5 (bucket 10) := by vfp5_bucket
theorem bucket11_frame : FormsFrame5 scalarDst5 (bucket 11) := by vfp5_bucket
theorem bucket12_frame : FormsFrame5 scalarDst5 (bucket 12) := by vfp5_bucket
theorem bucket17_frame : FormsFrame5 scalarDst5 (bucket 17) := by vfp5_bucket
theorem bucket18_frame : FormsFrame5 scalarDst5 (bucket 18) := by vfp5_bucket
theorem bucket19_frame : FormsFrame5 scalarDst5 (bucket 19) := by vfp5_bucket
theorem bucket20_frame : FormsFrame5 scalarDst5 (bucket 20) := by vfp5_bucket
theorem bucket21_frame : FormsFrame5 scalarDst5 (bucket 21) := by vfp5_bucket
theorem bucket22_frame : FormsFrame5 scalarDst5 (bucket 22) := by vfp5_bucket
theorem bucket23_frame : FormsFrame5 scalarDst5 (bucket 23) := by vfp5_bucket
theorem bucket24_frame : FormsFrame5 scalarDst5 (bucket 24) := by vfp5_bucket
theorem bucket25_frame : FormsFrame5 scalarDst5 (bucket 25) := by vfp5_bucket
theorem bucket26_frame : FormsFrame5 scalarDst5 (bucket 26) := by vfp5_bucket
theorem bucket27_frame : FormsFrame5 scalarDst5 (bucket 27) := by vfp5_bucket
theorem bucket28_frame : FormsFrame5 scalarDst5 (bucket 28) := by vfp5_bucket
theorem bucket29_frame : FormsFrame5 scalarDst5 (bucket 29) := by vfp5_bucket
theorem bucket30_frame : FormsFrame5 scalarDst5 (bucket 30) := by vfp5_bucket
theorem bucket36_frame : FormsFrame5 scalarDst5 (bucket 36) := by vfp5_bucket
theorem bucket37_frame : FormsFrame5 scalarDst5 (bucket 37) := by vfp5_bucket
theorem bucket39_frame : FormsFrame5 scalarDst5 (bucket 39) := by vfp5_bucket

end Buckets

/-- Every form of the family writes within `VfpFrame5` with its declared scalar destination. -/
theorem buckets_frame : BucketsFrame5 scalarDst5 Families.Cdna5.Vfp.buckets :=
  .cons bucket9_frame <|
  .cons bucket10_frame <|
  .cons bucket11_frame <|
  .cons bucket12_frame <|
  .cons bucket17_frame <|
  .cons bucket18_frame <|
  .cons bucket19_frame <|
  .cons bucket20_frame <|
  .cons bucket21_frame <|
  .cons bucket22_frame <|
  .cons bucket23_frame <|
  .cons bucket24_frame <|
  .cons bucket25_frame <|
  .cons bucket26_frame <|
  .cons bucket27_frame <|
  .cons bucket28_frame <|
  .cons bucket29_frame <|
  .cons bucket30_frame <|
  .cons bucket36_frame <|
  .cons bucket37_frame <|
  .cons bucket39_frame <|
  .nil

/-- The forms of any bucket. -/
theorem bucket_frame (b : Nat) : FormsFrame5 scalarDst5 (bucket b) := buckets_frame.lookup b

/-- Every listed class has a form. -/
theorem table_covers : ∀ k ∈ Families.Cdna5.Vfp.classes,
    (Families.Cdna5.Vfp.table k).isSome = true :=
  fun _ hk => Table.family_covers5 (t := Families.Cdna5.Vfp.table) (by simp [Table.families5]) hk

/-- The cdna5 table resolves every VFP class to its family form. -/
theorem forms5_eq_table : ∀ k ∈ Families.Cdna5.Vfp.classes,
    Table.forms5 k = Families.Cdna5.Vfp.table k :=
  fun _ hk => Table.forms5_of_family (t := Families.Cdna5.Vfp.table) (by simp [Table.families5]) hk

/-- The frame of a form the family table holds. -/
theorem table_frame {k : Nat} {f : Cdna5.Form} (h : Families.Cdna5.Vfp.table k = some f) :
    f.isSalu = false ∧ f.setVgprMsb = false ∧ ∃ b, f.kernel = .body b ∧
      ∀ (c : WaveConfig) (i : Cdna5.Inst) (g : Loc → BitVec 64),
        FrameOK g (VfpFrame5 c g (scalarDst5 k i)) (b c i) :=
  (bucket_frame (k / 32)).lookup h

/-- The V1 frame instantiated for every class of the family: its form exists, is a VALU body
form, and its body writes only VGPR words of lanes in `EXEC & vgpr_write_mask`, TRAPSTS and the
declared scalar destination's store (`scalarDst5`). -/
theorem classes_frame : ∀ k ∈ Families.Cdna5.Vfp.classes, ∃ f b,
    Families.Cdna5.Vfp.table k = some f ∧ f.isSalu = false ∧ f.setVgprMsb = false ∧
      f.kernel = .body b ∧ ∀ (c : WaveConfig) (i : Cdna5.Inst) (g : Loc → BitVec 64),
        FrameOK g (VfpFrame5 c g (scalarDst5 k i)) (b c i) := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (table_covers k hk)
  obtain ⟨hs, hm, b, hb, hfr⟩ := table_frame hf
  exact ⟨f, b, hf, hs, hm, hb, hfr⟩

-- Twelve classes declare a scalar destination (`scalarDst5`): exactly the forms named `v_s_*`
-- (V_S_*, 865-874) and `v_div_scale*` (1154, 1155).
#guard Families.Cdna5.Vfp.formList.all fun (k, f) =>
  (scalarDst5 k { cls := k, words := #[] }).isSome ==
    (f.name.startsWith "v_s_" || f.name.startsWith "v_div_scale")
#guard (Families.Cdna5.Vfp.classes.filter fun k =>
  (scalarDst5 k { cls := k, words := #[] }).isSome).length == 12

/-! ## The callback boundary of `Table.forms5` -/

section Boundary
variable {c : WaveConfig} {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
  {f : Cdna5.Form}

/-- Slice factoring: a VFP class at the callback boundary of `Table.forms5` runs as the slice
execution of its locked body (`Cdna5Wmma.boundary_slice`). -/
theorem vfp_eq_slice (hk : i.cls ∈ Families.Cdna5.Vfp.classes)
    (hf : Families.Cdna5.Vfp.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    ∃ b r, f.kernel = .body b ∧ t = Step.afterBody (applyWrites
      s.clearExecError.clearSetregVgprMsbHazard (execSlice (Step.Cdna5.lockedBody f i (b c i)).eff
        (project s.clearExecError.clearSetregVgprMsbHazard
          (Step.Cdna5.lockedBody f i (b c i)).eff))) r := by
  obtain ⟨-, hm, b, hb, -⟩ := table_frame hf
  obtain ⟨r, hr⟩ := Cdna5Wmma.boundary_slice (by rw [forms5_eq_table _ hk, hf]) hb hm h
  exact ⟨b, r, hb, hr⟩

/-- At the callback boundary, a VFP class changes no cell outside its frame on the pre-state
(`Cdna5V1.boundary_unchanged`). -/
theorem vfp_unchanged (hk : i.cls ∈ Families.Cdna5.Vfp.classes)
    (hf : Families.Cdna5.Vfp.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ¬ VfpFrame5 c (readLoc s) (scalarDst5 i.cls i) (.cell x)) :
    t.readCell x = s.readCell x := by
  obtain ⟨hs, hm, b, hb, hfr⟩ := table_frame hf
  exact Cdna5V1.boundary_unchanged (by rw [forms5_eq_table _ hk, hf]) hb hs hm _
    (hfr c i (readLoc s)) h hx

/-- At the callback boundary, a lane outside `EXEC & vgpr_write_mask` keeps its value in every
VGPR. -/
theorem vfp_inactive (hk : i.cls ∈ Families.Cdna5.Vfp.classes)
    (hf : Families.Cdna5.Vfp.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {l : Nat}
    (hl : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l =
      false) (reg : Nat) : t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) :=
  vfp_unchanged hk hf h fun hx => by
    have := VfpFrame5.vgpr hx
    rw [hl] at this
    cases this

/-- SCC (STATUS) is unchanged at the callback boundary by every VFP class (a declared scalar
destination is an SGPR-like word, never STATUS). -/
theorem vfp_status_unchanged (hk : i.cls ∈ Families.Cdna5.Vfp.classes)
    (hf : Families.Cdna5.Vfp.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    t.readCell .status = s.readCell .status :=
  vfp_unchanged hk hf h VfpFrame5.not_status

/-- At the callback boundary, a VFP class without a declared scalar destination changes no cell
besides VGPR words and TRAPSTS. -/
theorem vfp_scalar_unchanged (hk : i.cls ∈ Families.Cdna5.Vfp.classes)
    (hf : Families.Cdna5.Vfp.table i.cls = some f) (hsd : scalarDst5 i.cls i = none)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hv : ∀ r l, x ≠ .vgpr r l) (htr : x ≠ .trapsts) : t.readCell x = s.readCell x :=
  vfp_unchanged hk hf h fun hx => by
    rw [hsd] at hx
    rcases VfpFrame5.none_cell hx with ⟨r, l, hrl⟩ | hrl
    · exact hv r l (Loc.cell.inj hrl)
    · exact htr (Loc.cell.inj hrl)

/-- SCC (STATUS), VCC (both words, in their storage) and EXEC are unchanged at the callback
boundary by a VFP class without a declared scalar destination. -/
theorem vfp_scc_vcc_exec (hk : i.cls ∈ Families.Cdna5.Vfp.classes)
    (hf : Families.Cdna5.Vfp.table i.cls = some f) (hsd : scalarDst5 i.cls i = none)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    t.readCell .status = s.readCell .status ∧
      (∀ hi, t.readCell (c.vccCell hi) = s.readCell (c.vccCell hi)) ∧
      t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi := by
  have hvcc : ∀ hi, (∀ r l, c.vccCell hi ≠ .vgpr r l) ∧ c.vccCell hi ≠ .trapsts := by
    intro hi
    unfold WaveConfig.vccCell
    split
    · exact ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩
    · split <;> exact ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩
  refine ⟨vfp_status_unchanged hk hf h, fun hi => ?_, ?_, ?_⟩
  · exact vfp_scalar_unchanged hk hf hsd h (hvcc hi).1 (hvcc hi).2
  · exact vfp_scalar_unchanged hk hf hsd h (fun _ _ h => (by cases h)) (fun h => (by cases h))
  · exact vfp_scalar_unchanged hk hf hsd h (fun _ _ h => (by cases h)) (fun h => (by cases h))

/-- A class without a declared scalar destination: neither V_S_* (865-874) nor DIV_SCALE (1154,
1155). -/
theorem scalarDst5_none {k : Nat} (h1 : ¬ (865 ≤ k ∧ k ≤ 874)) (h2 : ¬ (k = 1154 ∨ k = 1155))
    (i : Cdna5.Inst) : scalarDst5 k i = none := by
  simp only [scalarDst5, h1, h2, ↓reduceIte]

end Boundary

end RjIsa.Verify.Cdna5VfpFrame
