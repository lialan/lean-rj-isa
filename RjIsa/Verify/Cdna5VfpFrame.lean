-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Base
import RjIsa.Verify.ExecVfp
import RjIsa.Glue.Cdna5.VfpConv

/-!
# Frames of the cdna5 VFP glue (V1, p8-v1)

The cdna5 VFP class bodies (`RjIsa.Exec.Families.Cdna5.Vfp`) are `kernelOf` around a generated
tail (`RjIsa.Exec.Gen.Cdna5.Vfp`): the static diagnostics, the DPP16/DPP8 modifier dispatch, then
guards and computations ending in one glue helper of `RjIsa.Glue.Cdna5.Vfp`. This file proves,
once per glue helper (`floatConversion_frame`, ..., `division_frame`), that it writes only

* VGPR words of lanes in `EXEC & vgpr_write_mask` (`LaneCell`),
* TRAPSTS (the FP status a successful call commits),
* for V_S_* and DIV_SCALE, the locations their declared scalar destination's store writes
  (`SdstCell`: `write_scalar` or `write_wave_mask_scalar` of that operand)

(`VfpFrame5`, as `FrameOK`), that `kernelOf` keeps a tail's frame (`kernelOf_frame`: the static
diagnostics add events only; the modifier template through `Cdna5V1.modifierBody_frame`, the
frame surviving the write-mask scope by `narrowMono_vfp`), and gives the combinators and the
tactics (`vfp5_form`, `vfp5_bucket`) that instantiate the frame for every form of the family
(`RjIsa.Verify.Cdna5VfpFrameForms*`).

The reads (`vin32`, `vin64`, `vinPair32`, `packedFloatInput`, `halfScalesP`, the scalar and
literal source reads, the DIV_SCALE old-SDST read) write nothing (`NoLocs`); `regLanes` and
`regs32` report nothing. The publication (`publish_frame5`) writes VGPR words of the call mask's
lanes in the VGPR write mask (a physical region: in the call mask), and `runCall_frame5` turns a
call mask within EXEC (and, for a region, within the write mask) into `VfpFrame5`.
-/

namespace RjIsa.Verify.Cdna5VfpFrame

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.VfpVerify
open RjIsa.Exec.Cdna5.Vfp (Call Dst Pub regLanes regs32 regWords32 invoke)
open RjIsa.Glue.Cdna5.Vfp
open RjIsa.Verify.Cdna5V1 (writeLanes32P_frame5 writeLanes64P_frame5 writeLanesBytesP_frame5
  laneCell_and_left writeScalar32P_scalar5 writeWaveMaskScalarP_scalar5 srcLane32P_locs
  srcLane64P_locs srcScalar32P_locs srcInput32P_locs srcInput32BytesP_locs srcInput64P_locs
  readWaveMaskScalarP_locs5 NarrowMono modifierBody_frame dppBody_frame)
open RjIsa.Exec.DppSdwa (narrowG execMaskP_narrowG LaneCell.narrow)

variable {c : WaveConfig}

/-! ## The frame -/

/-- The locations the store of a declared scalar destination `s` writes on some valuation: a
`write_scalar` (V_S_*) or a `write_wave_mask_scalar` (the DIV_SCALE condition) of `s`. -/
def SdstCell (c : WaveConfig) (s : Operand.Cdna5.Opnd) (x : Loc) : Prop :=
  (∃ (g : Loc → BitVec 64) (v : BitVec 32),
      x ∈ writeSet ((Operand.Cdna5.writeScalar32P c s v).run g)) ∨
    ∃ (g : Loc → BitVec 64) (v : BitVec 64),
      x ∈ writeSet ((Operand.Cdna5.writeWaveMaskScalarP c s v).run g)

/-- A location a cdna5 VFP body may write: a VGPR word of a lane in `EXEC & vgpr_write_mask`,
TRAPSTS, or a location of the declared scalar destination `sd` (`SdstCell`). -/
def VfpFrame5 (c : WaveConfig) (g : Loc → BitVec 64) (sd : Option Operand.Cdna5.Opnd)
    (x : Loc) : Prop :=
  LaneCell c g ((execMaskP c).run g &&& (vgprWriteMaskP c).run g) x ∨ x = .cell .trapsts ∨
    ∃ s, sd = some s ∧ SdstCell c s x

theorem SdstCell.scalar {s : Operand.Cdna5.Opnd} {x : Loc} (h : SdstCell c s x) : ScalarCell x := by
  rcases h with ⟨g, v, h⟩ | ⟨g, v, h⟩
  · exact writeScalar32P_scalar5 c s v g x h
  · exact writeWaveMaskScalarP_scalar5 c s v g x h

theorem VfpFrame5.trapsts {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd} {x : Loc}
    (h : x = .cell .trapsts) : VfpFrame5 c g sd x := .inr (.inl h)

theorem VfpFrame5.sdst32 {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    {s : Operand.Cdna5.Opnd} {v : BitVec 32} {x : Loc} (hs : sd = some s)
    (h : x ∈ writeSet ((Operand.Cdna5.writeScalar32P c s v).run g)) : VfpFrame5 c g sd x :=
  .inr (.inr ⟨s, hs, .inl ⟨g, v, h⟩⟩)

theorem VfpFrame5.sdstMask {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    {s : Operand.Cdna5.Opnd} {v : BitVec 64} {x : Loc} (hs : sd = some s)
    (h : x ∈ writeSet ((Operand.Cdna5.writeWaveMaskScalarP c s v).run g)) : VfpFrame5 c g sd x :=
  .inr (.inr ⟨s, hs, .inr ⟨g, v, h⟩⟩)

/-- A lane cell of lanes within EXEC is in the frame (`LaneCell` already bounds the lane by the
VGPR write mask). -/
theorem VfpFrame5.lane_sub {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    {lanes : BitVec 64} {x : Loc}
    (hsub : ∀ l, lanes.getLsbD l = true → ((execMaskP c).run g).getLsbD l = true)
    (h : LaneCell c g lanes x) : VfpFrame5 c g sd x := by
  obtain ⟨r, l, rfl, h1, h2⟩ := h
  refine .inl ⟨r, l, rfl, ?_, h2⟩
  have h2' := h2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h2'
  simp only [BitVec.getLsbD_and, vgprWriteMaskP_run, hsub l h1, h2'.1, h2'.2, Bool.and_self]

/-- Without a declared scalar destination the frame has VGPR words and TRAPSTS only. -/
theorem VfpFrame5.none_cell {g : Loc → BitVec 64} {x : Loc} (h : VfpFrame5 c g none x) :
    (∃ r l, x = .cell (.vgpr r l)) ∨ x = .cell .trapsts := by
  rcases h with ⟨r, l, rfl, -, -⟩ | h | ⟨s, h, -⟩
  · exact .inl ⟨r, l, rfl⟩
  · exact .inr h
  · cases h

/-- A VGPR word in the frame is one of a lane in `EXEC & vgpr_write_mask`. -/
theorem VfpFrame5.vgpr {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd} {r l : Nat}
    (h : VfpFrame5 c g sd (.cell (.vgpr r l))) :
    ((execMaskP c).run g &&& (vgprWriteMaskP c).run g).getLsbD l = true := by
  rcases h with ⟨r', l', hx, h1, -⟩ | h | ⟨s, -, h⟩
  · simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    exact h1
  · cases h
  · exact (SdstCell.scalar h).elim

/-- SCC (STATUS) is never in the frame. -/
theorem VfpFrame5.not_status {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    (h : VfpFrame5 c g sd (.cell .status)) : False := by
  rcases h with ⟨r, l, hx, -, -⟩ | h | ⟨s, -, h⟩
  · cases hx
  · cases h
  · exact (SdstCell.scalar h).elim

/-- The frame survives the write-mask scope of the DPP modifier template: the scope keeps EXEC
and narrows the VGPR write mask, which `LaneCell` re-checks on the outer valuation. -/
theorem narrowMono_vfp (sd : Option Operand.Cdna5.Opnd) :
    NarrowMono fun g x => VfpFrame5 c g sd x := by
  intro g m x h
  rcases h with h | h | h
  · rw [execMaskP_narrowG] at h
    exact VfpFrame5.lane_sub (fun l hl => hl)
      (laneCell_and_left (laneCell_and_left (LaneCell.narrow h)))
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## Combinators -/

section
variable {α β γ : Type} {g : Loc → BitVec 64} {P : Loc → Prop} {ws : β → List Write}

theorem fw_bind_gap {s : String} {f : α → BodyM β} : FrameOKW g P (Exec.gap s >>= f) ws := by
  intro r hr
  rw [run_bindX] at hr
  simp only [run_gap] at hr
  cases hr

/-- A bind whose first part has its own frame `Q` (on its reported writes `wa`). -/
theorem fw_bind_frame {x : BodyM α} {f : α → BodyM β} {Q : Loc → Prop} {wa : α → List Write}
    (hx : FrameOKW g Q x wa) (h : ∀ a, (∀ y ∈ writeSet (wa a), Q y) → FrameOKW g P (f a) ws) :
    FrameOKW g P (x >>= f) ws := by
  intro r hr
  rw [run_bindX] at hr
  split at hr
  · rename_i a ha
    exact h a (hx a ha) r hr
  · cases hr

end

/-- One step of a frame proof: binds, guards and matches (reducible unification only, so that
no entry mirror or helper is unfolded). -/
macro "vfp5_step" : tactic => `(tactic| first
  | (with_reducible apply FrameOKW.bind_read; intro _ _ _)
  | with_reducible apply FrameOKW.bind_liftRd
  | with_reducible apply FrameOKW.bind_pure
  | with_reducible apply FrameOKW.bind_ite
  | with_reducible exact fw_bind_gap
  | with_reducible apply FrameOKW.bind_bind
  | with_reducible apply FrameOKW.ite
  | with_reducible exact FrameOKW.gap
  | with_reducible apply FrameOKW.addEvents
  | with_reducible apply FrameOKW.withEvents
  | (with_reducible apply FrameOKW.bind; intro _)
  | (with_reducible dsimp only)
  | split)

/-! ## Reads write no location -/

theorem vin32_locs5 (c : WaveConfig) (s : Src) (mask : BitVec 64) (bm : BitVec 4)
    (g : Loc → BitVec 64) : writeSet ((Glue.Cdna5.Vfp.vin32 c s mask bm).run g).2 = [] := by
  unfold Glue.Cdna5.Vfp.vin32
  split
  · exact srcInput32P_locs c s mask g
  · exact srcInput32BytesP_locs c s mask bm g

theorem vin64_locs5 (c : WaveConfig) (s : Src) (mask : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.Vfp.vin64 c s mask).run g).2 = [] :=
  srcInput64P_locs c s mask g

theorem readLanePair32P_locs5 (c : WaveConfig) (s : Src) (preserve : Bool) (lane : Nat)
    (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.Vfp.readLanePair32P c s preserve lane).run g).2 = [] := by
  unfold Glue.Cdna5.Vfp.readLanePair32P
  split
  · rfl
  · split
    · rfl
    · simp only [Rd.run_bind]
      split
      · exact srcLane64P_locs c s lane g
      · simp only [Rd.run_bind, Rd.run_pure']
        exact srcLane32P_locs c s lane g

theorem pairLanes_locs5 (c : WaveConfig) (s : Src) (preserve : Bool) (lanes : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((Glue.Cdna5.Vfp.pairLanes c s preserve lanes ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    have ih := pairLanes_locs5 c s preserve lanes g ls
    simp only [Glue.Cdna5.Vfp.pairLanes]
    split <;> simp [writeSet_append, readLanePair32P_locs5, ih]

theorem vinPair32_locs5 (c : WaveConfig) (s : Src) (mask : BitVec 64) (preserve : Bool)
    (g : Loc → BitVec 64) : writeSet ((Glue.Cdna5.Vfp.vinPair32 c s mask preserve).run g).2 = [] := by
  unfold Glue.Cdna5.Vfp.vinPair32
  split
  · rfl
  · exact pairLanes_locs5 c s preserve mask g _

theorem packedFloatInput_locs5 (c : WaveConfig) (s : Src) (mask : BitVec 64)
    (narrow replicate bf16 : Bool) (bm : BitVec 4) (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.Vfp.packedFloatInput c s mask narrow replicate bf16 bm).run g).2 = [] := by
  unfold Glue.Cdna5.Vfp.packedFloatInput
  simp only [Rd.run_bind]
  split
  · exact vin32_locs5 c s mask _ g
  · exact vin32_locs5 c s mask _ g

theorem halfScalesP_locs5 (c : WaveConfig) (scale : Src) (sel : Exec.Cdna5.Vfp.ScaleSel)
    (mask : BitVec 64) (half : Nat) (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.Vfp.halfScalesP c scale sel mask half).run g).2 = [] := by
  unfold Glue.Cdna5.Vfp.halfScalesP
  dsimp only
  split
  · rfl
  · simp only [Rd.run_bind, Rd.run_pure']
    exact vin32_locs5 c scale _ _ g

instance (s : Src) (mask : BitVec 64) (bm : BitVec 4) :
    NoLocs (Glue.Cdna5.Vfp.vin32 c s mask bm) := ⟨vin32_locs5 c s mask bm⟩
instance (s : Src) (mask : BitVec 64) : NoLocs (Glue.Cdna5.Vfp.vin64 c s mask) :=
  ⟨vin64_locs5 c s mask⟩
instance (s : Src) (mask : BitVec 64) (preserve : Bool) :
    NoLocs (Glue.Cdna5.Vfp.vinPair32 c s mask preserve) := ⟨vinPair32_locs5 c s mask preserve⟩
instance (s : Src) (mask : BitVec 64) (narrow replicate bf16 : Bool) (bm : BitVec 4) :
    NoLocs (Glue.Cdna5.Vfp.packedFloatInput c s mask narrow replicate bf16 bm) :=
  ⟨packedFloatInput_locs5 c s mask narrow replicate bf16 bm⟩
instance (scale : Src) (sel : Exec.Cdna5.Vfp.ScaleSel) (mask : BitVec 64) (half : Nat) :
    NoLocs (Glue.Cdna5.Vfp.halfScalesP c scale sel mask half) :=
  ⟨halfScalesP_locs5 c scale sel mask half⟩
instance (s : Src) (lane : Nat) : NoLocs (Hand.Cdna5.srcLane64P c s lane) :=
  ⟨srcLane64P_locs c s lane⟩
instance (s : Src) : NoLocs (Hand.Cdna5.srcScalar32P c s) := ⟨srcScalar32P_locs c s⟩
instance (o : Operand.Cdna5.Opnd) : NoLocs (Operand.Cdna5.readWaveMaskScalarP c o) :=
  ⟨readWaveMaskScalarP_locs5 c o⟩

/-! ## Whole-word stores -/

theorem regWords32_lane (c : WaveConfig) (base : Nat) (lanes : BitVec 64)
    (val : Nat → Nat → BitVec 32) (regs : Nat) :
    ∀ x ∈ writeSet (regWords32 c base lanes val regs),
      ∃ r l, x = .cell (.vgpr r l) ∧ lanes.getLsbD l = true := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w, hw, hx⟩ := hx
  simp only [regWords32, List.mem_flatMap, List.mem_range] at hw
  obtain ⟨l, -, hl⟩ := hw
  split at hl
  · rename_i hlane
    simp only [List.mem_map] at hl
    obtain ⟨r, -, rfl⟩ := hl
    simp only [Write.word, Write.locs, List.mem_singleton] at hx
    exact ⟨_, l, hx, hlane⟩
  · simp at hl

/-- Whole-word stores on lanes within EXEC and the VGPR write mask are in the frame. -/
theorem VfpFrame5.of_regWords32 {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    {base : Nat} {lanes : BitVec 64} {val : Nat → Nat → BitVec 32} {regs : Nat} {x : Loc}
    (hsub : ∀ l, lanes.getLsbD l = true → ((execMaskP c).run g).getLsbD l = true ∧
      ((vgprWriteMaskP c).run g).getLsbD l = true)
    (hx : x ∈ writeSet (regWords32 c base lanes val regs)) : VfpFrame5 c g sd x := by
  obtain ⟨r, l, rfl, hl⟩ := regWords32_lane c base lanes val regs x hx
  obtain ⟨h1, h2⟩ := hsub l hl
  refine .inl ⟨r, l, rfl, ?_, ?_⟩
  · simp only [BitVec.getLsbD_and, h1, h2, Bool.and_self]
  · simpa only [vgprWriteMaskP_run] using h2

/-- `publishWords` (the division's copy of computed results) writes VGPR words of `lanes` in the
VGPR write mask. -/
theorem publishWords_frame5 (c : WaveConfig) (dst : Operand.Cdna5.Opnd) (regs : Nat)
    (lanes : BitVec 64) (val : Nat → Nat → BitVec 32) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((Glue.Cdna5.Vfp.publishWords c dst regs lanes val).run g),
      LaneCell c g lanes x := by
  intro x hx
  simp only [Glue.Cdna5.Vfp.publishWords, Rd.run_bind] at hx
  split at hx
  · simp only [Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hx
    obtain ⟨r, l, rfl, hl⟩ := regWords32_lane c _ _ val regs x hx
    simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
    exact ⟨r, l, rfl, hl.1, by simp only [BitVec.getLsbD_and, hl.2.1, hl.2.2, Bool.and_self]⟩
  · split at hx
    · exact writeLanes64P_frame5 c dst lanes _ g x hx
    · exact writeLanesBytesP_frame5 c dst lanes _ _ g x hx

/-! ## Publication and the entry call -/

/-- Whether a destination is a physical VGPR range (whose store does not consult the VGPR write
mask). -/
def isWide5 : Dst → Bool
  | .wide _ _ => true
  | _ => false

/-- A word a publication may write: a VGPR word of a lane of the call mask, in the VGPR write mask
unless the destination is a physical range. -/
def PubCell5 (c : WaveConfig) (g : Loc → BitVec 64) (k : Call) (x : Loc) : Prop :=
  ∃ r l, x = .cell (.vgpr r l) ∧ k.mask.getLsbD l = true ∧
    (isWide5 k.dst = true ∨ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true)

theorem PubCell5.of_laneCell {g : Loc → BitVec 64} {k : Call} {x : Loc}
    (h : LaneCell c g k.mask x) : PubCell5 c g k x := by
  obtain ⟨r, l, rfl, h1, h2⟩ := h
  exact ⟨r, l, rfl, h1, .inr h2⟩

theorem PubCell5.of_regWords32 {g : Loc → BitVec 64} {k : Call} {base : Nat} {m : BitVec 64}
    {val : Nat → Nat → BitVec 32} {regs : Nat} {x : Loc}
    (hm : ∀ l, m.getLsbD l = true → k.mask.getLsbD l = true ∧
      (isWide5 k.dst = true ∨ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true))
    (hx : x ∈ writeSet (regWords32 c base m val regs)) : PubCell5 c g k x := by
  obtain ⟨r, l, rfl, hl⟩ := regWords32_lane c base m val regs x hx
  exact ⟨r, l, rfl, (hm l hl).1, (hm l hl).2⟩

theorem publish_frame5 (c : WaveConfig) (k : Call) (g : Loc → BitVec 64) :
    FrameOKW g (PubCell5 c g k) (publish c k) Pub.writes := by
  unfold publish
  repeat' vfp5_step
  all_goals
    apply FrameOKW.pure
    intro x hx
    try simp only [writeSet_append, Exec.writeSet_cons, Write.locs, Exec.writeSet_nil, List.nil_append,
      List.append_nil, List.not_mem_nil, *] at hx
  all_goals first
    | exact PubCell5.of_laneCell (writeLanesBytesP_frame5 c _ _ _ _ g x hx)
    | exact PubCell5.of_laneCell (writeLanes64P_frame5 c _ _ _ g x hx)
    | (refine PubCell5.of_regWords32 (fun l hl => ?_) hx
       simp only [vgprWriteMaskP_run, BitVec.getLsbD_and, Bool.and_eq_true] at hl ⊢
       first
         | exact ⟨hl, .inl (by simp_all [isWide5])⟩
         | exact ⟨hl.1, .inr hl.2⟩)

theorem runCall_frame5 (c : WaveConfig) (reads : List Write) (k : Call) (g : Loc → BitVec 64)
    (sd : Option Operand.Cdna5.Opnd) (hr : writeSet reads = [])
    (hm : ∀ l, k.mask.getLsbD l = true → ((execMaskP c).run g).getLsbD l = true)
    (hw : isWide5 k.dst = true → ∀ l, k.mask.getLsbD l = true →
      ((vgprWriteMaskP c).run g).getLsbD l = true) :
    FrameOK g (VfpFrame5 c g sd) (runCall c reads k) := by
  have cell : ∀ x, PubCell5 c g k x → VfpFrame5 c g sd x := by
    rintro x ⟨r, l, rfl, h1, h2⟩
    have hwm : (g .vgprWriteMask &&& c.laneMask).getLsbD l = true := by
      rcases h2 with h2 | h2
      · have := hw h2 l h1
        simpa only [vgprWriteMaskP_run] using this
      · exact h2
    exact VfpFrame5.lane_sub (lanes := k.mask) hm ⟨r, l, rfl, h1, hwm⟩
  unfold runCall
  repeat' first
    | (with_reducible apply fw_bind_frame (publish_frame5 c k g); intro _ hp)
    | vfp5_step
  all_goals
    apply FrameOKW.pure
    intro x hx
    try simp only [writeSet_append, hr, List.nil_append, List.mem_append, Exec.writeSet_cons,
      Write.locs, Exec.writeSet_nil, List.append_nil, List.mem_singleton,
      List.not_mem_nil] at hx
  all_goals first
    | exact cell x (hp x hx)
    | exact VfpFrame5.trapsts hx
    | (rcases hx with hx | hx
       · exact cell x (hp x hx)
       · first
         | exact VfpFrame5.trapsts hx
         | exact VfpFrame5.trapsts (trapsts_mem hx))

/-- The side conditions of `runCall_frame5`: the reads write nothing, the call mask is within
EXEC, a physical-range store's mask within the VGPR write mask. -/
macro "vfp5_side" : tactic => `(tactic| first
  | ((try simp only [Prod.mk.injEq] at *)
     (try subst_vars)
     simp only [writeSet_append, List.append_nil, List.nil_append, *]
     done)
  | (intro _ l hl
     simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
     first | exact hl.2 | exact hl.1.2)
  | (intro h
     simp [isWide5, apply_ite] at h)
  | (intro l hl
     try simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
     first
       | exact hl
       | exact hl.1
       | exact hl.1.1
       | (split at hl <;> simp_all [BitVec.getLsbD_and])))

/-- A lane set within EXEC (`VfpFrame5.lane_sub`). -/
macro "vfp5_sub" : tactic => `(tactic| (
  intro l hl
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
  first | exact hl | exact hl.1 | exact hl.1.1 | exact hl.1.1.1))

/-- A lane set within EXEC and the VGPR write mask (`VfpFrame5.of_regWords32`). -/
macro "vfp5_sub2" : tactic => `(tactic| (
  intro l hl
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
  first | exact ⟨hl.1, hl.2⟩ | exact ⟨hl.1.1, hl.1.2⟩ | exact ⟨hl.1.1, hl.2⟩))

/-- A result that writes outside an entry call: reads (no location), lane stores, TRAPSTS and the
scalar destination's store. -/
macro "vfp5_leaf" : tactic => `(tactic| (
  (with_reducible apply FrameOKW.pure)
  intro x hx
  try simp only [writeSet_append, List.mem_append, Exec.writeSet_nil, Exec.writeSet_cons, Write.locs,
    List.mem_singleton, List.not_mem_nil, List.nil_append, List.append_nil, false_or, or_false,
    Rd.run_pure', *] at hx
  repeat' (with_reducible refine Or.elim hx (fun hx => ?_) (fun hx => ?_))
  all_goals first
    | with_reducible exact VfpFrame5.trapsts (trapsts_mem hx)
    | with_reducible exact VfpFrame5.trapsts hx
    | with_reducible exact VfpFrame5.sdst32 (by assumption) hx
    | with_reducible exact VfpFrame5.sdstMask (by assumption) hx
    | with_reducible exact VfpFrame5.lane_sub (by vfp5_sub) (writeLanes32P_frame5 _ _ _ _ _ x hx)
    | with_reducible exact VfpFrame5.lane_sub (by vfp5_sub) (writeLanes64P_frame5 _ _ _ _ _ x hx)
    | (with_reducible refine VfpFrame5.lane_sub ?_ (writeLanesBytesP_frame5 _ _ _ _ _ _ x hx)
       vfp5_sub)
    | with_reducible exact VfpFrame5.lane_sub (by vfp5_sub) (publishWords_frame5 _ _ _ _ _ _ x hx)
    | with_reducible exact VfpFrame5.of_regWords32 (by vfp5_sub2) hx))

/-- A frame proof: steps through the body and closes the entry call, empty, reporting and
storing results. -/
macro "vfp5_frame" : tactic => `(tactic| (
  repeat' first
    | ((with_reducible apply runCall_frame5) <;> vfp5_side)
    | with_reducible exact noOp_frame _ _
    | ((with_reducible apply FrameOKW.pure)
       intro x hx
       simp [writeSet_append, *] at hx
       done)
    | vfp5_step
    | vfp5_leaf))

/-! ## The glue helpers -/

section Helpers
variable {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}

theorem floatConversion_frame {e flags mods dst src fromDouble toDouble srcBytes dstBytes} :
    FrameOK g (VfpFrame5 c g sd)
      (floatConversion c e flags mods dst src fromDouble toDouble srcBytes dstBytes) := by
  unfold floatConversion; vfp5_frame

theorem unary32_frame {e flags mods dst src srcBytes dstBytes} :
    FrameOK g (VfpFrame5 c g sd) (unary32 c e flags mods dst src srcBytes dstBytes) := by
  unfold unary32; vfp5_frame

theorem binary32_frame {e flags mods dst a b dstBytes negations aBytes preserve} :
    FrameOK g (VfpFrame5 c g sd)
      (binary32 c e flags mods dst a b dstBytes negations aBytes preserve) := by
  unfold binary32; vfp5_frame

theorem ternary32_frame {e flags mods dst a b cc aBytes bBytes srcExec negations countByte} :
    FrameOK g (VfpFrame5 c g sd)
      (ternary32 c e flags mods dst a b cc aBytes bBytes srcExec negations countByte) := by
  unfold ternary32; vfp5_frame

theorem floatUnary32_frame {e flags mods dst src rdna3 guestRounding compatAllExec} :
    FrameOK g (VfpFrame5 c g sd)
      (floatUnary32 c e flags mods dst src rdna3 guestRounding compatAllExec) := by
  unfold floatUnary32; vfp5_frame

theorem exponentSdwa_frame {e flags dst src} :
    FrameOK g (VfpFrame5 c g sd) (exponentSdwa c e flags dst src) := by
  unfold exponentSdwa; vfp5_frame

theorem cdnaIntegralUnary_frame {e half oldCdna flags mods dst src} :
    FrameOK g (VfpFrame5 c g sd) (cdnaIntegralUnary c e half oldCdna flags mods dst src) := by
  unfold cdnaIntegralUnary; vfp5_frame

theorem floatUnary64_frame {e flags mods dst src rdna3 integerResult} :
    FrameOK g (VfpFrame5 c g sd) (floatUnary64 c e flags mods dst src rdna3 integerResult) := by
  unfold floatUnary64; vfp5_frame

theorem floatBinary64_frame {e flags mods dst a b rdna3} :
    FrameOK g (VfpFrame5 c g sd) (floatBinary64 c e flags mods dst a b rdna3) := by
  unfold floatBinary64; vfp5_frame

theorem float64Word_frame {e flags mods dst a b rdna3 ldexp preopRounding} :
    FrameOK g (VfpFrame5 c g sd)
      (float64Word c e flags mods dst a b rdna3 ldexp preopRounding) := by
  unfold float64Word; vfp5_frame

theorem floatPack_frame {e flags mods dst a b halfSources} :
    FrameOK g (VfpFrame5 c g sd) (floatPack c e flags mods dst a b halfSources) := by
  unfold floatPack; vfp5_frame

theorem floatBinary32_frame {e flags mods dst a b rdna3 compatMul} :
    FrameOK g (VfpFrame5 c g sd) (floatBinary32 c e flags mods dst a b rdna3 compatMul) := by
  unfold floatBinary32; vfp5_frame

theorem floatFma32_frame {e dx9 flags mods dst a b cc rdna3} :
    FrameOK g (VfpFrame5 c g sd) (floatFma32 c e dx9 flags mods dst a b cc rdna3) := by
  unfold floatFma32; vfp5_frame

theorem mixedFma_frame {e flags mods dst a b cc narrow dstBytes rdna3 preserveHalfDenormals
    gfx908} :
    FrameOK g (VfpFrame5 c g sd)
      (mixedFma c e flags mods dst a b cc narrow dstBytes rdna3 preserveHalfDenormals gfx908) := by
  unfold mixedFma; vfp5_frame

theorem mixedBf16_frame {e flags mods dst a b cc dstBytes} :
    FrameOK g (VfpFrame5 c g sd) (mixedBf16 c e flags mods dst a b cc dstBytes) := by
  unfold mixedBf16; vfp5_frame

theorem packedBf16_frame {e ternary mods dst a b cc} :
    FrameOK g (VfpFrame5 c g sd) (packedBf16 c e ternary mods dst a b cc) := by
  unfold packedBf16; vfp5_frame

theorem floatUnary16_frame {e flags mods dst src rdna3 guestRounding zeroExtendLow
    lowZeroesHigh} :
    FrameOK g (VfpFrame5 c g sd)
      (floatUnary16 c e flags mods dst src rdna3 guestRounding zeroExtendLow lowZeroesHigh) := by
  unfold floatUnary16; vfp5_frame

theorem floatBinary16_frame {e flags mods dst a b rdna3 zeroExtendLow} :
    FrameOK g (VfpFrame5 c g sd) (floatBinary16 c e flags mods dst a b rdna3 zeroExtendLow) := by
  unfold floatBinary16; vfp5_frame

theorem floatTernary64_frame {e flags mods dst a b cc rdna3} :
    FrameOK g (VfpFrame5 c g sd) (floatTernary64 c e flags mods dst a b cc rdna3) := by
  unfold floatTernary64; vfp5_frame

theorem floatTernary32_frame {e flags mods dst a b cc rdna3} :
    FrameOK g (VfpFrame5 c g sd) (floatTernary32 c e flags mods dst a b cc rdna3) := by
  unfold floatTernary32; vfp5_frame

theorem floatTernary16_frame {e flags mods dst a b cc rdna3 zeroExtendLow} :
    FrameOK g (VfpFrame5 c g sd)
      (floatTernary16 c e flags mods dst a b cc rdna3 zeroExtendLow) := by
  unfold floatTernary16; vfp5_frame

theorem packedBinary16_frame {e flags mods dst a b rdna3 narrow} :
    FrameOK g (VfpFrame5 c g sd) (packedBinary16 c e flags mods dst a b rdna3 narrow) := by
  unfold packedBinary16; vfp5_frame

theorem packedFma16_frame {e accumulate flags mods dst a b cc rdna3 narrow replicate} :
    FrameOK g (VfpFrame5 c g sd)
      (packedFma16 c e accumulate flags mods dst a b cc rdna3 narrow replicate) := by
  unfold packedFma16; vfp5_frame

theorem packedFma32_frame {e flags mods dst a b cc oldCdna} :
    FrameOK g (VfpFrame5 c g sd) (packedFma32 c e flags mods dst a b cc oldCdna) := by
  unfold packedFma32; vfp5_frame

theorem packedBinary32_frame {e flags mods dst a b oldCdna} :
    FrameOK g (VfpFrame5 c g sd) (packedBinary32 c e flags mods dst a b oldCdna) := by
  unfold packedBinary32; vfp5_frame

theorem fmac64_frame {mods dst a b} :
    FrameOK g (VfpFrame5 c g sd) (fmac64 c mods dst a b) := by
  unfold fmac64; vfp5_frame

theorem literalFma64_frame {multiply dst a b literal} :
    FrameOK g (VfpFrame5 c g sd) (literalFma64 c multiply dst a b literal) := by
  unfold literalFma64; vfp5_frame

theorem widen32ToPair_frame {e flags mods dst src srcBytes} :
    FrameOK g (VfpFrame5 c g sd) (widen32ToPair c e flags mods dst src srcBytes) := by
  unfold widen32ToPair; vfp5_frame

theorem bytePack_frame {e flags mods dst a b cc} :
    FrameOK g (VfpFrame5 c g sd) (bytePack c e flags mods dst a b cc) := by
  unfold bytePack; vfp5_frame

/-- V_S_*: the scalar destination's `write_scalar` and TRAPSTS. -/
theorem pseudoScalar_frame {e flags mods dst src half} (hsd : sd = some dst) :
    FrameOK g (VfpFrame5 c g sd) (pseudoScalar c e flags mods dst src half) := by
  unfold pseudoScalar; vfp5_frame

theorem wideScaledWidenByte_frame {e flags dst src scale outputWords mode inputWords sel} :
    FrameOK g (VfpFrame5 c g sd)
      (wideScaledWidenByte c e flags dst src scale outputWords mode inputWords sel) := by
  unfold wideScaledWidenByte; vfp5_frame

theorem wideScaledNarrow_frame {e ternary flags dst srcA srcB inputWords interleaved seed scale
    outputWords} :
    FrameOK g (VfpFrame5 c g sd)
      (wideScaledNarrow c e ternary flags dst srcA srcB inputWords interleaved seed scale
        outputWords) := by
  unfold wideScaledNarrow; vfp5_frame

theorem packedF64_frame {e fma mods dst a b cc} :
    FrameOK g (VfpFrame5 c g sd) (packedF64 c e fma mods dst a b cc) := by
  unfold packedF64; exact FrameOKW.gap

theorem packedU64_frame {e shiftAdd mods dst a b cc} :
    FrameOK g (VfpFrame5 c g sd) (packedU64 c e shiftAdd mods dst a b cc) := by
  unfold packedU64; exact FrameOKW.gap

/-- The steps of `division`: its pair-or-word source reads (`rd`) write nothing. -/
macro "vfp5_div" : tactic => `(tactic| (
  repeat' first
    | (with_reducible apply FrameOKW.bind_read; intro _ _ _)
    | (with_reducible apply FrameOKW.bind_read'
       · split <;> simp only [Rd.run_map, vin64_locs5, vin32_locs5]
       intro _ _ _)
    | vfp5_step
    | vfp5_leaf))

/-- `execute_division`: VGPR words of `EXEC & vgpr_write_mask` lanes (staged on the write mask or
stored directly), TRAPSTS, and for DIV_SCALE the condition's `write_wave_mask_scalar` to the
declared `sdst`. -/
theorem division_frame {e width op flags mods dst a b cc rdna3 sdst preserveInactive x}
    (hsd : ∀ s, sdst = some s → sd = some s) :
    FrameOK g (VfpFrame5 c g sd)
      (division c e width op flags mods dst a b cc rdna3 sdst preserveInactive x) := by
  unfold division
  cases sdst with
  | none => vfp5_div
  | some s =>
    have hs : sd = some s := hsd s rfl
    vfp5_div

end Helpers

/-! ## The class body -/

theorem withStaticUb_frame {i iu rs ov b g} {P : Loc → Prop} (h : FrameOK g P b) :
    FrameOK g P (withStaticUb c i iu rs ov b) := by
  intro r hr x hx
  simp only [withStaticUb, run_bindX, run_liftRd] at hr
  split at hr
  · rename_i r0 hr0
    simp only [run_pureX, Except.ok.injEq] at hr
    subst hr
    exact h r0 hr0 x hx
  · cases hr

/-- The DPP16/DPP8 modifier template (`Dpp.modifierBody`) keeps a tail's frame. -/
theorem modifierBody_frame5 {name spec d srcs} {tail : Dpp.Ctx → List Src → Body}
    {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    (ht : ∀ g' x ss, FrameOK g' (VfpFrame5 c g' sd) (tail x ss)) :
    FrameOK g (VfpFrame5 c g sd) (Hand.Cdna5.Dpp.modifierBody name spec c d srcs tail) :=
  fun r hr => modifierBody_frame name spec c d srcs tail (fun g x => VfpFrame5 c g sd x)
    (narrowMono_vfp sd) (fun g' x ss r hr => ht g' x ss r hr) g r hr

/-- The modifier dispatch (`Dpp.body`) keeps a tail's frame. -/
theorem dppBody_frame5 {name spec d srcs} {tail : Dpp.Ctx → List Src → Body}
    {g : Loc → BitVec 64} {sd : Option Operand.Cdna5.Opnd}
    (ht : ∀ g' x ss, FrameOK g' (VfpFrame5 c g' sd) (tail x ss)) :
    FrameOK g (VfpFrame5 c g sd) (Hand.Cdna5.Dpp.body name spec c d srcs tail) :=
  fun r hr => dppBody_frame name spec c d srcs tail (fun g x => VfpFrame5 c g sd x)
    (narrowMono_vfp sd) (fun g' x ss r hr => ht g' x ss r hr) g r hr

/-- `kernelOf` keeps the frame of its tail on every valuation (the static diagnostics add events;
the DPP16/DPP8 modifier template runs the tail on the valuation or its write-mask scope). -/
theorem kernelOf_frame {i name disp spec tail iu reserved overlap g}
    {sd : Option Operand.Cdna5.Opnd}
    (ht : ∀ g' x ss, FrameOK g' (VfpFrame5 c g' sd) (tail c i x ss)) :
    FrameOK g (VfpFrame5 c g sd) (kernelOf c i name disp spec tail iu reserved overlap) := by
  unfold kernelOf
  cases disp <;> dsimp only <;>
    repeat' first
      | split
      | with_reducible apply withStaticUb_frame
      | with_reducible exact ht _ _ _
      | (with_reducible apply modifierBody_frame5; exact fun g' x ss => ht g' x ss)
      | (with_reducible apply dppBody_frame5; exact fun g' x ss => ht g' x ss)

/-! ## The forms of the family -/

/-- The declared scalar destination of a cdna5 VFP class: V_S_* (classes 865-874) store their
result to `vdst` (`write_scalar`), DIV_SCALE (1154, 1155) its condition to `sdst`
(`write_wave_mask_scalar`); no other class declares one. -/
def scalarDst5 (cls : Nat) (i : Cdna5.Inst) : Option Operand.Cdna5.Opnd :=
  if 865 ≤ cls ∧ cls ≤ 874 then some (Cdna5.opnd i.dsts 0)
  else if cls = 1154 ∨ cls = 1155 then some (Cdna5.opnd i.dsts 1) else none

/-- The frames of a list of forms by class id: each is a VALU body form (not SALU, not
`S_SET_VGPR_MSB`) whose body writes within `VfpFrame5` with the class's declared scalar
destination `sdOf`. -/
def FormsFrame5 (sdOf : Nat → Cdna5.Inst → Option Operand.Cdna5.Opnd)
    (l : List (Nat × Cdna5.Form)) : Prop :=
  ∀ p ∈ l, p.2.isSalu = false ∧ p.2.setVgprMsb = false ∧ ∃ b, p.2.kernel = .body b ∧
    ∀ (c : WaveConfig) (i : Cdna5.Inst) (g : Loc → BitVec 64),
      FrameOK g (VfpFrame5 c g (sdOf p.1 i)) (b c i)

/-- The frames of a bucketed table (bucket key, forms by class id): every bucket's forms. -/
def BucketsFrame5 (sdOf : Nat → Cdna5.Inst → Option Operand.Cdna5.Opnd)
    (bs : List (Nat × List (Nat × Cdna5.Form))) : Prop :=
  ∀ p ∈ bs, FormsFrame5 sdOf p.2

section
variable {sdOf : Nat → Cdna5.Inst → Option Operand.Cdna5.Opnd}

theorem FormsFrame5.nil : FormsFrame5 sdOf [] := by
  intro p hp; cases hp

theorem FormsFrame5.cons {l : List (Nat × Cdna5.Form)} {cls : Nat} {f : Cdna5.Form}
    {b : WaveConfig → Cdna5.Inst → Body} (hs : f.isSalu = false) (hm : f.setVgprMsb = false)
    (hb : f.kernel = .body b)
    (h : ∀ (c : WaveConfig) (i : Cdna5.Inst) (g : Loc → BitVec 64),
      FrameOK g (VfpFrame5 c g (sdOf cls i)) (b c i))
    (hl : FormsFrame5 sdOf l) : FormsFrame5 sdOf ((cls, f) :: l) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨hs, hm, b, hb, h⟩
  · exact hl p hp

theorem FormsFrame5.lookup :
    ∀ {l : List (Nat × Cdna5.Form)}, FormsFrame5 sdOf l → ∀ {cls : Nat} {f : Cdna5.Form},
      l.lookup cls = some f → f.isSalu = false ∧ f.setVgprMsb = false ∧
        ∃ b, f.kernel = .body b ∧ ∀ (c : WaveConfig) (i : Cdna5.Inst) (g : Loc → BitVec 64),
          FrameOK g (VfpFrame5 c g (sdOf cls i)) (b c i)
  | [], _, _, _, h => by simp [List.lookup] at h
  | (k, f') :: l, hl, cls, f, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hk
      subst hk
      exact hl _ (List.mem_cons_self ..)
    · exact FormsFrame5.lookup (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h

theorem BucketsFrame5.nil : BucketsFrame5 sdOf [] := by
  intro p hp; cases hp

theorem BucketsFrame5.cons {bs : List (Nat × List (Nat × Cdna5.Form))} {b : Nat}
    {l : List (Nat × Cdna5.Form)} (h : FormsFrame5 sdOf l) (hs : BucketsFrame5 sdOf bs) :
    BucketsFrame5 sdOf ((b, l) :: bs) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hs p hp

/-- The forms of the bucket a key looks up (none: no forms). -/
theorem BucketsFrame5.lookup :
    ∀ {bs : List (Nat × List (Nat × Cdna5.Form))}, BucketsFrame5 sdOf bs → ∀ b : Nat,
      FormsFrame5 sdOf ((bs.lookup b).getD [])
  | [], _, _ => FormsFrame5.nil
  | (k, l) :: bs, hs, b => by
    simp only [List.lookup]
    split
    · exact hs _ (List.mem_cons_self ..)
    · exact BucketsFrame5.lookup (fun p hp => hs p (List.mem_cons_of_mem _ hp)) b

end

/-- The glue helper a generated tail ends in (default transparency: the tail, not the helper, is
unfolded when the forms make the helpers irreducible). -/
macro "vfp5_helper" : tactic => `(tactic| first
  | apply floatConversion_frame
  | apply unary32_frame
  | apply binary32_frame
  | apply ternary32_frame
  | apply floatUnary32_frame
  | apply exponentSdwa_frame
  | apply cdnaIntegralUnary_frame
  | apply floatUnary64_frame
  | apply floatBinary64_frame
  | apply float64Word_frame
  | apply floatPack_frame
  | apply floatBinary32_frame
  | apply floatFma32_frame
  | apply mixedFma_frame
  | apply mixedBf16_frame
  | apply packedBf16_frame
  | apply floatUnary16_frame
  | apply floatBinary16_frame
  | apply floatTernary64_frame
  | apply floatTernary32_frame
  | apply floatTernary16_frame
  | apply packedBinary16_frame
  | apply packedFma16_frame
  | apply packedFma32_frame
  | apply packedBinary32_frame
  | apply fmac64_frame
  | apply literalFma64_frame
  | apply widen32ToPair_frame
  | apply bytePack_frame
  | apply wideScaledWidenByte_frame
  | apply wideScaledNarrow_frame
  | apply packedF64_frame
  | apply packedU64_frame
  | (apply pseudoScalar_frame; rfl)
  | (apply division_frame; intro _ h; cases h; try rfl))

/-- One step through a generated tail: its reads and guards (the tails have no `match`, so the
`if`s inside a helper's flag and modifier arguments are never split). -/
macro "vfp5_tstep" : tactic => `(tactic| first
  | (with_reducible apply FrameOKW.bind_read; intro _ _ _)
  | with_reducible apply FrameOKW.bind_liftRd
  | with_reducible apply FrameOKW.bind_pure
  | with_reducible apply FrameOKW.ite
  | with_reducible exact FrameOKW.gap
  | (with_reducible apply FrameOKW.bind; intro _)
  | (with_reducible dsimp only))

/-- A frame proof of a generated tail: its guards, computations and one glue helper. The tail
itself (`Gen.Cdna5.Vfp.v*`) is opened by a default-transparency step on its first statement (a
read, a guard) or by the helper lemma. -/
macro "vfp5_form" : tactic => `(tactic| (
  repeat' first
    | with_reducible exact noOp_frame _ _
    | with_reducible exact rejectUnsupported_frame _ _
    | vfp5_tstep
    | vfp5_helper
    | apply FrameOKW.bind_liftRd
    | apply FrameOKW.ite))

/-- The frames of a bucket of the family table: each form is a `valu` form running `kernelOf`
(`kernelOf_frame`) over a generated tail (`vfp5_form`). -/
macro "vfp5_bucket" : tactic => `(tactic| (
  repeat' (refine FormsFrame5.cons rfl rfl rfl (fun c i g => kernelOf_frame (fun g' x ss => ?_)) ?_)
  all_goals (try exact FormsFrame5.nil)
  all_goals vfp5_form))

end RjIsa.Verify.Cdna5VfpFrame
