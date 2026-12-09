-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Verify.Scalar
import RjIsa.Exec.Hand.Cdna4.Vfp.Common

/-!
# Frames of the U-VFP glue (V1)

The generated U-VFP forms (`RjIsa.Exec.Gen.Cdna4.Vfp*`) are chains of reads, guards and
computations ending in one glue helper (`RjIsa.Glue.Vfp`, or the pilot's `executeMove32`). This
file proves, once per glue helper (`floatConversion_frame`, ..., `division_frame`), that it writes
only

* VGPR words of lanes in `EXEC & vgpr_write_mask` (`LaneCell`),
* TRAPSTS (the FP status a successful call commits),
* for DIV_SCALE, the locations its declared scalar destination writes

(`VfpFrame`, as `FrameOK`), and gives the combinators (`FrameOKW.bind`, `FrameOKW.ite`, ...) and
the `vfp_form` tactic that instantiate the frame for every generated form
(`RjIsa.Verify.ExecVfpGen*`, generated with the forms). `FormsFrame` (and, per bucket of a bucketed table, `BucketsFrame`) collects the per-form frames
of a form list; at the callback boundary of any execution table (`RjIsa.Verify.ExecVfpForms`
instantiates these for the family):

* `FormsFrame.inactive`: a lane outside `EXEC & vgpr_write_mask` keeps its value in every VGPR
  (the DIV_SCALE condition store writes no VGPR, `writeWaveMaskScalarP_not_vgpr`);
* `FormsFrame.scalar_unchanged`: SCC (STATUS), VCC and EXEC are unchanged unless a scalar
  destination is declared (`VfpFrame.not_scalar` at the body level);
* `executeInstruction_eq_slice_with`: the post-state is the slice execution of the locked body
  (`exec_eq_slice`, `runBody_eq_slice`).

The frame is lane-precise, not register-precise: it bounds the lanes and kinds of locations, not
the destination VGPR numbers (as the pilot's `LaneCell` frames).

Functional specs: `selectPackedHalves` computes each half of a packed word from one half of the
source and one sign bit, independently of the other selector (`selectPackedHalves_lo`,
`selectPackedHalves_hi`), and replication in `packedFloatInput` copies the low half into both
halves (`packedFloatInput_replicate`).
-/

namespace RjIsa.Exec.VfpVerify

open RjIsa.Operand RjIsa.Exec RjIsa.Glue RjIsa.Exec.Vfp RjIsa.Glue.Vfp

variable {c : WaveConfig}

/-! ## Frames of bodies -/

/-- Every value `b` reaches on the valuation `g` has writes (`ws`) only at locations satisfying
`P`. -/
def FrameOKW {α : Type} (g : Loc → BitVec 64) (P : Loc → Prop) (b : BodyM α)
    (ws : α → List Write) : Prop :=
  ∀ r, (ExceptT.run b).run g = .ok r → ∀ x ∈ writeSet (ws r), P x

/-- A body's frame: every result it reaches on `g` writes only locations satisfying `P`. -/
abbrev FrameOK (g : Loc → BitVec 64) (P : Loc → Prop) (b : Body) : Prop :=
  FrameOKW g P b Result.writes

section
variable {α β : Type} {g : Loc → BitVec 64} {P : Loc → Prop} {ws : β → List Write}

theorem FrameOKW.pure {r : β} (h : ∀ x ∈ writeSet (ws r), P x) :
    FrameOKW g P (Pure.pure r : BodyM β) ws := by
  intro r' hr
  simp only [run_pureX, Except.ok.injEq] at hr
  subst hr
  exact h

theorem FrameOKW.gap {s : String} : FrameOKW g P (Exec.gap s : BodyM β) ws := by
  intro r hr
  simp only [run_gap] at hr
  cases hr

theorem FrameOKW.bind {x : BodyM α} {f : α → BodyM β} (h : ∀ a, FrameOKW g P (f a) ws) :
    FrameOKW g P (x >>= f) ws := by
  intro r hr
  rw [run_bindX] at hr
  split at hr
  · exact h _ r hr
  · cases hr

theorem FrameOKW.bind_liftRd {p : Rd α} {f : α → BodyM β} (h : FrameOKW g P (f (p.run g)) ws) :
    FrameOKW g P (liftRd p >>= f) ws := by
  intro r hr
  rw [run_bindX, run_liftRd] at hr
  exact h r hr

theorem FrameOKW.bind_pure {a : α} {f : α → BodyM β} (h : FrameOKW g P (f a) ws) :
    FrameOKW g P (Pure.pure a >>= f) ws := by
  intro r hr
  rw [run_bindX, run_pureX] at hr
  exact h r hr

theorem FrameOKW.bind_ite {q : Prop} [Decidable q] {x y : BodyM α} {f : α → BodyM β}
    (hx : FrameOKW g P (x >>= f) ws) (hy : FrameOKW g P (y >>= f) ws) :
    FrameOKW g P ((if q then x else y) >>= f) ws := by
  split
  · exact hx
  · exact hy

theorem FrameOKW.ite {q : Prop} [Decidable q] {a b : BodyM β} (ha : FrameOKW g P a ws)
    (hb : FrameOKW g P b ws) : FrameOKW g P (if q then a else b) ws := by
  split
  · exact ha
  · exact hb

theorem FrameOKW.mono {Q : Loc → Prop} {b : BodyM β} (h : FrameOKW g P b ws)
    (hPQ : ∀ x, P x → Q x) : FrameOKW g Q b ws :=
  fun r hr x hx => hPQ x (h r hr x hx)

/-- A read program whose reports write no location. -/
class NoLocs {α : Type} (p : Rd (α × List Write)) : Prop where
  locs : ∀ g, writeSet (p.run g).2 = []

theorem FrameOKW.bind_read {p : Rd (α × List Write)} [NoLocs p] {f : α × List Write → BodyM β}
    (h : ∀ a rs, writeSet rs = [] → FrameOKW g P (f (a, rs)) ws) :
    FrameOKW g P (liftRd p >>= f) ws :=
  FrameOKW.bind_liftRd (h (p.run g).1 (p.run g).2 (NoLocs.locs g))

/-- Diagnostics around a body (`Glue.Diag.addEvents`) keep its frame. -/
theorem FrameOKW.addEvents {es : List Event} {b : Body} (h : FrameOKW g P b Result.writes) :
    FrameOKW g P (Glue.Diag.addEvents es b) Result.writes := by
  intro r hr x hx
  obtain ⟨r0, hr0, hw⟩ := addEvents_writes hr
  rw [hw] at hx
  exact h r0 hr0 x hx

/-- Diagnostics around a body (`Glue.Diag.withEvents`) keep its frame. -/
theorem FrameOKW.withEvents {pre : Rd (List Event)} {post : Result → Rd (List Event)} {b : Body}
    (h : FrameOKW g P b Result.writes) :
    FrameOKW g P (Glue.Diag.withEvents pre post b) Result.writes := by
  intro r hr x hx
  obtain ⟨r0, hr0, hw⟩ := withEvents_writes hr
  rw [hw] at hx
  exact h r0 hr0 x hx

end

/-- The empty result. -/
theorem FrameOK.nil {g : Loc → BitVec 64} {P : Loc → Prop} :
    FrameOK g P (Pure.pure { writes := [] }) :=
  FrameOKW.pure (by simp)

/-! ## The VFP frame -/

/-- A location a VFP body may write: a VGPR word of a lane in `EXEC & vgpr_write_mask`, TRAPSTS,
or (DIV_SCALE) a location its scalar destination `sd` writes. -/
def VfpFrame (c : WaveConfig) (g : Loc → BitVec 64) (sd : Option Opnd) (x : Loc) : Prop :=
  LaneCell c g ((execMaskP c).run g &&& (vgprWriteMaskP c).run g) x ∨ x = .cell .trapsts ∨
    ∃ s v, sd = some s ∧ x ∈ writeSet ((writeWaveMaskScalarP c s v).run g)

/-- Without a declared scalar destination, SCC (STATUS), VCC and EXEC are not in the frame. -/
theorem VfpFrame.not_scalar {g : Loc → BitVec 64} {x : Loc} (h : VfpFrame c g none x) :
    x ≠ .cell .status ∧ x ≠ .cell .vccLo ∧ x ≠ .cell .vccHi ∧ x ≠ .cell .execLo ∧
      x ≠ .cell .execHi := by
  rcases h with ⟨r, l, rfl, -, -⟩ | rfl | ⟨s, v, h, -⟩
  · simp
  · simp
  · cases h

theorem VfpFrame.trapsts {g : Loc → BitVec 64} {sd : Option Opnd} {x : Loc}
    (h : x = .cell .trapsts) : VfpFrame c g sd x := .inr (.inl h)

theorem VfpFrame.scalar {g : Loc → BitVec 64} {s : Opnd} {v : BitVec 64} {x : Loc}
    (h : x ∈ writeSet ((writeWaveMaskScalarP c s v).run g)) : VfpFrame c g (some s) x :=
  .inr (.inr ⟨s, v, rfl, h⟩)

theorem VfpFrame.lane {g : Loc → BitVec 64} {sd : Option Opnd} {x : Loc}
    (h : LaneCell c g ((execMaskP c).run g &&& (vgprWriteMaskP c).run g) x) :
    VfpFrame c g sd x := .inl h

/-! ## Reads write no location -/

theorem readLane64ExecP_locs (c : WaveConfig) (o : Opnd) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((readLane64ExecP c o lane).run g).2 = [] := by
  unfold readLane64ExecP
  split
  · rfl
  split
  · rfl
  · split
    · simp
    · split
      · rfl
      · split
        · rfl
        · exact resolveSrcScalar64P_locs c o.ev _ g

theorem readLane64P_locs (c : WaveConfig) (o : Opnd) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((readLane64P c o lane).run g).2 = [] := by
  unfold readLane64P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · split
      · simp
      · exact readLane64ExecP_locs c o lane g
  · exact readLane64ExecP_locs c o lane g

theorem readLanes64With_locs (rd : Nat → Rd (BitVec 64 × List Write)) (lanes : BitVec 64)
    (g : Loc → BitVec 64) (hrd : ∀ l, writeSet ((rd l).run g).2 = []) :
    ∀ ls, writeSet ((readLanes64With rd lanes ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    have ih := readLanes64With_locs rd lanes g hrd ls
    simp only [readLanes64With]
    split <;> simp [writeSet_append, hrd, ih]

theorem vin32_locs (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (bm : BitVec 4)
    (g : Loc → BitVec 64) : writeSet ((vin32 c o mask bm).run g).2 = [] := by
  unfold vin32
  split
  · exact vectorInput32P_locs c o mask g
  · split
    · rfl
    · split
      · simp only [Rd.run_map]
        exact readLanesP_locs c o mask g _
      · exact readLanesP_locs c o mask g _

theorem vin64_locs (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((vin64 c o mask).run g).2 = [] := by
  unfold vin64
  split
  · rfl
  · exact readLanes64With_locs _ _ g (fun l => readLane64P_locs c o l g) _

theorem readLanePair32P_locs (c : WaveConfig) (o : Opnd) (preserve : Bool) (lane : Nat)
    (g : Loc → BitVec 64) : writeSet ((readLanePair32P c o preserve lane).run g).2 = [] := by
  unfold readLanePair32P
  split
  · rfl
  · simp only [Rd.run_bind]
    split
    · exact readLane64P_locs c o lane g
    · simp only [Rd.run_bind, Rd.run_pure']
      exact readLane32P_locs c o lane g

theorem vinPair32_locs (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (preserve : Bool)
    (g : Loc → BitVec 64) : writeSet ((vinPair32 c o mask preserve).run g).2 = [] := by
  unfold vinPair32
  split
  · rfl
  · exact readLanes64With_locs _ _ g (fun l => readLanePair32P_locs c o preserve l g) _

theorem packedFloatInput_locs (c : WaveConfig) (o : Opnd) (mask : BitVec 64)
    (narrow replicate bf16 : Bool) (bm : BitVec 4) (g : Loc → BitVec 64) :
    writeSet ((packedFloatInput c o mask narrow replicate bf16 bm).run g).2 = [] := by
  unfold packedFloatInput
  simp only [Rd.run_bind]
  split
  · exact vin32_locs c o mask _ g
  · exact vin32_locs c o mask _ g

instance (o : Opnd) (mask : BitVec 64) (bm : BitVec 4) : NoLocs (vin32 c o mask bm) :=
  ⟨vin32_locs c o mask bm⟩
instance (o : Opnd) (mask : BitVec 64) : NoLocs (vin64 c o mask) := ⟨vin64_locs c o mask⟩
instance (o : Opnd) (mask : BitVec 64) (preserve : Bool) :
    NoLocs (vinPair32 c o mask preserve) := ⟨vinPair32_locs c o mask preserve⟩
instance (o : Opnd) (mask : BitVec 64) (narrow replicate bf16 : Bool) (bm : BitVec 4) :
    NoLocs (packedFloatInput c o mask narrow replicate bf16 bm) :=
  ⟨packedFloatInput_locs c o mask narrow replicate bf16 bm⟩

/-! ## Lane writes -/

theorem writeVgpr64P_lane (g : Loc → BitVec 64) (reg lane : Nat) (v : BitVec 64) :
    ∀ w ∈ (writeVgpr64P c reg lane v).run g, LaneW c g lane w := by
  intro w hw x hx
  simp only [writeVgpr64P, Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
  split at hw
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      simp only [Write.word, Write.locs, List.mem_singleton] at hx <;> exact ⟨_, hx, hc.1⟩
  · simp at hw

theorem writeLane64ExecP_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 64) :
    ∀ w ∈ (writeLane64ExecP c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLane64ExecP] at hw
  split at hw
  · simp at hw
  · split at hw
    · simp only [Rd.run_bind] at hw
      exact writeVgpr64P_lane g _ lane v w hw
    · simp only [Rd.run_pure', List.mem_singleton] at hw
      subst hw
      exact LaneW.error g lane _

theorem stageLane32P_lane (g : Loc → BitVec 64) (o : Opnd) (bm : BitVec 4) (l : Nat)
    (v : BitVec 32) : ∀ w ∈ (stageLane32P c o bm l v).run g, LaneW c g l w := by
  intro w hw
  simp only [stageLane32P, Rd.run_bind] at hw
  split at hw
  · split at hw
    · simp at hw
    · simp only [Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
      split at hw
      · rename_i hc
        simp only [List.mem_singleton] at hw
        subst hw
        intro x hx
        simp only [Write.locs, List.mem_singleton] at hx
        exact ⟨_, hx, hc⟩
      · simp at hw
  · split at hw
    · simp only [Rd.run_pure', List.mem_singleton] at hw
      subst hw
      exact LaneW.error g l _
    · exact writeLaneExecP_lane g o l v w hw

theorem stageLane64P_lane (g : Loc → BitVec 64) (o : Opnd) (l : Nat) (v : BitVec 64) :
    ∀ w ∈ (stageLane64P c o l v).run g, LaneW c g l w := by
  intro w hw
  simp only [stageLane64P, Rd.run_bind] at hw
  split at hw
  · split at hw
    · simp at hw
    · simp only [Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
      split at hw
      · rename_i hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        intro x hx
        rcases hw with rfl | rfl <;>
          simp only [Write.word, Write.locs, List.mem_singleton] at hx <;> exact ⟨_, hx, hc⟩
      · simp at hw
  · exact writeLane64ExecP_lane g o l v w hw

theorem lanesW_lane {g : Loc → BitVec 64} {lanes : BitVec 64} {w : Nat → Rd (List Write)}
    (hw : ∀ l, ∀ x ∈ (w l).run g, LaneW c g l x) :
    ∀ ls, ∀ x ∈ (lanesW lanes w ls).run g, ∃ l, lanes.getLsbD l = true ∧ LaneW c g l x
  | [] => by intro x hx; simp [lanesW] at hx
  | l :: ls => by
    intro x hx
    simp only [lanesW] at hx
    split at hx
    · simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨l, ‹_›, hw l x hx⟩
      · exact lanesW_lane hw ls x hx
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hx
      exact lanesW_lane hw ls x hx

theorem regWords_lane (base : Nat) (lanes : BitVec 64) (val : Nat → Nat → BitVec 32)
    (regs : Nat) : ∀ w ∈ regWords base lanes val regs, ∀ x ∈ w.locs,
      ∃ r l, x = .cell (.vgpr r l) ∧ lanes.getLsbD l = true := by
  intro w hw x hx
  simp only [regWords, List.mem_flatMap, List.mem_range] at hw
  obtain ⟨l, -, hl⟩ := hw
  split at hl
  · rename_i hlane
    simp only [List.mem_map] at hl
    obtain ⟨r, -, rfl⟩ := hl
    simp only [Write.word, Write.locs, List.mem_singleton] at hx
    exact ⟨_, l, hx, hlane⟩
  · simp at hl

/-! ## Publication and the entry call -/

/-- Whether a destination is a physical VGPR range (whose store does not consult the VGPR write
mask). -/
def isWide : Dst → Bool
  | .wide _ _ => true
  | _ => false

/-- A word a publication may write: a VGPR word of a lane of the call mask, in the VGPR write mask
unless the destination is a physical range. -/
def PubCell (c : WaveConfig) (g : Loc → BitVec 64) (k : Call) (x : Loc) : Prop :=
  ∃ r l, x = .cell (.vgpr r l) ∧ k.mask.getLsbD l = true ∧
    (isWide k.dst = true ∨ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true)

theorem PubCell.of_laneW {g : Loc → BitVec 64} {k : Call} {l : Nat} {w : Write}
    (hl : k.mask.getLsbD l = true) (hw : LaneW c g l w) : ∀ x ∈ w.locs, PubCell c g k x := by
  intro x hx
  obtain ⟨r, rfl, h⟩ := hw x hx
  exact ⟨r, l, rfl, hl, .inr h⟩

theorem PubCell.of_lanesW {g : Loc → BitVec 64} {k : Call} {w : Nat → Rd (List Write)}
    (hw : ∀ l, ∀ x ∈ (w l).run g, LaneW c g l x) :
    ∀ x ∈ writeSet ((lanesW k.mask w (List.range 64)).run g), PubCell c g k x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w', hw', hx⟩ := hx
  obtain ⟨l, hl, hlw⟩ := lanesW_lane hw _ w' hw'
  exact PubCell.of_laneW hl hlw x hx

theorem PubCell.of_regWords {g : Loc → BitVec 64} {k : Call} {base regs : Nat}
    {val : Nat → Nat → BitVec 32} {m : BitVec 64}
    (hm : ∀ l, m.getLsbD l = true →
      k.mask.getLsbD l = true ∧ (isWide k.dst = true ∨ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true)) :
    ∀ x ∈ writeSet (regWords base m val regs), PubCell c g k x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w', hw', hx⟩ := hx
  obtain ⟨r, l, rfl, hl⟩ := regWords_lane base m val regs w' hw' x hx
  exact ⟨r, l, rfl, (hm l hl).1, (hm l hl).2⟩

/-- One step of a frame proof: binds, guards and matches (reducible unification only, so that
no entry mirror is unfolded). -/
macro "vfp_step" : tactic => `(tactic| first
  | (with_reducible apply FrameOKW.bind_read; intro _ _ _)
  | with_reducible apply FrameOKW.bind_liftRd
  | with_reducible apply FrameOKW.bind_pure
  | with_reducible apply FrameOKW.bind_ite
  | with_reducible apply FrameOKW.ite
  | with_reducible exact FrameOKW.gap
  | with_reducible apply FrameOKW.addEvents
  | with_reducible apply FrameOKW.withEvents
  | (with_reducible apply FrameOKW.bind; intro _)
  | (with_reducible dsimp only)
  | split)

theorem publish_frame (c : WaveConfig) (k : Call) (g : Loc → BitVec 64) :
    FrameOKW g (PubCell c g k) (publish c k) Pub.writes := by
  unfold publish
  repeat' vfp_step
  all_goals
    apply FrameOKW.pure
    intro x hx
    simp only [writeSet_append, writeSet_cons, Write.locs, writeSet_nil, List.nil_append,
      List.append_nil, List.not_mem_nil, *] at hx
  all_goals first
    | with_reducible exact PubCell.of_lanesW (fun l => stageLane32P_lane g _ _ l _) x hx
    | with_reducible exact PubCell.of_lanesW (fun l => stageLane64P_lane g _ l _) x hx
    | with_reducible refine PubCell.of_regWords (fun l hl => ?_) x hx
      simp only [vgprWriteMaskP_run, BitVec.getLsbD_and, Bool.and_eq_true] at hl ⊢
      first
        | exact ⟨hl, .inl (by simp_all [isWide])⟩
        | exact ⟨hl.1, .inr hl.2⟩

theorem trapsts_mem {q : Prop} [Decidable q] {v : BitVec 32} {x : Loc}
    (hx : x ∈ writeSet (if q then [] else [Write.bits .trapsts v v])) : x = .cell .trapsts := by
  split at hx
  · simp at hx
  · simpa [Write.locs] using hx

theorem runCall_frame (c : WaveConfig) (reads : List Write) (k : Call) (g : Loc → BitVec 64)
    (sd : Option Opnd) (hr : writeSet reads = [])
    (hm : ∀ l, k.mask.getLsbD l = true → ((execMaskP c).run g).getLsbD l = true)
    (hw : isWide k.dst = true → ∀ l, k.mask.getLsbD l = true →
      ((vgprWriteMaskP c).run g).getLsbD l = true) :
    FrameOK g (VfpFrame c g sd) (runCall c reads k) := by
  have cell : ∀ x, PubCell c g k x → VfpFrame c g sd x := by
    rintro x ⟨r, l, rfl, h1, h2⟩
    have hwm : (g .vgprWriteMask &&& c.laneMask).getLsbD l = true := by
      rcases h2 with h2 | h2
      · have := hw h2 l h1
        simp only [vgprWriteMaskP_run] at this
        exact this
      · exact h2
    refine .inl ⟨r, l, rfl, ?_, hwm⟩
    simp only [vgprWriteMaskP_run, BitVec.getLsbD_and, hm l h1, Bool.true_and]
    simpa only [BitVec.getLsbD_and] using hwm
  unfold runCall
  apply FrameOKW.ite
  · exact FrameOKW.pure (by simp [hr])
  · intro r h
    rw [run_bindX] at h
    split at h
    · rename_i p hp
      have hpub := publish_frame c k g p hp
      split at h
      · simp only [run_pureX, Except.ok.injEq] at h
        subst h
        intro x hx
        simp only [writeSet_append, hr, List.nil_append] at hx
        exact cell x (hpub x hx)
      · simp only [run_pureX, Except.ok.injEq] at h
        subst h
        intro x hx
        simp only [writeSet_append, hr, List.nil_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact cell x (hpub x hx)
        · exact .inr (.inl (trapsts_mem hx))
    · cases h

theorem noOp_frame (g : Loc → BitVec 64) (P : Loc → Prop) :
    FrameOK g P Vfp.noOp :=
  FrameOKW.pure (by simp)

theorem rejectUnsupported_frame (g : Loc → BitVec 64) (P : Loc → Prop) :
    FrameOK g P Hand.Cdna4.Vfp.rejectUnsupported :=
  FrameOKW.pure (by simp [Write.locs])

/-- The side conditions of `runCall_frame`: the reads write nothing, the call mask is within
EXEC, a physical-range store's mask within the VGPR write mask. -/
macro "vfp_side" : tactic => `(tactic| first
  | ((try simp only [Prod.mk.injEq] at *)
     (try subst_vars)
     simp only [writeSet_append, List.append_nil, List.nil_append, *]
     done)
  | (intro _ l hl
     simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
     exact hl.2)
  | (intro h
     simp [isWide, apply_ite] at h)
  | (intro l hl
     try simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hl
     first
       | exact hl
       | exact hl.1
       | (split at hl <;> simp_all [BitVec.getLsbD_and])))

/-- A frame proof: steps through the body and closes the entry call, empty and reporting
results. -/
macro "vfp_frame" : tactic => `(tactic| (
  repeat' first
    | ((with_reducible apply runCall_frame) <;> vfp_side)
    | with_reducible exact noOp_frame _ _
    | with_reducible exact rejectUnsupported_frame _ _
    | ((with_reducible apply FrameOKW.pure)
       intro x hx
       simp [writeSet_append, *] at hx
       done)
    | vfp_step))

/-! ## The glue helpers -/

theorem floatConversion_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (fromDouble toDouble : Bool) (srcBytes dstBytes : BitVec 4)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatConversion c e flags mods dst src fromDouble toDouble srcBytes dstBytes) := by
  unfold floatConversion
  vfp_frame

theorem unary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (srcBytes dstBytes : BitVec 4)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (unary32 c e flags mods dst src srcBytes dstBytes) := by
  unfold unary32
  vfp_frame

theorem binary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (dstBytes : BitVec 4) (negations : BitVec 32) (aBytes : BitVec 4) (preserve : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (binary32 c e flags mods dst a b dstBytes negations aBytes preserve) := by
  unfold binary32
  vfp_frame

theorem ternary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (aBytes bBytes : BitVec 4) (srcExec : BitVec 64) (negations : BitVec 32) (countByte : Nat)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (ternary32 c e flags mods dst a b cc aBytes bBytes srcExec negations countByte) := by
  unfold ternary32
  vfp_frame

theorem floatUnary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (rdna3 : Bool) (guestRounding : Bool) (compatAllExec : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatUnary32 c e flags mods dst src rdna3 guestRounding compatAllExec) := by
  unfold floatUnary32
  vfp_frame

theorem cdnaIntegralUnary_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (half oldCdna : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (cdnaIntegralUnary c e flags mods dst src half oldCdna) := by
  unfold cdnaIntegralUnary
  vfp_frame

theorem floatUnary64_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (rdna3 : Bool) (integerResult : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatUnary64 c e flags mods dst src rdna3 integerResult) := by
  unfold floatUnary64
  vfp_frame

theorem floatBinary64_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (rdna3 : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatBinary64 c e flags mods dst a b rdna3) := by
  unfold floatBinary64
  vfp_frame

theorem float64Word_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (rdna3 ldexp : Bool) (preopRounding : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (float64Word c e flags mods dst a b rdna3 ldexp preopRounding) := by
  unfold float64Word
  vfp_frame

theorem floatPack_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (halfSources : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatPack c e flags mods dst a b halfSources) := by
  unfold floatPack
  vfp_frame

theorem floatBinary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (rdna3 : Bool) (compatMul : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatBinary32 c e flags mods dst a b rdna3 compatMul) := by
  unfold floatBinary32
  vfp_frame

theorem floatFma32_frame (c : WaveConfig) (e : Entry) (dx9 : Bool) (flags mods : BitVec 64) (dst a b cc : Opnd) (rdna3 : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatFma32 c e dx9 flags mods dst a b cc rdna3) := by
  unfold floatFma32
  vfp_frame

theorem mixedFma_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (narrow : Nat) (dstBytes : BitVec 4) (rdna3 : Bool) (preserveHalfDenormals : Bool) (gfx908 : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (mixedFma c e flags mods dst a b cc narrow dstBytes rdna3 preserveHalfDenormals gfx908) := by
  unfold mixedFma
  vfp_frame

theorem bytePack_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (bytePack c e flags mods dst a b cc) := by
  unfold bytePack
  vfp_frame

theorem dot2F32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (bf16 : Bool) (narrow replicate : Nat)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (dot2F32 c e flags mods dst a b cc bf16 narrow replicate) := by
  unfold dot2F32
  vfp_frame

theorem floatUnary16_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (rdna3 : Bool) (guestRounding : Bool) (zeroExtendLow : Bool) (lowZeroesHigh : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatUnary16 c e flags mods dst src rdna3 guestRounding zeroExtendLow lowZeroesHigh) := by
  unfold floatUnary16
  vfp_frame

theorem floatBinary16_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (rdna3 : Bool) (zeroExtendLow : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatBinary16 c e flags mods dst a b rdna3 zeroExtendLow) := by
  unfold floatBinary16
  vfp_frame

theorem floatTernary64_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (rdna3 : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatTernary64 c e flags mods dst a b cc rdna3) := by
  unfold floatTernary64
  vfp_frame

theorem floatTernary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (rdna3 : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatTernary32 c e flags mods dst a b cc rdna3) := by
  unfold floatTernary32
  vfp_frame

theorem floatTernary16_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (rdna3 : Bool) (zeroExtendLow : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (floatTernary16 c e flags mods dst a b cc rdna3 zeroExtendLow) := by
  unfold floatTernary16
  vfp_frame

theorem packedBinary16_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (rdna3 : Bool) (narrow : Nat)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (packedBinary16 c e flags mods dst a b rdna3 narrow) := by
  unfold packedBinary16
  vfp_frame

theorem packedFma16_frame (c : WaveConfig) (e : Entry) (accumulate : Bool) (flags mods : BitVec 64) (dst a b cc : Opnd) (rdna3 : Bool) (narrow replicate : Nat)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (packedFma16 c e accumulate flags mods dst a b cc rdna3 narrow replicate) := by
  unfold packedFma16
  vfp_frame

theorem packedFma32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (oldCdna : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (packedFma32 c e flags mods dst a b cc oldCdna) := by
  unfold packedFma32
  vfp_frame

theorem packedBinary32_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd) (oldCdna : Bool)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (packedBinary32 c e flags mods dst a b oldCdna) := by
  unfold packedBinary32
  vfp_frame

theorem fmac64_frame (c : WaveConfig) (oldCdna : Bool) (mods : BitVec 64) (dst a b : Opnd)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (fmac64 c oldCdna mods dst a b) := by
  unfold fmac64
  vfp_frame

theorem pairMove_frame (c : WaveConfig) (packed : Bool) (mods : BitVec 64) (dst a : Opnd) (b : Option Opnd)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (pairMove c packed mods dst a b) := by
  unfold pairMove
  vfp_frame

theorem widen32ToPair_frame (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd) (srcBytes : BitVec 4)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (widen32ToPair c e flags mods dst src srcBytes) := by
  unfold widen32ToPair
  vfp_frame

theorem scaledConversion_frame (c : WaveConfig) (e : Entry) (narrow ternary pairA pairD signedSpecialScale seedB : Bool) (flags mods : BitVec 64) (dst srcA : Opnd) (srcB : Option Opnd) (scale : Opnd) (srcBytes dstBytes : BitVec 4)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (scaledConversion c e narrow ternary pairA pairD signedSpecialScale seedB flags mods dst srcA srcB scale srcBytes dstBytes) := by
  unfold scaledConversion
  vfp_frame

theorem wideScaledWiden_frame (c : WaveConfig) (e : Entry) (flags : BitVec 64) (dst src : Nat) (scale : Opnd) (outputWords : Nat) (mode : BitVec 64) (inputWords : Nat)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (wideScaledWiden c e flags dst src scale outputWords mode inputWords) := by
  unfold wideScaledWiden
  vfp_frame

theorem wideScaledNarrow_frame (c : WaveConfig) (e : Entry) (ternary : Bool) (flags : BitVec 64) (dst srcA srcB : Nat) (inputWords : Nat) (interleaved : Bool) (seed : Option Opnd) (scale : Opnd)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (wideScaledNarrow c e ternary flags dst srcA srcB inputWords interleaved seed scale) := by
  unfold wideScaledNarrow
  vfp_frame

/-! ## Division -/

section
variable {α β γ : Type} {g : Loc → BitVec 64} {P : Loc → Prop} {ws : β → List Write}

/-- A read whose reports write no location, by a proof instead of an instance. -/
theorem FrameOKW.bind_read' {p : Rd (α × List Write)} {f : α × List Write → BodyM β}
    (hp : writeSet (p.run g).2 = [])
    (h : ∀ a rs, writeSet rs = [] → FrameOKW g P (f (a, rs)) ws) :
    FrameOKW g P (liftRd p >>= f) ws :=
  FrameOKW.bind_liftRd (h (p.run g).1 (p.run g).2 hp)

/-- Reassociate a bind of a bind. -/
theorem FrameOKW.bind_bind {x : BodyM α} {f : α → BodyM γ} {h : γ → BodyM β}
    (hh : FrameOKW g P (x >>= fun a => f a >>= h) ws) : FrameOKW g P ((x >>= f) >>= h) ws := by
  intro r hr
  apply hh r
  simp only [run_bindX] at hr ⊢
  split at hr
  · rename_i b hb
    split at hb
    · rename_i a ha
      simp only [hb, hr]
    · cases hb
  · cases hr

end

theorem LaneCell.of_lanesW {g : Loc → BitVec 64} {lanes : BitVec 64} {w : Nat → Rd (List Write)}
    (hw : ∀ l, ∀ x ∈ (w l).run g, LaneW c g l x) :
    ∀ x ∈ writeSet ((lanesW lanes w (List.range 64)).run g), LaneCell c g lanes x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w', hw', hx⟩ := hx
  obtain ⟨l, hl, hlw⟩ := lanesW_lane hw _ w' hw'
  obtain ⟨r, rfl, h⟩ := hlw x hx
  exact ⟨r, l, rfl, hl, h⟩

theorem LaneCell.of_regWords {g : Loc → BitVec 64} {lanes m : BitVec 64} {base regs : Nat}
    {val : Nat → Nat → BitVec 32}
    (hm : ∀ l, m.getLsbD l = true →
      lanes.getLsbD l = true ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true) :
    ∀ x ∈ writeSet (regWords base m val regs), LaneCell c g lanes x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w', hw', hx⟩ := hx
  obtain ⟨r, l, rfl, hl⟩ := regWords_lane base m val regs w' hw' x hx
  exact ⟨r, l, rfl, (hm l hl).1, (hm l hl).2⟩

/-- `publishWords` writes VGPR words of lanes of `lanes` in the VGPR write mask. -/
theorem publishWords_cell (c : WaveConfig) (dst : Opnd) (regs : Nat) (lanes : BitVec 64)
    (val : Nat → Nat → BitVec 32) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((publishWords c dst regs lanes val).run g), LaneCell c g lanes x := by
  intro x hx
  simp only [publishWords, Rd.run_bind] at hx
  split at hx
  · simp only [Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hx
    refine LaneCell.of_regWords (fun l hl => ?_) x hx
    rw [BitVec.getLsbD_and, Bool.and_eq_true] at hl
    exact hl
  · split at hx
    · exact LaneCell.of_lanesW (fun l => stageLane64P_lane g _ l _) x hx
    · exact LaneCell.of_lanesW (fun l => stageLane32P_lane g _ _ l _) x hx

/-- A result of `division`: its writes, split into reads (no location), published words,
TRAPSTS and the DIV_SCALE condition. -/
macro "vfp_div_leaf" : tactic => `(tactic| (
  (with_reducible apply FrameOKW.pure)
  intro x hx
  simp only [writeSet_append, List.mem_append, writeSet_nil, writeSet_cons,
    Write.locs, List.mem_singleton, List.not_mem_nil, List.nil_append, List.append_nil, false_or,
    or_false, Rd.run_pure', *] at hx
  repeat' (with_reducible refine Or.elim hx (fun hx => ?_) (fun hx => ?_))
  all_goals first
    | with_reducible exact VfpFrame.trapsts hx
    | ((with_reducible apply VfpFrame.scalar); with_reducible exact hx)
    | with_reducible exact VfpFrame.lane (publishWords_cell _ _ _ _ _ _ x hx)
    | with_reducible exact VfpFrame.lane (LaneCell.of_lanesW (fun l => stageLane64P_lane _ _ l _) x hx)
    | with_reducible exact VfpFrame.lane (LaneCell.of_lanesW (fun l => stageLane32P_lane _ _ _ l _) x hx)
    | (with_reducible refine VfpFrame.lane (LaneCell.of_regWords (fun l hl => ?_) x hx)
       simp only [vgprWriteMaskP_run, BitVec.getLsbD_and, Bool.and_eq_true] at hl ⊢
       exact hl)))

theorem division_frame (c : WaveConfig) (e : Entry) (width : Nat) (op : DivOp)
    (flags mods : BitVec 64) (dst a b cc : Opnd) (rdna3 : Bool) (sdst : Option Opnd)
    (preserveInactive : Bool) (g : Loc → BitVec 64) :
    FrameOK g (VfpFrame c g sdst)
      (division c e width op flags mods dst a b cc rdna3 sdst preserveInactive) := by
  unfold division
  apply FrameOKW.withEvents
  unfold divisionCore
  repeat' first
    | (with_reducible apply FrameOKW.bind_read'
       · split <;> simp only [Rd.run_map, vin64_locs, vin32_locs]
       intro _ _ _)
    | with_reducible apply FrameOKW.bind_bind
    | with_reducible apply FrameOKW.bind_liftRd
    | with_reducible apply FrameOKW.bind_pure
    | with_reducible apply FrameOKW.ite
    | with_reducible exact FrameOKW.gap
    | vfp_div_leaf
    | (with_reducible dsimp only)
    | split
    | (with_reducible apply FrameOKW.bind; intro _)

/-- The pilot's `execute_move32` (VOP3 `v_mov_b32`-shaped VFP forms): its `execute_unary32` writes
VGPR words of EXEC lanes in the VGPR write mask (`executeUnary32_frame`). -/
theorem executeMove32_frame (c : WaveConfig) (sdwa : Bool) (dst src : Opnd)
    (g : Loc → BitVec 64) (sd : Option Opnd) :
    FrameOK g (VfpFrame c g sd) (Glue.executeMove32 c sdwa dst src) := by
  unfold Glue.executeMove32
  split
  · exact FrameOKW.gap
  · intro r hr x hx
    obtain ⟨r', l, rfl, h1, h2⟩ := executeUnary32_frame c _ _ _ _ dst src g r hr x hx
    refine VfpFrame.lane ⟨r', l, rfl, ?_, h2⟩
    simp only [vgprWriteMaskP_run, BitVec.getLsbD_and, h1, Bool.true_and]
    simpa only [BitVec.getLsbD_and] using h2

/-! ## Generated forms -/

/-- The glue helper a generated form ends in. -/
macro "vfp_helper" : tactic => `(tactic| first
  | with_reducible apply executeMove32_frame
  | with_reducible apply floatConversion_frame
  | with_reducible apply unary32_frame
  | with_reducible apply binary32_frame
  | with_reducible apply ternary32_frame
  | with_reducible apply floatUnary32_frame
  | with_reducible apply cdnaIntegralUnary_frame
  | with_reducible apply floatUnary64_frame
  | with_reducible apply floatBinary64_frame
  | with_reducible apply float64Word_frame
  | with_reducible apply floatPack_frame
  | with_reducible apply floatBinary32_frame
  | with_reducible apply floatFma32_frame
  | with_reducible apply mixedFma_frame
  | with_reducible apply bytePack_frame
  | with_reducible apply dot2F32_frame
  | with_reducible apply floatUnary16_frame
  | with_reducible apply floatBinary16_frame
  | with_reducible apply floatTernary64_frame
  | with_reducible apply floatTernary32_frame
  | with_reducible apply floatTernary16_frame
  | with_reducible apply packedBinary16_frame
  | with_reducible apply packedFma16_frame
  | with_reducible apply packedFma32_frame
  | with_reducible apply packedBinary32_frame
  | with_reducible apply fmac64_frame
  | with_reducible apply pairMove_frame
  | with_reducible apply widen32ToPair_frame
  | with_reducible apply scaledConversion_frame
  | with_reducible apply wideScaledWiden_frame
  | with_reducible apply wideScaledNarrow_frame
  | with_reducible apply division_frame)

/-- A frame proof of a generated form: its guards, computations and modifier dispatch, then one
glue helper (`vfp_helper`). -/
macro "vfp_form" : tactic => `(tactic| (
  repeat' first
    | vfp_helper
    | with_reducible exact noOp_frame _ _
    | with_reducible exact rejectUnsupported_frame _ _
    | ((with_reducible apply FrameOKW.pure)
       intro x hx
       simp [writeSet_append, Write.locs, *] at hx
       done)
    | vfp_step))

/-! ## Scalar destinations write no VGPR -/

theorem resolveDstWriteP_not_vgpr (c : WaveConfig) (ev : Nat) (v : BitVec 32) (m0 : Nat)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((resolveDstWriteP c ev v m0).run g), ∀ r l, x ≠ .cell (.vgpr r l) := by
  intro x hx r l hxe
  subst hxe
  unfold resolveDstWriteP at hx
  repeat' (first | (split at hx) | (simp only [Rd.run_bind, Rd.run_pure'] at hx))
  all_goals simp [writeTtmpP, setFlatScratchW, setVccRawW, writeSgprW, setM0W, Write.word,
    Write.locs, WaveConfig.flatScratchCell, WaveConfig.vccCell, apply_ite] at hx
  all_goals (repeat' split at hx) <;> simp_all

theorem resolveDstWrite64P_not_vgpr (c : WaveConfig) (ev : Nat) (v : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((resolveDstWrite64P c ev v).run g), ∀ r l, x ≠ .cell (.vgpr r l) := by
  intro x hx r l hxe
  subst hxe
  unfold resolveDstWrite64P at hx
  repeat' (first | (split at hx) | (simp only [Rd.run_pure'] at hx))
  all_goals simp [writeTtmp64P, setFlatScratchW, setVccRawW, writeSgpr64W, writeExecW, Write.word,
    Write.locs, WaveConfig.flatScratchCell, WaveConfig.vccCell, apply_ite] at hx
  all_goals (repeat' split at hx) <;> simp_all

/-- The DIV_SCALE condition store (`write_explicit_lane_mask`) writes no VGPR, whatever the
operand. -/
theorem writeWaveMaskScalarP_not_vgpr (c : WaveConfig) (s : Opnd) (v : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((writeWaveMaskScalarP c s v).run g), ∀ r l, x ≠ .cell (.vgpr r l) := by
  intro x hx
  unfold writeWaveMaskScalarP at hx
  split at hx
  · unfold writeScalar32P at hx
    repeat' (first | (split at hx) | (simp only [Rd.run_bind, Rd.run_pure'] at hx))
    all_goals first
      | (simp at hx)
      | (unfold writeScalarExecP at hx
         split at hx
         · simp at hx
         · exact resolveDstWriteP_not_vgpr c _ _ _ g x hx)
  · unfold writeScalar64P at hx
    repeat' (first | (split at hx) | (simp only [Rd.run_bind, Rd.run_pure'] at hx))
    all_goals first
      | (simp at hx)
      | (unfold writeScalar64ExecP at hx
         split at hx
         · simp at hx
         · exact resolveDstWrite64P_not_vgpr c _ _ g x hx)

/-! ## Forms and the callback boundary -/

/-- `execute_instruction_locked` around a non-SALU body adds no located write. -/
theorem lockedX_valu_frame (c : WaveConfig) (isValu isSalu : Bool) (hs : isSalu = false)
    (dsts : List Opnd) (body : Body) (g : Loc → BitVec 64) (P : Loc → Prop) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run g = .ok r' → ∀ x ∈ writeSet r'.writes, P x)
    (h : (ExceptT.run (Step.lockedX c isValu isSalu dsts body)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, P x := by
  subst hs
  have hp : (preserveSccP false dsts).run g = false := by
    unfold preserveSccP; split <;> rfl
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX, hp] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [Write.locs] at hx
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      simp only [writeSet_cons, writeSet_append, List.mem_append, Write.locs,
        List.nil_append] at hx
      rcases hx with hx | hx
      · exact hb r' hr' x hx
      · simp at hx
    · cases h

/-- The frames of a list of forms by class id: each is non-SALU and its class callback writes
within `VfpFrame` with the class's declared scalar destination `sdOf`. -/
def FormsFrame (sdOf : Nat → List Opnd → Option Opnd) (l : List (Nat × Cdna4.Form)) : Prop :=
  ∀ p ∈ l, p.2.isSalu = false ∧ ∀ (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64),
    FrameOK g (VfpFrame c g (sdOf p.1 (dstOperandsMeta i))) (p.2.callback c i)

theorem FormsFrame.nil {sdOf : Nat → List Opnd → Option Opnd} : FormsFrame sdOf [] := by
  intro p hp; cases hp

theorem FormsFrame.cons {sdOf : Nat → List Opnd → Option Opnd} {l : List (Nat × Cdna4.Form)}
    {cls : Nat} {f : Cdna4.Form} (hs : f.isSalu = false)
    (h : ∀ (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64),
      FrameOK g (VfpFrame c g (sdOf cls (dstOperandsMeta i))) (f.callback c i))
    (hl : FormsFrame sdOf l) : FormsFrame sdOf ((cls, f) :: l) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨hs, h⟩
  · exact hl p hp

theorem FormsFrame.lookup {sdOf : Nat → List Opnd → Option Opnd} :
    ∀ {l : List (Nat × Cdna4.Form)}, FormsFrame sdOf l → ∀ {cls : Nat} {f : Cdna4.Form},
      l.lookup cls = some f → f.isSalu = false ∧
        ∀ (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64),
          FrameOK g (VfpFrame c g (sdOf cls (dstOperandsMeta i))) (f.callback c i)
  | [], _, _, _, h => by simp [List.lookup] at h
  | (k, b) :: l, hl, cls, f, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hk
      subst hk
      exact hl _ (List.mem_cons_self ..)
    · exact FormsFrame.lookup (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h

/-- The frames of a bucketed table (bucket key, forms by class id): every bucket's forms. -/
def BucketsFrame (sdOf : Nat → List Opnd → Option Opnd)
    (bs : List (Nat × List (Nat × Cdna4.Form))) : Prop :=
  ∀ p ∈ bs, FormsFrame sdOf p.2

theorem BucketsFrame.nil {sdOf : Nat → List Opnd → Option Opnd} : BucketsFrame sdOf [] := by
  intro p hp; cases hp

theorem BucketsFrame.cons {sdOf : Nat → List Opnd → Option Opnd}
    {bs : List (Nat × List (Nat × Cdna4.Form))} {b : Nat} {l : List (Nat × Cdna4.Form)}
    (h : FormsFrame sdOf l) (hs : BucketsFrame sdOf bs) : BucketsFrame sdOf ((b, l) :: bs) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hs p hp

/-- The forms of the bucket a key looks up (none: no forms). -/
theorem BucketsFrame.lookup {sdOf : Nat → List Opnd → Option Opnd} :
    ∀ {bs : List (Nat × List (Nat × Cdna4.Form))}, BucketsFrame sdOf bs → ∀ b : Nat,
      FormsFrame sdOf ((bs.lookup b).getD [])
  | [], _, _ => FormsFrame.nil
  | (k, l) :: bs, hs, b => by
    simp only [List.lookup]
    split
    · exact hs _ (List.mem_cons_self ..)
    · exact BucketsFrame.lookup (fun p hp => hs p (List.mem_cons_of_mem _ hp)) b

/-- The forms of all buckets. -/
theorem BucketsFrame.flatMap {sdOf : Nat → List Opnd → Option Opnd}
    {bs : List (Nat × List (Nat × Cdna4.Form))} (hs : BucketsFrame sdOf bs) :
    FormsFrame sdOf (bs.flatMap (·.2)) := by
  intro p hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
  exact hs q hq p hp

section Boundary

variable {sdOf : Nat → List Opnd → Option Opnd} {l : List (Nat × Cdna4.Form)}
  {table : Nat → Option Cdna4.Form} {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
  {al : List Allow} {f : Cdna4.Form}

/-- The writes of a covered form's locked body at the callback boundary, through the frame. -/
theorem FormsFrame.writes (hl : FormsFrame sdOf l) (ht : table i.cls = some f)
    (hlk : l.lookup i.cls = some f) (h : Step.executeInstruction c i s table = .done t e al) :
    ∃ r : Result, t = Step.afterBody (applyWrites s r.writes) r ∧
      ∀ x ∈ writeSet r.writes, VfpFrame c (readLoc s) (sdOf i.cls (dstOperandsMeta i)) x := by
  obtain ⟨hs, hfr⟩ := hl.lookup hlk
  unfold Step.executeInstruction at h
  rw [ht] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i t' r hrun
    simp only [Outcome.done.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
    exact ⟨r, rfl, lockedX_valu_frame c _ _ hs _ _ _ _ r (hfr c i (readLoc s)) hr⟩

/-- At the callback boundary, a lane outside `EXEC & vgpr_write_mask` keeps its value in every
VGPR. -/
theorem FormsFrame.inactive (hl : FormsFrame sdOf l) (ht : table i.cls = some f)
    (hlk : l.lookup i.cls = some f) (h : Step.executeInstruction c i s table = .done t e al)
    {lane : Nat}
    (hlane : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD lane =
      false)
    (reg : Nat) : t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) := by
  obtain ⟨r, rfl, hw⟩ := hl.writes ht hlk h
  rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
  apply readCell_applyWrites
  intro hm
  rcases hw _ hm with ⟨r', l', hx, h1, -⟩ | hx | ⟨sd, v, -, hx⟩
  · simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    rw [hlane] at h1
    cases h1
  · cases hx
  · exact writeWaveMaskScalarP_not_vgpr c sd v _ _ hx reg lane rfl

/-- At the callback boundary, a form without a declared scalar destination changes no cell
besides VGPR words and TRAPSTS: in particular not SCC (STATUS), VCC or EXEC. -/
theorem FormsFrame.cell (hl : FormsFrame sdOf l) (ht : table i.cls = some f)
    (hlk : l.lookup i.cls = some f) (hsd : sdOf i.cls (dstOperandsMeta i) = none)
    (h : Step.executeInstruction c i s table = .done t e al) {x : Cell}
    (hv : ∀ r l, x ≠ .vgpr r l) (htr : x ≠ .trapsts) : t.readCell x = s.readCell x := by
  obtain ⟨r, rfl, hw⟩ := hl.writes ht hlk h
  rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
  apply readCell_applyWrites
  intro hm
  have := hw _ hm
  rw [hsd] at this
  rcases this with ⟨r', l', hx, -, -⟩ | hx | ⟨sd, v, hsd', -⟩
  · simp only [Loc.cell.injEq] at hx
    exact hv r' l' hx
  · simp only [Loc.cell.injEq] at hx
    exact htr hx
  · cases hsd'

theorem vccCell_not_vgpr (hi : Bool) (r l : Nat) : c.vccCell hi ≠ .vgpr r l := by
  unfold WaveConfig.vccCell
  split
  · simp
  · split <;> simp

theorem vccCell_ne_trapsts (hi : Bool) : c.vccCell hi ≠ .trapsts := by
  unfold WaveConfig.vccCell
  split
  · simp
  · split <;> simp

/-- SCC (STATUS), VCC (both words, in their storage) and EXEC are unchanged at the callback
boundary by a form without a declared scalar destination. -/
theorem FormsFrame.scalar_unchanged (hl : FormsFrame sdOf l) (ht : table i.cls = some f)
    (hlk : l.lookup i.cls = some f) (hsd : sdOf i.cls (dstOperandsMeta i) = none)
    (h : Step.executeInstruction c i s table = .done t e al) :
    t.readCell .status = s.readCell .status ∧
      t.readCell (c.vccCell false) = s.readCell (c.vccCell false) ∧
      t.readCell (c.vccCell true) = s.readCell (c.vccCell true) ∧
      t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply hl.cell ht hlk hsd h <;>
    first | exact vccCell_not_vgpr _ | exact vccCell_ne_trapsts _ | simp

/-- The callback boundary through the slice, for any execution table: the post-state is the
slice execution of the locked body (`exec_eq_slice`), with the reported ALU causes raised and the
events applied (`Step.afterBody`). -/
theorem executeInstruction_eq_slice_with
    (h : Step.executeInstruction c i s table = .done t e al) :
    ∃ (f : Cdna4.Form) (r : Result), table i.cls = some f ∧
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

end Boundary

/-! ## Functional specs -/

/-- Replication without narrowing copies each lane's low half into both halves. -/
theorem packedFloatInput_replicate (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (bf16 : Bool)
    (bm : BitVec 4) (g : Loc → BitVec 64) (l : Nat) :
    ((packedFloatInput c o mask false true bf16 bm).run g).1 l =
      let w := ((vin32 c o mask bm).run g).1 l
      w.setWidth 16 ++ w.setWidth 16 := by
  simp [packedFloatInput]

/-- The low half of a packed source: the half `low` selects, its sign flipped by bit 0 of `signs`;
the high selector does not matter. -/
theorem selectPackedHalves_lo (v : BitVec 32) (low high : Bool) (signs : BitVec 32) :
    (selectPackedHalves v low high signs).extractLsb' 0 16 =
      v.extractLsb' (if low then 16 else 0) 16 ^^^
        (if signs.getLsbD 0 then 0x8000#16 else 0#16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [selectPackedHalves, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h15 : i < 15
  · have c1 : ∀ i < 16, (65535 : BitVec 32).getLsbD i = true := by decide
    have c2 : ∀ i < 15, (32768#16).getLsbD i = false := by decide
    have c3 : (if signs.getLsbD 0 = true then 32768#16 else 0#16).getLsbD i = false := by
      split
      · exact c2 i h15
      · simp
    rw [c1 i hi, c3]
    simp [h15, show i < 32 by omega]
  · obtain rfl : i = 15 := by omega
    cases hs : signs.getLsbD 0 <;> simp <;> decide

/-- The high half of a packed source: the half `high` selects, its sign flipped by bit 16 of
`signs`; the low selector does not matter. -/
theorem selectPackedHalves_hi (v : BitVec 32) (low high : Bool) (signs : BitVec 32) :
    (selectPackedHalves v low high signs).extractLsb' 16 16 =
      v.extractLsb' (if high then 16 else 0) 16 ^^^
        (if signs.getLsbD 16 then 0x8000#16 else 0#16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [selectPackedHalves, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  by_cases h15 : i < 15
  · have c2 : ∀ i < 15, (32768#16).getLsbD i = false := by decide
    have c4 : ∀ i < 15, (65537 : BitVec 32).getLsbD (16 + i - 15) = false := by decide
    have c5 : ∀ i < 16, (65535 : BitVec 32).getLsbD (16 + i) = false := by decide
    have c3 : (if signs.getLsbD 16 = true then 32768#16 else 0#16).getLsbD i = false := by
      split
      · exact c2 i h15
      · simp
    rw [c5 i hi, c3, c4 i h15]
    simp [show 16 + i < 32 by omega]
  · obtain rfl : i = 15 := by omega
    cases hs : signs.getLsbD 16 <;> simp <;> decide

end RjIsa.Exec.VfpVerify
