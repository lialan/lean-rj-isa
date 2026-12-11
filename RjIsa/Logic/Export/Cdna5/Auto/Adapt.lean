-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Adapt
import RjIsa.Logic.Cdna5.Auto.Family
import RjIsa.Logic.Cdna5.Auto.Ternary
import RjIsa.Logic.Cdna5.Auto.SaluLanes
import RjIsa.Logic.Cdna5.Auto.Cmp
import RjIsa.Logic.Cdna5.Auto.Carry
import RjIsa.Logic.Cdna5.Auto.Vfp
import RjIsa.Logic.Cdna5.Auto.PermK
import RjIsa.Logic.Cdna5.Auto.ReadFirstLane
import RjIsa.Logic.Cdna5.Auto.Vopd
import RjIsa.Logic.Cdna5.Auto.PermFb
import RjIsa.Logic.Cdna5.Auto.PermFbK

/-!
# Exported gfx1250 goals from generated straight-line programs

The counterpart of `RjIsa.Logic.Export.Cdna5.goal_of_v5`/`keep_of_v5` for the programs of
`RjIsa.Logic.Cdna5.Auto` (`ProgOk`): their issues write plain cells (`PlainW`: any in-bounds
cell except the PC, MODE and EXEC, STATUS only in SCC), not only VGPR lanes. `FpOk W P` states
that each issue writes inside the footprint `W`; `progA_of` turns a covering program and its
footprint into the `ProgA` record the frame argument (`ProgA.modifies`) runs on. `goal_of_auto`
and `keep_of_auto` take the same side conditions as `goal_of_v5` and `keep_of_v5`.
-/

namespace RjIsa.Logic.Export.Cdna5.Auto

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export (Contract Footprint free free_left free_right)
open RjIsa.Logic.Export.Cdna5 (ready_of_pre ne_of_footprint frameOk keepOk agree agree_of_frame
  obs_iff region_frame)

/-- Every issue of `P` writes inside `W` on every state. -/
def FpOk (W : Footprint) (P : Auto.Prog) : Prop :=
  ∀ p ∈ P, ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (p.2 s)

theorem fpOk_nil (W : Footprint) : FpOk W [] := fun _ h => by cases h

theorem fpOk_cons {W : Footprint} {n : Nat} {f : WaveState cfg → List Write} {P : Auto.Prog}
    (h : ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (f s)) (hP : FpOk W P) :
    FpOk W ((n, f) :: P) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hP p hp

theorem nw_wUnary {W : Footprint} {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (F : BitVec 32 → BitVec 32) (a : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wUnary r F a s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wBinary {W : Footprint} {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (F : BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wBinary r F a b s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wTernary {W : Footprint} {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (a b c : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wTernary r F a b c s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wBinaryL {W : Footprint} {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (F : Nat → BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wBinaryL r F a b s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wVfpB {W : Footprint} {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (m : RjArith.Mirror) (mods : BitVec 64) (a b : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wVfpB r m mods a b s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wPerm {W : Footprint} (cross : Bool) {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (a k1 k2 : Nat) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wPerm cross r a k1 k2 s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wPermFb {W : Footprint} (cross fi : Bool) {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (a k1 k2 : Nat) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wPermFb cross fi r a k1 k2 s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wNone {W : Footprint} :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wNone s) :=
  fun _ => nw_nil

theorem nw_wCnd {W : Footprint} {r : Nat} (hW : ∀ l, W (.vgpr r l) = true) (a b : SrcK) (x : Cell) :
    ∀ (s : WaveState cfg) y, W y = false → Loc.cell y ∉ writeSet (wCnd r a b x s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wSalu {W : Footprint} {d : Option Nat} {c : Bool}
    (hd : (d.all fun k => W (.sgpr k)) = true) (hc : (!c || W .status) = true)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a b : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wSalu d c K a b s) := by
  intro s x hx hm
  unfold wSalu sWrites at hm
  simp only [writeSet, List.flatMap_append, List.mem_append] at hm
  rcases hm with hm | hm
  · cases d with
    | none => simp at hm
    | some k =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.word, Write.locs,
        List.mem_singleton, Loc.cell.injEq] at hm
      subst hm
      simp only [Option.all_some] at hd
      rw [hd] at hx
      cases hx
  · cases c with
    | false => simp at hm
    | true =>
      simp only [↓reduceIte, writeSccW, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Write.locs, List.mem_singleton, Loc.cell.injEq] at hm
      subst hm
      simp only [Bool.not_true, Bool.false_or] at hc
      rw [hc] at hx
      cases hx

theorem nw_wCmp {W : Footprint} {x : Cell} {hi : Bool} (hW : W x = true)
    (hh : (!hi || W .vccHi) = true) (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK) :
    ∀ (s : WaveState cfg) y, W y = false → Loc.cell y ∉ writeSet (wCmp x hi P a b s) := by
  intro s y hy hm
  unfold wCmp wMask at hm
  simp only [writeSet, List.flatMap_cons, Write.word, Write.locs, List.mem_append,
    List.mem_singleton, Loc.cell.injEq] at hm
  rcases hm with hm | hm
  · subst hm
    rw [hW] at hy
    cases hy
  · cases hi with
    | false => simp at hm
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.locs,
        List.mem_singleton, Loc.cell.injEq] at hm
      subst hm
      simp only [Bool.not_true, Bool.false_or] at hh
      rw [hh] at hy
      cases hy

theorem nw_wMask {W : Footprint} {x : Cell} {hi : Bool} (hW : W x = true)
    (hh : (!hi || W .vccHi) = true) (v : BitVec 32) :
    ∀ y, W y = false → Loc.cell y ∉ writeSet (wMask x hi v) := by
  intro y hy hm
  unfold wMask at hm
  simp only [writeSet, List.flatMap_cons, Write.word, Write.locs, List.mem_append,
    List.mem_singleton, Loc.cell.injEq] at hm
  rcases hm with hm | hm
  · subst hm
    rw [hW] at hy
    cases hy
  · cases hi with
    | false => simp at hm
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.locs,
        List.mem_singleton, Loc.cell.injEq] at hm
      subst hm
      simp only [Bool.not_true, Bool.false_or] at hh
      rw [hh] at hy
      cases hy

theorem nw_wCarry {W : Footprint} {r : Nat} {x : Cell} {hi : Bool}
    (hV : ∀ l, W (.vgpr r l) = true) (hW : W x = true) (hh : (!hi || W .vccHi) = true)
    (op : RjArith.Int.CarryOp) (a b : SrcK) (wc : Bool) (xc : Cell) :
    ∀ (s : WaveState cfg) y, W y = false →
      Loc.cell y ∉ writeSet (wCarry r x hi op a b wc xc s) := by
  intro s y hy hm
  unfold wCarry at hm
  rw [writeSet_append, List.mem_append] at hm
  rcases hm with hm | hm
  · exact nw_vWrites r _ _ _ hV y hy hm
  · exact nw_wMask hW hh _ y hy hm

theorem nw_wPermK {W : Footprint} (cross : Bool) {r : Nat} (hW : ∀ l, W (.vgpr r l) = true)
    (a : Nat) (k₁ k₂ : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wPermK cross r a k₁ k₂ s) :=
  fun _ => nw_vWrites r _ _ _ hW

/-- One SGPR word inside the footprint. -/
theorem nw_sgprWord {W : Footprint} {k : Nat} (hW : W (.sgpr k) = true) (v : BitVec 32) :
    ∀ x, W x = false → Loc.cell x ∉ writeSet [.word (.sgpr k) v] := by
  intro x hx hm
  simp only [writeSet, List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.word,
    Write.locs, List.mem_singleton, Loc.cell.injEq] at hm
  subst hm
  rw [hW] at hx
  cases hx

theorem nw_wMovk {W : Footprint} {k : Nat} (hW : W (.sgpr k) = true) (v : BitVec 32) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wMovk k v s) :=
  fun _ => nw_sgprWord hW v

theorem nw_wRfl {W : Footprint} {k : Nat} (hW : W (.sgpr k) = true) (a : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (wRfl k a s) :=
  fun _ => nw_sgprWord hW _

theorem nw_wPermFbK {W : Footprint} (cross fi : Bool) {r : Nat}
    (hW : ∀ l, W (.vgpr r l) = true) (a : Nat) (k₁ k₂ : SrcK) :
    ∀ (s : WaveState cfg) x, W x = false →
      Loc.cell x ∉ writeSet (wPermFbK cross fi r a k₁ k₂ s) :=
  fun _ => nw_vWrites r _ _ _ hW

theorem nw_wVopd {W : Footprint} {rx ry : Nat} (hX : ∀ l, W (.vgpr rx l) = true)
    (hY : ∀ l, W (.vgpr ry l) = true) (Fx : BitVec 32 → BitVec 32 → BitVec 32) (ax bx : SrcK)
    (Fy : BitVec 32 → BitVec 32 → BitVec 32) (ay by' : SrcK) :
    ∀ (s : WaveState cfg) y, W y = false →
      Loc.cell y ∉ writeSet (wVopd rx Fx ax bx ry Fy ay by' s) := by
  intro s y hy hm
  unfold wVopd at hm
  rw [writeSet_append, List.mem_append] at hm
  rcases hm with hm | hm
  · exact nw_vWrites rx _ _ _ hX y hy hm
  · exact nw_vWrites ry _ _ _ hY y hy hm

/-- The issue at word `k` writes plain cells inside `W`. -/
def StepAtA (b : BitVec 64) (code : Array (BitVec 32)) (W : Footprint) (k n : Nat) : Prop :=
  ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    ∃ ws, PlainW ws ∧ (∀ x, W x = false → Loc.cell x ∉ writeSet ws) ∧
      (aluMachine cfg).step b code s = .next (issuePost s ws n)

/-- The instruction starts and sizes of a program from word `k`. -/
def starts : Nat → Auto.Prog → List (Nat × Nat)
  | _, [] => []
  | k, (n, _) :: P => (k, n) :: starts (k + n) P

/-- A straight-line program as `RjIsa.Logic.Export.Cdna5.Prog` has it, with plain writes. -/
structure ProgA (b : BitVec 64) (code : Array (BitVec 32)) (W : Footprint)
    (Q : List (Nat × Nat)) : Prop where
  steps : ∀ p ∈ Q, StepAtA b code W p.1 p.2
  next : ∀ p ∈ Q, p.1 + p.2 = code.size ∨ ∃ q ∈ Q, q.1 = p.1 + p.2
  start : code.size = 0 ∨ ∃ p ∈ Q, p.1 = 0
  size : code.size < 2 ^ 32
  pc : W .pcLo = true ∧ W .pcHi = true

theorem starts_steps {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint} :
    ∀ (P : Auto.Prog) (k : Nat), ProgOk b code k P → FpOk W P →
      ∀ p ∈ starts k P, StepAtA b code W p.1 p.2
  | [], _, _, _, p, hp => by cases hp
  | (n, f) :: P, k, ⟨⟨_, hI⟩, hP⟩, hw, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · intro s hr hpc
      obtain ⟨hpl, hst⟩ := hI s hr hpc
      exact ⟨f s, hpl, hw _ (List.mem_cons_self ..) s, hst⟩
    · exact starts_steps P (k + n) hP (fun q hq => hw q (List.mem_cons_of_mem _ hq)) p hp

theorem starts_next {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (P : Auto.Prog) (k : Nat), ProgOk b code k P →
      ∀ p ∈ starts k P, p.1 + p.2 = code.size ∨ ∃ q ∈ starts k P, q.1 = p.1 + p.2
  | [], _, _, p, hp => by cases hp
  | (n, f) :: P, k, ⟨_, hP⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · cases P with
      | nil => exact .inl (show k + n = code.size from hP)
      | cons q P => exact .inr ⟨(k + n, q.1), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
    · rcases starts_next P (k + n) hP p hp with h | ⟨q, hq, he⟩
      · exact .inl h
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem progA_of {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint} {P : Auto.Prog}
    (hp : ProgOk b code 0 P) (hw : FpOk W P) (hs : code.size < 2 ^ 32)
    (hpc : W .pcLo = true ∧ W .pcHi = true) : ProgA b code W (starts 0 P) where
  steps := starts_steps P 0 hp hw
  next := starts_next P 0 hp
  start := by
    cases P with
    | nil => exact .inl (show 0 = code.size from hp).symm
    | cons q P => exact .inr ⟨(0, q.1), List.mem_cons_self .., rfl⟩
  size := hs
  pc := hpc

/-- The run invariant: `Ready`, the PC at a start or at the end. -/
def ProgA.J (b : BitVec 64) (code : Array (BitVec 32)) (Q : List (Nat × Nat))
    (s : WaveState cfg) : Prop :=
  Ready s ∧ (s.pc = b + BitVec.ofNat 64 (4 * code.size) ∨
    ∃ p ∈ Q, s.pc = b + BitVec.ofNat 64 (4 * p.1))

theorem ProgA.modifies {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint}
    {Q : List (Nat × Nat)} (hp : ProgA b code W Q) :
    Modifies ((region b code).sys (aluMachine cfg)) ((region b code).exitTest (aluMachine cfg))
      (ProgA.J b code Q) (fun s x => s.readCell x) (fun x => W x = true) := by
  intro s t ⟨hr, hpc⟩ hex hst
  rcases hpc with hpc | ⟨p, hmem, hpc⟩
  · rw [exitTest_at b code code.size hpc (Nat.le_refl _) hp.size] at hex
    simp at hex
  · obtain ⟨ws, hv, hw, he⟩ := hp.steps p hmem s hr hpc
    have he' : (region b code).sys (aluMachine cfg) s = .next (issuePost s ws p.2) := he
    rw [he'] at hst
    obtain rfl := RjIsa.Logic.Step.next.inj hst
    refine ⟨⟨ready_post' p.2 hr hv, ?_⟩, fun x hx => ?_⟩
    · have ht := post_pc b ws p.2 hpc
      rcases hp.next p hmem with h | ⟨q, hq, hqe⟩
      · exact .inl (by rw [ht, h])
      · exact .inr ⟨q, hq, by rw [ht, hqe]⟩
    · have hx' : W x = false := by simpa using hx
      exact (readCell_issuePost_of s ws p.2 (hw x hx') (ne_of_footprint hx' hp.pc.1)
        (ne_of_footprint hx' hp.pc.2)).symm

theorem ProgA.init {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint}
    {Q : List (Nat × Nat)} (hp : ProgA b code W Q) {s : WaveState cfg} (hr : Ready s) :
    ProgA.J b code Q ((region b code).init (aluMachine cfg) s) := by
  refine ⟨ready_init hr, ?_⟩
  rcases hp.start with h | ⟨p, hmem, h0⟩
  · exact .inl (by rw [init_pc, h])
  · exact .inr ⟨p, hmem, by rw [init_pc, h0]⟩

/-- **Exported gfx1250 goal from a generated V5 theorem**: `goal_of_v5` for programs with plain
writes. -/
theorem goal_of_auto {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    {cs : List Cell} {rs : List Nat} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hc : k.constraints = []) (hm : k.inputMasks = [])
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (hok : k.liveOut.all (frameOk W₁ W₂ rs) = true) :
    Equiv machine (Pre k) (Obs k) (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) :=
  Logic.Cdna5.Equiv.of_alu (equiv_of_lanes (issue := aluStep cfg Exec.Table.forms5) h
    (pre_sat k hc hm) (fun _ hs => ready_of_pre hb hs) hcs hp₁.modifies hp₂.modifies
    (fun _ hs => hp₁.init (ready_of_pre hb hs)) (fun _ hs => hp₂.init (ready_of_pre hb hs))
    hp₁.pc hp₂.pc hok)

/-! ## Live-out cells the programs write -/

/-- `frameOk`, with the cells `xs` admitted as well (the V5 theorem compares them; a `.scc` key
through STATUS). -/
def frameOkC (W₁ W₂ : Footprint) (rs : List Nat) (xs : List Cell) : Item → Bool
  | .key (.cell x) m => xs.contains x || frameOk W₁ W₂ rs (.key (.cell x) m)
  | .key .scc m => xs.contains .status || frameOk W₁ W₂ rs (.key .scc m)
  | i => frameOk W₁ W₂ rs i

theorem agree_of_frameC {W₁ W₂ : Footprint} {rs : List Nat} {xs : List Cell}
    {s t₁ t₂ : WaveState cfg} {i : Item} (h₁ : ∀ x, W₁ x = false → t₁.readCell x = s.readCell x)
    (h₂ : ∀ x, W₂ x = false → t₂.readCell x = s.readCell x)
    (hr : ∀ r ∈ rs, ∀ l < waveLanes, t₁.readCell (.vgpr r l) = t₂.readCell (.vgpr r l))
    (hx : ∀ x ∈ xs, t₁.readCell x = t₂.readCell x) (hi : frameOkC W₁ W₂ rs xs i = true) :
    agree t₁ t₂ i := by
  cases i with
  | key k m =>
    cases k with
    | cell x =>
      simp only [frameOkC, Bool.or_eq_true, List.contains_iff_mem] at hi
      rcases hi with hi | hi
      · show t₁.readCell x &&& m = t₂.readCell x &&& m
        rw [hx x hi]
      · exact agree_of_frame h₁ h₂ hr hi
    | scc =>
      simp only [frameOkC, Bool.or_eq_true, List.contains_iff_mem] at hi
      rcases hi with hi | hi
      · show (if t₁.readScc then (1 : BitVec 32) else 0) &&& m =
          (if t₂.readScc then (1 : BitVec 32) else 0) &&& m
        have hs : t₁.readScc = t₂.readScc := congrArg (·.getLsbD 0) (hx _ hi)
        rw [hs]
      · exact agree_of_frame h₁ h₂ hr hi
  | lanes r m a => exact agree_of_frame h₁ h₂ hr hi

/-- `equiv_of_lanes` with the live-out cells `xs` compared by the V5 theorem. -/
theorem equiv_of_cells {issue : Array (BitVec 32) → WaveState cfg → Logic.Step (WaveState cfg)}
    {k : Contract} {pre : WaveState cfg → Prop} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {W₁ W₂ : Footprint} {rs : List Nat} {xs : List Cell}
    {J₁ J₂ : WaveState cfg → Prop}
    (h : Equiv (Wave.machine cfg issue) pre
      (fun t (ω : Cell → BitVec 32) => ∀ x ∈ cs, t.readCell x = ω x)
      (Wave.Region.ofRange b₁ c₁ pre) (Wave.Region.ofRange b₂ c₂ pre))
    (hsat : ∃ s, Pre k s) (hpre : ∀ s, Pre k s → pre s)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs) (hxs : ∀ x ∈ xs, x ∈ cs)
    (hm₁ : Modifies ((Wave.Region.ofRange b₁ c₁ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₁ c₁ pre).exitTest (Wave.machine cfg issue)) J₁
      (fun s x => s.readCell x) (fun x => W₁ x = true))
    (hm₂ : Modifies ((Wave.Region.ofRange b₂ c₂ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₂ c₂ pre).exitTest (Wave.machine cfg issue)) J₂
      (fun s x => s.readCell x) (fun x => W₂ x = true))
    (hJ₁ : ∀ s, Pre k s → J₁ ((Wave.Region.ofRange b₁ c₁ pre).init (Wave.machine cfg issue) s))
    (hJ₂ : ∀ s, Pre k s → J₂ ((Wave.Region.ofRange b₂ c₂ pre).init (Wave.machine cfg issue) s))
    (hpc₁ : W₁ .pcLo = true ∧ W₁ .pcHi = true) (hpc₂ : W₂ .pcLo = true ∧ W₂ .pcHi = true)
    (hok : k.liveOut.all (frameOkC W₁ W₂ rs xs) = true) :
    Equiv (Wave.machine cfg issue) (Pre k) (Obs k) (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) := by
  refine ⟨hsat, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s (hpre s hs)
  refine ⟨t₁, t₂, h₁, h₂, obs_iff fun i hi => ?_⟩
  have he : ∀ x ∈ cs, t₁.readCell x = t₂.readCell x := fun x hx =>
    ((ho fun y => t₁.readCell y).1 (fun _ _ => rfl) x hx).symm
  rw [List.all_eq_true] at hok
  exact agree_of_frameC (s := s) (region_frame hm₁ hpc₁ (hJ₁ s hs) h₁)
    (region_frame hm₂ hpc₂ (hJ₂ s hs) h₂) (fun r hr l hl => he _ (hcs r hr l hl))
    (fun x hx => he x (hxs x hx)) (hok i hi)

/-- **Exported gfx1250 goal with written live-out cells**: `goal_of_auto` where the V5 theorem
also compares the cells `xs` the programs may write (SGPRs, STATUS for SCC). -/
theorem goal_of_auto' {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    {cs : List Cell} {rs : List Nat} {xs : List Cell} {W₁ W₂ : Footprint}
    {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hc : k.constraints = []) (hm : k.inputMasks = [])
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs) (hxs : ∀ x ∈ xs, x ∈ cs)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (hok : k.liveOut.all (frameOkC W₁ W₂ rs xs) = true) :
    Equiv machine (Pre k) (Obs k) (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) :=
  Logic.Cdna5.Equiv.of_alu (equiv_of_cells (issue := aluStep cfg Exec.Table.forms5) h
    (pre_sat k hc hm) (fun _ hs => ready_of_pre hb hs) hcs hxs hp₁.modifies hp₂.modifies
    (fun _ hs => hp₁.init (ready_of_pre hb hs)) (fun _ hs => hp₂.init (ready_of_pre hb hs))
    hp₁.pc hp₂.pc hok)

/-- **The keep-inactive clause from a generated V5 theorem**: `keep_of_v5` for programs with
plain writes. -/
theorem keep_of_auto {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    {cs : List Cell} {rs ks : List Nat} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂) (hok : keepOk W₁ W₂ rs ks = true) :
    KeepsInactive machine (Pre k) ks (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) := by
  intro s hs t₁ t₂ h₁ h₂ r hr l hl _
  have hR := ready_of_pre hb hs
  obtain ⟨u₁, u₂, g₁, g₂, ho⟩ := h.2 s hR
  have g₁' : (Wave.Region.ofRange b₁ c₁ (Pre k)).Reach machine s (.exit u₁) := reach_of_alu g₁
  have g₂' : (Wave.Region.ofRange b₂ c₂ (Pre k)).Reach machine s (.exit u₂) := reach_of_alu g₂
  obtain rfl := Outcome.exit.inj (Reach.det h₁ g₁' (Outcome.done_exit t₁) (Outcome.done_exit u₁))
  obtain rfl := Outcome.exit.inj (Reach.det h₂ g₂' (Outcome.done_exit t₂) (Outcome.done_exit u₂))
  simp only [keepOk, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.mem_range] at hok
  rcases hok r hr with hm | hf
  · exact (ho fun y => t₁.readCell y).1 (fun _ _ => rfl) _ (hcs r hm l hl)
  · have hx := hf l hl
    rw [region_frame (issue := aluStep cfg Exec.Table.forms5) hp₂.modifies hp₂.pc
        (hp₂.init hR) g₂ _ (free_right hx),
      region_frame (issue := aluStep cfg Exec.Table.forms5) hp₁.modifies hp₁.pc
        (hp₁.init hR) g₁ _ (free_left hx)]

end RjIsa.Logic.Export.Cdna5.Auto
