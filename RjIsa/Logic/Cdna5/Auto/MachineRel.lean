-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLiftRel
import RjIsa.Logic.Examples.Cdna5.Machine
import RjIsa.Logic.Cdna5.Auto.Prog
import RjIsa.Logic.Cdna5.Auto.Family
import RjIsa.Logic.Cdna5.Auto.Ternary
import RjIsa.Logic.Cdna5.Auto.Salu
import RjIsa.Logic.Cdna5.Auto.Cnd
import RjIsa.Logic.Cdna5.Auto.Cmp
import RjIsa.Logic.Cdna5.Auto.Carry
import RjIsa.Logic.Cdna5.Auto.Vfp
import RjIsa.Logic.Cdna5.Auto.PermK
import RjIsa.Logic.Cdna5.Auto.ReadFirstLane
import RjIsa.Logic.Cdna5.Auto.Vopd
import RjIsa.Logic.Cdna5.Auto.PermFb
import RjIsa.Logic.Cdna5.Auto.PermFbK

/-!
# Automated gfx1250 region proofs: the machine lift with memory in flight at the entry

`RjIsa.Logic.Examples.Cdna5.Machine.lift` takes inputs that complete no wait counter. A region
entered with memory operations in flight (rj_isa_diff `pending_effects` `DISJOINT`, operations
without register destinations) sees them complete during the region: at the machine level a
completion is an input (`Inputs.releases`) that releases a counter
(`RjIsa.Logic.Cdna5.MachineLiftRel`). `mequiv_of_progs` lifts the V5 theorem of two generated
programs (`ProgOk`) for any inputs, through `Logic.Cdna5.Equiv.liftRel`. Its obligation is that
each program's steps do not depend on the wait counters (`WaitBlind`), which holds when every
instruction's closed-form writes do not read them (`WaitFree`, `ProgWF`): from a `Ready` state
with other counters the family lemma gives the same issue (`InstOk` holds on every `Ready`
state, whatever its counters), so the step is the step with those counters
(`issuePost_wait`).

* `WaitFree W`: `W` reads no wait counter; one lemma per family (`waitFree_wSalu`, ...), from the
  reads of the families (`readCell_wait`, `srcV_wait`, `execOf_wait`, `sccOf_wait`,
  `vfpFlags_wait`);
* `ProgWF P`: every instruction of `P` is `WaitFree`;
* `waitBlind_prog`: a covering `ProgOk` program with `ProgWF` is `WaitBlind` on `ProgJ` (`Ready`,
  the PC at an instruction start or at the end, `wordsOf`);
* `mequiv_of_progs`: the V5 equivalence of two such programs on the gfx1250 wave machine
  (`Examples.Cdna5.Machine.MEquiv`) for any inputs.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Write)

/-! ## Reads that do not see the wait counters -/

theorem readCell_wait (s : WaveState cfg) (x : WaitCounters) (y : Cell) :
    ({ s with wait := x } : WaveState cfg).readCell y = s.readCell y := by
  cases y <;> rfl

theorem srcV_wait (s : WaveState cfg) (x : WaitCounters) (a : SrcK) (l : Nat) :
    srcV { s with wait := x } a l = srcV s a l := by
  cases a <;> simp only [srcV, readCell_wait]

theorem execOf_wait (s : WaveState cfg) (x : WaitCounters) :
    execOf { s with wait := x } = execOf s := by
  simp only [execOf_eq, readCell_wait]

theorem sccOf_wait (s : WaveState cfg) (x : WaitCounters) :
    sccOf { s with wait := x } = sccOf s := by
  simp only [sccOf, readCell_wait]

theorem vfpFlags_wait (s : WaveState cfg) (x : WaitCounters) :
    vfpFlags { s with wait := x } = vfpFlags s := by
  simp only [vfpFlags, readCell_wait]

theorem ready_wait {s : WaveState cfg} (h : Ready s) (x : WaitCounters) :
    Ready { s with wait := x } :=
  ⟨h.1, h.2, fun l hl => h.3 l (by rwa [execOf_wait] at hl), h.4⟩

/-! ## Wait-free writes -/

/-- The writes do not read the wait counters. -/
def WaitFree (W : WaveState cfg → List Write) : Prop := ∀ s x, W { s with wait := x } = W s

theorem waitFree_wNone : WaitFree wNone := fun _ _ => rfl

theorem waitFree_wUnary (r : Nat) (F : BitVec 32 → BitVec 32) (a : SrcK) :
    WaitFree (wUnary r F a) := fun s x => by
  simp only [wUnary, execOf_wait, srcV_wait]

theorem waitFree_wBinary (r : Nat) (F : BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) :
    WaitFree (wBinary r F a b) := fun s x => by
  simp only [wBinary, execOf_wait, srcV_wait]

theorem waitFree_wBinaryL (r : Nat) (F : Nat → BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) :
    WaitFree (wBinaryL r F a b) := fun s x => by
  simp only [wBinaryL, execOf_wait, srcV_wait]

theorem waitFree_wTernary (r : Nat) (F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (a b c : SrcK) : WaitFree (wTernary r F a b c) := fun s x => by
  simp only [wTernary, execOf_wait, srcV_wait]

theorem waitFree_wPerm (cross : Bool) (r a k1 k2 : Nat) : WaitFree (wPerm cross r a k1 k2) :=
  fun s x => by
  simp only [wPerm, execOf_wait, readCell_wait]

theorem waitFree_wPermFb (cross fi : Bool) (r a k1 k2 : Nat) :
    WaitFree (wPermFb cross fi r a k1 k2) := fun s x => by
  simp only [wPermFb, execOf_wait]
  congr 1

theorem waitFree_wSalu (d : Option Nat) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a b : SrcK) :
    WaitFree (wSalu d c K a b) := fun s x => by
  simp only [wSalu, srcV_wait, sccOf_wait]

theorem waitFree_wCnd (r : Nat) (a b : SrcK) (y : Cell) : WaitFree (wCnd r a b y) := fun s x => by
  simp only [wCnd, execOf_wait, readCell_wait, srcV_wait]

theorem waitFree_wCmp (y : Cell) (hi : Bool) (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK) :
    WaitFree (wCmp y hi P a b) := fun s x => by
  simp only [wCmp, execOf_wait, srcV_wait]

theorem waitFree_wCarry (r : Nat) (y : Cell) (hi : Bool) (op : RjArith.Int.CarryOp) (a b : SrcK)
    (wc : Bool) (xc : Cell) : WaitFree (wCarry r y hi op a b wc xc) := fun s x => by
  simp only [wCarry, execOf_wait, srcV_wait, readCell_wait]

theorem waitFree_wVfpB (r : Nat) (m : RjArith.Mirror) (mods : BitVec 64) (a b : SrcK) :
    WaitFree (wVfpB r m mods a b) := fun s x => by
  simp only [wVfpB, execOf_wait, srcV_wait, vfpFlags_wait]

theorem waitFree_wPermK (cross : Bool) (r a : Nat) (k₁ k₂ : SrcK) :
    WaitFree (wPermK cross r a k₁ k₂) := fun s x => by
  simp only [wPermK, execOf_wait, readCell_wait, srcV_wait]

theorem waitFree_wMovk (k : Nat) (v : BitVec 32) : WaitFree (wMovk k v) := fun _ _ => rfl

theorem waitFree_wRfl (k : Nat) (a : SrcK) : WaitFree (wRfl k a) := fun s x => by
  simp only [wRfl, execOf_wait, srcV_wait]

theorem waitFree_wPermFbK (cross fi : Bool) (r a : Nat) (k₁ k₂ : SrcK) :
    WaitFree (wPermFbK cross fi r a k₁ k₂) := fun s x => by
  simp only [wPermFbK, execOf_wait]
  congr 1

theorem waitFree_wVopd (rx : Nat) (Fx : BitVec 32 → BitVec 32 → BitVec 32) (ax bx : SrcK)
    (ry : Nat) (Fy : BitVec 32 → BitVec 32 → BitVec 32) (ay by' : SrcK) :
    WaitFree (wVopd rx Fx ax bx ry Fy ay by') := fun s x => by
  simp only [wVopd, wBinary, execOf_wait, srcV_wait]

/-- Every instruction of the program has wait-free writes. -/
def ProgWF : Prog → Prop
  | [] => True
  | (_, W) :: P => WaitFree W ∧ ProgWF P

theorem progWF_nil : ProgWF [] := trivial

theorem progWF_cons {n : Nat} {W : WaveState cfg → List Write} {P : Prog} (h : WaitFree W)
    (hP : ProgWF P) : ProgWF ((n, W) :: P) :=
  ⟨h, hP⟩

/-! ## Programs whose steps do not read the wait counters -/

/-- The word indices of a program's instruction starts from word `k`, then its end. -/
def wordsOf : Nat → Prog → List Nat
  | k, [] => [k]
  | k, (n, _) :: P => k :: wordsOf (k + n) P

theorem mem_wordsOf_self (k : Nat) (P : Prog) : k ∈ wordsOf k P := by
  cases P with
  | nil => exact List.mem_singleton_self k
  | cons p P => exact List.mem_cons_self ..

/-- The issue-level fetch past the end of a code fails. -/
theorem fetch_past_end (b : BitVec 64) (code : Array (BitVec 32)) (hs : code.size < 2 ^ 32) :
    Wave.fetch b code (b + BitVec.ofNat 64 (4 * code.size)) = none := by
  have h1 : b + BitVec.ofNat 64 (4 * code.size) - b = BitVec.ofNat 64 (4 * code.size) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have h2 : (BitVec.ofNat 64 (4 * code.size)).toNat = 4 * code.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : ¬ (4 * code.size % 4 = 0 ∧ 4 * code.size / 4 < code.size) := by omega
  simp only [Wave.fetch, h1, h2, h3, ↓reduceIte]

/-- The steps of a covering program from a `Ready` state at an instruction start or the end: the
step is an instruction's issue to a `Ready` state at the next start or the end, and from the
state with other wait counters it is the same issue with those counters. -/
theorem progOk_steps {b : BitVec 64} {code : Array (BitVec 32)} (hs : code.size < 2 ^ 32) :
    ∀ (P : Prog) (k : Nat), ProgOk b code k P → ProgWF P → ∀ k₀ ∈ wordsOf k P,
      ∀ s t, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k₀) →
        (aluMachine cfg).step b code s = .next t →
        Ready t ∧ (∃ k₁ ∈ wordsOf k P, t.pc = b + BitVec.ofNat 64 (4 * k₁)) ∧
          ∀ x, (aluMachine cfg).step b code { s with wait := x } = .next { t with wait := x }
  | [], k, hP, _, k₀, hk₀, s, t, _, hpc, hst => by
    have hk : k = code.size := hP
    have hk₀' : k₀ = k := List.mem_singleton.1 hk₀
    subst hk₀' hk
    have hf : Wave.fetch b code s.pc = none := by rw [hpc]; exact fetch_past_end b code hs
    have hg : (aluMachine cfg).step b code s = .gap s := by
      change (match Wave.fetch b code s.pc with
        | some w => aluStep cfg Exec.Table.forms5 w s
        | none => .gap s) = _
      rw [hf]
    rw [hg] at hst
    cases hst
  | (n, W) :: P, k, ⟨⟨_, hI⟩, hP⟩, ⟨hw, hwP⟩, k₀, hk₀, s, t, hr, hpc, hst => by
    rcases List.mem_cons.1 hk₀ with rfl | hk₀
    · obtain ⟨hpl, he⟩ := hI s hr hpc
      rw [he] at hst
      obtain rfl := RjIsa.Logic.Step.next.inj hst
      refine ⟨ready_post' n hr hpl,
        ⟨k₀ + n, List.mem_cons_of_mem _ (mem_wordsOf_self _ _), post_pc b _ n hpc⟩, fun x => ?_⟩
      obtain ⟨-, he'⟩ := hI { s with wait := x } (ready_wait hr x) hpc
      rw [he', hw s x, issuePost_wait]
    · obtain ⟨h1, ⟨k₁, hk₁, h2⟩, h3⟩ := progOk_steps hs P (k + n) hP hwP k₀ hk₀ s t hr hpc hst
      exact ⟨h1, ⟨k₁, List.mem_cons_of_mem _ hk₁, h2⟩, h3⟩

/-- The run invariant of a program at `b`: `Ready`, the PC at an instruction start or the end. -/
def ProgJ (b : BitVec 64) (P : Prog) (s : WaveState cfg) : Prop :=
  Ready s ∧ ∃ k₀ ∈ wordsOf 0 P, s.pc = b + BitVec.ofNat 64 (4 * k₀)

/-- **A generated program's steps do not read the wait counters.** -/
theorem waitBlind_prog {b : BitVec 64} {code : Array (BitVec 32)} {P : Prog}
    (hs : code.size < 2 ^ 32) (hp : ProgOk b code 0 P) (hw : ProgWF P) :
    WaitBlind Exec.Table.forms5 b code (ProgJ b P) where
  wait s x h := ⟨ready_wait h.1 x, h.2⟩
  step s t h hst := by
    obtain ⟨k₀, hk, hpc⟩ := h.2
    obtain ⟨h1, h2, -⟩ := progOk_steps hs P 0 hp hw k₀ hk s t h.1 hpc hst
    exact ⟨h1, h2⟩
  comm s t x h hst := by
    obtain ⟨k₀, hk, hpc⟩ := h.2
    exact (progOk_steps hs P 0 hp hw k₀ hk s t h.1 hpc hst).2.2 x

/-- Entering a program's region from a `Ready` state meets its invariant. -/
theorem progJ_entry (b : BitVec 64) (P : Prog) {w : WaveState cfg} (h : Ready w) :
    ProgJ b P { w with pc := b } :=
  ⟨⟨h.1, h.2, h.3, h.4⟩, 0, mem_wordsOf_self 0 P, by simp⟩

/-- **V5 of two generated programs on the gfx1250 wave machine, for any inputs**: memory
operations in flight at the entry may complete at any step. -/
theorem mequiv_of_progs {inp : RjIsa.Machine.Inputs} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : Prog}
    (hp : Examples.Cdna5.Machine.Placed b₁ c₁.size b₂ c₂.size)
    (hs₁ : c₁.size < 2 ^ 32) (hs₂ : c₂.size < 2 ^ 32)
    (hp₁ : ProgOk b₁ c₁ 0 P₁) (hp₂ : ProgOk b₂ c₂ 0 P₂) (hw₁ : ProgWF P₁) (hw₂ : ProgWF P₂)
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂)) :
    Examples.Cdna5.Machine.MEquiv inp cs b₁ c₁ b₂ c₂ := by
  obtain ⟨s, hs, hsl⟩ := Examples.Cdna5.Machine.ready_idle_sat
  exact Logic.Cdna5.Equiv.liftRel (pre := Ready) (obs := obs cs) (waitBlind_prog hs₁ hp₁ hw₁)
    (waitBlind_prog hs₂ hp₂ hw₂) (fun _ h => progJ_entry _ _ h) (fun _ h => progJ_entry _ _ h)
    (fun _ _ h => ⟨h.1, h.2, h.3, h.4⟩) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (Logic.Cdna5.mpre_sat hs hsl hs.pend hp.fit₁ hp.fit₂ hp.apart) h

end RjIsa.Logic.Cdna5.Auto
