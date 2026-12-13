-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Prog

/-!
# The lane runs of a per-lane global store

A vector store whose EXEC lanes each write `S` bytes at their own address `a l`.

* `lstoreMem M E a S byte`: the bytes after every lane `l` of `E` (below 32, in ascending lane
  order) writes `byte l j` at `a l + j` for `j < S`. A later (higher) lane overwrites an earlier
  one: `lstoreMem_apply` gives the value of every byte as the write of the highest EXEC lane whose
  range holds it (`lastCover`), else the old byte.
* `laneOrderedRuns_runs`: for any lane addresses, the runs of `Lanes.laneOrderedRuns` are good
  (`RunG`: lane-ordered, the lanes of a run at consecutive slots of `S` bytes) and their lanes,
  in order, are the lanes of the mask (`runLanes`).
* `foldl_writeReq_runs`: the requests of good runs (`runReq`) write the same bytes as the lanes of
  the runs, one lane after the other (`laneWrite`).
* `coalescedRuns_asc`: when the EXEC lanes ascend (`LaneAsc`: each slot ends at or below the start
  of the next lane's slot, and two adjacent slots belong to adjacent lanes), the coalescer takes
  the lane-ordered path (`Lanes.laneOrderedRuns`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Mem RjIsa.Logic.Cdna5.MemLift
open RjIsa.Verify.MachineMem (mem_lanesOf lanesOf_pairwise stepR laneOrderedRuns_eq)

/-! ## The bytes of a per-lane store -/

/-- The write of lane `l`: `size` bytes at `a l`, byte `j` is `byte l j`. -/
def laneWrite (a : Nat → Nat) (size : Nat) (byte : Nat → Nat → BitVec 8) (g : Nat → BitVec 8)
    (l : Nat) : Nat → BitVec 8 :=
  fun x => if a l ≤ x ∧ x < a l + size then byte l (x - a l) else g x

/-- The bytes after every lane `l` of `E` below 32, in ascending lane order, writes `size` bytes
at `a l`, byte `j` being `byte l j`. -/
def lstoreMem (M : Nat → BitVec 8) (E : BitVec 64) (a : Nat → Nat) (size : Nat)
    (byte : Nat → Nat → BitVec 8) : Nat → BitVec 8 :=
  (Lanes.lanesOf E.toNat 32).foldl (laneWrite a size byte) M

/-- The EXEC lanes of `E` below 32 ascend at slots of `S` bytes: the slot of a lower lane ends at
or below the start of a higher lane's, and only adjacent lanes have adjacent slots. -/
def LaneAsc (E : BitVec 64) (a : Nat → Nat) (S : Nat) : Prop :=
  ∀ p l, p < l → l < 32 → E.getLsbD p = true → E.getLsbD l = true →
    a p + S ≤ a l ∧ (a l = a p + S → l = p + 1)

/-- The last lane of `ls` whose `size` bytes at `a l` hold `x`. -/
def lastCover (ls : List Nat) (a : Nat → Nat) (size x : Nat) : Option Nat :=
  ls.reverse.find? fun l => decide (a l ≤ x ∧ x < a l + size)

theorem lastCover_cons (m : Nat) (ls : List Nat) (a : Nat → Nat) (size x : Nat) :
    lastCover (m :: ls) a size x =
      (lastCover ls a size x).or (if a m ≤ x ∧ x < a m + size then some m else none) := by
  unfold lastCover
  rw [List.reverse_cons, List.find?_append]
  congr 1
  simp only [List.find?_cons, List.find?_nil]
  by_cases h : a m ≤ x ∧ x < a m + size
  · simp [h]
  · simp [h]

/-- **The bytes of a run of lane writes**: the write of the last lane that holds the byte, else
the old byte. -/
theorem foldl_laneWrite_apply (a : Nat → Nat) (size : Nat) (byte : Nat → Nat → BitVec 8) :
    ∀ (ls : List Nat) (M : Nat → BitVec 8) (x : Nat),
      ls.foldl (laneWrite a size byte) M x =
        match lastCover ls a size x with
        | some l => byte l (x - a l)
        | none => M x
  | [], M, x => rfl
  | m :: ls, M, x => by
    rw [List.foldl_cons, foldl_laneWrite_apply a size byte ls, lastCover_cons]
    cases lastCover ls a size x with
    | some l => rfl
    | none =>
      by_cases h : a m ≤ x ∧ x < a m + size
      · simp [h, laneWrite]
      · simp [h, laneWrite]

theorem lastCover_eq_none {ls : List Nat} {a : Nat → Nat} {size x : Nat}
    (h : ∀ l ∈ ls, ¬ (a l ≤ x ∧ x < a l + size)) : lastCover ls a size x = none := by
  unfold lastCover
  rw [List.find?_eq_none]
  intro l hl
  simpa using h l (List.mem_reverse.1 hl)

theorem lastCover_eq_some {ls : List Nat} {a : Nat → Nat} {size x l : Nat} (hl : l ∈ ls)
    (hc : a l ≤ x ∧ x < a l + size) (hu : ∀ l' ∈ ls, a l' ≤ x ∧ x < a l' + size → l' = l) :
    lastCover ls a size x = some l := by
  induction ls with
  | nil => cases hl
  | cons m ls ih =>
    rw [lastCover_cons]
    by_cases hm : l ∈ ls
    · rw [ih hm (fun l' h' hc' => hu l' (List.mem_cons_of_mem _ h') hc')]
      rfl
    · have e : l = m := by
        rcases List.mem_cons.1 hl with h | h
        · exact h
        · exact absurd h hm
      subst e
      rw [lastCover_eq_none (fun l' h' hc' => hm (by
        rw [← hu l' (List.mem_cons_of_mem _ h') hc']; exact h'))]
      simp [hc]

/-- **The bytes of a per-lane store**: byte `x` is the write of the highest EXEC lane whose range
holds `x` (lanes are written in ascending order, a later lane overwrites), else the old byte. -/
theorem lstoreMem_apply (M : Nat → BitVec 8) (E : BitVec 64) (a : Nat → Nat) (size : Nat)
    (byte : Nat → Nat → BitVec 8) (x : Nat) :
    lstoreMem M E a size byte x =
      match lastCover (Lanes.lanesOf E.toNat 32) a size x with
      | some l => byte l (x - a l)
      | none => M x :=
  foldl_laneWrite_apply a size byte _ M x

/-- **Frame of a per-lane store**: a byte outside the range of every EXEC lane keeps its value. -/
theorem lstoreMem_out {M : Nat → BitVec 8} {E : BitVec 64} {a : Nat → Nat} {size : Nat}
    {byte : Nat → Nat → BitVec 8} {x : Nat}
    (h : ∀ l < 32, E.getLsbD l = true → ¬ (a l ≤ x ∧ x < a l + size)) :
    lstoreMem M E a size byte x = M x := by
  rw [lstoreMem_apply, lastCover_eq_none]
  intro l hl
  obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
  exact h l h1 (by rw [← BitVec.testBit_toNat]; exact h2)

/-- **A byte of exactly one lane**: when EXEC lane `l` is the only EXEC lane whose range holds
`x`, byte `x` is lane `l`'s. -/
theorem lstoreMem_lane {M : Nat → BitVec 8} {E : BitVec 64} {a : Nat → Nat} {size : Nat}
    {byte : Nat → Nat → BitVec 8} {x l : Nat} (hl : l < 32) (hE : E.getLsbD l = true)
    (hc : a l ≤ x ∧ x < a l + size)
    (hu : ∀ l' < 32, E.getLsbD l' = true → a l' ≤ x ∧ x < a l' + size → l' = l) :
    lstoreMem M E a size byte x = byte l (x - a l) := by
  rw [lstoreMem_apply, lastCover_eq_some (mem_lanesOf.2 ⟨hl, by rw [BitVec.testBit_toNat]; exact hE⟩)
    hc (fun l' h' hc' => by
      obtain ⟨h1, h2⟩ := mem_lanesOf.1 h'
      exact hu l' h1 (by rw [← BitVec.testBit_toNat]; exact h2) hc')]

/-- **A byte of an ascending per-lane store**: when the EXEC lanes ascend (`LaneAsc`), no two
EXEC lanes' ranges overlap, and byte `j < size` of EXEC lane `l`'s range is lane `l`'s byte `j`. -/
theorem lstoreMem_asc {M : Nat → BitVec 8} {E : BitVec 64} {a : Nat → Nat} {size : Nat}
    {byte : Nat → Nat → BitVec 8} (hasc : LaneAsc E a size) {l j : Nat} (hl : l < 32)
    (hE : E.getLsbD l = true) (hj : j < size) :
    lstoreMem M E a size byte (a l + j) = byte l j := by
  rw [lstoreMem_lane hl hE ⟨by omega, by omega⟩ (fun l' hl' hE' hc => ?_), Nat.add_sub_cancel_left]
  rcases Nat.lt_trichotomy l' l with h | h | h
  · have := (hasc l' l h hl hE' hE).1
    omega
  · exact h
  · have := (hasc l l' h hl' hE hE').1
    omega

/-- Per-lane stores of equal lane bytes on the EXEC lanes give equal memory. -/
theorem lstoreMem_congr {M : Nat → BitVec 8} {E : BitVec 64} {a : Nat → Nat} {size : Nat}
    {b₁ b₂ : Nat → Nat → BitVec 8}
    (h : ∀ l < 32, E.getLsbD l = true → ∀ j < size, b₁ l j = b₂ l j) :
    lstoreMem M E a size b₁ = lstoreMem M E a size b₂ := by
  funext x
  rw [lstoreMem_apply, lstoreMem_apply]
  have hm : ∀ l, lastCover (Lanes.lanesOf E.toNat 32) a size x = some l →
      l < 32 ∧ E.getLsbD l = true ∧ a l ≤ x ∧ x < a l + size := by
    intro l hl
    unfold lastCover at hl
    have h1 := List.mem_of_find?_eq_some hl
    have h2 := List.find?_some hl
    obtain ⟨h3, h4⟩ := mem_lanesOf.1 (List.mem_reverse.1 h1)
    simp only [decide_eq_true_eq] at h2
    exact ⟨h3, by rw [← BitVec.testBit_toNat]; exact h4, h2⟩
  revert hm
  cases lastCover (Lanes.lanesOf E.toNat 32) a size x with
  | none => intro _; rfl
  | some l =>
    intro hm
    obtain ⟨h1, h2, h3, h4⟩ := hm l rfl
    exact h l h1 h2 _ (by omega)

/-! ## Lane-ordered runs -/

/-- A good lane-ordered run of lanes of `S` bytes: `k > 0` lanes from `firstLane` at consecutive
slots from `address`. -/
def RunG (addrs : Array Nat) (S : Nat) (r : Lanes.Run) : Prop :=
  r.laneOrdered = true ∧ ∃ k, 0 < k ∧ r.size = k * S ∧
    ∀ i < k, Lanes.addr addrs (r.firstLane + i) = r.address + i * S

/-- The lanes of a run. -/
def runLanes (S : Nat) (r : Lanes.Run) : List Nat := List.range' r.firstLane (r.size / S)

/-- The request of a lane-ordered run (`appendRequests`). -/
def runReq (S : Nat) (r : Lanes.Run) : TReq := ⟨r.address, r.firstLane * S, r.size, 0⟩

/-- Byte `j` of lane `l` of a lane-major payload of `S` bytes per lane. -/
def bufByte (buf : Array (BitVec 8)) (S l j : Nat) : BitVec 8 := buf.getD (l * S + j) 0

theorem writeReq_range (buf : Array (BitVec 8)) (a : Nat → Nat) {S : Nat} (f A : Nat) :
    ∀ (k : Nat) (g : Nat → BitVec 8), (∀ i < k, a (f + i) = A + i * S) →
      writeReq buf g ⟨A, f * S, k * S, 0⟩ =
        (List.range' f k).foldl (laneWrite a S (bufByte buf S)) g
  | 0, g, _ => by
    funext x
    simp only [writeReq, Nat.zero_mul, Nat.add_zero, List.range'_zero, List.foldl_nil]
    rw [ite_eq_right (by omega)]
  | k + 1, g, h => by
    rw [List.range'_1_concat, List.foldl_append, ← writeReq_range buf a f A k g
      (fun i hi => h i (by omega))]
    have hk := h k (by omega)
    funext x
    simp only [List.foldl_cons, List.foldl_nil, laneWrite, writeReq, hk, bufByte]
    have e1 : (f + k) * S = f * S + k * S := Nat.add_mul ..
    have e2 : (k + 1) * S = k * S + S := Nat.succ_mul ..
    rw [e1, e2]
    by_cases hx : A + k * S ≤ x ∧ x < A + k * S + S
    · rw [ite_eq_left hx, ite_eq_left (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hx]
      by_cases hy : A ≤ x ∧ x < A + k * S
      · rw [ite_eq_left hy, ite_eq_left (by omega)]
      · rw [ite_eq_right hy, ite_eq_right (by omega)]

theorem writeReq_runG {addrs : Array Nat} {S : Nat} (hS : 0 < S) (buf : Array (BitVec 8))
    (g : Nat → BitVec 8) {r : Lanes.Run} (h : RunG addrs S r) :
    writeReq buf g (runReq S r) =
      (runLanes S r).foldl (laneWrite (Lanes.addr addrs) S (bufByte buf S)) g := by
  obtain ⟨-, k, -, hsz, ha⟩ := h
  have hk : r.size / S = k := by rw [hsz, Nat.mul_div_cancel _ hS]
  unfold runReq runLanes
  rw [hk]
  show writeReq buf g ⟨r.address, r.firstLane * S, r.size, 0⟩ = _
  rw [hsz]
  exact writeReq_range buf _ r.firstLane r.address k g ha

/-- **The requests of good runs** write the lanes of the runs in order. -/
theorem foldl_writeReq_runs {addrs : Array Nat} {S : Nat} (hS : 0 < S) (buf : Array (BitVec 8)) :
    ∀ (rs : List Lanes.Run) (M : Nat → BitVec 8), (∀ r ∈ rs, RunG addrs S r) →
      (rs.map (runReq S)).foldl (writeReq buf) M =
        (rs.flatMap (runLanes S)).foldl (laneWrite (Lanes.addr addrs) S (bufByte buf S)) M
  | [], _, _ => rfl
  | r :: rs, M, h => by
    rw [List.map_cons, List.foldl_cons, List.flatMap_cons, List.foldl_append,
      writeReq_runG hS buf M (h r (List.mem_cons_self ..))]
    exact foldl_writeReq_runs hS buf rs _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem runG_single (addrs : Array Nat) {S : Nat} (l : Nat) :
    RunG addrs S ⟨Lanes.addr addrs l, 1 <<< l, l, S, true⟩ :=
  ⟨rfl, 1, Nat.one_pos, (Nat.one_mul S).symm, fun i hi => by
    have : i = 0 := by omega
    subst this
    simp⟩

theorem runLanes_single {S : Nat} (hS : 0 < S) (A m l : Nat) :
    runLanes S ⟨A, m, l, S, true⟩ = [l] := by
  simp [runLanes, Nat.div_self hS]

/-- One step of the lane-ordered scan keeps the runs good and appends the lane to their lanes. -/
theorem stepR_runs {addrs : Array Nat} {S : Nat} (hS : 0 < S)
    (acc : List Lanes.Run × Option Lanes.Run) (l : Nat)
    (h : ∀ r ∈ acc.1 ++ acc.2.toList, RunG addrs S r) :
    (∀ r ∈ (stepR addrs S acc l).1 ++ (stepR addrs S acc l).2.toList, RunG addrs S r) ∧
      ((stepR addrs S acc l).1 ++ (stepR addrs S acc l).2.toList).flatMap (runLanes S) =
        (acc.1 ++ acc.2.toList).flatMap (runLanes S) ++ [l] := by
  obtain ⟨rs, cur⟩ := acc
  cases cur with
  | none =>
    simp only [stepR, Option.toList_some, Option.toList_none, List.append_nil] at h ⊢
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_append.1 hr with hr | hr
      · exact h r hr
      · rw [List.mem_singleton.1 hr]; exact runG_single addrs l
    · rw [List.flatMap_append, List.flatMap_singleton, runLanes_single hS]
  | some r =>
    have hr : RunG addrs S r := h r (by simp)
    have hrs : ∀ q ∈ rs, RunG addrs S q := fun q hq => h q (by simp [hq])
    obtain ⟨hro, k, hk, hsz, ha⟩ := hr
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hdiv : r.size / S = k' + 1 := by rw [hsz, Nat.mul_div_cancel _ hS]
    unfold stepR
    simp only [hdiv]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hc1, -⟩, hc3⟩ := hc
      have hl : l = r.firstLane + (k' + 1) := by omega
      have hlast : r.firstLane + (k' + 1) - 1 = r.firstLane + k' := by omega
      rw [hlast] at hc3
      have hak := ha k' (by omega)
      have hsz2 : r.size + S = (k' + 2) * S := by rw [hsz, Nat.succ_mul (k' + 1)]
      dsimp only
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine ⟨fun q hq => ?_, ?_⟩
      · rcases hq with hq | hq
        · exact hrs q hq
        · rw [hq]
          refine ⟨hro, k' + 2, by omega, hsz2, fun i hi => ?_⟩
          show Lanes.addr addrs (r.firstLane + i) = r.address + i * S
          by_cases hi' : i < k' + 1
          · exact ha i hi'
          · have e : i = k' + 1 := by omega
            rw [e, ← hl, hc3, hak, Nat.succ_mul]
            omega
      · congr 1
        show List.range' r.firstLane ((r.size + S) / S) = List.range' r.firstLane (r.size / S) ++ [l]
        rw [hdiv, hsz2, Nat.mul_div_cancel _ hS, List.range'_1_concat, hl]
    · dsimp only
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine ⟨fun q hq => ?_, ?_⟩
      · rcases hq with hq | hq | hq
        · exact hrs q hq
        · rw [hq]; exact ⟨hro, k' + 1, hk, hsz, ha⟩
        · rw [hq]; exact runG_single addrs l
      · rw [runLanes_single hS]

theorem foldl_stepR_runs {addrs : Array Nat} {S : Nat} (hS : 0 < S) :
    ∀ (xs : List Nat) (acc : List Lanes.Run × Option Lanes.Run),
      (∀ r ∈ acc.1 ++ acc.2.toList, RunG addrs S r) →
      (∀ r ∈ (xs.foldl (stepR addrs S) acc).1 ++ (xs.foldl (stepR addrs S) acc).2.toList,
          RunG addrs S r) ∧
        ((xs.foldl (stepR addrs S) acc).1 ++ (xs.foldl (stepR addrs S) acc).2.toList).flatMap
          (runLanes S) = (acc.1 ++ acc.2.toList).flatMap (runLanes S) ++ xs
  | [], acc, h => ⟨h, by simp⟩
  | x :: xs, acc, h => by
    obtain ⟨h1, h2⟩ := stepR_runs hS acc x h
    obtain ⟨h3, h4⟩ := foldl_stepR_runs hS xs _ h1
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, List.append_assoc]
    rfl

/-- **The lane-ordered runs** of any lane addresses are good, and their lanes in order are the
lanes of the mask. -/
theorem laneOrderedRuns_runs (addrs : Array Nat) (mask wf : Nat) {S : Nat} (hS : 0 < S) :
    (∀ r ∈ Lanes.laneOrderedRuns addrs mask wf S, RunG addrs S r) ∧
      (Lanes.laneOrderedRuns addrs mask wf S).flatMap (runLanes S) = Lanes.lanesOf mask wf := by
  rw [laneOrderedRuns_eq]
  obtain ⟨h1, h2⟩ := foldl_stepR_runs (addrs := addrs) hS (Lanes.lanesOf mask wf) ([], none)
    (by simp)
  exact ⟨h1, by rw [h2]; simp⟩

/-! ## The coalescer on ascending lanes -/

theorem go_none_asc {addrs : Array Nat} {mask S : Nat} (full : Bool)
    (hasc : ∀ p l, p < l → l < 32 → mask.testBit p = true → mask.testBit l = true →
      Lanes.addr addrs p + S ≤ Lanes.addr addrs l ∧
        (Lanes.addr addrs l = Lanes.addr addrs p + S → l = p + 1))
    (htop : ∀ l < 32, mask.testBit l = true → Lanes.addr addrs l + S ≤ 2 ^ 64) (hS : 0 < S) :
    ∀ (rest : List Nat) (prev : Nat), prev < 32 → mask.testBit prev = true →
      (∀ l ∈ rest, prev < l ∧ l < 32 ∧ mask.testBit l = true) → rest.Pairwise (· < ·) →
      Lanes.coalescedRuns.go addrs mask 32 S full prev rest = none
  | [], _, _, _, _, _ => by simp only [Lanes.coalescedRuns.go]
  | lane :: rest, prev, hp, hpa, hr, hpw => by
    obtain ⟨h1, h2, h3⟩ := hr lane (List.mem_cons_self ..)
    obtain ⟨e1, e2⟩ := hasc prev lane h1 h2 hpa h3
    have et := htop lane h2 h3
    simp only [Lanes.coalescedRuns.go]
    rw [ite_eq_right]
    · exact go_none_asc full hasc htop hS rest lane h2 h3
        (fun l hl => ⟨(List.pairwise_cons.1 hpw).1 l hl, (hr l (List.mem_cons_of_mem _ hl)).2⟩)
        (List.pairwise_cons.1 hpw).2
    · simp only [Lanes.maxU64, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
        ne_eq, beq_iff_eq, gt_iff_lt, not_or, not_and, Nat.not_lt]
      refine ⟨⟨by omega, by omega⟩, fun h he => absurd (e2 he) h⟩

/-- **The coalescer on ascending lanes** takes the lane-ordered path. -/
theorem coalescedRuns_asc {addrs : Array Nat} {mask S : Nat} (hS : 0 < S)
    (hasc : ∀ p l, p < l → l < 32 → mask.testBit p = true → mask.testBit l = true →
      Lanes.addr addrs p + S ≤ Lanes.addr addrs l ∧
        (Lanes.addr addrs l = Lanes.addr addrs p + S → l = p + 1))
    (htop : ∀ l < 32, mask.testBit l = true → Lanes.addr addrs l + S ≤ 2 ^ 64) :
    Lanes.coalescedRuns addrs mask 32 S = Lanes.laneOrderedRuns addrs mask 32 S := by
  unfold Lanes.coalescedRuns
  by_cases h : (mask % 2 ^ 32 == 0 || S == 0) = true
  · rw [ite_eq_left h]
    have hz : mask % 2 ^ 32 = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact h
      · omega
    unfold Lanes.laneOrderedRuns
    rw [lanesOf_nil_of_mod hz]
    rfl
  · rw [ite_eq_right h]
    have hg : ∀ full, Lanes.coalescedRuns.go addrs mask 32 S full
        ((Lanes.lanesOf mask 32).headD 0) ((Lanes.lanesOf mask 32).drop 1) = none := by
      intro full
      have hp := lanesOf_pairwise mask 32
      have hm : ∀ l, l ∈ Lanes.lanesOf mask 32 → l < 32 ∧ mask.testBit l = true :=
        fun l h => mem_lanesOf.1 h
      revert hp hm
      generalize Lanes.lanesOf mask 32 = ls
      intro hp hm
      cases ls with
      | nil => rfl
      | cons f rest =>
        obtain ⟨hf1, hf2⟩ := hm f (List.mem_cons_self ..)
        exact go_none_asc _ hasc htop hS rest f hf1 hf2
          (fun l hl => ⟨(List.pairwise_cons.1 hp).1 l hl, hm l (List.mem_cons_of_mem _ hl)⟩)
          (List.pairwise_cons.1 hp).2
    simp only [hg]

end RjIsa.Logic.Cdna5.Lift
