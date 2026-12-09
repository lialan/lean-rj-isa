-- SPDX-License-Identifier: MIT
import RjIsaFfi.Cdna4

/-!
# Wire version 4: the batch run is wire version 3's run

Wire version 3 answered every read of a register cell by looking the cell up in the request's
operand records, and kept the body's writes in a map. Version 4 answers reads from a batch
(`RjIsaFfi.Exec.Batch`): one array slot per batch word and lane, the header cells in front of
the scalar words, updated in place by the body's writes. This module proves the two agree.

* `runSpec` is the reference run: a read of a cell is the body's last write of it, else its
  request value `cell?` (`none` for a register outside the batch, a batch miss); every other read
  is `loc?`; a write is kept in an association list. This is version 3's semantics on version 4's
  request.
* `get_ofRequest`, `read_ofRequest`: every read of the request's batch is the request's read.
* `runBatch_eq_spec`: on a well-formed request, `runBatch` and `runSpec` stop for the same reason
  (`runBatch_stop`; a read the batch does not hold is `Stop.miss` in both, which `replyOf` answers
  as a flagged model gap, `replyOf_miss`), or end in states that hold the same value for every
  cell, with the same execution error and the same other effects.
* `execExec_eq`, `formAnswer_eq`: the production path (a form callback's read program run on the
  batch directly) is `execute` on `ofExec` of the callback, and a class's production answer is
  its handler's answer.

The reply is not proved: `specReply` builds the reference reply from the reference state (every
word as `specGet` holds it, the units in first-write order), and the test library compares it
byte for byte with every production answer under `RJISA_BATCH_CHECK=1` (docs/ffi.md, "Wire
version 4").
-/

namespace RjIsaFfi.BatchSpec

open RjIsa RjIsa.Operand RjIsaFfi.Slice RjIsaFfi.Exec

/-! ## Batch slots -/


theorem findKey_go_spec (keys : Array Nat) (k e : Nat) :
    findKey.go keys k e = keys.size ∨
      ∃ h : findKey.go keys k e < keys.size, keys[findKey.go keys k e] = k := by
  fun_induction findKey.go keys k e <;> simp_all

theorem findKey_getD (keys : Array Nat) (k : Nat) (h : findKey keys k < keys.size) :
    keys.getD (findKey keys k) 0 = k := by
  rcases findKey_go_spec keys k 0 with h' | ⟨h', h''⟩
  · simp [findKey, h'] at h
  · simp [findKey, Array.getD, h', h'']

theorem getD_set! (a : Array (BitVec 32)) (i j : Nat) (v d : BitVec 32) (hi : i < a.size) :
    (a.set! i v).getD j d = if i = j then v else a.getD j d := by
  rw [Array.set!, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j <;> simp_all

theorem slot_div {n e l : Nat} (hl : l < n) : (e * n + l) / n = e := by
  have hn : 0 < n := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hl, Nat.add_zero]

theorem slot_mod {n e l : Nat} (hl : l < n) : (e * n + l) % n = l := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]

theorem slot_lt {n e l m : Nat} (he : e < m) (hl : l < n) : e * n + l < m * n := by
  have : (e + 1) * n ≤ m * n := Nat.mul_le_mul_right n he
  rw [Nat.succ_mul] at this
  omega

def slotOf (b : Batch) : Cell → Option (Nat ⊕ Nat)
  | .vgpr u l =>
    if l < b.lanes ∧ findKey b.vkeys u < b.vkeys.size then
      some (.inl (findKey b.vkeys u * b.lanes + l))
    else none
  | .sgpr i =>
    if findKey b.skeys (sgprKey i) < b.skeys.size then
      some (.inr (hdrCells + findKey b.skeys (sgprKey i)))
    else none
  | .ttmp i =>
    if findKey b.skeys (ttmpKey i) < b.skeys.size then
      some (.inr (hdrCells + findKey b.skeys (ttmpKey i)))
    else none
  | y => some (.inr (hdrSlot y))

def viaSlot (b : Batch) (y : Cell) : Option (BitVec 32) :=
  if b.inB y then
    match slotOf b y with
    | some (.inl i) => some (b.vfile.getD i 0)
    | some (.inr s) => some (b.sfile.getD s 0)
    | none => b.over.lookup y
  else some 0

theorem get_eq (b : Batch) (y : Cell) : b.get y = viaSlot b y := by
  cases y <;> simp only [Batch.get, viaSlot, slotOf] <;> (try split) <;> (try split) <;> simp_all

/-- The header cell of a scalar-file slot below `hdrCells`. -/
def hdrCell : Nat → Cell
  | 0 => .execLo | 1 => .execHi | 2 => .vccLo | 3 => .vccHi | 4 => .flatScratchLo
  | 5 => .flatScratchHi | 6 => .m0 | 7 => .status | 8 => .mode | 9 => .trapsts | 10 => .pcLo
  | _ => .pcHi

/-- The cell of a slot (a left inverse of `slotOf`). -/
def cellOf (b : Batch) : Nat ⊕ Nat → Cell
  | .inl i => .vgpr (b.vkeys.getD (i / b.lanes) 0) (i % b.lanes)
  | .inr s =>
    if s < hdrCells then hdrCell s
    else
      let k := b.skeys.getD (s - hdrCells) 0
      if k % 2 = 0 then .sgpr (k / 2) else .ttmp (k / 2)

theorem cellOf_slotOf (b : Batch) {y : Cell} {k : Nat ⊕ Nat} (h : slotOf b y = some k) :
    cellOf b k = y := by
  cases y with
  | vgpr u l =>
    simp only [slotOf] at h
    split at h
    · rename_i hc
      cases h
      simp only [cellOf, slot_div hc.1, slot_mod hc.1, findKey_getD _ _ hc.2]
    · cases h
  | sgpr i =>
    simp only [slotOf] at h
    split at h
    · rename_i hc
      cases h
      have hk := findKey_getD _ _ hc
      have h1 : ¬ (12 + findKey b.skeys (sgprKey i) < 12) := by omega
      have h2 : sgprKey i % 2 = 0 := by simp only [sgprKey]; omega
      have h3 : sgprKey i / 2 = i := by simp only [sgprKey]; omega
      simp only [cellOf, hdrCells, Nat.add_sub_cancel_left, hk, h1, h2, h3, ite_false, ite_true]
    · cases h
  | ttmp i =>
    simp only [slotOf] at h
    split at h
    · rename_i hc
      cases h
      have hk := findKey_getD _ _ hc
      have h1 : ¬ (12 + findKey b.skeys (ttmpKey i) < 12) := by omega
      have h2 : ¬ (ttmpKey i % 2 = 0) := by simp only [ttmpKey]; omega
      have h3 : ttmpKey i / 2 = i := by simp only [ttmpKey]; omega
      simp only [cellOf, hdrCells, Nat.add_sub_cancel_left, hk, h1, h2, h3, ite_false]
    · cases h
  | _ => simp only [slotOf] at h; cases h; rfl

theorem slotOf_inj (b : Batch) {y z : Cell} {k : Nat ⊕ Nat} (hy : slotOf b y = some k)
    (hz : slotOf b z = some k) : y = z := by
  rw [← cellOf_slotOf b hy, cellOf_slotOf b hz]


/-! ## Frame lemmas -/

section frame

variable (b : Batch)

theorem touch_fields (f : Nat) (u : WUnit) :
    (b.touch f u).lanes = b.lanes ∧ (b.touch f u).sgprBlock = b.sgprBlock ∧
    (b.touch f u).vgprBlock = b.vgprBlock ∧ (b.touch f u).vgprLanes = b.vgprLanes ∧
    (b.touch f u).vkeys = b.vkeys ∧ (b.touch f u).skeys = b.skeys ∧
    (b.touch f u).wmask = b.wmask ∧ (b.touch f u).vfile = b.vfile ∧
    (b.touch f u).sfile = b.sfile ∧ (b.touch f u).over = b.over ∧
    (b.touch f u).error = b.error := by
  unfold Batch.touch; split <;> simp

theorem inB_congr {b b' : Batch} (h1 : b'.sgprBlock = b.sgprBlock)
    (h2 : b'.vgprBlock = b.vgprBlock) (h3 : b'.vgprLanes = b.vgprLanes) (z : Cell) :
    b'.inB z = b.inB z := by
  cases z <;> simp [Batch.inB, h1, h2, h3]

theorem slotOf_congr {b b' : Batch} (h1 : b'.lanes = b.lanes) (h2 : b'.vkeys = b.vkeys)
    (h3 : b'.skeys = b.skeys) (z : Cell) : slotOf b' z = slotOf b z := by
  cases z <;> simp [slotOf, h1, h2, h3]

theorem viaSlot_congr {b b' : Batch} (h1 : b'.lanes = b.lanes) (h2 : b'.sgprBlock = b.sgprBlock)
    (h3 : b'.vgprBlock = b.vgprBlock) (h4 : b'.vgprLanes = b.vgprLanes)
    (h5 : b'.vkeys = b.vkeys) (h6 : b'.skeys = b.skeys) (z : Cell) :
    viaSlot b' z =
      if b.inB z then
        match slotOf b z with
        | some (.inl i) => some (b'.vfile.getD i 0)
        | some (.inr s) => some (b'.sfile.getD s 0)
        | none => b'.over.lookup z
      else some 0 := by
  simp only [viaSlot, inB_congr h2 h3 h4, slotOf_congr h1 h5 h6]

theorem setV_fields (i e : Nat) (v : BitVec 32) :
    (b.setV i e v).lanes = b.lanes ∧ (b.setV i e v).sgprBlock = b.sgprBlock ∧
    (b.setV i e v).vgprBlock = b.vgprBlock ∧ (b.setV i e v).vgprLanes = b.vgprLanes ∧
    (b.setV i e v).vkeys = b.vkeys ∧ (b.setV i e v).skeys = b.skeys ∧
    (b.setV i e v).wmask = b.wmask ∧ (b.setV i e v).vfile = b.vfile.set! i v ∧
    (b.setV i e v).sfile = b.sfile ∧ (b.setV i e v).over = b.over ∧
    (b.setV i e v).error = b.error := by
  unfold Batch.setV Batch.touch; split <;> simp

theorem setS_fields (s f : Nat) (u : WUnit) (v : BitVec 32) :
    (b.setS s f u v).lanes = b.lanes ∧ (b.setS s f u v).sgprBlock = b.sgprBlock ∧
    (b.setS s f u v).vgprBlock = b.vgprBlock ∧ (b.setS s f u v).vgprLanes = b.vgprLanes ∧
    (b.setS s f u v).vkeys = b.vkeys ∧ (b.setS s f u v).skeys = b.skeys ∧
    (b.setS s f u v).wmask = b.wmask ∧ (b.setS s f u v).vfile = b.vfile ∧
    (b.setS s f u v).sfile = b.sfile.set! s v ∧ (b.setS s f u v).over = b.over ∧
    (b.setS s f u v).error = b.error := by
  unfold Batch.setS Batch.touch; split <;> simp

theorem viaSlot_setV (i e : Nat) (v : BitVec 32) (hi : i < b.vfile.size) (z : Cell) :
    viaSlot (b.setV i e v) z =
      if b.inB z ∧ slotOf b z = some (.inl i) then some v else viaSlot b z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, -⟩ := setV_fields b i e v
  rw [viaSlot_congr h1 h2 h3 h4 h5 h6, h8, h9, h10]
  unfold viaSlot
  by_cases hz : b.inB z
  · simp only [hz, ite_true, true_and]
    cases hs : slotOf b z with
    | none => simp
    | some k =>
      cases k with
      | inl j =>
        dsimp only
        rw [getD_set! _ _ _ _ _ hi]
        by_cases hij : i = j
        · subst hij; simp
        · have : ¬ (j = i) := fun h => hij h.symm
          simp [hij, this]
      | inr s => simp
  · simp [hz]

theorem viaSlot_setS (s f : Nat) (u : WUnit) (v : BitVec 32) (hs : s < b.sfile.size) (z : Cell) :
    viaSlot (b.setS s f u v) z =
      if b.inB z ∧ slotOf b z = some (.inr s) then some v else viaSlot b z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, -⟩ := setS_fields b s f u v
  rw [viaSlot_congr h1 h2 h3 h4 h5 h6, h8, h9, h10]
  unfold viaSlot
  by_cases hz : b.inB z
  · simp only [hz, ite_true, true_and]
    cases hsl : slotOf b z with
    | none => simp
    | some k =>
      cases k with
      | inl j => simp
      | inr t =>
        dsimp only
        rw [getD_set! _ _ _ _ _ hs]
        by_cases hst : s = t
        · subst hst; simp
        · have : ¬ (t = s) := fun h => hst h.symm
          simp [hst, this]
  · simp [hz]

theorem viaSlot_over (y : Cell) (v : BitVec 32) (log : Array WUnit) (z : Cell) :
    viaSlot { b with over := (y, v) :: b.over, log := log } z =
      if b.inB z ∧ slotOf b z = none ∧ z = y then some v else viaSlot b z := by
  rw [viaSlot_congr (b := b) (b' := { b with over := (y, v) :: b.over, log := log })
    rfl rfl rfl rfl rfl rfl]
  unfold viaSlot
  by_cases hz : b.inB z
  · simp only [hz, ite_true, true_and]
    cases hs : slotOf b z with
    | none =>
      by_cases hzy : z = y
      · simp [List.lookup, hzy]
      · have hb : (z == y) = false := by simp [hzy]
        simp [List.lookup, hb, hzy]
    | some k => cases k <;> simp
  · simp [hz]

end frame

/-! ## `Batch.put` by slot -/

theorem put_out (b : Batch) (y : Cell) (m v : BitVec 32) (h : b.inB y = false) :
    b.put y m v = .ok b := by
  simp [Batch.put, h]

theorem put_inl (b : Batch) (y : Cell) (m v : BitVec 32) (i : Nat) (hin : b.inB y = true)
    (hs : slotOf b y = some (.inl i)) :
    ∃ e, b.put y m v = .ok (b.setV i e (merge (b.vfile.getD i 0) m v)) := by
  cases y with
  | vgpr u l =>
    simp only [slotOf] at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨findKey b.vkeys u, by simp [Batch.put, hin, hc]⟩
    · cases hs
  | sgpr i => simp only [slotOf] at hs; split at hs <;> cases hs
  | ttmp i => simp only [slotOf] at hs; split at hs <;> cases hs
  | _ => simp [slotOf] at hs

theorem put_inr (b : Batch) (y : Cell) (m v : BitVec 32) (s : Nat) (hin : b.inB y = true)
    (hs : slotOf b y = some (.inr s)) :
    ∃ f u, b.put y m v = .ok (b.setS s f u (merge (b.sfile.getD s 0) m v)) := by
  cases y with
  | vgpr u l => simp only [slotOf] at hs; split at hs <;> cases hs
  | sgpr i =>
    simp only [slotOf] at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨hdrUnits + findKey b.skeys (sgprKey i), .sreg (findKey b.skeys (sgprKey i)),
        by simp [Batch.put, Batch.putS, hin, hc]⟩
    · cases hs
  | ttmp i =>
    simp only [slotOf] at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨hdrUnits + findKey b.skeys (ttmpKey i), .sreg (findKey b.skeys (ttmpKey i)),
        by simp [Batch.put, Batch.putS, hin, hc]⟩
    · cases hs
  | _ => simp only [slotOf] at hs; cases hs; exact ⟨_, _, rfl⟩

theorem put_none (b : Batch) (y : Cell) (m v : BitVec 32) (hin : b.inB y = true)
    (hs : slotOf b y = none) : b.put y m v = b.putOver y m v := by
  cases y with
  | vgpr u l =>
    simp only [slotOf] at hs
    split at hs
    · cases hs
    · rename_i hc
      simp only [Batch.put, hin, ite_true]
      simp only [hc, ite_false]
  | sgpr i =>
    simp only [slotOf] at hs
    split at hs
    · cases hs
    · rename_i hc
      simp [Batch.put, Batch.putS, hin, hc]
  | ttmp i =>
    simp only [slotOf] at hs
    split at hs
    · cases hs
    · rename_i hc
      simp [Batch.put, Batch.putS, hin, hc]
  | _ => simp [slotOf] at hs

/-- Slots are inside the files. -/
theorem slot_inl_lt (b : Batch) {y : Cell} {i : Nat}
    (hv : b.vfile.size = b.vkeys.size * b.lanes) (hs : slotOf b y = some (.inl i)) :
    i < b.vfile.size := by
  cases y with
  | vgpr u l =>
    simp only [slotOf] at hs
    split at hs
    · rename_i hc; cases hs; rw [hv]; exact slot_lt hc.2 hc.1
    · cases hs
  | sgpr _ => simp only [slotOf] at hs; split at hs <;> cases hs
  | ttmp _ => simp only [slotOf] at hs; split at hs <;> cases hs
  | _ => simp [slotOf] at hs

theorem slot_inr_lt (b : Batch) {y : Cell} {s : Nat}
    (hv : b.sfile.size = hdrCells + b.skeys.size) (hs : slotOf b y = some (.inr s)) :
    s < b.sfile.size := by
  cases y with
  | vgpr _ _ => simp only [slotOf] at hs; split at hs <;> cases hs
  | sgpr _ =>
    simp only [slotOf] at hs
    split at hs
    · rename_i hc; cases hs; rw [hv]; omega
    · cases hs
  | ttmp _ =>
    simp only [slotOf] at hs
    split at hs
    · rename_i hc; cases hs; rw [hv]; omega
    · cases hs
  | _ => simp only [slotOf] at hs; cases hs; rw [hv]; simp only [hdrSlot, hdrCells]; omega


/-! ## The reference semantics (wire version 3's) -/

structure SpecSt where
  w : List (Cell × BitVec 32) := []
  error : Option ExecError := none

def specGet (r : Request) (c : WaveConfig) (w : List (Cell × BitVec 32)) (y : Cell) :
    Option (BitVec 32) :=
  match w.lookup y with
  | some v => some v
  | none => cell? r c y

def specRead (r : Request) (c : WaveConfig) (w : List (Cell × BitVec 32)) (x : Loc) :
    Option (BitVec 64) :=
  match x with
  | .cell y => (specGet r c w y).map (·.setWidth 64)
  | x => loc? r c x

def specPut (r : Request) (c : WaveConfig) (s : SpecSt) (y : Cell) (mask v : BitVec 32) :
    Except String SpecSt :=
  if y.InBounds c then
    match specGet r c s.w y with
    | some o => .ok { s with w := (y, merge o mask v) :: s.w }
    | none =>
      if mask == BitVec.allOnes 32 then .ok { s with w := (y, v) :: s.w }
      else .error (Batch.maskedMiss y)
  else .ok s

def runSpec (r : Request) (c : WaveConfig) : Body → SpecSt → Except Stop (SpecSt × Fx)
  | .done (.ok fx), s => .ok (s, fx)
  | .done (.error why), _ => .error (.gap why)
  | .get x k, s =>
    match specRead r c s.w x with
    | some v => runSpec r c (k v) s
    | none => .error (.miss (readMiss x))
  | .put (.bits y mask v) k, s =>
    match specPut r c s y mask v with
    | .ok s => runSpec r c k s
    | .error why => .error (.miss why)
  | .put (.error e) k, s => runSpec r c k { s with error := some e }
  | .put .clearError k, s => runSpec r c k { s with error := none }

theorem specGet_cons (r : Request) (c : WaveConfig) (w : List (Cell × BitVec 32)) (y z : Cell)
    (v : BitVec 32) : specGet r c ((y, v) :: w) z = if z = y then some v else specGet r c w z := by
  by_cases h : z = y
  · subst h; simp [specGet, List.lookup]
  · have hb : (z == y) = false := by simp [h]
    simp [specGet, List.lookup, hb, h]

/-! ## The invariant -/

structure Inv (r : Request) (c : WaveConfig) (b : Batch) (s : SpecSt) : Prop where
  sgprBlock : b.sgprBlock = c.sgprBlock
  vgprBlock : b.vgprBlock = c.vgprBlock
  vgprLanes : b.vgprLanes = c.vgprLanes
  wmask : b.wmask = ofU64 r.vgprWriteMask
  vsize : b.vfile.size = b.vkeys.size * b.lanes
  ssize : b.sfile.size = hdrCells + b.skeys.size
  get : ∀ y, b.get y = specGet r c s.w y
  error : b.error = s.error

/-- Both fail with the same reason, or both succeed in related states. -/
def RelE {α β ε : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e'
  | _, _ => False

variable {r : Request} {c : WaveConfig} {b : Batch} {s : SpecSt}

theorem inB_eq (h : Inv r c b s) (y : Cell) : b.inB y = decide (y.InBounds c) := by
  cases y <;> simp [Batch.inB, Cell.InBounds, h.sgprBlock, h.vgprBlock, h.vgprLanes]

theorem read_eq (h : Inv r c b s) (x : Loc) : b.read r c x = specRead r c s.w x := by
  cases x <;> simp [Batch.read, specRead, h.get, h.wmask, loc?]

theorem inv_setV (h : Inv r c b s) {y : Cell} {i : Nat} (hin : b.inB y = true)
    (hs : slotOf b y = some (.inl i)) (e : Nat) (nv : BitVec 32) :
    Inv r c (b.setV i e nv) { s with w := (y, nv) :: s.w } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := setV_fields b i e nv
  have hi := slot_inl_lt b h.vsize hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact h.sgprBlock
  · rw [h3]; exact h.vgprBlock
  · rw [h4]; exact h.vgprLanes
  · rw [h7]; exact h.wmask
  · rw [h8, h5, h1]; simp [h.vsize]
  · rw [h9, h6]; exact h.ssize
  · intro z
    rw [get_eq, viaSlot_setV b i e nv hi, specGet_cons]
    by_cases hzy : z = y
    · subst hzy; simp [hin, hs]
    · have : ¬ (b.inB z = true ∧ slotOf b z = some (.inl i)) := fun ⟨_, hz⟩ =>
        hzy (slotOf_inj b hz hs)
      simp only [this, hzy, ite_false, ← get_eq, h.get]
  · rw [h11]; exact h.error

theorem inv_setS (h : Inv r c b s) {y : Cell} {t : Nat} (hin : b.inB y = true)
    (hs : slotOf b y = some (.inr t)) (f : Nat) (u : WUnit) (nv : BitVec 32) :
    Inv r c (b.setS t f u nv) { s with w := (y, nv) :: s.w } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := setS_fields b t f u nv
  have ht := slot_inr_lt b h.ssize hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact h.sgprBlock
  · rw [h3]; exact h.vgprBlock
  · rw [h4]; exact h.vgprLanes
  · rw [h7]; exact h.wmask
  · rw [h8, h5, h1]; exact h.vsize
  · rw [h9, h6]; simp [h.ssize]
  · intro z
    rw [get_eq, viaSlot_setS b t f u nv ht, specGet_cons]
    by_cases hzy : z = y
    · subst hzy; simp [hin, hs]
    · have : ¬ (b.inB z = true ∧ slotOf b z = some (.inr t)) := fun ⟨_, hz⟩ =>
        hzy (slotOf_inj b hz hs)
      simp only [this, hzy, ite_false, ← get_eq, h.get]
  · rw [h11]; exact h.error

theorem inv_over (h : Inv r c b s) {y : Cell} (hin : b.inB y = true) (hs : slotOf b y = none)
    (nv : BitVec 32) (log : Array WUnit) :
    Inv r c { b with over := (y, nv) :: b.over, log := log } { s with w := (y, nv) :: s.w } := by
  refine ⟨h.sgprBlock, h.vgprBlock, h.vgprLanes, h.wmask, h.vsize, h.ssize, ?_, h.error⟩
  intro z
  rw [get_eq, viaSlot_over b y nv log z, specGet_cons]
  by_cases hzy : z = y
  · subst hzy; simp [hin, hs]
  · simp only [hzy, and_false, ite_false, ← get_eq, h.get]

theorem put_inv (h : Inv r c b s) (y : Cell) (m v : BitVec 32) :
    RelE (Inv r c) (b.put y m v) (specPut r c s y m v) := by
  have hib := inB_eq h y
  by_cases hy : y.InBounds c
  · have hin : b.inB y = true := by simp [hib, hy]
    have hg := h.get y
    rw [get_eq] at hg
    unfold specPut
    simp only [hy, ite_true]
    cases hs : slotOf b y with
    | some k =>
      cases k with
      | inl i =>
        obtain ⟨e, he⟩ := put_inl b y m v i hin hs
        have hv : specGet r c s.w y = some (b.vfile.getD i 0) := by
          rw [← hg]; simp [viaSlot, hin, hs]
        rw [he, hv]
        exact inv_setV h hin hs e _
      | inr t =>
        obtain ⟨f, u, he⟩ := put_inr b y m v t hin hs
        have hv : specGet r c s.w y = some (b.sfile.getD t 0) := by
          rw [← hg]; simp [viaSlot, hin, hs]
        rw [he, hv]
        exact inv_setS h hin hs f u _
    | none =>
      rw [put_none b y m v hin hs]
      have hv : specGet r c s.w y = b.over.lookup y := by
        rw [← hg]; simp [viaSlot, hin, hs]
      rw [hv]
      unfold Batch.putOver
      cases ho : b.over.lookup y with
      | some o => exact inv_over h hin hs _ b.log
      | none =>
        by_cases hm : (m == BitVec.allOnes 32) = true
        · simp only [hm, ite_true]; exact inv_over h hin hs _ _
        · simp only [hm]; rfl
  · have hin : b.inB y = false := by simp [hib, hy]
    rw [put_out b y m v hin]
    unfold specPut
    simp only [hy, ite_false]
    exact h

/-- Related runs: the same failure, or related final states with the same effects. -/
def RelRun (r : Request) (c : WaveConfig) :
    Except Stop (Batch × Fx) → Except Stop (SpecSt × Fx) → Prop :=
  RelE fun p q => Inv r c p.1 q.1 ∧ p.2 = q.2

theorem runBatch_rel (body : Body) :
    ∀ b s, Inv r c b s → RelRun r c (runBatch r c body b) (runSpec r c body s) := by
  induction body with
  | done res =>
    intro b s h
    cases res <;> simp [runBatch, runSpec, RelRun, RelE, h]
  | get x k ih =>
    intro b s h
    simp only [runBatch, runSpec]
    rw [read_eq h x]
    cases specRead r c s.w x with
    | none => simp [RelRun, RelE]
    | some v => exact ih v b s h
  | put w k ih =>
    intro b s h
    cases w with
    | bits y m v =>
      simp only [runBatch, runSpec]
      have hp := put_inv h y m v
      cases hb : b.put y m v <;> cases hs : specPut r c s y m v <;>
        simp only [hb, hs, RelE] at hp ⊢
      · simp [RelRun, RelE, hp]
      · exact ih _ _ hp
    | error e => exact ih _ _ { h with error := rfl }
    | clearError => exact ih _ _ { h with error := rfl }

/-! ## The request's batch -/

theorem getD_append_size {α : Type} (a s : Array α) (e : Nat) (d : α) :
    (a ++ s).getD (a.size + e) d = s.getD e d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right]

theorem getD_append_lt {α : Type} (a s : Array α) (k : Nat) (d : α) (hk : k < a.size) :
    (a ++ s).getD k d = a.getD k d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hk]

theorem inB_ofRequest (r : Request) (c : WaveConfig) (y : Cell) :
    (Batch.ofRequest r c).inB y = decide (y.InBounds c) := by
  have h1 : (Batch.ofRequest r c).sgprBlock = c.sgprBlock := rfl
  have h2 : (Batch.ofRequest r c).vgprBlock = c.vgprBlock := rfl
  have h3 : (Batch.ofRequest r c).vgprLanes = c.vgprLanes := rfl
  cases y <;> simp [Batch.inB, Cell.InBounds, h1, h2, h3]

/-- The batch holds the request: a cell's batch value is its request value (`cell?`, wire
version 3's per-read lookup), `none` exactly for a register outside the batch. -/
theorem get_ofRequest (r : Request) (c : WaveConfig) (y : Cell) :
    (Batch.ofRequest r c).get y = cell? r c y := by
  have hs (e : Nat) := getD_append_size
    #[lo r.exec, hi r.exec, lo r.vcc, hi r.vcc, lo r.flatScratch, hi r.flatScratch,
      r.m0.toBitVec, r.status.toBitVec, r.mode.toBitVec, r.trapsts.toBitVec, lo r.pc, hi r.pc]
    r.sdata e 0
  unfold Batch.get cell?
  rw [inB_ofRequest]
  by_cases hy : y.InBounds c
  · simp only [hy, decide_true, ite_true, not_true_eq_false, ite_false]
    cases y with
    | vgpr u l =>
      simp only [Batch.ofRequest, vcell?, List.lookup]
      by_cases hl : l < r.waveSize <;> by_cases he : findKey r.vkeys u < r.vkeys.size <;>
        simp [hl, he]
    | sgpr i =>
      simp only [Batch.ofRequest, scell?, List.lookup]
      by_cases he : findKey r.skeys (sgprKey i) < r.skeys.size
      · simp only [he, ite_true]; exact congrArg some (hs _)
      · simp [he]
    | ttmp i =>
      simp only [Batch.ofRequest, scell?, List.lookup]
      by_cases he : findKey r.skeys (ttmpKey i) < r.skeys.size
      · simp only [he, ite_true]; exact congrArg some (hs _)
      · simp [he]
    | _ =>
      simp only [Batch.ofRequest, hdrSlot]
      rw [getD_append_lt _ _ _ _ (by simp)]
      rfl
  · simp [hy]

/-- Every read of the request's batch is the request's read (`loc?`). -/
theorem read_ofRequest (r : Request) (c : WaveConfig) (x : Loc) :
    (Batch.ofRequest r c).read r c x = loc? r c x := by
  cases x <;> first | rfl | simp [Batch.read, loc?, get_ofRequest]

theorem inv_ofRequest {r : Request} (c : WaveConfig) (hwf : r.WF) :
    Inv r c (Batch.ofRequest r c) {} := by
  refine ⟨rfl, rfl, rfl, rfl, hwf.1, ?_, ?_, rfl⟩
  · simp [Batch.ofRequest, hwf.2, hdrCells]
  · intro y; rw [get_ofRequest]; simp [specGet]

/-- **The batch run is the reference run.** On a well-formed request, a body run on the batch
(`runBatch`) and the reference run (`runSpec`: every read of a cell is its request value
`cell?` unless the body wrote it, every other read `loc?`) stop for the same reason, or end in
states that hold the same value for every cell, with the same execution error and the same other
effects. In particular a read outside the batch is a batch miss in both (`Stop.miss`). -/
theorem runBatch_eq_spec {r : Request} (c : WaveConfig) (hwf : r.WF) (body : Body) :
    RelRun r c (runBatch r c body (Batch.ofRequest r c)) (runSpec r c body {}) :=
  runBatch_rel body _ _ (inv_ofRequest c hwf)

/-- Both runs stop for the same reason. -/
theorem runBatch_stop {r : Request} (c : WaveConfig) (hwf : r.WF) (body : Body) (e : Stop) :
    runBatch r c body (Batch.ofRequest r c) = .error e ↔ runSpec r c body {} = .error e := by
  have h := runBatch_eq_spec c hwf body
  revert h
  cases runBatch r c body (Batch.ofRequest r c) <;> cases runSpec r c body {} <;>
    simp [RelRun, RelE] <;> intro h <;> simp [h]

/-- A batch miss answers a flagged model gap: the adapter runs the native callback and counts
`batch_miss`. -/
theorem replyOf_miss (detail why : String) :
    replyOf detail (.error (.miss why)) =
      { status := .modelGap, detail := why, batchMiss := true } :=
  rfl

/-! ## The production path -/

theorem runBatch_writes (r : Request) (c : WaveConfig) (fx : Fx) :
    ∀ (ws : List Operand.Write) (b : Batch),
      runBatch r c (ws.foldr (fun w k => .put w k) (.done (.ok fx))) b =
        match Cdna4.putAll b ws with
        | .ok b => .ok (b, fx)
        | .error why => .error (.miss why)
  | [], b => by simp [runBatch, Cdna4.putAll]
  | .bits y m v :: ws, b => by
    simp only [List.foldr, runBatch, Cdna4.putAll]
    cases b.put y m v with
    | ok b => exact runBatch_writes r c fx ws b
    | error why => rfl
  | .error e :: ws, b => by
    simp only [List.foldr, runBatch, Cdna4.putAll]
    exact runBatch_writes r c fx ws _
  | .clearError :: ws, b => by
    simp only [List.foldr, runBatch, Cdna4.putAll]
    exact runBatch_writes r c fx ws _

theorem runExecRd_eq (r : Request) (c : WaveConfig) :
    ∀ (t : Rd (Except RjIsa.Exec.Gap RjIsa.Exec.Result)) (b : Batch),
      Cdna4.runExecRd r c t b = runBatch r c (Cdna4.ofExec.go t) b
  | .pure (.error g), b => by simp [Cdna4.runExecRd, Cdna4.ofExec.go, Body.gap, runBatch]
  | .pure (.ok res), b => by
    simp only [Cdna4.runExecRd, Cdna4.ofExec.go, Cdna4.fxOf,
      gt_iff_lt]
    by_cases he : maxEvents < res.events.length
    · simp [he, Body.gap, runBatch]
    · simp only [he, ite_false]
      cases RjIsaFfi.Mem.records res.mem with
      | ok mem => simp only [Body.ofEffWith]; rw [runBatch_writes]; rfl
      | error why => simp [Body.gap, runBatch]
  | .get x k, b => by
    simp only [Cdna4.runExecRd, Cdna4.ofExec.go, runBatch]
    cases b.read r c x with
    | some v => exact runExecRd_eq r c (k v) b
    | none => rfl

/-- **The production path is `execute` on `ofExec`**: running a form callback's read program on
the batch directly (`execExec`) answers exactly what the body of `ofExec` does. -/
theorem execExec_eq (r : Request) (c : WaveConfig) (body : RjIsa.Exec.Body) (detail : String) :
    Cdna4.execExec r c body detail = execute r c (Cdna4.ofExec body) detail := by
  simp only [Cdna4.execExec, execute, Cdna4.runExec, Cdna4.ofExec, runExecRd_eq]

/-- The production answer of a class is its handler's answer. -/
theorem formAnswer_eq (table : Nat → Option RjIsa.Exec.Cdna4.Form) (cls : Nat) :
    Cdna4.formAnswer table cls = Cdna4.handlerAnswer (Cdna4.formHandler table cls) := by
  funext req d
  simp only [Cdna4.formAnswer, Cdna4.handlerAnswer, Cdna4.formHandler]
  cases table cls with
  | some f => simp only [execExec_eq]
  | none => rfl

/-! ## The reference reply -/

/-- A unit of the reference reply: a header unit (`hdrUnit`) or a register (a VGPR with all its
lanes). -/
inductive RUnit where
  | hdr (k : Nat)
  | sgpr (i : Nat)
  | ttmp (i : Nat)
  | vgpr (u : Nat)
  deriving DecidableEq

/-- The reply unit of a cell. -/
def unitOf : Cell → RUnit
  | .sgpr i => .sgpr i
  | .ttmp i => .ttmp i
  | .vgpr u _ => .vgpr u
  | y => .hdr (hdrUnit (hdrSlot y))

/-- The reply units of writes `w` (newest first), in first-write order. -/
def units (w : List (Cell × BitVec 32)) : List RUnit :=
  w.foldr (fun (y, _) us => if us.contains (unitOf y) then us else us ++ [unitOf y]) []

/-- The reference write of a reply unit: every word as the reference state holds it, a VGPR's
written lanes as its lane mask (0 for a lane neither the request nor a write holds). -/
def specWrite (r : Request) (c : WaveConfig) (w : List (Cell × BitVec 32)) :
    RUnit → Except String Slice.Write
  | .hdr k =>
    let g (y : Cell) := w32 ((specGet r c w y).getD 0)
    let pairOf (kind : UInt8) (y0 y1 : Cell) : Slice.Write :=
      { kind, index := 0, width := 2, laneMask := 0, values := #[g y0, g y1] }
    let oneOf (kind : UInt8) (y : Cell) : Slice.Write :=
      { kind, index := 0, width := 1, laneMask := 0, values := #[g y] }
    .ok <| match k with
      | 0 => pairOf kExec .execLo .execHi
      | 1 => pairOf kVcc .vccLo .vccHi
      | 2 => pairOf kFlatScratch .flatScratchLo .flatScratchHi
      | 3 => oneOf kM0 .m0
      | 4 => oneOf kStatus .status
      | 5 => oneOf kMode .mode
      | 6 => oneOf kTrapsts .trapsts
      | _ => pairOf kPc .pcLo .pcHi
  | .sgpr i => .ok (Batch.one kSgpr i ((specGet r c w (.sgpr i)).getD 0))
  | .ttmp i => .ok (Batch.one kTtmp i ((specGet r c w (.ttmp i)).getD 0))
  | .vgpr u =>
    let outside := w.any fun (y, _) => match y with
      | .vgpr u' l => u' == u && l ≥ r.waveSize
      | _ => false
    if outside then .error (laneMiss r.waveSize) else
    let lanes := List.range r.waveSize
    let mask := lanes.foldl (fun m l =>
      if (w.lookup (.vgpr u l)).isSome then m ||| ((1 : UInt64) <<< l.toUInt64) else m) 0
    let (kind, n) := vgprKind u
    .ok { kind, index := n.toUInt16, width := 1, laneMask := mask,
          values := (lanes.map fun l => w32 ((specGet r c w (.vgpr u l)).getD 0)).toArray }

/-- The reference reply of a reference state (`Batch.reply`'s fields). -/
def specReply (r : Request) (c : WaveConfig) (s : SpecSt) (fx : Fx) (detail : String) :
    Except String Reply := do
  let ws ← (units s.w).mapM (specWrite r c s.w)
  let allowances ← allowances (fun y => s.w.lookup y) fx.allow
  return { status := .served, execError := (s.error.map errorCode).getD 0,
           causes := fx.causes.toNat.toUInt32, writes := ws.toArray, allowances,
           events := fx.events, mem := fx.mem, detail }

/-- The reference reply of a reference run (`replyOf`). -/
def specReplyOf (r : Request) (c : WaveConfig) (detail : String) :
    Except Stop (SpecSt × Fx) → Reply
  | .ok (s, fx) => match specReply r c s fx detail with
    | .ok reply => reply
    | .error why => { status := .modelGap, detail := why }
  | .error (.gap why) => { status := .modelGap, detail := why }
  | .error (.miss why) => { status := .modelGap, detail := why, batchMiss := true }

/-- The reference reply of a body on a request (`execute`). -/
def specExecute (r : Request) (c : WaveConfig) (body : Body) (detail : String := "") : Reply :=
  if r.WF then specReplyOf r c detail (runSpec r c body {}) else malformedBatch

end RjIsaFfi.BatchSpec
