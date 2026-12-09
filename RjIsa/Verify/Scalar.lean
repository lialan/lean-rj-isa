-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Glue.Salu
import RjIsa.Glue.MemScalar
import RjIsa.Glue.Sctrl

/-!
# Scalar operand lemmas shared by the families

The scalar-operand facts the U-SALU, U-SCTRL, U-VINT, U-VFP and U-MFMA lemmas use, stated once.

* Reads write nothing: `resolveSrcScalar64P_locs`, `readScalar64ExecP_locs`,
  `readScalar64P_locs` (the 32-bit ones are in `RjIsa.Verify.ExecPilot`).
* Scalar destinations write only scalar words: `ScalarCell` (an SGPR, a TTMP, EXEC, VCC,
  FLAT_SCRATCH or M0), `AllScalar`, and `resolveDstWriteP_scalar`, `resolveDstWrite64P_scalar`,
  `writeScalar32P_scalar`, `writeScalar64P_scalar` with the write helpers under them.
* The scalar register range ports agree: `RjIsa.Glue.Salu.scalarRegisterForSelector` and
  `resolveScalarStorageRange` (S_MOVREL) are `RjIsa.Glue.Mem`'s (the memory address helpers) up to
  the storage type (`scalarRegisterForSelector_salu`, `resolveScalarStorageRange_salu`);
  `RjIsa.Glue.Sctrl`'s are `RjIsa.Glue.Mem`'s, the storage range on selectors whose range fits
  32 bits (`scalarRegisterForSelector_sctrl`, `resolveScalarStorageRange_sctrl`).
-/

namespace RjIsa.Exec

open RjIsa.Operand

/-! ## Reads write no location -/

theorem resolveSrcScalar64P_locs (c : WaveConfig) (ev m0 : Nat) (g : Loc → BitVec 64) :
    writeSet ((resolveSrcScalar64P c ev m0).run g).2 = [] := by
  unfold resolveSrcScalar64P
  dsimp only
  simp only [run_ite, snd_ite, writeSet_ite, noW_run, invalidEncoding, Rd.run_pure', Rd.run_map,
    writeSet_nil, writeSet_error, ite_self, resolveSrcScalarP_locs]

theorem readScalar64ExecP_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readScalar64ExecP c o).run g).2 = [] := by
  unfold readScalar64ExecP
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact resolveSrcScalar64P_locs c o.ev _ g

theorem readScalar64P_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readScalar64P c o).run g).2 = [] := by
  unfold readScalar64P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · split
      · simp
      · exact readScalar64ExecP_locs c o g
  · exact readScalar64ExecP_locs c o g

/-! ## Scalar destinations -/

/-- A scalar storage word a scalar destination may name: an SGPR, a TTMP, EXEC, VCC,
FLAT_SCRATCH or M0 (never a VGPR, STATUS, MODE or TRAPSTS). -/
def ScalarCell : Loc → Prop
  | .cell (.sgpr _) | .cell (.ttmp _) | .cell .execLo | .cell .execHi | .cell .vccLo
  | .cell .vccHi | .cell .flatScratchLo | .cell .flatScratchHi | .cell .m0 => True
  | _ => False

/-- Every location written by `ws` is a scalar word. -/
def AllScalar (ws : List Write) : Prop := ∀ x ∈ writeSet ws, ScalarCell x

theorem AllScalar.nil : AllScalar [] := by intro x hx; simp at hx

theorem AllScalar.error (e : ExecError) : AllScalar [.error e] := by
  intro x hx; simp [Write.locs] at hx

theorem AllScalar.append {a b : List Write} (ha : AllScalar a) (hb : AllScalar b) :
    AllScalar (a ++ b) := by
  intro x hx
  rw [writeSet_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem AllScalar.ite (p : Prop) [Decidable p] {a b : List Write} (ha : AllScalar a)
    (hb : AllScalar b) : AllScalar (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem AllScalar.word {x : Cell} (hx : ScalarCell (.cell x)) (v : BitVec 32) :
    AllScalar [.word x v] := by
  intro y hy
  simp only [writeSet_cons, Write.word, Write.locs, writeSet_nil, List.append_nil,
    List.mem_singleton] at hy
  subst hy
  exact hx

theorem AllScalar.bits {x : Cell} (hx : ScalarCell (.cell x)) (m v : BitVec 32) :
    AllScalar [.bits x m v] := by
  intro y hy
  simp only [writeSet_cons, Write.locs, writeSet_nil, List.append_nil, List.mem_singleton] at hy
  subst hy
  exact hx

theorem AllScalar.cons {w : Write} {ws : List Write} (hw : AllScalar [w]) (hws : AllScalar ws) :
    AllScalar (w :: ws) := AllScalar.append hw hws

theorem scalarCell_vccCell (c : WaveConfig) (hi : Bool) : ScalarCell (.cell (c.vccCell hi)) := by
  unfold WaveConfig.vccCell
  split
  · exact trivial
  · split <;> exact trivial

theorem scalarCell_flatScratchCell (c : WaveConfig) (hi : Bool) :
    ScalarCell (.cell (c.flatScratchCell hi)) := by
  unfold WaveConfig.flatScratchCell
  split
  · exact trivial
  · split <;> exact trivial

theorem setVccRawW_scalar (c : WaveConfig) (v : BitVec 64) : AllScalar (setVccRawW c v) :=
  .cons (.word (scalarCell_vccCell c false) _) (.cons (.word (scalarCell_vccCell c true) _) .nil)

theorem setVccW_scalar (c : WaveConfig) (v : BitVec 64) : AllScalar (setVccW c v) := by
  unfold setVccW
  split
  · exact setVccRawW_scalar c v
  · exact .cons (.bits (scalarCell_vccCell c false) _ _)
      (.cons (.bits (scalarCell_vccCell c true) _ _) .nil)

theorem setExecW_scalar (c : WaveConfig) (v : BitVec 64) : AllScalar (setExecW c v) :=
  .cons (.bits (by exact trivial) _ _) (.cons (.bits (by exact trivial) _ _) .nil)

theorem writeExecW_scalar (v : BitVec 64) : AllScalar (writeExecW v) :=
  .cons (.word (by exact trivial) _) (.cons (.word (by exact trivial) _) .nil)

theorem setFlatScratchW_scalar (c : WaveConfig) (v : BitVec 64) :
    AllScalar (setFlatScratchW c v) :=
  .cons (.word (scalarCell_flatScratchCell c false) _)
    (.cons (.word (scalarCell_flatScratchCell c true) _) .nil)

theorem writeSgprW_scalar (c : WaveConfig) (reg : Nat) (v : BitVec 32) :
    AllScalar (writeSgprW c reg v) := by
  unfold writeSgprW
  exact .ite _ (.word (by exact trivial) _) .nil

theorem writeSgpr64W_scalar (c : WaveConfig) (reg : Nat) (v : BitVec 64) :
    AllScalar (writeSgpr64W c reg v) := by
  unfold writeSgpr64W
  exact .ite _ (.cons (.word (by exact trivial) _) (.word (by exact trivial) _)) .nil

theorem writeTtmpP_scalar (idx : Nat) (v : BitVec 32) (g : Loc → BitVec 64) :
    AllScalar ((writeTtmpP idx v).run g) := by
  simp only [writeTtmpP, Rd.run_bind, Rd.run_pure']
  exact .ite _ (.word (by exact trivial) _) .nil

theorem writeTtmp64P_scalar (idx : Nat) (v : BitVec 64) (g : Loc → BitVec 64) :
    AllScalar ((writeTtmp64P idx v).run g) := by
  simp only [writeTtmp64P, Rd.run_bind, Rd.run_pure']
  exact .ite _ (.cons (.word (by exact trivial) _) (.word (by exact trivial) _)) .nil

theorem resolveDstWriteP_scalar (c : WaveConfig) (ev : Nat) (v : BitVec 32) (m0 : Nat)
    (g : Loc → BitVec 64) : AllScalar ((resolveDstWriteP c ev v m0).run g) := by
  unfold resolveDstWriteP
  dsimp only
  simp only [run_ite, Rd.run_bind, Rd.run_pure']
  refine .ite _ (setFlatScratchW_scalar c _) (.ite _ (setFlatScratchW_scalar c _) (.ite _
    (.ite _ .nil (writeSgprW_scalar c _ _)) (.ite _ (setVccRawW_scalar c _) (.ite _
    (setVccRawW_scalar c _) (.ite _ (writeTtmpP_scalar _ _ g) (.ite _ .nil (.ite _
    (.word (by exact trivial) _) (.ite _ (.word (by exact trivial) _) (.ite _ (.word (by exact trivial) _)
    (.error _))))))))))

theorem resolveDstWrite64P_scalar (c : WaveConfig) (ev : Nat) (v : BitVec 64)
    (g : Loc → BitVec 64) : AllScalar ((resolveDstWrite64P c ev v).run g) := by
  unfold resolveDstWrite64P
  dsimp only
  simp only [run_ite, Rd.run_pure']
  refine .ite _ .nil (.ite _ (setFlatScratchW_scalar c _) (.ite _ (.ite _ .nil
    (writeSgpr64W_scalar c _ _)) (.ite _ (setVccRawW_scalar c _) (.ite _ (writeTtmp64P_scalar _ _ g)
    (.ite _ .nil (.ite _ (writeExecW_scalar _) (.error _)))))))

theorem writeScalar32P_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 32) (g : Loc → BitVec 64) :
    AllScalar ((writeScalar32P c o v).run g) := by
  have he : AllScalar ((writeScalarExecP c o v).run g) := by
    unfold writeScalarExecP
    split
    · exact .nil
    · exact resolveDstWriteP_scalar c _ _ _ g
  unfold writeScalar32P
  split
  · simp only [Rd.run_bind]
    split
    · split
      · exact .nil
      · exact he
    · exact he
  · exact he

theorem writeScalar64P_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 64) (g : Loc → BitVec 64) :
    AllScalar ((writeScalar64P c o v).run g) := by
  have he : AllScalar ((writeScalar64ExecP c o v).run g) := by
    unfold writeScalar64ExecP
    split
    · exact .nil
    · exact resolveDstWrite64P_scalar c _ _ g
  unfold writeScalar64P
  simp only [Rd.run_bind]
  split
  · split
    · exact .nil
    · exact he
  · exact he

/-! ## The scalar register range ports -/

/-- The SALU glue's register file of a memory-glue storage kind (the same seven files). -/
def Salu.Storage.ofMem : Mem.ScalarStorage → Salu.Storage
  | .sgpr => .sgpr
  | .flatScratch => .flatScratch
  | .vcc => .vcc
  | .ttmp => .ttmp
  | .m0 => .m0
  | .exec => .exec
  | .discard => .discard

theorem Salu.Storage.ofMem_inj {a b : Mem.ScalarStorage} :
    Salu.Storage.ofMem a = Salu.Storage.ofMem b ↔ a = b := by
  cases a <;> cases b <;> simp [Salu.Storage.ofMem]

/-- `RjIsa.Glue.Salu.scalarRegisterForSelector` is `RjIsa.Glue.Mem.scalarRegisterForSelector`'s
register file and index. -/
theorem scalarRegisterForSelector_salu (c : WaveConfig) (sel : Nat) :
    Glue.Salu.scalarRegisterForSelector c.family sel =
      (Glue.Mem.scalarRegisterForSelector c sel).map
        fun r => (Salu.Storage.ofMem r.storage, r.index) := by
  unfold Glue.Salu.scalarRegisterForSelector Glue.Mem.scalarRegisterForSelector
  simp only [apply_ite (Option.map _), Option.map_some, Option.map_none, Salu.Storage.ofMem]

/-- The two ports' check that the selectors after the first continue the range. -/
theorem contiguous_salu (c : WaveConfig) (sel count idx : Nat) (st : Mem.ScalarStorage) :
    ((List.range count).tail.all fun k => Glue.Salu.scalarRegisterForSelector c.family (sel + k) ==
      some (Salu.Storage.ofMem st, idx + k)) =
    ((List.drop 1 (List.range count)).all fun o =>
      match Glue.Mem.scalarRegisterForSelector c (sel + o) with
      | some cur => cur.storage == st && cur.index == idx + o
      | none => false) := by
  rw [List.drop_one]
  congr 1
  funext k
  rw [scalarRegisterForSelector_salu]
  cases Glue.Mem.scalarRegisterForSelector c (sel + k) with
  | none => rfl
  | some cur =>
    apply Bool.eq_iff_iff.2
    simp [Salu.Storage.ofMem_inj]

private theorem ite_not_true {α : Type} (b : Bool) (x y : α) :
    (if (!b) = true then x else y) = if b = true then y else x := by
  cases b <;> rfl

/-- `RjIsa.Glue.Salu.resolveScalarStorageRange` is `RjIsa.Glue.Mem.resolveScalarStorageRange`'s
register file and first index. -/
theorem resolveScalarStorageRange_salu (c : WaveConfig) (sel count : Nat) :
    Glue.Salu.resolveScalarStorageRange c sel count =
      (Glue.Mem.resolveScalarStorageRange c sel count).map
        fun r => (Salu.Storage.ofMem r.storage, r.index) := by
  unfold Glue.Salu.resolveScalarStorageRange Glue.Mem.resolveScalarStorageRange
  have hg : (count == 0 || count > 255 || sel > 2 ^ 32 - 1 - (count - 1)) =
      (count == 0 || count > 255 || sel + (count - 1) > 0xFFFFFFFF) := by
    by_cases h0 : count = 0
    · simp [h0]
    · by_cases h1 : count > 255
      · simp [h1]
      · have : (sel > 2 ^ 32 - 1 - (count - 1)) ↔ (sel + (count - 1) > 0xFFFFFFFF) := by omega
        simp [h1, this]
  rw [hg]
  split
  · rfl
  · rw [scalarRegisterForSelector_salu]
    cases hr : Glue.Mem.scalarRegisterForSelector c sel with
    | none => rfl
    | some r =>
      obtain ⟨st, idx, w⟩ := r
      simp only [Option.map_some, contiguous_salu]
      cases st <;> simp [Salu.Storage.ofMem, apply_ite (Option.map _), ite_not_true] <;> rfl

/-- `RjIsa.Glue.Sctrl.scalarRegisterForSelector` is `RjIsa.Glue.Mem.scalarRegisterForSelector`. -/
theorem scalarRegisterForSelector_sctrl (c : WaveConfig) (sel : Nat) :
    Glue.Sctrl.scalarRegisterForSelector c sel = Glue.Mem.scalarRegisterForSelector c sel := rfl

/-- `RjIsa.Glue.Sctrl.resolveScalarStorageRange` is `RjIsa.Glue.Mem.resolveScalarStorageRange` on a
range that fits 32-bit selectors (the SCTRL port omits that check). -/
theorem resolveScalarStorageRange_sctrl (c : WaveConfig) (sel count : Nat)
    (h : sel + (count - 1) ≤ 0xFFFFFFFF) :
    Glue.Sctrl.resolveScalarStorageRange c sel count =
      Glue.Mem.resolveScalarStorageRange c sel count := by
  unfold Glue.Sctrl.resolveScalarStorageRange Glue.Mem.resolveScalarStorageRange
  have : (sel + (count - 1) > 0xFFFFFFFF) = False := by simp; omega
  simp only [this, decide_false, Bool.or_false]
  rfl

end RjIsa.Exec
