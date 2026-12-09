-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintCompare

/-!
# Compare masks stay inside EXEC (unit U-VINT)

lean-rj-arith proves that every compare kernel returns a mask inside EXEC
(`RjArith.Int.compareWave64_le_exec`, `RjArith.Amdgpu.Compare.classifyWave64_le_exec`, ...), but
with `bv_decide`, whose native certificates isalint rejects. This module derives the Wave64 facts
the cdna4 compares need again, from the same kernel definitions and with bitwise rewriting only
(`andNot_zero_iff`), and lifts them to the five mirror families of `RjIsa.Exec.Vint.CmpMirror`:

* `cmpMirror_le_exec`: on a frame whose EXEC is `exec`, the mask `d` of a successful compare
  mirror is 0 on every lane outside `exec` (`d &&& ~~~exec = 0`).

Together with the commits (`RjIsa.Glue.runMaskCommit`, which replace whole registers in Wave64)
this says what rocjitsu writes for lanes outside EXEC: 0 (`RjIsa.Verify.ExecVint`).
-/

namespace RjIsa.Exec.VintMask

open RjArith

/-! ## Bitwise facts -/

theorem andNot_zero_iff {n : Nat} {x y : BitVec n} :
    x &&& ~~~y = 0 ↔ ∀ i, x.getLsbD i = true → y.getLsbD i = true := by
  constructor
  · intro h i hx
    have hi : i < n := BitVec.lt_of_getLsbD hx
    have h' := congrArg (fun z => z.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hx, hi, decide_true, Bool.true_and] at h'
    cases hy : y.getLsbD i
    · simp [hy] at h'
    · rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hx : x.getLsbD i
    · simp
    · simp [h i hx]

theorem and_andNot_self {n : Nat} (x e : BitVec n) : x &&& e &&& ~~~e = 0 := by
  rw [andNot_zero_iff]
  intro i h
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h
  exact h.2

theorem andNot_trans {n : Nat} {r e x : BitVec n} (h1 : r &&& ~~~e = 0) (h2 : e &&& ~~~x = 0) :
    r &&& ~~~x = 0 := by
  rw [andNot_zero_iff] at *
  exact fun i h => h2 i (h1 i h)

theorem zero_andNot {n : Nat} (e : BitVec n) : (0 : BitVec n) &&& ~~~e = 0 := by
  rw [andNot_zero_iff]
  intro i h
  simp at h

theorem self_andNot {n : Nat} (e : BitVec n) : e &&& ~~~e = 0 := by
  rw [andNot_zero_iff]
  exact fun _ h => h

/-- A Wave64 mask built from two half masks, each inside its EXEC half. -/
theorem halves_andNot (lo hi : BitVec 32) (exec : BitVec 64)
    (hl : lo &&& ~~~(execHalf exec 0) = 0) (hh : hi &&& ~~~(execHalf exec 1) = 0) :
    (hi ++ lo) &&& ~~~exec = 0 := by
  rw [andNot_zero_iff] at *
  intro i h
  rw [BitVec.getLsbD_append] at h
  by_cases hi32 : i < 32
  · simp only [hi32, ↓reduceIte] at h
    have h' := hl i h
    simp only [execHalf, BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and,
      Nat.mul_zero, Nat.zero_add] at h'
    exact h'
  · simp only [hi32, ↓reduceIte] at h
    have h' := hh (i - 32) h
    have e : 32 * 1 + (i - 32) = i := by omega
    simp only [execHalf, BitVec.getLsbD_extractLsb', e, Bool.and_eq_true] at h'
    exact h'.2

/-! ## DPP routing -/

theorem dpp16Source_exec_le (exec : BitVec 32) (inst : BitVec 64) (a : Vgpr 32) :
    (Dpp.dpp16Source exec inst a).2 &&& ~~~exec = 0 := by
  unfold Dpp.dpp16Source
  dsimp only
  rw [andNot_zero_iff]
  intro i h
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h
  exact h.1.1

theorem route_exec_le (exec : BitVec 32) (inst : BitVec 64) (a : Vgpr 32) :
    (Dpp.route exec inst a).2 &&& ~~~exec = 0 := by
  unfold Dpp.route
  split
  · exact self_andNot exec
  · exact dpp16Source_exec_le exec inst a

/-! ## Integer compares -/

theorem intCompareLanes_le_exec (w : Int.Width) (signed : Bool) (p : ComparePredicate)
    (mode : BitVec 64) (exec : BitVec 32) (a b : Vector (Vgpr 32) w.words) :
    Int.compareLanes w signed p mode exec a b &&& ~~~exec = 0 := by
  simp only [Int.compareLanes]
  exact and_andNot_self _ _

theorem intCompareWave32Body_le_exec (w : Int.Width) (signed : Bool) (p : ComparePredicate)
    (flags mode : BitVec 64) (exec : BitVec 32) (a b : Vector (Vgpr 32) w.words) (r : BitVec 32)
    (h : Int.compareWave32Body w signed p flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
    exact zero_andNot _
  · cases h
    exact intCompareLanes_le_exec ..

theorem intCompareWave32_le_exec (w : Int.Width) (signed : Bool) (p : ComparePredicate)
    (flags mode : BitVec 64) (exec : BitVec 32) (a b : Vector (Vgpr 32) w.words) (r : BitVec 32)
    (h : Int.compareWave32 w signed p flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  unfold Int.compareWave32 at h
  split at h
  · exact intCompareWave32Body_le_exec _ _ _ _ _ _ _ _ _ h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
    exact zero_andNot _
  · have hb := intCompareWave32Body_le_exec _ _ _ _ _ _ _ _ _ h
    exact andNot_trans hb (route_exec_le exec mode (a[0]'w.words_pos))

theorem intCompareWave64_le_exec (w : Int.Width) (signed : Bool) (p : ComparePredicate)
    (flags mode exec : BitVec 64) (a b : Vector (Vgpr 64) w.words) (r : BitVec 64)
    (h : Int.compareWave64 w signed p flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  unfold Int.compareWave64 at h
  split at h
  · obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
    cases h
    exact Int.compareSingleLane_le_exec ..
  · unfold Dpp.wave64Halves at h
    obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
    split at h
    · cases h
      exact zero_andNot _
    · obtain ⟨lo, hlo, h⟩ := RjArith.Except.bind_eq_ok h
      obtain ⟨hi, hhi, h⟩ := RjArith.Except.bind_eq_ok h
      cases h
      exact halves_andNot _ _ _ (intCompareWave32_le_exec _ _ _ _ _ _ _ _ _ hlo)
        (intCompareWave32_le_exec _ _ _ _ _ _ _ _ _ hhi)

/-! ## Class tests -/

theorem classifyLanes_le_exec (w : Int.Width) (mode : BitVec 64) (exec : BitVec 32)
    (a : Vector (Vgpr 32) w.words) (b : Vgpr 32) :
    Amdgpu.Compare.classifyLanes w mode exec a b &&& ~~~exec = 0 := by
  simp only [Amdgpu.Compare.classifyLanes]
  exact and_andNot_self _ _

theorem classifyWave32Body_le_exec (w : Int.Width) (flags mode : BitVec 64) (exec : BitVec 32)
    (a : Vector (Vgpr 32) w.words) (b : Vgpr 32) (r : BitVec 32)
    (h : Amdgpu.Compare.classifyWave32Body w flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.classifyWave32Body at h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
    exact zero_andNot _
  · cases h
    exact classifyLanes_le_exec ..

theorem classifyWave32_le_exec (w : Int.Width) (flags mode : BitVec 64) (exec : BitVec 32)
    (a : Vector (Vgpr 32) w.words) (b : Vgpr 32) (r : BitVec 32)
    (h : Amdgpu.Compare.classifyWave32 w flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.classifyWave32 at h
  split at h
  · exact classifyWave32Body_le_exec _ _ _ _ _ _ _ h
  · obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
    split at h
    · cases h
      exact zero_andNot _
    · have hb := classifyWave32Body_le_exec _ _ _ _ _ _ _ h
      exact andNot_trans hb (route_exec_le exec mode (a[0]'w.words_pos))

theorem classifyWave64_le_exec (w : Int.Width) (flags mode exec : BitVec 64)
    (a : Vector (Vgpr 64) w.words) (b : Vgpr 64) (r : BitVec 64)
    (h : Amdgpu.Compare.classifyWave64 w flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.classifyWave64 Dpp.wave64Halves at h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
    exact zero_andNot _
  · obtain ⟨lo, hlo, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨hi, hhi, h⟩ := RjArith.Except.bind_eq_ok h
    cases h
    exact halves_andNot _ _ _ (classifyWave32_le_exec _ _ _ _ _ _ _ hlo)
      (classifyWave32_le_exec _ _ _ _ _ _ _ hhi)

theorem classEntryWave64_le_exec (w : Int.Width) (flags mode exec : BitVec 64)
    (a : Vector (Vgpr 64) w.words) (b : Vgpr 64) (r : BitVec 64)
    (h : Amdgpu.Compare.classEntryWave64 w flags mode exec a b = .ok r) : r &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.classEntryWave64 at h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
  · exact classifyWave64_le_exec _ _ _ _ _ _ _ h

/-! ## Floating compares (gfx950) -/

theorem evaluateWave32Body_le_exec (w : Int.Width) (p : ComparePredicate)
    (g : Amdgpu.GuestFp) (report : Bool) (mode : BitVec 64) (exec : BitVec 32)
    (a b : Vector (Vgpr 32) w.words) (compat : Bool) :
    (Amdgpu.Compare.evaluateWave32Body w p g report mode exec a b compat).d &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.evaluateWave32Body
  split
  · exact zero_andNot _
  · exact and_andNot_self _ _

theorem evaluateWave32_le_exec (w : Int.Width) (p : ComparePredicate)
    (g : Amdgpu.GuestFp) (report : Bool) (mode : BitVec 64) (exec : BitVec 32)
    (a b : Vector (Vgpr 32) w.words) (compat : Bool) :
    (Amdgpu.Compare.evaluateWave32 w p g report mode exec a b compat).d &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.evaluateWave32
  split
  · exact zero_andNot _
  split
  · exact andNot_trans (evaluateWave32Body_le_exec ..) (route_exec_le exec mode (a[0]'w.words_pos))
  · exact evaluateWave32Body_le_exec ..

theorem fpCompareWave64_le_exec (w : Int.Width) (p : ComparePredicate)
    (flags mode exec : BitVec 64) (a b : Vector (Vgpr 64) w.words) (r : BitVec 64 × BitVec 32)
    (h : Amdgpu.Compare.compareWave64 w p flags mode exec a b = .ok r) : r.1 &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.compareWave64 at h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
    exact zero_andNot _
  · cases h
    have l := evaluateWave32_le_exec w p
      (Amdgpu.GuestFp.ofFlags (resolveCompatibility flags semStrict))
      (reportsFpStatus (resolveCompatibility flags semStrict)) (Dpp.halfWaveFlags mode 0)
      (execHalf exec 0) (a.map fun v => v.half 0) (b.map fun v => v.half 0)
      ((flags &&& semanticsMask == semCompatibility) && mode &&& aluClamp != 0)
    have k := evaluateWave32_le_exec w p
      (Amdgpu.GuestFp.ofFlags (resolveCompatibility flags semStrict))
      (reportsFpStatus (resolveCompatibility flags semStrict)) (Dpp.halfWaveFlags mode 1)
      (execHalf exec 1) (a.map fun v => v.half 1) (b.map fun v => v.half 1)
      ((flags &&& semanticsMask == semCompatibility) && mode &&& aluClamp != 0)
    exact halves_andNot _ _ _ l k

theorem compareGfx950Wave64_le_exec (w : Int.Width) (p : ComparePredicate)
    (flags mode exec : BitVec 64) (a b : Vector (Vgpr 64) w.words) (r : BitVec 64 × BitVec 32)
    (h : Amdgpu.Compare.compareGfx950Wave64 w p flags mode exec a b = .ok r) :
    r.1 &&& ~~~exec = 0 :=
  fpCompareWave64_le_exec _ _ _ _ _ _ _ _ h

/-! ## Constant compares -/

theorem constantCompareWave64_le_exec (value : Bool) (w : Int.Width) (floating : Bool)
    (flags mode exec r : BitVec 64)
    (h : Amdgpu.Compare.constantCompareWave64 value w floating flags mode exec = .ok r) :
    r &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.constantCompareWave64 at h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  split at h
  · cases h
    exact zero_andNot _
  split at h
  · cases h
    exact halves_andNot _ _ _ (dpp16Source_exec_le ..) (dpp16Source_exec_le ..)
  · cases h
    exact self_andNot _

theorem constantEntryWave64_le_exec (value : Bool) (w : Int.Width) (floating : Bool)
    (flags mode exec r : BitVec 64)
    (h : Amdgpu.Compare.constantEntryWave64 value w floating flags mode exec = .ok r) :
    r &&& ~~~exec = 0 := by
  unfold Amdgpu.Compare.constantEntryWave64 at h
  obtain ⟨_, _, h⟩ := RjArith.Except.bind_eq_ok h
  exact constantCompareWave64_le_exec _ _ _ _ _ _ _ h

theorem constantGfx950Wave64_le_exec (value : Bool) (w : Int.Width) (flags mode exec : BitVec 64)
    (a b : Vector (Vgpr 64) w.words) (r : BitVec 64 × BitVec 32)
    (h : Amdgpu.Compare.constantGfx950Wave64 value w flags mode exec a b = .ok r) :
    r.1 &&& ~~~exec = 0 :=
  (Amdgpu.Compare.constantGfx950_spec _ _ _ _
    (fun _ _ hd => constantEntryWave64_le_exec _ _ _ _ _ _ _ hd) _ h).1

/-! ## Mirrors -/

theorem map_eq_ok {ε α β : Type} {g : α → β} {x : _root_.Except ε α} {y : β}
    (h : g <$> x = .ok y) : ∃ a, x = .ok a ∧ g a = y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, _root_.Except.ok.inj h⟩

theorem outMask_maskOut (d : BitVec 64) : outMask (Api.CompareInt.maskOut 64 d) "d" = d := by
  simp [outMask, Api.CompareInt.maskOut, MirrorOut.single, Output.mask]

theorem outMask_statusOut (d : BitVec 64) (s : BitVec 32) :
    outMask (Api.CompareFp.statusOut 64 d "trapsts" s) "d" = d := by
  simp [outMask, Api.CompareFp.statusOut, Output.mask]

open RjIsa.Exec.Vint in
/-- The mask `d` of a successful Wave64 compare mirror holds no lane outside the frame's EXEC. -/
theorem cmpMirror_le_exec (m : CmpMirror) (f : Frame) (exec : BitVec 64)
    (hx : f.exec 64 = .ok exec) (out : MirrorOut) (h : Glue.cmpMirror m f = .ok out) :
    outMask out "d" &&& ~~~exec = 0 := by
  cases m with
  | int w s p =>
    simp only [Glue.cmpMirror, Api.CompareInt.mirrorWave64] at h
    obtain ⟨d, hd, rfl⟩ := map_eq_ok h
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    obtain ⟨e, he, hd⟩ := RjArith.Except.bind_eq_ok hd
    rw [hx] at he
    cases he
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    rw [outMask_maskOut]
    exact intCompareWave64_le_exec _ _ _ _ _ _ _ _ _ hd
  | cls w =>
    simp only [Glue.cmpMirror, Api.CompareFp.classMirrorWave64] at h
    obtain ⟨d, hd, rfl⟩ := map_eq_ok h
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    obtain ⟨e, he, hd⟩ := RjArith.Except.bind_eq_ok hd
    rw [hx] at he
    cases he
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    rw [outMask_maskOut]
    exact classEntryWave64_le_exec _ _ _ _ _ _ _ hd
  | const v w =>
    simp only [Glue.cmpMirror, Api.CompareFp.constantMirrorWave64] at h
    obtain ⟨d, hd, rfl⟩ := map_eq_ok h
    obtain ⟨_, -, hd⟩ := RjArith.Except.bind_eq_ok hd
    obtain ⟨e, he, hd⟩ := RjArith.Except.bind_eq_ok hd
    rw [hx] at he
    cases he
    rw [outMask_maskOut]
    exact constantEntryWave64_le_exec _ _ _ _ _ _ _ hd
  | fp w p =>
    simp only [Glue.cmpMirror, Api.CompareFpArch.gfx950MirrorWave64] at h
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨e, he, h⟩ := RjArith.Except.bind_eq_ok h
    rw [hx] at he
    cases he
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨r, hr, h⟩ := RjArith.Except.bind_eq_ok h
    cases h
    rw [outMask_statusOut]
    exact compareGfx950Wave64_le_exec _ _ _ _ _ _ _ _ hr
  | fpConst v w =>
    simp only [Glue.cmpMirror, Api.CompareFpArch.gfx950ConstantMirrorWave64] at h
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨e, he, h⟩ := RjArith.Except.bind_eq_ok h
    rw [hx] at he
    cases he
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨_, -, h⟩ := RjArith.Except.bind_eq_ok h
    obtain ⟨r, hr, h⟩ := RjArith.Except.bind_eq_ok h
    cases h
    rw [outMask_statusOut]
    exact constantGfx950Wave64_le_exec _ _ _ _ _ _ _ _ hr

/-- The frames of the compare glue carry their EXEC. -/
theorem kernelFrame_exec (flags mods exec : BitVec 64) (ops : List (String × Operand)) :
    (kernelFrame flags mods exec ops).exec 64 = .ok exec :=
  Frame.exec_complete ..

end RjIsa.Exec.VintMask
