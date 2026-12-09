-- SPDX-License-Identifier: MIT
import RjIsa.Verify.V5Glue
import RjIsa.Exec.Gen.Cdna4.Vfp3

/-!
# The functional spec of `execute_pair_move<Packed>` (gfx950)

`Glue.Vfp.pairMove cfg true mods dst a (some b)` is `V_PK_MOV_B32` (class 647,
`Gen.Cdna4.Vfp.vPkMovB32Vop3p`). On `WaveConfig.gfx950Full` with GPR indexing off, for VGPR-pair
operands `dst = v[d:d+1]`, `a = v[ra:ra+1]`, `b = v[rb:rb+1]` and controls `mods` among
`PK_LO_A_HIGH`, `PK_LO_B_HIGH` (`pairMove_spec`):

* an empty EXEC writes nothing;
* otherwise, on every lane of `EXEC & vgpr_write_mask`, `v[d]` receives `v[ra+1]` with
  `PK_LO_A_HIGH` and `v[ra]` without, and `v[d+1]` receives `v[rb+1]` with `PK_LO_B_HIGH` and
  `v[rb]` without (`pkMovVal`, both read before the write); no other cell is written, no FP
  status is reported, no event is raised.

The lane values come from the lean-rj-arith entry `rj_arith_v_pk_mov_b32_w64`
(`RjArith.Lane.pairMove`) on the glue's frame (`pkMov_frame`), not from a restatement.

Pieces: a VGPR-pair source reads `pack v[r+1] v[r]` in every lane (`readLane64_pair`,
`vin64_pair`); the destination takes the direct bulk store (`directBaseP_pair`), whose writes are
`regWords`; `readCell_regWords` reads them back lane by lane.
-/

set_option maxRecDepth 100000

namespace RjIsa.Verify.V5

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjIsa.Logic RjIsa.Logic.WavePilot

/-! ## Operands -/

/-- A VGPR-pair source `v[r:r+1]` read lane by lane. -/
structure VSrc64 (o : Opnd) (r : Nat) : Prop where
  del : o.delegate = none
  rv : o.readsValue = true
  off : resolvedVgprOffset o.type o.ev = some r
  remap : remappedValuSource cfg o r 2 = none
  range : validOperandVgprRange cfg r 2 = true
  own : ownsVgpr cfg r 2 = true

/-- A VGPR-pair destination `v[r:r+1]` eligible for the direct bulk store. -/
structure VDst64 (o : Opnd) (r : Nat) : Prop where
  size : o.size = 64
  cap : Glue.Vfp.simdCapable cfg o = true
  rv : o.readsValue = true
  off : resolvedVgprOffset o.type o.ev = some r
  own : ownsVgpr cfg r 2 = true

/-- A VGPR-pair source reads `pack v[r+1] v[r]`. -/
theorem readLane64_pair {s : WaveState cfg} (hg : s.gprIdxEn = false) {o : Opnd} {r : Nat}
    (h : VSrc64 o r) (l : Nat) :
    (readLane64P cfg o l).run (readLoc s) =
      (pack (s.readCell (.vgpr (r + 1) l)) (s.readCell (.vgpr r l)), []) := by
  simp only [readLane64P, simdVgprBaseP, h.del, Option.isSome_none, Bool.and_false, h.rv,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.off, Rd.run_bind, Rd.run_map,
    Examples.Pilot.gprIdx_off hg, h.remap, h.range, Bool.not_true, readLane64ExecP, noW,
    readVgpr64P, h.own, getCell_run, Rd.run_pure']

/-- The 64-bit lane loop over a source whose lane read is `f l` without writes. -/
theorem readLanes64With_uniform (rd : Nat → Rd (BitVec 64 × List Write)) (g : Loc → BitVec 64)
    (f : Nat → BitVec 64) (h : ∀ l, (rd l).run g = (f l, [])) (lanes : BitVec 64) :
    ∀ ls : List Nat, ((readLanes64With rd lanes ls).run g).2 = [] ∧
      ∀ k ∈ ls, lanes.getLsbD k = true → ((readLanes64With rd lanes ls).run g).1 k = f k
  | [] => ⟨rfl, by simp⟩
  | l :: ls => by
    obtain ⟨ih1, ih2⟩ := readLanes64With_uniform rd g f h lanes ls
    by_cases hl : lanes.getLsbD l = true
    · simp only [readLanes64With, Rd.run_bind, hl, ↓reduceIte, h, Rd.run_pure', ih1,
        List.nil_append, List.mem_cons]
      refine ⟨trivial, ?_⟩
      rintro k (rfl | hk) hkl
      · simp
      · by_cases hkl' : k = l
        · simp [hkl']
        · simp only [hkl', ↓reduceIte]; exact ih2 k hk hkl
    · simp only [readLanes64With, Rd.run_bind, hl, Bool.false_eq_true, ↓reduceIte,
        Rd.run_pure', ih1, List.nil_append, List.mem_cons]
      refine ⟨trivial, ?_⟩
      rintro k (rfl | hk) hkl
      · exact absurd hkl hl
      · by_cases hkl' : k = l
        · subst hkl'; exact absurd hkl hl
        · simp only [hkl', ↓reduceIte]; exact ih2 k hk hkl

/-- `VectorInput64` of a VGPR pair: no writes, and `pack v[r+1] v[r]` on every lane of the
mask. -/
theorem vin64_pair {s : WaveState cfg} (hg : s.gprIdxEn = false) {o : Opnd} {r : Nat}
    (h : VSrc64 o r) (exec : BitVec 64) :
    ∃ v, (Glue.Vfp.vin64 cfg o exec).run (readLoc s) = (v, []) ∧
      ∀ k < 64, exec.getLsbD k = true →
        v k = pack (s.readCell (.vgpr (r + 1) k)) (s.readCell (.vgpr r k)) := by
  by_cases he : exec = 0
  · refine ⟨fun _ => 0, by simp [Glue.Vfp.vin64, he], ?_⟩
    intro k _ hk
    simp [he] at hk
  · obtain ⟨h1, h2⟩ := readLanes64With_uniform (readLane64P cfg o) (readLoc s)
      (fun l => pack (s.readCell (.vgpr (r + 1) l)) (s.readCell (.vgpr r l)))
      (readLane64_pair hg h) exec (List.range 64)
    refine ⟨((readLanes64With (readLane64P cfg o) exec (List.range 64)).run
      (readLoc s)).1, ?_, fun k hk hl => h2 k (List.mem_range.2 hk) hl⟩
    have he' : (exec == 0) = false := by simpa using he
    simp only [Glue.Vfp.vin64, he', Bool.false_eq_true, ↓reduceIte]
    rw [← h1]

/-- A VGPR-pair destination takes the direct bulk store at its base. -/
theorem directBaseP_pair {s : WaveState cfg} (hg : s.gprIdxEn = false) {o : Opnd} {r : Nat}
    (h : VDst64 o r) : (Glue.Vfp.directBaseP cfg o 2).run (readLoc s) = some r := by
  have hb : (simdVgprBaseP cfg o true).run (readLoc s) = some r := by
    simp only [simdVgprBaseP, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.rv,
      h.off, Rd.run_map, Examples.Pilot.gprIdx_off hg]
  simp only [Glue.Vfp.directBaseP, h.size, h.cap, bne_self_eq_false, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, Rd.run_bind, hb, h.own, Rd.run_pure']

/-- `readRegsP` of two registers. -/
theorem readRegsP_two (base : Nat) (g : Loc → BitVec 64) :
    (readRegsP base 2).run g =
      [(readRegLanesP base (List.range 64)).run g,
       (readRegLanesP (base + 1) (List.range 64)).run g] := by
  simp only [readRegsP, Rd.run_bind, Rd.run_pure']

/-! ## The entry on the glue's frame -/

/-- `rj_arith_v_pk_mov_b32_w64` on the frame `publish` builds for a two-VGPR destination: the
arith lane function `RjArith.Lane.pairMove` on the destination's old words and the two pairs. -/
theorem pkMov_frame (flags mods m : BitVec 64) (d0 d1 : Nat → BitVec 32)
    (va vb : Nat → BitVec 64) :
    RjArith.Api.rj_arith_v_pk_mov_b32_w64 (RjArith.Frame.complete flags (some mods) (some m.toNat)
      [("d", vgprsOf [d0, d1]), ("a", pairOf va), ("b", pairOf vb),
       ("trapsts", .ofWord (0 : BitVec 32)), ("state", .ofWord (0 : BitVec 32)),
       ("mode", .ofWord mods)]) =
      RjArith.Lane.outRegs "d" <$> RjArith.Lane.pairMove true flags mods m
        #v[vgprOf d0, vgprOf d1]
        #v[vgprOf fun l => (va l).setWidth 32, vgprOf fun l => (va l).extractLsb' 32 32]
        #v[vgprOf fun l => (vb l).setWidth 32, vgprOf fun l => (vb l).extractLsb' 32 32] := by
  have hd : vgprsOf [d0, d1] = .ofVgprs #v[vgprOf d0, vgprOf d1] := by
    simp [vgprsOf, RjArith.Operand.ofVgprs]
  have ha : pairOf va = .ofVgprs
      #v[vgprOf fun l => (va l).setWidth 32, vgprOf fun l => (va l).extractLsb' 32 32] := by
    simp [pairOf, vgprsOf, RjArith.Operand.ofVgprs]
  have hb : pairOf vb = .ofVgprs
      #v[vgprOf fun l => (vb l).setWidth 32, vgprOf fun l => (vb l).extractLsb' 32 32] := by
    simp [pairOf, vgprsOf, RjArith.Operand.ofVgprs]
  rw [hd, ha, hb]
  frame_simp [RjArith.Api.rj_arith_v_pk_mov_b32_w64]

/-- The CU flags validate with no control bits. -/
theorem pkMov_validate :
    RjArith.validate (RjArith.resolveCompatibility cfg.arithmeticFlags RjArith.semStrict) 0 =
      .ok () := by
  rfl

theorem outLaneReg_outRegs (v : Vector (RjArith.Vgpr 64) 2) {r : Nat} (hr : r < 2) (l : Nat) :
    outLaneReg (RjArith.Lane.outRegs "d" v) "d" r l = (v[r]'hr).lane l := by
  simp [outLaneReg, outVgpr?, RjArith.Lane.outRegs, RjArith.MirrorOut.single,
    RjArith.OutOperand.exact, hr]

theorem setWidth_pack (h l : BitVec 32) : (pack h l).setWidth 32 = l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, getLsbD_pack]
  simp [hi]

theorem extract_pack (h l : BitVec 32) : (pack h l).extractLsb' 32 32 = h := hi32_pack h l

/-! ## The bulk store's writes -/

theorem regWords_congr (base : Nat) (lanes : BitVec 64) (f f' : Nat → Nat → BitVec 32)
    (regs : Nat) (h : ∀ r < regs, ∀ l < 64, lanes.getLsbD l = true → f r l = f' r l) :
    regWords base lanes f regs = regWords base lanes f' regs := by
  suffices hs : ∀ ls : List Nat, (∀ l ∈ ls, l < 64) →
      ls.flatMap (fun l => if lanes.getLsbD l then
        (List.range regs).map fun r => Write.word (.vgpr (base + r) l) (f r l) else []) =
      ls.flatMap (fun l => if lanes.getLsbD l then
        (List.range regs).map fun r => Write.word (.vgpr (base + r) l) (f' r l) else []) from
    hs _ fun l hl => List.mem_range.1 hl
  intro ls hls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons]
    rw [ih fun k hk => hls k (List.mem_cons_of_mem _ hk)]
    congr 1
    split
    · rename_i hm
      refine List.map_congr_left fun r hr => ?_
      rw [h r (List.mem_range.1 hr) l (hls l (List.mem_cons_self ..)) hm]
    · rfl

theorem regWords_zero (base : Nat) (f : Nat → Nat → BitVec 32) (regs : Nat) :
    regWords base 0 f regs = [] := by
  simp [regWords]

/-- The writes of `regWords` over the lanes `ls`. -/
def regWordsL (base : Nat) (lanes : BitVec 64) (val : Nat → Nat → BitVec 32) (regs : Nat)
    (ls : List Nat) : List Write :=
  ls.flatMap fun l =>
    if lanes.getLsbD l then (List.range regs).map fun r => .word (.vgpr (base + r) l) (val r l)
    else []

theorem mem_writeSet_regWordsL {base : Nat} {lanes : BitVec 64} {val : Nat → Nat → BitVec 32}
    {regs : Nat} {ls : List Nat} {x : Loc} (h : x ∈ writeSet (regWordsL base lanes val regs ls)) :
    ∃ r < regs, ∃ l ∈ ls, lanes.getLsbD l = true ∧ x = .cell (.vgpr (base + r) l) := by
  induction ls with
  | nil => simp [regWordsL, writeSet] at h
  | cons l ls ih =>
    have he : regWordsL base lanes val regs (l :: ls) =
        (if lanes.getLsbD l then (List.range regs).map fun r => .word (.vgpr (base + r) l) (val r l)
          else []) ++ regWordsL base lanes val regs ls := by
      simp [regWordsL]
    rw [he, writeSet_append, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i hm
        simp only [writeSet, List.flatMap_map, List.mem_flatMap, List.mem_range, Write.word,
          Write.locs, List.mem_singleton] at h
        obtain ⟨r, hr, rfl⟩ := h
        exact ⟨r, hr, l, List.mem_cons_self .., hm, rfl⟩
      · simp [writeSet] at h
    · obtain ⟨r, hr, k, hk, hm, rfl⟩ := ih h
      exact ⟨r, hr, k, List.mem_cons_of_mem _ hk, hm, rfl⟩

/-- A cell outside the stored lanes keeps its value. -/
theorem readCell_regWords_of (u : WaveState cfg) {base : Nat} {lanes : BitVec 64}
    {val : Nat → Nat → BitVec 32} {regs : Nat} {x : Cell}
    (hx : ∀ r < regs, ∀ l < 64, lanes.getLsbD l = true → x ≠ .vgpr (base + r) l) :
    (applyWrites u (regWords base lanes val regs)).readCell x = u.readCell x := by
  refine readCell_applyWrites fun h => ?_
  obtain ⟨r, hr, l, hl, hm, he⟩ := mem_writeSet_regWordsL (ls := List.range 64) h
  exact hx r hr l (List.mem_range.1 hl) hm (Loc.cell.inj he)

/-- Within one lane's block, register `r` reads its value. -/
theorem readCell_block (u : WaveState cfg) (base l : Nat) (val : Nat → Nat → BitVec 32) {r : Nat}
    (hb : base + r < cfg.vgprBlock) (hl : l < 64) :
    ∀ rs : List Nat, rs.Nodup → r ∈ rs →
      (applyWrites u (rs.map fun r => .word (.vgpr (base + r) l) (val r l))).readCell
        (.vgpr (base + r) l) = val r l
  | [], _, h => by cases h
  | k :: rs, hnd, h => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, applyWrites_cons]
    by_cases hk : k = r
    · subst hk
      rw [readCell_applyWrites]
      · rw [applyWrite_word]
        exact WaveState.readCell_writeCell_self _ (show Cell.InBounds cfg (.vgpr (base + k) l)
          from ⟨hb, hl⟩) _
      · intro hx
        simp only [writeSet, List.flatMap_map, List.mem_flatMap, Write.word, Write.locs,
          List.mem_singleton, Loc.cell.injEq, Cell.vgpr.injEq, and_true] at hx
        obtain ⟨k', hk', he⟩ := hx
        exact hnd.1 (by rw [show k' = k by omega] at hk'; exact hk')
    · have h' : r ∈ rs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hk
        · exact h
      exact readCell_block _ base l val hb hl rs hnd.2 h'

/-- Register `base + r` (`r < regs`) of a stored lane reads its value. -/
theorem readCell_regWordsL (u : WaveState cfg) (base : Nat) (lanes : BitVec 64)
    (val : Nat → Nat → BitVec 32) (regs : Nat) {r : Nat} (hr : r < regs)
    (hb : base + r < cfg.vgprBlock) :
    ∀ ls : List Nat, ls.Nodup → ∀ l ∈ ls, l < 64 → lanes.getLsbD l = true →
      (applyWrites u (regWordsL base lanes val regs ls)).readCell (.vgpr (base + r) l) = val r l
  | [], _, l, hl, _, _ => by cases hl
  | k :: ls, hnd, l, hl, h64, hm => by
    rw [List.nodup_cons] at hnd
    have he : regWordsL base lanes val regs (k :: ls) =
        (if lanes.getLsbD k then (List.range regs).map fun r => .word (.vgpr (base + r) k) (val r k)
          else []) ++ regWordsL base lanes val regs ls := by
      simp [regWordsL]
    rw [he, applyWrites_append]
    by_cases hkl : k = l
    · subst hkl
      rw [readCell_applyWrites]
      · simp only [hm, ↓reduceIte]
        exact readCell_block u base k val hb h64 _ List.nodup_range (List.mem_range.2 hr)
      · intro hx
        obtain ⟨_, _, k', hk', _, he⟩ := mem_writeSet_regWordsL hx
        simp only [Loc.cell.injEq, Cell.vgpr.injEq] at he
        exact hnd.1 (he.2 ▸ hk')
    · have hl' : l ∈ ls := by
        rcases List.mem_cons.1 hl with h | h
        · exact absurd h.symm hkl
        · exact h
      exact readCell_regWordsL _ base lanes val regs hr hb ls hnd.2 l hl' h64 hm

/-- Register `base + r` (`r < regs`), lane `l < 64`, after the bulk store. -/
theorem readCell_regWords (u : WaveState cfg) (base : Nat) (lanes : BitVec 64)
    (val : Nat → Nat → BitVec 32) (regs : Nat) {r : Nat} (hr : r < regs)
    (hb : base + r < cfg.vgprBlock) {l : Nat} (hl : l < 64) :
    (applyWrites u (regWords base lanes val regs)).readCell (.vgpr (base + r) l) =
      if lanes.getLsbD l then val r l else u.readCell (.vgpr (base + r) l) := by
  by_cases hm : lanes.getLsbD l = true
  · simp only [hm, ↓reduceIte]
    exact readCell_regWordsL u base lanes val regs hr hb _ List.nodup_range l
      (List.mem_range.2 hl) hl hm
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine readCell_regWords_of u fun r' _ l' _ hm' hx => ?_
    simp only [Cell.vgpr.injEq] at hx
    rw [← hx.2] at hm'
    exact hm hm'

/-- The bulk store writes only VGPR lanes. -/
theorem mem_writeSet_regWords {base : Nat} {lanes : BitVec 64} {val : Nat → Nat → BitVec 32}
    {regs : Nat} {x : Loc} (h : x ∈ writeSet (regWords base lanes val regs)) :
    ∃ r < regs, ∃ l < 64, lanes.getLsbD l = true ∧ x = .cell (.vgpr (base + r) l) := by
  obtain ⟨r, hr, l, hl, hm, he⟩ := mem_writeSet_regWordsL (ls := List.range 64) h
  exact ⟨r, hr, l, List.mem_range.1 hl, hm, he⟩

theorem failed_regWords (base : Nat) (lanes : BitVec 64) (val : Nat → Nat → BitVec 32)
    (regs : Nat) : failed (regWords base lanes val regs) = false := by
  simp only [failed, List.any_eq_false]
  intro w hw
  simp only [regWords, List.mem_flatMap, List.mem_range] at hw
  obtain ⟨l, -, hl⟩ := hw
  split at hl
  · simp only [List.mem_map] at hl
    obtain ⟨r, -, rfl⟩ := hl
    simp [Write.word, Write.isError]
  · simp at hl

/-! ## The spec -/

/-- The word `V_PK_MOV_B32` stores in register `r` (0: D0, 1: D1) of lane `l`: D0 from A's
high (`PK_LO_A_HIGH`) or low register, D1 from B's high (`PK_LO_B_HIGH`) or low register. -/
def pkMovVal (s : WaveState cfg) (mods : BitVec 64) (ra rb : Nat) (r l : Nat) : BitVec 32 :=
  if r = 0 then
    s.readCell (.vgpr (if mods &&& RjArith.pkLoAHigh != 0 then ra + 1 else ra) l)
  else
    s.readCell (.vgpr (if mods &&& RjArith.pkLoBHigh != 0 then rb + 1 else rb) l)

/-- VGPR-pair sources have no 64-bit source diagnostics: `Glue.Diag.lane64` reports only a scalar
pair that crosses a register region. -/
theorem vin64Ub_vsrc {a b : Opnd} {ra rb : Nat} (ha : VSrc64 a ra) (hb : VSrc64 b rb)
    (m : BitVec 64) : Glue.Vfp.vin64Ub cfg [a, b] m = [] := by
  simp [Glue.Vfp.vin64Ub, Glue.Diag.vector64, Glue.Diag.lane64, ha.off, hb.off]

/-- **The functional spec of `execute_pair_move<true>`** (`Glue.Vfp.pairMove`, `V_PK_MOV_B32`)
on gfx950 with GPR indexing off, VGPR-pair operands and controls among `PK_LO_A_HIGH`,
`PK_LO_B_HIGH`: the body succeeds without FP status or events (VGPR pairs have no 64-bit source
diagnostics, `vin64Ub_vsrc`), and its writes are the whole-word stores of `pkMovVal` to `v[d]`,
`v[d+1]` on the lanes of `EXEC & vgpr_write_mask` (none for an empty EXEC). -/
theorem pairMove_spec {s : WaveState cfg} (hg : s.gprIdxEn = false) (mods : BitVec 64)
    (hm : mods &&& ~~~(RjArith.pkLoAHigh ||| RjArith.pkLoBHigh) = 0) {dst a b : Opnd}
    {d ra rb : Nat} (hd : VDst64 dst d) (ha : VSrc64 a ra) (hb : VSrc64 b rb) :
    ∃ r, (ExceptT.run (Glue.Vfp.pairMove cfg true mods dst a (some b))).run (readLoc s) = .ok r ∧
      r.causes = 0 ∧ r.events = [] ∧
      r.writes = regWords d (s.execMask &&& s.vgprWriteMaskView) (pkMovVal s mods ra rb) 2 := by
  by_cases he : s.execMask = 0
  · refine ⟨{ writes := [] }, ?_, rfl, rfl, ?_⟩
    · simp only [Glue.Vfp.pairMove, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state,
        he, beq_self_eq_true, ↓reduceIte, run_pureX]
    · rw [he, zero_and64, regWords_zero]
  have he' : (s.execMask == 0) = false := by simpa using he
  obtain ⟨va, hva, hva'⟩ := vin64_pair hg ha s.execMask
  obtain ⟨vb, hvb, hvb'⟩ := vin64_pair hg hb s.execMask
  generalize hM : s.execMask &&& s.vgprWriteMaskView = M
  -- the entry's result on the lanes of `M`
  have hmir : ∀ d0 d1 : Nat → BitVec 32, ∃ v : Vector (RjArith.Vgpr 64) 2,
      RjArith.Api.rj_arith_v_pk_mov_b32_w64 (RjArith.Frame.complete cfg.arithmeticFlags (some mods)
        (some M.toNat)
        [("d", vgprsOf [d0, d1]), ("a", pairOf va), ("b", pairOf vb),
         ("trapsts", .ofWord (0 : BitVec 32)), ("state", .ofWord (0 : BitVec 32)),
         ("mode", .ofWord mods)]) = .ok (RjArith.Lane.outRegs "d" v) ∧
      ∀ r (hr : r < 2), ∀ l < 64, M.getLsbD l = true → (v[r]'hr).lane l = pkMovVal s mods ra rb r l := by
    intro d0 d1
    rw [pkMov_frame]
    have hval : RjArith.validate (RjArith.resolveCompatibility cfg.arithmeticFlags RjArith.semStrict)
        (mods &&& ~~~(RjArith.pkLoAHigh ||| RjArith.pkLoBHigh)) = .ok () := by
      rw [hm]
      exact pkMov_validate
    by_cases hM0 : M = 0
    · refine ⟨#v[vgprOf d0, vgprOf d1], ?_, fun r hr l _ hl => by simp [hM0] at hl⟩
      simp only [RjArith.Lane.pairMove, ↓reduceIte, hval, hM0, beq_self_eq_true,
        RjArith.Frame.ok_bind, pure, Except.pure, RjArith.Frame.ok_map]
    · have hM0' : (M == 0) = false := by simpa using hM0
      let A : Vector (RjArith.Vgpr 64) 2 :=
        #v[vgprOf fun l => (va l).setWidth 32, vgprOf fun l => (va l).extractLsb' 32 32]
      let B : Vector (RjArith.Vgpr 64) 2 :=
        #v[vgprOf fun l => (vb l).setWidth 32, vgprOf fun l => (vb l).extractLsb' 32 32]
      let low := if true && mods &&& RjArith.pkLoAHigh != 0 then A[1] else A[0]
      let high := if true then (if mods &&& RjArith.pkLoBHigh != 0 then B[1] else B[0]) else A[1]
      refine ⟨#v[RjArith.Vgpr.mapExec M (vgprOf d0) fun i => low[i],
        RjArith.Vgpr.mapExec M (vgprOf d1) fun i => high[i]], ?_, ?_⟩
      · simp only [RjArith.Lane.pairMove, ↓reduceIte, hval, hM0', Bool.false_eq_true,
          RjArith.Frame.ok_bind, pure, Except.pure, RjArith.Frame.ok_map]
        rfl
      · intro r hr l hl hml
        have hex : s.execMask.getLsbD l = true := by
          rw [← hM] at hml
          simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hml
          exact hml.1
        match r, hr with
        | 0, _ =>
          show (RjArith.Vgpr.mapExec M (vgprOf d0) fun i => low[i]).lane l = _
          rw [lane_mapExec M _ _ hl]
          simp only [hml, ↓reduceIte]
          by_cases hA : mods &&& RjArith.pkLoAHigh = 0
          · simp [low, A, pkMovVal, hA, vgprOf, hva' l hl hex, setWidth_pack]
          · have hA' : ¬ (mods &&& RjArith.pkLoAHigh = 0#64) := hA
            simp [low, A, pkMovVal, hA', vgprOf, hva' l hl hex, extract_pack]
        | 1, _ =>
          show (RjArith.Vgpr.mapExec M (vgprOf d1) fun i => high[i]).lane l = _
          rw [lane_mapExec M _ _ hl]
          simp only [hml, ↓reduceIte]
          by_cases hB : mods &&& RjArith.pkLoBHigh = 0
          · simp [high, B, pkMovVal, hB, vgprOf, hvb' l hl hex, setWidth_pack]
          · have hB' : ¬ (mods &&& RjArith.pkLoBHigh = 0#64) := hB
            simp [high, B, pkMovVal, hB', vgprOf, hvb' l hl hex, extract_pack]
  obtain ⟨v, hv, hvl⟩ := hmir ((readRegLanesP d (List.range 64)).run (readLoc s))
    ((readRegLanesP (d + 1) (List.range 64)).run (readLoc s))
  have hM' : M &&& s.vgprWriteMaskView = M := by rw [← hM, and_self_right]
  let ws := regWords d M (outLaneReg (RjArith.Lane.outRegs "d" v) "d") 2
  refine ⟨{ writes := ws, causes := 0, allow := allowOf (RjArith.Lane.outRegs "d" v) "d" ws d },
    ?_, rfl, rfl, ?_⟩
  · simp only [Glue.Vfp.pairMove, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state, he',
      Bool.false_eq_true, ↓reduceIte, hva, hvb, vgprWriteMaskP_run_state, Glue.Vfp.runCall,
      Glue.Diag.addEvents, Option.toList_some, vin64Ub_vsrc ha hb,
      failed, List.append_nil, List.any_nil, Glue.Vfp.publish, directBaseP_pair hg hd,
      readRegsP_two, hM, hM', invoke, Call.initD, Call.frame, List.nil_append,
      List.cons_append, callMirror, hv, run_pureX, Bool.false_and, beq_self_eq_true, ws]
    rw [and_self_right, hM]
  · exact regWords_congr _ _ _ _ _ fun r hr l hl hml => by
      rw [outLaneReg_outRegs v hr, hvl r hr l hl hml]

end RjIsa.Verify.V5
