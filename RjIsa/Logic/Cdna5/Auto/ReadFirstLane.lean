-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Movk

/-!
# Automated region proofs on gfx1250: `V_READFIRSTLANE_B32`

`v_readfirstlane_b32 sD, vA` (VOP1 and VOP3 encodings, `Glue.Cdna5.executeReadLane` with `first`)
reads source `vA` on the lowest EXEC lane, lane 0 for an empty EXEC (`execute_read_lane<true>`,
`firstActiveLane` of the entry), and writes the word to the scalar destination. The family takes
destinations `s0`-`s101` (`sdstOf?`; VCC_LO, M0, EXEC, TTMP and NULL destinations are refused) and
a source that is a VGPR, an SGPR or a constant (`SrcIs`):

* `firstLane e`: the glue's lane, the lowest set bit of `e` below 32, else 0 (`firstLane_lt`);
* `rfl_mirror`: the entry on the glue's frame returns the source word of that lane;
* `wRfl k a`: SGPR `k` gets `srcV s a (firstLane (execOf s))`; `instOk_rfl` is the family lemma.

An empty EXEC still writes `sD` (with lane 0 of the source), so `wRfl` writes on every wave.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP readLoc)

/-- The lane `execute_read_lane<true>` reads on EXEC `e`: the lowest set bit below 32, lane 0 for
an empty EXEC. -/
def firstLane (e : BitVec 64) : Nat :=
  if e == 0 then 0 else ((List.range 32).find? (e.getLsbD ·)).getD 0

theorem firstLane_lt (e : BitVec 64) : firstLane e < 32 := by
  unfold firstLane
  split
  · decide
  · cases h : (List.range 32).find? (e.getLsbD ·) with
    | none => decide
    | some l => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem find?_range_congr {p q : Nat → Bool} (h : ∀ i < 32, p i = q i) :
    (List.range 32).find? p = (List.range 32).find? q := by
  have key : ∀ ls : List Nat, (∀ i ∈ ls, i < 32) → ls.find? p = ls.find? q := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons a ls ih =>
      intro hls
      simp only [List.find?_cons, h a (hls a (List.mem_cons_self ..)),
        ih fun i hi => hls i (List.mem_cons_of_mem _ hi)]
  exact key _ fun i hi => List.mem_range.mp hi

/-- The entry's lane is the glue's. -/
theorem firstActiveLane_eq (e : BitVec 64) :
    RjArith.Lane.firstActiveLane (e.setWidth 32) = firstLane e := by
  unfold RjArith.Lane.firstActiveLane firstLane
  rw [find?_range_congr (q := (e.getLsbD ·)) fun i hi => setWidth_getLsbD hi]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    subst h
    decide
  · rfl

/-- The entry on the glue's frame: the source word of the first lane. -/
theorem rfl_mirror (e : BitVec 64) (v : BitVec 32) (he : e.toNat < 2 ^ 32) :
    RjArith.Api.rj_arith_v_readfirstlane_b32_w32 (frame32 cfg.arithmeticFlags 0 e
      [("a", lanes32 fun k => if k = firstLane e then v else 0)]) =
      .ok (RjArith.Lane.outWord 32 "d" v) := by
  simp only [frame32]
  frame_simp [RjArith.Api.rj_arith_v_readfirstlane_b32_w32, flags5, readExec32 he]
  have hl := firstLane_lt e
  simp [RjArith.Lane.readFirstLane, RjArith.Lane.noDppValidate, validate0, firstActiveLane_eq,
    RjArith.Vgpr.lane, vgprOf32, hl]
  rfl

theorem lo32_outMask_outWord (v : BitVec 32) :
    lo32 (outMask (RjArith.Lane.outWord 32 "d" v) "d") = v := by
  simp only [outMask, RjArith.Lane.outWord, RjArith.Output.mask, lo32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  omega

/-! ## The family -/

/-- `V_READFIRSTLANE_B32` of source `a` into SGPR `k`. -/
def wRfl (k : Nat) (a : SrcK) (s : WaveState cfg) : List Write :=
  [.word (.sgpr k) (srcV s a (firstLane (execOf s)))]

theorem plain_wRfl {k : Nat} (hk : k ≤ 101) (a : SrcK) (s : WaveState cfg) :
    PlainW (wRfl k a s) :=
  plainW_cons (okWrite_sgpr hk _) plainW_nil

section
variable {s : WaveState cfg}

/-- **The `V_READFIRSTLANE_B32` body.** -/
theorem exec_rfl (hb : s.vgprMsbMode = 0) {dst src : Opnd} {k : Nat} {a : SrcK}
    (hd : sdstOf? dst = some k) (ha : SrcIs src a) :
    (ExceptT.run (Glue.Cdna5.executeReadLane cfg true dst { o := src } 0 [])).run (readLoc s) =
      .ok { writes := wRfl k a s } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hfl : (if (execOf s == 0) = true then 0
      else ((List.range cfg.lanes).find? ((execOf s).getLsbD ·)).getD 0) = firstLane (execOf s) :=
    rfl
  have hsrc := laneSrc_srcIs hb ha (firstLane (execOf s))
  have hm := rfl_mirror (execOf s) (srcV s a (firstLane (execOf s))) (execOf_lt s)
  unfold Glue.Cdna5.executeReadLane
  have hsl : (srcLane32P cfg { o := src } (firstLane (execOf s))).run (readLoc s) =
      (srcV s a (firstLane (execOf s)), []) := hsrc
  simp only [run_bindX, run_liftRd, hex, ↓reduceIte, hfl, hsl, failed_nil,
    Bool.false_eq_true, callMirror_ok hm, writeScalar32P_sdst hd, lo32_outMask_outWord,
    List.nil_append, run_pureX]
  rfl

end

/-- **A `V_READFIRSTLANE_B32` instruction** (module docstring). -/
theorem instOk_rfl {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {dst src : Opnd} {kd : Nat} {a : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executeReadLane cfg true dst { o := src } 0 [])
    (hdst : sdstOf? dst = some kd) (ha : SrcIs src a) :
    InstOk b code k n (wRfl kd a) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_rfl hr.bank hdst ha))
    (plain_wRfl (sdstOf?_le hdst) a)

end RjIsa.Logic.Cdna5.Auto
