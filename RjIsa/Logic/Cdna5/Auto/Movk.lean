-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Salu

/-!
# Automated region proofs on gfx1250: `S_MOVK_I32`

`s_movk_i32 sD, simm16` (SOPK) is a generated SALU body (`Glue.Cdna5.Scalar.run`) whose spec is
outside the SALU shapes (`SShape`): its first local is the encoded 16-bit immediate (`In.enc16`,
the operand's encoding value, not a scalar read), and its entry `rj_arith_s_movk_i32`
sign-extends it (`RjArith.Scalar.movkI32`, `signedImmediate`). The family writes that word to the
destination SGPR `s0`-`s101` and nothing else (no SCC):

* `movkSpec sp`: the spec is `S_MOVK_I32`'s (no SCC guard, flags statements or EXEC argument; the
  locals `immediate`, `d`; `d` written to operand 1), decided on the instance;
* `mirror_movk`: on that frame the entry returns `movkI32` of the immediate;
* `movkI32_eq`: `movkI32 imm` is `imm.signExtend 32`;
* `wMovk k v`: SGPR `k` gets the word `v`; `instOk_movk` with `v` the sign-extended immediate of
  the instance (`movkI32 (BitVec.ofNat 16 ev) = v`, decided), so the closer reads the literal.

As in `instOk_salu`, the body is `runForm` with no crossing 64-bit selector number among the
operand encodings (decided): `runForm` also tests the immediate's value, so `s_movk_i32` with an
immediate of 105, 107, 123 or 127 (`scalarPairCrossesRegion`) runs `runUb` and is refused.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed readLoc)
open RjIsa.Exec.Cdna5.Salu (In Out opAt)

/-! ## The spec and the entry -/

/-- `S_MOVK_I32`'s spec (module docstring). -/
def movkSpec (sp : Exec.Cdna5.Salu.Spec) : Bool :=
  !sp.sccGuard && sp.flags.isEmpty && sp.execArg.isNone &&
    sp.ins == [.enc16 0, .zero] && sp.args == [("d", 1, 32), ("immediate", 0, 16)] &&
    sp.outs == [.scalar32 1 "d"]

theorem movkSpec_spec {sp : Exec.Cdna5.Salu.Spec} (h : movkSpec sp = true) :
    sp.sccGuard = false ∧ sp.flags = [] ∧ sp.execArg = none ∧ sp.ins = [.enc16 0, .zero] ∧
      sp.args = [("d", 1, 32), ("immediate", 0, 16)] ∧ sp.outs = [.scalar32 1 "d"] := by
  simp only [movkSpec, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨hg, hf⟩, hx⟩, hi⟩, ha⟩, ho⟩ := h
  exact ⟨hg, hf, hx, hi, ha, ho⟩

/-- `S_MOVK_I32`'s word: the immediate sign-extended to 32 bits. Proved bit by bit:
`RjArith.Scalar.signedImmediate_eq` closes it by `bv_decide`, whose native axiom
(`_native.bv_decide.ax_*`) is outside propext, Classical.choice and Quot.sound. -/
theorem movkI32_eq (imm : BitVec 16) : RjArith.Scalar.movkI32 imm = imm.signExtend 32 := by
  have hc : ∀ i < 32, (0xffff0000 : BitVec 32).getLsbD i = decide (16 ≤ i) := by decide
  have hk : ∀ j < 16, (0x8000 : BitVec 16).getLsbD j = decide (j = 15) := by decide
  have hb : (imm &&& (0x8000 : BitVec 16) != 0) = imm.getLsbD 15 := by
    cases h15 : imm.getLsbD 15
    · simp only [bne_eq_false_iff_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have h0 : (0 : BitVec 16).getLsbD j = false := by simp
      rw [BitVec.getLsbD_and, hk j hj, h0]
      by_cases hj15 : j = 15
      · subst hj15
        rw [h15, Bool.false_and]
      · simp [hj15]
    · simp only [bne_iff_ne, ne_eq]
      intro h0
      have := congrArg (fun x => x.getLsbD 15) h0
      simp only [BitVec.getLsbD_and, hk 15 (by omega), h15] at this
      simp at this
  unfold RjArith.Scalar.movkI32 RjArith.Scalar.signedImmediate
  rw [hb]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last]
  have hge : 16 ≤ i → imm.getLsbD i = false := fun h => BitVec.getLsbD_of_ge imm i h
  cases h15 : imm.getLsbD 15
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : (0 : BitVec 32).getLsbD i = false := by simp
    rw [hz, Bool.or_false]
    by_cases hi16 : i < 16
    · simp only [hi, hi16, decide_true, Bool.true_and, ↓reduceIte]
    · simp only [hi, hi16, decide_true, Bool.true_and, ↓reduceIte, hge (by omega)]
  · simp only [↓reduceIte]
    rw [hc i hi]
    by_cases hi16 : i < 16
    · have h' : ¬ 16 ≤ i := by omega
      simp only [hi, hi16, h', decide_true, decide_false, Bool.true_and, Bool.or_false,
        ↓reduceIte]
    · have h' : 16 ≤ i := by omega
      simp only [hi, hi16, h', decide_true, Bool.true_and, Bool.or_true, ↓reduceIte, hge h']

/-- The entry on `S_MOVK_I32`'s frame with the immediate `e`. -/
theorem mirror_movk (e : Nat) :
    RjArith.Api.rj_arith_s_movk_i32 (.complete cfg.arithmeticFlags (some 0) none
      [("d", .ofWord (0 : BitVec 32)), ("immediate", .ofWord (BitVec.ofNat 16 e))]) =
      .ok (RjArith.Scalar.out [.mask "d" (RjArith.Scalar.movkI32 (BitVec.ofNat 16 e))]) := by
  frame_simp [RjArith.Api.rj_arith_s_movk_i32, RjArith.Scalar.prologue, flags5, validate0]

/-! ## The family -/

/-- `S_MOVK_I32` into SGPR `k` with the sign-extended immediate `v`. -/
def wMovk (k : Nat) (v : BitVec 32) (_ : WaveState cfg) : List Write :=
  [.word (.sgpr k) v]

theorem plain_wMovk {k : Nat} (hk : k ≤ 101) (v : BitVec 32) (s : WaveState cfg) :
    PlainW (wMovk k v s) :=
  plainW_cons (okWrite_sgpr hk v) plainW_nil

theorem sdstOf?_le {o : Opnd} {k : Nat} (h : sdstOf? o = some k) : k ≤ 101 := by
  unfold sdstOf? at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  · cases h

/-- **The `S_MOVK_I32` body.** -/
theorem exec_movk {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd} {kd : Nat}
    (hsp : movkSpec sp = true) (hmir : sp.mirror = RjArith.Api.rj_arith_s_movk_i32)
    (hdst : sdstOf? (opAt ops 1) = some kd) (s : WaveState cfg) :
    (ExceptT.run (Glue.Cdna5.Scalar.run cfg sp ops)).run (readLoc s) =
      .ok { writes := wMovk kd (RjArith.Scalar.movkI32 (BitVec.ofNat 16 (opAt ops 0).ev)) s } := by
  obtain ⟨hg, hf, hx, hi, hargs, ho⟩ := movkSpec_spec hsp
  have hr : (Glue.Cdna5.Scalar.readIns cfg ops sp.ins).run (readLoc s) =
      ([BitVec.ofNat 64 ((opAt ops 0).ev % 2 ^ 16), 0], []) := by
    simp [hi, Glue.Cdna5.Scalar.readIns, Glue.Cdna5.Scalar.readIn, Rd.run_bind]
  have hfr : Glue.Cdna5.Scalar.frameOf cfg.arithmeticFlags sp
      [BitVec.ofNat 64 ((opAt ops 0).ev % 2 ^ 16), 0] =
      .complete cfg.arithmeticFlags (some 0) none
        [("d", .ofWord (0 : BitVec 32)),
          ("immediate", .ofWord (BitVec.ofNat 16 (opAt ops 0).ev))] := by
    have h16 : (opAt ops 0).ev % 65536 % 18446744073709551616 % 65536 =
        (opAt ops 0).ev % 65536 := by omega
    simp [Glue.Cdna5.Scalar.frameOf, hargs, hx, Exec.Cdna5.Salu.argNat, Exec.Cdna5.Salu.val,
      RjArith.Operand.ofWord, h16]
  have hm : sp.mirror (Glue.Cdna5.Scalar.frameOf cfg.arithmeticFlags sp
      [BitVec.ofNat 64 ((opAt ops 0).ev % 2 ^ 16), 0]) =
      .ok (RjArith.Scalar.out [.mask "d"
        (RjArith.Scalar.movkI32 (BitVec.ofNat 16 (opAt ops 0).ev))]) := by
    rw [hfr, hmir]
    exact mirror_movk _
  rw [run_salu hg hf hr hm, ho]
  simp [Glue.Cdna5.Scalar.writeOuts, Glue.Cdna5.Scalar.writeOut, Rd.run_bind,
    Exec.Cdna5.Salu.outVal, RjIsa.Exec.Salu.outNat?, RjArith.Scalar.out, RjArith.Output.mask,
    writeScalar32P_sdst hdst, wMovk]

/-- **An `S_MOVK_I32` instruction** (module docstring). -/
theorem instOk_movk {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd} {kd : Nat} {v : BitVec 32}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (hsp : movkSpec sp = true) (hmir : sp.mirror = RjArith.Api.rj_arith_s_movk_i32)
    (hdst : sdstOf? (opAt ops 1) = some kd)
    (hv : RjArith.Scalar.movkI32 (BitVec.ofNat 16 (opAt ops 0).ev) = v) :
    InstOk b code k n (wMovk kd v) :=
  instOk_of_body hp hk hs hd hsz
    (fun s _ => bodyRun_of_noTtmp hf hkern hn (by
      rw [hbody]
      unfold Glue.Cdna5.Scalar.runForm
      rw [hx]
      rw [← hv]
      exact exec_movk hsp hmir hdst s))
    (plain_wMovk (sdstOf?_le hdst) v)

end RjIsa.Logic.Cdna5.Auto
