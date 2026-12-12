-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Lanes
import RjIsa.Logic.Cdna5.Auto.Vfp
import RjIsa.Glue.Cdna5.Vopd

/-!
# Automated region proofs on gfx1250: the VOPD family

The dual-issue class `VOPD` (class 0: VOPDXY, 2 or 3 words with a literal, and VOPD3) runs two
slots, X and Y (`Glue.Cdna5.Vopd.pair`): both read their sources from the pre-issue state, then
X's result is committed on the EXEC lanes of its destination, then Y's. This module takes the
pairs whose two slots are integer slots with a 32-bit VGPR destination:

* the slot entries (`RjArith.Api.Dual`) on the slot's call frame (`Exec.Cdna5.Vopd.call`: the
  CU flags, status word 0): `MirrorDU` (`v_dual_mov_b32`) and `MirrorDB` (two sources:
  `v_dual_add_nc_u32`, `_lshlrev_b32`, `_sub_nc_u32`, `_lshrrev_b32`, `_ashrrev_i32`,
  `_max_i32`, `_min_i32`, and `v_dual_bitop2_b32` under its truth table): on a nonempty EXEC the
  entry succeeds, leaves the status word 0, and its `d` is the lane function of the sources on
  the EXEC lanes. The lane functions are those of the VINT entries (`Auto.Lanes`; the RDNA-style
  slot entries resolve the CU flags to strict, as the VINT prologue does), `movL` (`src1` is not
  read) and `bitop2L` (`V_BITOP3_B32`'s lane with a zero third source);
* `SlotOk x r F a b`: slot `x` has a 32-bit VGPR destination `r` and, on a wave with VGPR-MSB mode
  0 and a nonempty EXEC, `runSlot` (status 0) reads its sources without writes and yields an
  output with status 0 whose `d` is `F` of the sources on the EXEC lanes. `slotOk_mov`,
  `slotOk_add`, ... give it from the slot's opcode, destination and sources (`SrcIs`: a VGPR, an
  SGPR `s0`-`s101`, an inline constant or the literal);
* `instOk_vopd`: the `InstOk` of a VOPD instruction whose two slots are `SlotOk` and whose
  operands pass the decode-time operand check (`invalidOperands` false: a bank conflict or too
  many scalar inputs is reported as undefined behaviour, an event the plain issue step does not
  take). Its writes are `wVopd`: X's lane writes on EXEC, then Y's, all sources read on the
  pre-issue state.

The slot's NEG bits (VOPD3) are not passed to the integer and move entries (`runSlot` gives them a
zero modifier word), so they do not matter here. Not taken: the FP slots (FMAC, FMAAK, FMAMK, the
FP32 and FP64 arithmetic: MODE-dependent flags and FP status), `v_dual_cndmask_b32` (VCC or an
SGPR lane mask) and the 64-bit slots.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP readLoc getCell)
open RjIsa.Exec.Cdna5.Vopd (Slot v32 statusOut dWord)
open RjIsa.Glue.Cdna5.Vopd (slots runSlot dualPair pair invalidOperands commit)

/-! ## Lane functions -/

/-- `v_dual_mov_b32`'s lane function: `src0` (the slot reads no `src1`). -/
def movL (a _ : BitVec 32) : BitVec 32 := a

/-- `v_dual_bitop2_b32`'s lane function under the truth table `t`: `V_BITOP3_B32`'s lane with a
zero third source (`rj_arith_v_dual_bitop2_b32_w32` binds `c` to zeros). -/
def bitop2L (t : BitVec 64) (a b : BitVec 32) : BitVec 32 := lane_bitop3_b32 t a b 0

/-! ## Slot entries -/

/-- The call frame of a slot entry (`Exec.Cdna5.Vopd.call`) under the modifier word `mods` and
EXEC `e`, with the shared status word 0. -/
def dualFrame (mods e : BitVec 64) (ops : List (String × RjArith.Operand)) : RjArith.Frame :=
  .complete cfg.arithmeticFlags (some mods) (some e.toNat)
    (ops ++ [("excp_flag_user", .ofWord (0 : BitVec 32))])

/-- A one-source slot entry (`v_dual_mov_b32`): on a nonempty Wave32 EXEC `e` it succeeds, leaves
the status word 0, and its `d` is `F a` on the EXEC lanes. -/
def MirrorDU (m : RjArith.Mirror) (F : BitVec 32 → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (a : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (dualFrame 0 e [("d", v32 fun _ => 0), ("a", v32 a)]) = .ok out ∧
      statusOut out 0 = 0 ∧ ∀ l < 32, e.getLsbD l = true → dWord out 0 l = F (a l)

/-- A two-source slot entry under the modifier word `mods`: on a nonempty Wave32 EXEC `e` it
succeeds, leaves the status word 0, and its `d` is `F a b` on the EXEC lanes. -/
def MirrorDB (m : RjArith.Mirror) (mods : BitVec 64) (F : BitVec 32 → BitVec 32 → BitVec 32) :
    Prop :=
  ∀ (e : BitVec 64) (a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (dualFrame mods e [("d", v32 fun _ => 0), ("a", v32 a), ("b", v32 b)]) = .ok out ∧
      statusOut out 0 = 0 ∧ ∀ l < 32, e.getLsbD l = true → dWord out 0 l = F (a l) (b l)

theorem dWord_zero (m : RjArith.MirrorOut) (l : Nat) : dWord m 0 l = outLane m "d" l := rfl

/-- An entry whose result is the integer VGPR `d` of `mapExec` with `F` on a zero `d`. -/
theorem mirrorDB_of {m : RjArith.Mirror} {mods : BitVec 64}
    {F : BitVec 32 → BitVec 32 → BitVec 32}
    (h : ∀ (e : BitVec 64) (a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
      m (dualFrame mods e [("d", v32 fun _ => 0), ("a", v32 a), ("b", v32 b)]) =
        .ok (RjArith.MirrorOut.vgpr "d" .int (RjArith.Vgpr.mapExec (e.setWidth 32)
          (vgprOf32 fun _ => 0) fun i => F ((vgprOf32 a)[i]) ((vgprOf32 b)[i])))) :
    MirrorDB m mods F := by
  intro e a b he hne
  refine ⟨_, h e a b he hne, rfl, fun l hl hel => ?_⟩
  rw [dWord_zero, outLane_vgprOut, lane_mapExec _ _ _ hl, setWidth_getLsbD hl, hel]
  simp [vgprOf32]

theorem flagsS : RjArith.resolveAndValidate
    (RjArith.resolveCompatibility cfg.arithmeticFlags RjArith.semStrict) RjArith.semStrict =
      .ok 0x20000#64 := rfl

theorem validS :
    RjArith.validateSemantics
      (RjArith.resolveCompatibility cfg.arithmeticFlags RjArith.semStrict) = .ok () := rfl

/-- Unfold the ordinary entry a slot entry forwards to, on the forwarded frame, down to its lane
function (`mirror_unfold` without the `frame32` step). -/
syntax "dual_unfold" "[" term,* "]" : tactic

macro_rules
  | `(tactic| dual_unfold [$ts,*]) => do
    let extra ← ts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let fin := extra.push (← `(Lean.Parser.Tactic.simpLemma| validate0))
    `(tactic| (
      frame_simp [$ts,*, RjArith.Api.IntegerArith.vop2, RjArith.Api.IntegerArith.vop3,
        RjArith.Api.IntegerArith.prologue, RjArith.Api.IntegerArith.modeWord,
        RjIsa.Logic.Examples.Cdna5.flags5, flagsS]
      simp only [RjArith.Int.Add.binary, RjArith.Int.Add.arithmetic, RjArith.Int.boolean,
        RjArith.Int.shift32, RjArith.Int.MinMax.binary, RjArith.Int.MinMax.minmax,
        RjArith.Int.bitop3, RjArith.Dpp.dispatch]
      simp [$fin,*]))

/-- `v_dual_mov_b32` (`rdna`: the CU flags resolved to strict, then `rj_arith_v_mov_b32_w32`). -/
theorem mirrorD_mov : MirrorDU RjArith.Api.rj_arith_v_dual_mov_b32_w32 id := by
  intro e a he hne
  refine ⟨RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 fun _ => 0)
    fun i => (vgprOf32 a)[i]), ?_, rfl, fun l hl hel => ?_⟩
  · rw [RjArith.Api.rj_arith_v_dual_mov_b32_w32_eq (dualFrame 0 e _) rfl validS]
    simp only [dualFrame, v32]
    frame_simp [RjArith.Api.rj_arith_v_mov_b32_w32, flagsS, readExec32 he]
    unfold RjArith.Lane.vMovB32 RjArith.Dpp.dispatch
    frame_simp [validate0]
    simp only [hne, ↓reduceIte, mw0]
    rfl
  · rw [dWord_zero, Examples.Cdna5.outLane_out1, lane_mapExec _ _ _ hl, setWidth_getLsbD hl, hel]
    simp [vgprOf32]

/-- `v_dual_add_nc_u32` (`rdna`, then `rj_arith_v_add_nc_u32_w32`). -/
theorem mirrorD_add : MirrorDB RjArith.Api.rj_arith_v_dual_add_nc_u32_w32 0 addNc := by
  refine mirrorDB_of fun e a b he hne => ?_
  rw [RjArith.Api.rj_arith_v_dual_add_nc_u32_w32_eq (dualFrame 0 e _) rfl validS]
  simp only [dualFrame, v32]
  dual_unfold [RjArith.Api.rj_arith_v_add_nc_u32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_lshlrev_b32` (`rdna`, then `rj_arith_v_lshlrev_b32_w32`). -/
theorem mirrorD_lshlrev :
    MirrorDB RjArith.Api.rj_arith_v_dual_lshlrev_b32_w32 0 lane_lshlrev_b32 := by
  refine mirrorDB_of fun e a b he hne => ?_
  rw [RjArith.Api.rj_arith_v_dual_lshlrev_b32_w32_eq (dualFrame 0 e _) rfl validS]
  simp only [dualFrame, v32]
  dual_unfold [RjArith.Api.rj_arith_v_lshlrev_b32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_sub_nc_u32` (`gfx1250`, then `rj_arith_v_sub_nc_u32_w32`). -/
theorem mirrorD_sub : MirrorDB RjArith.Api.rj_arith_v_dual_sub_nc_u32_w32 0 lane_sub_nc_u32 := by
  refine mirrorDB_of fun e a b he hne => ?_
  rw [RjArith.Api.rj_arith_v_dual_sub_nc_u32_w32_eq (dualFrame 0 e _) 0 rfl (by decide)]
  simp only [dualFrame, v32]
  dual_unfold [RjArith.Api.rj_arith_v_sub_nc_u32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_lshrrev_b32` (`gfx1250`, then `rj_arith_v_lshrrev_b32_w32`). -/
theorem mirrorD_lshrrev :
    MirrorDB RjArith.Api.rj_arith_v_dual_lshrrev_b32_w32 0 lane_lshrrev_b32 := by
  refine mirrorDB_of fun e a b he hne => ?_
  rw [RjArith.Api.rj_arith_v_dual_lshrrev_b32_w32_eq (dualFrame 0 e _) 0 rfl (by decide)]
  simp only [dualFrame, v32]
  dual_unfold [RjArith.Api.rj_arith_v_lshrrev_b32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_ashrrev_i32` (`gfx1250`, then `rj_arith_v_ashrrev_i32_w32`). -/
theorem mirrorD_ashrrev :
    MirrorDB RjArith.Api.rj_arith_v_dual_ashrrev_i32_w32 0 lane_ashrrev_i32 := by
  refine mirrorDB_of fun e a b he hne => ?_
  rw [RjArith.Api.rj_arith_v_dual_ashrrev_i32_w32_eq (dualFrame 0 e _) 0 rfl (by decide)]
  simp only [dualFrame, v32]
  dual_unfold [RjArith.Api.rj_arith_v_ashrrev_i32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_max_i32` (`gfx1250`, the controls as `rj_arith_v_max_i32_w32`'s `mode`). -/
theorem mirrorD_max : MirrorDB RjArith.Api.rj_arith_v_dual_max_i32_w32 0 lane_max_i32 := by
  refine mirrorDB_of fun e a b he hne => ?_
  unfold RjArith.Api.rj_arith_v_dual_max_i32_w32
  simp only [dualFrame, v32]
  rw [RjArith.Amdgpu.Dual.gfx1250_eq _ _ _ _ _ 0 rfl (by decide),
    RjArith.Amdgpu.Dual.forward_complete (bound := [])
      (hb := by frame_simp [RjArith.Amdgpu.Dual.bindArgs, pure, Except.pure])]
  frame_simp [RjArith.Amdgpu.Dual.forwardedOps, RjArith.Amdgpu.Dual.backs,
    RjArith.Amdgpu.Dual.renameOut_nil_fun]
  dual_unfold [RjArith.Api.rj_arith_v_max_i32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_min_i32` (`gfx1250`, the controls as `rj_arith_v_min_i32_w32`'s `mode`). -/
theorem mirrorD_min : MirrorDB RjArith.Api.rj_arith_v_dual_min_i32_w32 0 lane_min_i32 := by
  refine mirrorDB_of fun e a b he hne => ?_
  unfold RjArith.Api.rj_arith_v_dual_min_i32_w32
  simp only [dualFrame, v32]
  rw [RjArith.Amdgpu.Dual.gfx1250_eq _ _ _ _ _ 0 rfl (by decide),
    RjArith.Amdgpu.Dual.forward_complete (bound := [])
      (hb := by frame_simp [RjArith.Amdgpu.Dual.bindArgs, pure, Except.pure])]
  frame_simp [RjArith.Amdgpu.Dual.forwardedOps, RjArith.Amdgpu.Dual.backs,
    RjArith.Amdgpu.Dual.renameOut_nil_fun]
  dual_unfold [RjArith.Api.rj_arith_v_min_i32_w32, readExec32 he, hne]
  rfl

/-- `v_dual_bitop2_b32` under a truth table `t` (`gfx1250`: controls inside the table mask, then
`rj_arith_v_bitop3_b32_w32` with a zero `c`). -/
theorem mirrorD_bitop2 (t : BitVec 64) (ht : t &&& ~~~RjArith.Int.bitop3TableMask = 0)
    (ht' : t &&& ~~~(RjArith.Int.bitop3TableMask ||| RjArith.aluClamp) = 0)
    (hd : t >>> 32 = 0) :
    MirrorDB RjArith.Api.rj_arith_v_dual_bitop2_b32_w32 t (bitop2L t) := by
  refine mirrorDB_of fun e a b he hne => ?_
  unfold RjArith.Api.rj_arith_v_dual_bitop2_b32_w32
  simp only [dualFrame, v32]
  rw [RjArith.Amdgpu.Dual.gfx1250_eq _ _ _ _ _ t rfl ht,
    RjArith.Amdgpu.Dual.forward_complete
      (bound := [⟨"c", some (.ofVgpr (Vector.replicate 32 (0 : BitVec 32))), "c", false⟩])
      (hb := by frame_simp [RjArith.Amdgpu.Dual.bindArgs, pure, Except.pure])]
  frame_simp [RjArith.Amdgpu.Dual.forwardedOps, RjArith.Amdgpu.Dual.backs,
    RjArith.Amdgpu.Dual.renameOut_nil_fun]
  dual_unfold [RjArith.Api.rj_arith_v_bitop3_b32_w32, readExec32 he, hne, hd, ht']
  rfl

/-! ## Slots -/

/-- The integer slots of `runSlot` (`int32`, and BITOP2 with its truth table as the modifier
word): MODE is read, then `a`, `b`, then the entry with the CU flags. -/
def intSlot (name : String) (m : RjArith.Mirror) (mods : BitVec 64) (x : Slot) (e : BitVec 64)
    (st : BitVec 32) : BodyM (List Write × Option RjArith.MirrorOut) := do
  let _ ← liftRd (getCell .mode)
  let (a, wa) ← liftRd (vectorInput32P cfg x.src0 e)
  let (b, wb) ← liftRd (vectorInput32P cfg x.src1 e)
  RjIsa.Exec.Cdna5.Vopd.call name m cfg.arithmeticFlags mods e st
    [("d", v32 fun _ => 0), ("a", v32 a), ("b", v32 b)] (wa ++ wb)

/-- The move slot of `runSlot`: MODE is read, then `a`, then the entry with the CU flags. -/
def movSlot (x : Slot) (e : BitVec 64) (st : BitVec 32) :
    BodyM (List Write × Option RjArith.MirrorOut) := do
  let _ ← liftRd (getCell .mode)
  let (a, wa) ← liftRd (vectorInput32P cfg x.src0 e)
  RjIsa.Exec.Cdna5.Vopd.call "rj_arith_v_dual_mov_b32_w32" RjArith.Api.rj_arith_v_dual_mov_b32_w32
    cfg.arithmeticFlags 0 e st [("d", v32 fun _ => 0), ("a", v32 a)] wa

/-- Select the case of `runSlot`'s opcode switch. -/
macro "slot_case" hop:term : tactic => `(tactic| (
  simp only [runSlot, $hop:term, Glue.Cdna5.Vopd.opFmacF32, Glue.Cdna5.Vopd.opFmaakF32,
    Glue.Cdna5.Vopd.opFmamkF32, Glue.Cdna5.Vopd.opMulF32, Glue.Cdna5.Vopd.opAddF32,
    Glue.Cdna5.Vopd.opSubF32, Glue.Cdna5.Vopd.opSubrevF32, Glue.Cdna5.Vopd.opMulDx9ZeroF32,
    Glue.Cdna5.Vopd.opMovB32, Glue.Cdna5.Vopd.opCndmaskB32, Glue.Cdna5.Vopd.opMaxNumF32,
    Glue.Cdna5.Vopd.opMinNumF32, Glue.Cdna5.Vopd.opAddNcU32, Glue.Cdna5.Vopd.opLshlrevB32,
    Glue.Cdna5.Vopd.opBitop2B32, Glue.Cdna5.Vopd.opFmaF32, Glue.Cdna5.Vopd.opSubNcU32,
    Glue.Cdna5.Vopd.opLshrrevB32, Glue.Cdna5.Vopd.opAshrrevI32, Glue.Cdna5.Vopd.opMaxI32,
    Glue.Cdna5.Vopd.opMinI32, Glue.Cdna5.Vopd.opFmaF64, Glue.Cdna5.Vopd.opAddF64,
    Glue.Cdna5.Vopd.opMulF64, Glue.Cdna5.Vopd.opMaxNumF64, Glue.Cdna5.Vopd.opMinNumF64,
    Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
  rfl))

section
variable {x : Slot} (e : BitVec 64) (st : BitVec 32)

theorem runSlot_mov (hop : x.op = Glue.Cdna5.Vopd.opMovB32) :
    runSlot cfg x e st = movSlot x e st := by slot_case hop

theorem runSlot_add (hop : x.op = Glue.Cdna5.Vopd.opAddNcU32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_add_nc_u32_w32"
      RjArith.Api.rj_arith_v_dual_add_nc_u32_w32 0 x e st := by slot_case hop

theorem runSlot_lshlrev (hop : x.op = Glue.Cdna5.Vopd.opLshlrevB32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_lshlrev_b32_w32"
      RjArith.Api.rj_arith_v_dual_lshlrev_b32_w32 0 x e st := by slot_case hop

theorem runSlot_bitop2 (hop : x.op = Glue.Cdna5.Vopd.opBitop2B32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_bitop2_b32_w32"
      RjArith.Api.rj_arith_v_dual_bitop2_b32_w32 (BitVec.ofNat 64 x.imm) x e st := by
  slot_case hop

theorem runSlot_sub (hop : x.op = Glue.Cdna5.Vopd.opSubNcU32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_sub_nc_u32_w32"
      RjArith.Api.rj_arith_v_dual_sub_nc_u32_w32 0 x e st := by slot_case hop

theorem runSlot_lshrrev (hop : x.op = Glue.Cdna5.Vopd.opLshrrevB32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_lshrrev_b32_w32"
      RjArith.Api.rj_arith_v_dual_lshrrev_b32_w32 0 x e st := by slot_case hop

theorem runSlot_ashrrev (hop : x.op = Glue.Cdna5.Vopd.opAshrrevI32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_ashrrev_i32_w32"
      RjArith.Api.rj_arith_v_dual_ashrrev_i32_w32 0 x e st := by slot_case hop

theorem runSlot_max (hop : x.op = Glue.Cdna5.Vopd.opMaxI32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_max_i32_w32"
      RjArith.Api.rj_arith_v_dual_max_i32_w32 0 x e st := by slot_case hop

theorem runSlot_min (hop : x.op = Glue.Cdna5.Vopd.opMinI32) :
    runSlot cfg x e st = intSlot "rj_arith_v_dual_min_i32_w32"
      RjArith.Api.rj_arith_v_dual_min_i32_w32 0 x e st := by slot_case hop

end

/-- Slot `x` has the 32-bit VGPR destination `r`, and on a wave with VGPR-MSB mode 0 and a
nonempty EXEC it reads its sources without writes and yields an output with status 0 whose `d`
is `F` of sources `a`, `b` on the EXEC lanes. -/
structure SlotOk (x : Slot) (r : Nat) (F : BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) :
    Prop where
  wide : x.wide = false
  dst : vgprOf? x.dst = some r
  run : ∀ s : WaveState cfg, s.vgprMsbMode = 0 → execOf s ≠ 0 → ∃ out : RjArith.MirrorOut,
    (ExceptT.run (runSlot cfg x (execOf s) 0)).run (readLoc s) = .ok ([], some out) ∧
    statusOut out 0 = 0 ∧
    ∀ l < 32, (execOf s).getLsbD l = true → dWord out 0 l = F (srcV s a l) (srcV s b l)

theorem vin_mask {s : WaveState cfg} {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v)
    (m : BitVec 64) : (vectorInput32P cfg o m).run (readLoc s) = (maskL m v, []) :=
  srcInput_mask h m

theorem maskL_of {m : BitVec 64} {v : Nat → BitVec 32} {l : Nat} (hl : l < 32)
    (he : m.getLsbD l = true) : maskL m v l = v l := by
  simp [maskL, hl, he]

/-- An integer slot (`intSlot`) of a `MirrorDB` entry. -/
theorem slotOk_int {x : Slot} {r : Nat} {F : BitVec 32 → BitVec 32 → BitVec 32} {a b : SrcK}
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64}
    (hrun : ∀ e st, runSlot cfg x e st = intSlot name m mods x e st) (hm : MirrorDB m mods F)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOk x r F a b := by
  refine ⟨hw, hd, fun s hbank h0 => ?_⟩
  obtain ⟨out, hout, hst, hl⟩ := hm (execOf s) (maskL (execOf s) (srcV s a))
    (maskL (execOf s) (srcV s b)) (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
  refine ⟨out, ?_, hst, fun l hl' he => ?_⟩
  · rw [hrun]
    unfold intSlot RjIsa.Exec.Cdna5.Vopd.call
    simp only [run_bindX, run_liftRd, vin_mask (laneSrc_srcIs hbank ha),
      vin_mask (laneSrc_srcIs hbank hb), List.append_nil]
    erw [callMirror_ok hout]
    rfl
  · rw [hl l hl' he, maskL_of hl' he, maskL_of hl' he]

/-- `v_dual_mov_b32` of source `a` into VGPR `r`. -/
theorem slotOk_mov {x : Slot} {r : Nat} {a : SrcK} (hop : x.op = Glue.Cdna5.Vopd.opMovB32)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a) :
    SlotOk x r movL a (.const 0) := by
  refine ⟨hw, hd, fun s hbank h0 => ?_⟩
  obtain ⟨out, hout, hst, hl⟩ := mirrorD_mov (execOf s) (maskL (execOf s) (srcV s a))
    (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
  refine ⟨out, ?_, hst, fun l hl' he => ?_⟩
  · rw [runSlot_mov _ _ hop]
    unfold movSlot RjIsa.Exec.Cdna5.Vopd.call
    simp only [run_bindX, run_liftRd, vin_mask (laneSrc_srcIs hbank ha)]
    erw [callMirror_ok hout]
    rfl
  · rw [hl l hl' he, maskL_of hl' he]
    rfl

theorem slotOk_add {x : Slot} {r : Nat} {a b : SrcK} (hop : x.op = Glue.Cdna5.Vopd.opAddNcU32)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOk x r addNc a b :=
  slotOk_int (runSlot_add · · hop) mirrorD_add hw hd ha hb

theorem slotOk_lshlrev {x : Slot} {r : Nat} {a b : SrcK}
    (hop : x.op = Glue.Cdna5.Vopd.opLshlrevB32) (hw : x.wide = false)
    (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a) (hb : SrcIs x.src1 b) :
    SlotOk x r lane_lshlrev_b32 a b :=
  slotOk_int (runSlot_lshlrev · · hop) mirrorD_lshlrev hw hd ha hb

theorem slotOk_sub {x : Slot} {r : Nat} {a b : SrcK} (hop : x.op = Glue.Cdna5.Vopd.opSubNcU32)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOk x r lane_sub_nc_u32 a b :=
  slotOk_int (runSlot_sub · · hop) mirrorD_sub hw hd ha hb

theorem slotOk_lshrrev {x : Slot} {r : Nat} {a b : SrcK}
    (hop : x.op = Glue.Cdna5.Vopd.opLshrrevB32) (hw : x.wide = false)
    (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a) (hb : SrcIs x.src1 b) :
    SlotOk x r lane_lshrrev_b32 a b :=
  slotOk_int (runSlot_lshrrev · · hop) mirrorD_lshrrev hw hd ha hb

theorem slotOk_ashrrev {x : Slot} {r : Nat} {a b : SrcK}
    (hop : x.op = Glue.Cdna5.Vopd.opAshrrevI32) (hw : x.wide = false)
    (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a) (hb : SrcIs x.src1 b) :
    SlotOk x r lane_ashrrev_i32 a b :=
  slotOk_int (runSlot_ashrrev · · hop) mirrorD_ashrrev hw hd ha hb

theorem slotOk_max {x : Slot} {r : Nat} {a b : SrcK} (hop : x.op = Glue.Cdna5.Vopd.opMaxI32)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOk x r lane_max_i32 a b :=
  slotOk_int (runSlot_max · · hop) mirrorD_max hw hd ha hb

theorem slotOk_min {x : Slot} {r : Nat} {a b : SrcK} (hop : x.op = Glue.Cdna5.Vopd.opMinI32)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOk x r lane_min_i32 a b :=
  slotOk_int (runSlot_min · · hop) mirrorD_min hw hd ha hb

/-- `v_dual_bitop2_b32` with the truth table `t` (the slot's `src2_imm`). -/
theorem slotOk_bitop2 {x : Slot} {r : Nat} {t : BitVec 64} {a b : SrcK}
    (hop : x.op = Glue.Cdna5.Vopd.opBitop2B32) (hi : BitVec.ofNat 64 x.imm = t)
    (ht : t &&& ~~~RjArith.Int.bitop3TableMask = 0)
    (ht' : t &&& ~~~(RjArith.Int.bitop3TableMask ||| RjArith.aluClamp) = 0) (hd32 : t >>> 32 = 0)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOk x r (bitop2L t) a b :=
  slotOk_int (fun e st => by rw [runSlot_bitop2 e st hop, hi]) (mirrorD_bitop2 t ht ht' hd32)
    hw hd ha hb

/-! ## The pair -/

/-- A VOPD pair of slot X (lane function `Fx` of `ax`, `bx` into VGPR `rx`) and slot Y: X's
writes on the EXEC lanes, then Y's, all sources read on the pre-issue state. -/
def wVopd (rx : Nat) (Fx : BitVec 32 → BitVec 32 → BitVec 32) (ax bx : SrcK) (ry : Nat)
    (Fy : BitVec 32 → BitVec 32 → BitVec 32) (ay by' : SrcK) (s : WaveState cfg) :
    List Write :=
  wBinary rx Fx ax bx s ++ wBinary ry Fy ay by' s

theorem plain_wVopd {rx ry : Nat} (hx : rx < 1024) (hy : ry < 1024)
    (Fx Fy : BitVec 32 → BitVec 32 → BitVec 32) (ax bx ay by' : SrcK) (s : WaveState cfg) :
    PlainW (wVopd rx Fx ax bx ry Fy ay by' s) :=
  plainW_append (plain_wBinary hx _ _ _ s) (plain_wBinary hy _ _ _ s)

section
variable {s : WaveState cfg}

theorem commit_vgpr (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {x : Slot} {r : Nat} (hw : x.wide = false) (hd : vgprOf? x.dst = some r)
    (out : RjArith.MirrorOut) :
    (commit cfg x (execOf s &&& s.vgprWriteMaskView) out).run (readLoc s) =
      vWrites r (execOf s) (dWord out 0) (List.range 32) := by
  simp only [commit, hw, Bool.false_eq_true, ↓reduceIte, writeLanes32P_vgpr hb hd, hwm]

/-- `pair` on a wave with VGPR-MSB mode 0 whose EXEC lanes are writable: the writes of `wVopd`,
no causes and no events. -/
theorem exec_pair (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {w : Array (BitVec 32)} (hinv : invalidOperands w = false) {rx ry : Nat}
    {Fx Fy : BitVec 32 → BitVec 32 → BitVec 32} {ax bx ay by' : SrcK}
    (hx : SlotOk (slots w).1 rx Fx ax bx) (hy : SlotOk (slots w).2 ry Fy ay by') :
    ∃ res : Result, (ExceptT.run (pair cfg w)).run (readLoc s) = .ok res ∧
      res.writes = wVopd rx Fx ax bx ry Fy ay by' s ∧ res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hw32 : (cfg.waveSize != .w32) = false := rfl
  unfold pair dualPair
  generalize slots w = xy at hx hy
  obtain ⟨x, y⟩ := xy
  by_cases h0 : execOf s = 0
  · refine ⟨{ writes := [] }, ?_, ?_, rfl, rfl⟩
    · simp only [run_bindX, run_liftRd, hex, hw32, h0, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, run_pureX, bne_self_eq_false, Bool.false_and]
      rfl
    · have hz : ∀ l, (execOf s).getLsbD l = false := fun l => by rw [h0]; simp
      simp only [wVopd, wBinary, vWrites_zero _ _ _ _ hz, List.append_nil]
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨ox, hrx, hsx, hlx⟩ := hx.run s hb h0
    obtain ⟨oy, hry, hsy, hly⟩ := hy.run s hb h0
    simp only [run_bindX, run_liftRd, hex, hw32, h0', hinv, Bool.false_eq_true,
      ↓reduceIte, Bool.and_false, RjIsa.Operand.vgprWriteMaskP_run_state, hrx, hsx, hry,
      failed_nil, List.append_nil, commit_vgpr hb hwm hx.wide hx.dst,
      commit_vgpr hb hwm hy.wide hy.dst, Examples.Cdna5.failed_vWrites, hsy, beq_self_eq_true,
      run_pureX, List.nil_append]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    show vWrites _ _ _ _ ++ vWrites _ _ _ _ = wBinary _ _ _ _ s ++ wBinary _ _ _ _ s
    congr 1
    · apply vWrites_congr
      intro l hl' he
      exact hlx l (List.mem_range.1 hl') he
    · apply vWrites_congr
      intro l hl' he
      exact hly l (List.mem_range.1 hl') he

end

/-- A VOPD instruction whose slots are integer slots with 32-bit VGPR destinations (`SlotOk`)
and whose operands pass the decode-time check. -/
theorem instOk_vopd {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {rx ry : Nat} {Fx Fy : BitVec 32 → BitVec 32 → BitVec 32} {ax bx ay by' : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = pair cfg d.words)
    (hinv : invalidOperands d.words = false)
    (hx : SlotOk (slots d.words).1 rx Fx ax bx) (hy : SlotOk (slots d.words).2 ry Fy ay by') :
    InstOk b code k n (wVopd rx Fx ax bx ry Fy ay by') :=
  instOk_of_run hp hk hs hd hsz
    (fun s hr => by
      obtain ⟨res, hrun, hw, hc, he⟩ := exec_pair hr.bank hr.wmEq hinv hx hy
      exact ⟨res, bodyRun_of hf hkern hsalu (by rw [hbody]; exact hrun), hw, hc, he⟩)
    (plain_wVopd (vgprOf?_lt hx.dst) (vgprOf?_lt hy.dst) Fx Fy ax bx ay by')

end RjIsa.Logic.Cdna5.Auto
