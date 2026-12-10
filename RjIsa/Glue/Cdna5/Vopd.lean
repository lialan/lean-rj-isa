-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Decode.Cdna5.Vopd
import RjIsa.Operand.Cdna5FromDecoded
import RjIsa.Glue.Vector
import RjIsa.Glue.VfpCore
import RjIsa.Glue.Diag
import RjArith.Api.Dual

/-!
# cdna5 VOPD and VOPD3 (`Vopd::execute_impl`, hand port)

The dual-issue class 0 of gfx1250: two VALU operations, X and Y, in one VOPDXY (2-3 words) or
VOPD3 (3 words) instruction. Its ExecSpec record is `hand` (`inventory/isa/cdna5/execspec.jsonl`:
the slot switch is outside the generator's vocabulary), so this is a hand port of
`generated/cdna5/vopd_exec.cpp` and `shared/rj_arith_vopd_exec.h`:

* `slots`: the two slots (`Vopd::x_`, `y_`) of a window, from the cdna5 decoder's constructor
  state (`Decode.Cdna5.vopdState`: the eight operand objects with their sizes, types and VGPR-MSB
  roles; `vopdImm`: `src2_imm`), so both formats and the 64-bit (FP64) X slots of VOPD3 share
  one operand path with the decoder;
* `runSlot`: one case of the `invoke` switch: the slot's flags (`float32_flags`,
  `float16_f64_flags` or the plain arithmetic flags), modifiers (`slot.neg`), source reads
  (`VectorInput32`/`VectorInput64` on the EXEC lanes, the FMAC accumulator, the CNDMASK wave
  mask), and the call of its Wave32 dual entry through the lean-rj-arith mirror;
* `dualPair` (`execute_dual_pair<2>`): an empty EXEC does nothing; X then Y are invoked on
  pre-instruction storage (Y is not invoked after an X error code; both slots share the FP status
  word); an error code reports `UnsupportedOperandValue` unless a read already failed; a failed
  read commits nothing; then X's and Y's results are committed on `EXEC & vgpr_write_mask` (a
  64-bit destination as register pairs), and only after both commits the shared FP status is ORed
  into TRAPSTS and raised as pending ALU causes;
* `invalidOperands`: the decode-time `INVALID_VOPD_OPERANDS` flag (bank conflicts, scalar
  inputs), which `check_static_isa_diagnostics` reports as undefined behaviour;
* `pair`: the static report on a Wave32 wave with a nonempty EXEC, then Wave64 is
  `InvalidInstructionEncoding`, Wave32 runs `dualPair`.

The two-inline-zero-move fast path (`execute_dual_zero_moves`) commits the same words as the
pair path (both slots move 0 with the same entry, flags and EXEC), so `dualPair` covers it.
-/

namespace RjIsa.Exec.Cdna5.Vopd

/-! ## Model plumbing

The slot record and the operand marshalling of the mirror calls, outside the glue's provenance
scope. -/

open RjIsa.Operand (Write)
open RjIsa.Operand.Cdna5 RjArith

/-- One slot of the pair (`Vopd::Slot`, `generated/cdna5/vopd.h`): its opcode, destination and
three source objects, `src2_imm`, the source negations, whether CNDMASK reads VCC (VOPDXY) and
whether the slot is 64-bit (`is_float64_op`). -/
structure Slot where
  op : Nat
  dst : Opnd
  src0 : Opnd
  src1 : Opnd
  src2 : Opnd
  imm : Nat
  neg : Nat
  usesVcc : Bool
  wide : Bool

/-- A one-VGPR Wave32 operand. -/
def v32 (f : Nat → BitVec 32) : RjArith.Operand := .ofVgpr (vgprOf32 f)

/-- A Wave32 register pair (low words, then high words: `uint32_t *d[] = {result, result + 32}`). -/
def v64 (f : Nat → BitVec 64) : RjArith.Operand :=
  .ofVgprs (#v[vgprOf32 fun l => (f l).setWidth 32, vgprOf32 fun l => (f l >>> 32).setWidth 32] :
    Vector (Vgpr 32) 2)

/-- The FP status word an entry leaves in its `state` pointer: its `excp_flag_user` or `trapsts`
status output, or the word it was given when it has none (the integer and move entries take no
status pointer). -/
def statusOut (m : MirrorOut) (prev : BitVec 32) : BitVec 32 :=
  match m.outs.findSome? fun o => match o with
    | .status n rep => if n == "excp_flag_user" || n == "trapsts" then some rep else none
    | _ => none with
  | some s => s
  | none => prev

/-- Word `(r, l)` of VGPR output `d` (0 outside it). -/
def dWord (m : MirrorOut) (r l : Nat) : BitVec 32 :=
  match outVgpr? m "d" with
  | some v => if h : r < v.layout.regs then (v.rep[r]'h).lane l else 0
  | none => 0

/-- Call one slot's entry: the reads' writes and the outputs (`none` for an error code). -/
def call (name : String) (m : Mirror) (flags mods : BitVec 64) (exec : BitVec 64)
    (status : BitVec 32) (ops : List (String × RjArith.Operand)) (reads : List Write) :
    BodyM (List Write × Option MirrorOut) := do
  let out? ← callMirror name m
    (.complete flags (some mods) (some exec.toNat)
      (ops ++ [("excp_flag_user", .ofWord status)]))
  return (reads, out?)

end RjIsa.Exec.Cdna5.Vopd

namespace RjIsa.Glue.Cdna5.Vopd

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP vccMaskP getCell
  resolveSrcScalarStatically)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vopd RjArith

/-! ## Slot opcodes (`kVopd*`) -/

/-- `kVopdFmacF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:23 @ e74d2436 -/
def opFmacF32 : Nat := 0

/-- `kVopdFmaakF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:24 @ e74d2436 -/
def opFmaakF32 : Nat := 1

/-- `kVopdFmamkF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:25 @ e74d2436 -/
def opFmamkF32 : Nat := 2

/-- `kVopdMulF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:26 @ e74d2436 -/
def opMulF32 : Nat := 3

/-- `kVopdAddF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:27 @ e74d2436 -/
def opAddF32 : Nat := 4

/-- `kVopdSubF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:28 @ e74d2436 -/
def opSubF32 : Nat := 5

/-- `kVopdSubrevF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:29 @ e74d2436 -/
def opSubrevF32 : Nat := 6

/-- `kVopdMulDx9ZeroF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:30 @ e74d2436 -/
def opMulDx9ZeroF32 : Nat := 7

/-- `kVopdMovB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:31 @ e74d2436 -/
def opMovB32 : Nat := 8

/-- `kVopdCndmaskB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:32 @ e74d2436 -/
def opCndmaskB32 : Nat := 9

/-- `kVopdMaxNumF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:33 @ e74d2436 -/
def opMaxNumF32 : Nat := 10

/-- `kVopdMinNumF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:34 @ e74d2436 -/
def opMinNumF32 : Nat := 11

/-- `kVopdAddNcU32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:35 @ e74d2436 -/
def opAddNcU32 : Nat := 16

/-- `kVopdLshlrevB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:36 @ e74d2436 -/
def opLshlrevB32 : Nat := 17

/-- `kVopdBitop2B32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:37 @ e74d2436 -/
def opBitop2B32 : Nat := 18

/-- `kVopdFmaF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:38 @ e74d2436 -/
def opFmaF32 : Nat := 19

/-- `kVopdSubNcU32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:39 @ e74d2436 -/
def opSubNcU32 : Nat := 20

/-- `kVopdLshrrevB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:40 @ e74d2436 -/
def opLshrrevB32 : Nat := 21

/-- `kVopdAshrrevI32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:41 @ e74d2436 -/
def opAshrrevI32 : Nat := 22

/-- `kVopdMaxI32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:42 @ e74d2436 -/
def opMaxI32 : Nat := 23

/-- `kVopdMinI32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:43 @ e74d2436 -/
def opMinI32 : Nat := 24

/-- `kVopdFmaF64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:44 @ e74d2436 -/
def opFmaF64 : Nat := 32

/-- `kVopdAddF64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:45 @ e74d2436 -/
def opAddF64 : Nat := 33

/-- `kVopdMulF64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:46 @ e74d2436 -/
def opMulF64 : Nat := 34

/-- `kVopdMaxNumF64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:47 @ e74d2436 -/
def opMaxNumF64 : Nat := 35

/-- `kVopdMinNumF64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:48 @ e74d2436 -/
def opMinNumF64 : Nat := 36

/-! ## Slots -/

/-- The two slots of a VOPD/VOPD3 window (`Vopd::Vopd`, `init_operands`): the operand objects
of the constructor state (0 `dstx_`, 1 `dsty_`, 2-4 `srcx*_`, 5-7 `srcy*_`), `src2_imm` (the
VOPD3 `vsrc2` field, the VOPDXY literal of `fmaak`/`fmamk`), the VOPD3 negations, and
`uses_vcc` for a VOPDXY CNDMASK.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:249-347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:433-458 @ e74d2436 -/
def slots (words : Array (BitVec 32)) : Slot × Slot :=
  let w0 := (words.getD 0 0).toNat
  let w1 := (words.getD 1 0).toNat
  let w2 := (words.getD 2 0).toNat
  let f := Decode.Cdna5.vopdFields w0 w1 w2
  let st := Decode.Cdna5.vopdState w0 w1 w2
  let o (k : Nat) : Opnd := Opnd.ofDecoded (st.slots.getD k default)
  ({ op := f.opx, dst := o 0, src0 := o 2, src1 := o 3, src2 := o 4,
     imm := Decode.Cdna5.vopdImm f f.opx f.vsrcx2, neg := f.negx,
     usesVcc := !f.vopd3 && f.opx == opCndmaskB32, wide := Decode.Cdna5.vopdF64 f.opx },
   { op := f.opy, dst := o 1, src0 := o 5, src1 := o 6, src2 := o 7,
     imm := Decode.Cdna5.vopdImm f f.opy f.vsrcy2, neg := f.negy,
     usesVcc := !f.vopd3 && f.opy == opCndmaskB32, wide := Decode.Cdna5.vopdF64 f.opy })

/-! ## Inputs -/

/-- `VectorInput64` on a wave of `c.lanes` lanes: an empty mask reads nothing; otherwise every
lane of the mask reads the operand with `read_lane64` (a VGPR pair from its banked register, a
pair leaving the block reads 0; a constant is widened as a 64-bit operand).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:223-300 @ e74d2436 -/
def vectorInput64P (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 64) × List Write) :=
  let rec
    /-- The per-lane loop of `VectorInput64` over the lanes `ls`.

    Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:223-300 @ e74d2436 -/
    go : List Nat → Rd ((Nat → BitVec 64) × List Write)
    | [] => pure (fun _ => 0, [])
    | l :: ls => do
      let r ← if exec.getLsbD l then readLane64P c o l else pure (0, [])
      let rs ← go ls
      pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)
  if exec == 0 then pure (fun _ => 0, []) else go (List.range c.lanes)

/-- `((slot.neg & 1) ? RJ_ARITH_ALU_NEG_A : 0) | ((slot.neg & 2) ? RJ_ARITH_ALU_NEG_B : 0)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:76-77 @ e74d2436 -/
def negAB (neg : Nat) : BitVec 64 :=
  (if neg % 2 == 1 then aluNegA else 0) ||| (if neg / 2 % 2 == 1 then aluNegB else 0)

/-- `negAB` and `((slot.neg & 4) ? RJ_ARITH_ALU_NEG_C : 0)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:207-209 @ e74d2436 -/
def negABC (neg : Nat) : BitVec 64 := negAB neg ||| (if neg / 4 % 2 == 1 then aluNegC else 0)

/-- The flags of the FP32 slots: `float32_flags(wf, flags, false) & ~RJ_ARITH_FP_DX10_CLAMP_OFF`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:70-71 @ e74d2436 -/
def flagsF32 (mode : BitVec 32) (arith : BitVec 64) : BitVec 64 :=
  Glue.float32Flags mode arith false &&& ~~~fpDx10ClampOff

/-- The flags of the FP64 slots: `float16_f64_flags(wf, flags, false) &
~RJ_ARITH_FP_DX10_CLAMP_OFF`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:245-246 @ e74d2436 -/
def flagsF64 (mode : BitVec 32) (arith : BitVec 64) : BitVec 64 :=
  Glue.Vfp.float16F64Flags mode arith false &&& ~~~fpDx10ClampOff

/-! ## One slot (`invoke`) -/

/-- One case of the `invoke` switch of `Vopd::execute_impl`: the slot's flags, modifiers and
source reads on the EXEC lanes, and its Wave32 dual entry (`d` starts as zeros, the FMAC
accumulator as the destination's lanes). `status` is the shared FP status word. An opcode outside
the switch reports `UnimplementedInstruction` (and the entry's error code). The CNDMASK condition
is `vcc_mask()` for VOPDXY, `read_wave_mask_scalar(src2)` for VOPD3.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:64-306 @ e74d2436 -/
def runSlot (c : WaveConfig) (s : Slot) (exec : BitVec 64) (status : BitVec 32) :
    BodyM (List Write × Option MirrorOut) := do
  let mode ← liftRd (getCell .mode)
  let arith := c.arithmeticFlags
  let zero : RjArith.Operand := v32 fun _ => 0
  let in32 (o : Opnd) := liftRd (Operand.Cdna5.vectorInput32P c o exec)
  let in64 (o : Opnd) := liftRd (vectorInput64P c o exec)
  -- the FP32 binary slots: a, b, then the entry with NEG_A/NEG_B
  let bin32 (name : String) (m : Mirror) : BodyM (List Write × Option MirrorOut) := do
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    call name m (flagsF32 mode arith) (negAB s.neg) exec status
      [("d", zero), ("a", v32 a), ("b", v32 b)] (wa ++ wb)
  -- the integer slots: a, b, then the entry with zero controls
  let int32 (name : String) (m : Mirror) : BodyM (List Write × Option MirrorOut) := do
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    call name m arith 0 exec status [("d", zero), ("a", v32 a), ("b", v32 b)] (wa ++ wb)
  -- the FP64 binary slots
  let bin64 (name : String) (m : Mirror) : BodyM (List Write × Option MirrorOut) := do
    let (a, wa) ← in64 s.src0
    let (b, wb) ← in64 s.src1
    call name m (flagsF64 mode arith) (negAB s.neg) exec status
      [("d", v64 fun _ => 0), ("a", v64 a), ("b", v64 b)] (wa ++ wb)
  if s.op == opFmacF32 then
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    let (acc, wd) ← in32 s.dst
    call "rj_arith_v_dual_fmac_f32_w32_gfx1250" Api.rj_arith_v_dual_fmac_f32_w32_gfx1250
      (flagsF32 mode arith) (negAB s.neg) exec status
      [("d", v32 acc), ("a", v32 a), ("b", v32 b)] (wa ++ wb ++ wd)
  else if s.op == opFmaakF32 then
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    call "rj_arith_v_dual_fmaak_f32_w32_gfx12" Api.rj_arith_v_dual_fmaak_f32_w32_gfx12
      (flagsF32 mode arith) 0 exec status
      [("d", zero), ("a", v32 a), ("b", v32 b), ("literal", .ofWord (BitVec.ofNat 32 s.imm))]
      (wa ++ wb)
  else if s.op == opFmamkF32 then
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    call "rj_arith_v_dual_fmamk_f32_w32_gfx12" Api.rj_arith_v_dual_fmamk_f32_w32_gfx12
      (flagsF32 mode arith) 0 exec status
      [("d", zero), ("a", v32 a), ("b", v32 b), ("literal", .ofWord (BitVec.ofNat 32 s.imm))]
      (wa ++ wb)
  else if s.op == opMulF32 then
    bin32 "rj_arith_v_dual_mul_f32_w32_gfx1250" Api.rj_arith_v_dual_mul_f32_w32_gfx1250
  else if s.op == opAddF32 then
    bin32 "rj_arith_v_dual_add_f32_w32_gfx1250" Api.rj_arith_v_dual_add_f32_w32_gfx1250
  else if s.op == opSubF32 then
    bin32 "rj_arith_v_dual_sub_f32_w32_gfx1250" Api.rj_arith_v_dual_sub_f32_w32_gfx1250
  else if s.op == opSubrevF32 then
    bin32 "rj_arith_v_dual_subrev_f32_w32_gfx1250" Api.rj_arith_v_dual_subrev_f32_w32_gfx1250
  else if s.op == opMulDx9ZeroF32 then
    bin32 "rj_arith_v_dual_mul_dx9_zero_f32_w32_gfx1250"
      Api.rj_arith_v_dual_mul_dx9_zero_f32_w32_gfx1250
  else if s.op == opMovB32 then
    let (a, wa) ← in32 s.src0
    call "rj_arith_v_dual_mov_b32_w32" Api.rj_arith_v_dual_mov_b32_w32 arith 0 exec status
      [("d", zero), ("a", v32 a)] wa
  else if s.op == opCndmaskB32 then
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    let (cond, wc) ← liftRd (if s.usesVcc then (fun m => (m, ([] : List Write))) <$> vccMaskP c
      else readWaveMaskScalarP c s.src2)
    call "rj_arith_v_dual_cndmask_b32_w32_gfx1250" Api.rj_arith_v_dual_cndmask_b32_w32_gfx1250
      arith (negAB s.neg) exec status
      [("d", zero), ("a", v32 a), ("b", v32 b), ("condition", .ofWord (cond.setWidth 32))]
      (wa ++ wb ++ wc)
  else if s.op == opMaxNumF32 then
    bin32 "rj_arith_v_dual_max_num_f32_w32_gfx1250" Api.rj_arith_v_dual_max_num_f32_w32_gfx1250
  else if s.op == opMinNumF32 then
    bin32 "rj_arith_v_dual_min_num_f32_w32_gfx1250" Api.rj_arith_v_dual_min_num_f32_w32_gfx1250
  else if s.op == opAddNcU32 then
    int32 "rj_arith_v_dual_add_nc_u32_w32" Api.rj_arith_v_dual_add_nc_u32_w32
  else if s.op == opLshlrevB32 then
    int32 "rj_arith_v_dual_lshlrev_b32_w32" Api.rj_arith_v_dual_lshlrev_b32_w32
  else if s.op == opBitop2B32 then
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    call "rj_arith_v_dual_bitop2_b32_w32" Api.rj_arith_v_dual_bitop2_b32_w32 arith
      (BitVec.ofNat 64 s.imm) exec status [("d", zero), ("a", v32 a), ("b", v32 b)] (wa ++ wb)
  else if s.op == opFmaF32 then
    let (a, wa) ← in32 s.src0
    let (b, wb) ← in32 s.src1
    let (c', wc) ← in32 s.src2
    call "rj_arith_v_dual_fma_f32_w32_gfx1250" Api.rj_arith_v_dual_fma_f32_w32_gfx1250
      (flagsF32 mode arith) (negABC s.neg) exec status
      [("d", zero), ("a", v32 a), ("b", v32 b), ("c", v32 c')] (wa ++ wb ++ wc)
  else if s.op == opSubNcU32 then
    int32 "rj_arith_v_dual_sub_nc_u32_w32" Api.rj_arith_v_dual_sub_nc_u32_w32
  else if s.op == opLshrrevB32 then
    int32 "rj_arith_v_dual_lshrrev_b32_w32" Api.rj_arith_v_dual_lshrrev_b32_w32
  else if s.op == opAshrrevI32 then
    int32 "rj_arith_v_dual_ashrrev_i32_w32" Api.rj_arith_v_dual_ashrrev_i32_w32
  else if s.op == opMaxI32 then
    int32 "rj_arith_v_dual_max_i32_w32" Api.rj_arith_v_dual_max_i32_w32
  else if s.op == opMinI32 then
    int32 "rj_arith_v_dual_min_i32_w32" Api.rj_arith_v_dual_min_i32_w32
  else if s.op == opFmaF64 then
    let (a, wa) ← in64 s.src0
    let (b, wb) ← in64 s.src1
    let (c', wc) ← in64 s.src2
    call "rj_arith_v_dual_fma_f64_w32_gfx1250" Api.rj_arith_v_dual_fma_f64_w32_gfx1250
      (flagsF64 mode arith) (negABC s.neg) exec status
      [("d", v64 fun _ => 0), ("a", v64 a), ("b", v64 b), ("c", v64 c')] (wa ++ wb ++ wc)
  else if s.op == opAddF64 then
    bin64 "rj_arith_v_dual_add_f64_w32_gfx1250" Api.rj_arith_v_dual_add_f64_w32_gfx1250
  else if s.op == opMulF64 then
    bin64 "rj_arith_v_dual_mul_f64_w32_gfx1250" Api.rj_arith_v_dual_mul_f64_w32_gfx1250
  else if s.op == opMaxNumF64 then
    bin64 "rj_arith_v_dual_max_num_f64_w32_gfx1250" Api.rj_arith_v_dual_max_num_f64_w32_gfx1250
  else if s.op == opMinNumF64 then
    bin64 "rj_arith_v_dual_min_num_f64_w32_gfx1250" Api.rj_arith_v_dual_min_num_f64_w32_gfx1250
  else return ([.error .unimplementedInstruction], none)

/-! ## The pair (`execute_dual_pair<2>`) -/

/-- Commit one slot's result on `mask` (`commit` of `execute_dual_pair`): a 64-bit destination
writes register pairs (`write_operand64`, the low words then the high words of `d`), a 32-bit one
the words of `d`'s first register (`commit_dual_word`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:78-95 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:16-26 @ e74d2436 -/
def commit (c : WaveConfig) (s : Slot) (mask : BitVec 64) (out : MirrorOut) : Rd (List Write) :=
  if s.wide then
    let rec
      /-- The per-lane `write_operand64` store loop of a 64-bit commit over the lanes `ls`.

      Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:81-90 @ e74d2436 -/
      go : List Nat → Rd (List Write)
      | [] => pure []
      | l :: ls => do
        let w ← if mask.getLsbD l then
            writeLane64P c s.dst l (dWord out 1 l ++ dWord out 0 l)
          else pure []
        let ws ← go ls
        pure (w ++ ws)
    go (List.range c.lanes)
  else writeLanes32P c s.dst mask (dWord out 0)

/-- `execute_dual_pair<2>` on the two slots of `words` with the EXEC mask `exec` (module
comment). The NaN allowances of each slot's committed words come from its own output.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:55-101 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:30-49 @ e74d2436 -/
def dualPair (c : WaveConfig) (words : Array (BitVec 32)) (exec : BitVec 64) : Body := do
  let (x, y) := slots words
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (wx, ox) ← runSlot c x exec 0
  let some outX := ox
    | return { writes := wx ++ (if failed wx then [] else [.error .unsupportedOperandValue]) }
  let (wy, oy) ← runSlot c y exec (statusOut outX 0)
  let reads := wx ++ wy
  let some outY := oy
    | return { writes := reads ++ (if failed reads then [] else [.error .unsupportedOperandValue]) }
  if failed reads then return { writes := reads }
  let cx ← liftRd (commit c x (exec &&& wm) outX)
  if failed cx then return { writes := reads ++ cx }
  let cy ← liftRd (commit c y (exec &&& wm) outY)
  if failed cy then return { writes := reads ++ cx ++ cy }
  let causes := statusOut outY (statusOut outX 0)
  return { writes := reads ++ cx ++ cy ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
           causes, allow := allowOf outX "d" cx ++ allowOf outY "d" cy }

/-! ## The static operand check (`INVALID_VOPD_OPERANDS`) -/

/-- The VGPR an operand denotes for liveness (`to_register_ref` of class VGPR), before the MSB
banks: none for a sized-zero or fieldless operand, a scalar or a constant.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:1933-1990 @ e74d2436 -/
def vgprRef (o : Opnd) : Option Nat :=
  if o.size == 0 || o.fieldless then none else staticVgprOffset o.type o.ev

/-- `Operand::const_value` is set: an immediate type, or a non-register selector that resolves
statically (an inline constant).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:842-853 @ e74d2436 -/
def isConst (o : Opnd) : Bool :=
  o.type.isImmediate || ((vgprRef o).isNone && (resolveSrcScalarStatically o.ev).isSome)

/-- `bank_conflict`: two VGPR operands share a 32-bit bank (`index % 4`; a 64-bit operand also
the next bank) unless they are the same register of the same size.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:348-365 @ e74d2436 -/
def bankConflict (a b : Opnd) : Bool :=
  match vgprRef a, vgprRef b with
  | some x, some y =>
    let mask (i bits : Nat) : Nat := 2 ^ (i % 4) ||| (if bits == 64 then 2 ^ ((i + 1) % 4) else 0)
    !(x == y && a.size == b.size) && (mask x a.size &&& mask y b.size) != 0
  | _, _ => false

/-- The constructor's `INVALID_VOPD_OPERANDS` flag: a bank conflict between the two `src0`s (not
for MOV/MOV), the two SRC1-port sources, and the two SRC2-port sources (VOPD3: both slots with an
explicit `src2`; VOPDXY: two FMAMK `vsrc1`s of the same parity, unless shared), or more than two
distinct scalar inputs (EXEC and SCC counted as one) plus the literal.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:346-426 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:433-443 @ e74d2436 -/
def invalidOperands (words : Array (BitVec 32)) : Bool :=
  let w0 := (words.getD 0 0).toNat
  let w1 := (words.getD 1 0).toNat
  let w2 := (words.getD 2 0).toNat
  let f := Decode.Cdna5.vopdFields w0 w1 w2
  let st := Decode.Cdna5.vopdState w0 w1 w2
  let o (k : Nat) : Opnd := Opnd.ofDecoded (st.slots.getD k default)
  let split := f.opx == opMovB32 && f.opy == opMovB32
  let src1Port (op : Nat) : Bool := op != opMovB32 && (f.vopd3 || op != opFmamkF32)
  let hasSrc2 (op : Nat) : Bool := op == opCndmaskB32 || op == opFmaF32 || op == opFmaF64
  let port2 :=
    if f.vopd3 then hasSrc2 f.opx && hasSrc2 f.opy && bankConflict (o 4) (o 7)
    else
      let x := o 3
      let y := o 6
      f.opx == opFmamkF32 && f.opy == opFmamkF32 && !(x.ev == y.ev && x.size == y.size) &&
        x.ev % 2 == y.ev % 2
  let sels := (st.src.filterMap fun k =>
    let s := o k
    if (vgprRef s).isSome || isConst s then none
    else if s.ev == 126 || s.ev == 127 || s.ev == 253 then some 126
    else if s.ev ≥ 124 then none
    else some s.ev).eraseDups
  (!split && bankConflict (o 2) (o 5)) || (src1Port f.opx && src1Port f.opy &&
    bankConflict (o 3) (o 6)) || port2 || sels.length + (if f.lit.isSome then 1 else 0) > 2

/-- The reason of the static VOPD check.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2055-2058 @ e74d2436 -/
def invalidReason : String := "invalid VOPD operand combination"

/-- `Vopd::execute_impl` on a VOPD/VOPD3 window (`words`) after `check_static_isa_diagnostics`:
the static check reports `invalidOperands` on a Wave32 wave with a nonempty EXEC (it runs in
`execute_instruction_locked` after the setreg-hazard drop and before the class callback, where
nothing observes it); then a Wave64 wave reports `InvalidInstructionEncoding`, a Wave32 wave runs
`dualPair`. The two-inline-zero-move fast path (`execute_dual_zero_moves`) commits what
`dualPair` commits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1689 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2058 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:51-307 @ e74d2436 -/
def pair (c : WaveConfig) (words : Array (BitVec 32)) : Body := do
  if c.waveSize != .w32 then return { writes := [.error .invalidInstructionEncoding] }
  let exec ← liftRd (execMaskP c)
  let ev := if exec != 0 && invalidOperands words then Diag.ub invalidReason else []
  let r ← dualPair c words exec
  return { r with events := ev ++ r.events }

end RjIsa.Glue.Cdna5.Vopd
