-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Decode.Cdna5.Wmma
import RjArith.Api.Wmma1250
import RjArith.Api.IntegerMatrix
import RjIsa.Glue.Diag

/-!
# cdna5 WMMA and SWMMAC (`vop3p_exec.cpp`, Wave32 matrix bridge)

The gfx1250 matrix classes run through the Wave32 instantiations of the CDNA dense and sparse
matrix bridge (`shared/rj_arith_dense_matrix_exec.h`) on lean-rj-arith's `Wmma1250` (and the
integer `IntegerMatrix`) mirrors:

* `execDense` (`exec_dense_fp_matrix<F, R, 32, Acc, Packed, Wide>`): A and B regions (zeros
  outside the storage block), the accumulator from `Acc` VGPRs or a broadcast constant (Packed:
  `INLINE_C` and one broadcast register; Wide: the low and high words in alternate registers), the
  entry's `controls` word or `instruction_flags`, and the published result;
* `execSparse` (`exec_sparse_matrix<A, B, D, Index, 32, C>`): A, B, index and the tied accumulator
  (`C` registers from the destination), `D` published registers;
* `publish`: `try_bulk_write_vgprs` / `commit_matrix_result` on Wave32: `R` registers from the
  destination on the lanes of the VGPR write mask, nothing outside the block;
* `denseBody`, `sparseBody`: the generated class bodies (resolved VGPR offsets, the register or
  constant accumulator, the class's guard, controls, flags and constant-word rule), instantiated
  per class by `tools/exec_gen/wmma.py` (`RjIsa/Exec/Families/Cdna5/Gen/Wmma.lean`);
* `f64Body` (`V_WMMA_F64_16X16X4_F64`) and `scaleBody` (`V_WMMA_SCALE*_F32_*`, VOP3PX2) are hand
  ports of their ExecSpec `hand` records.

The VOP3P modifier fields are read from the instruction words (`vop3pAt`).
-/

namespace RjIsa.Exec.Cdna5.Wmma

/-! ## Model plumbing

The VOP3P field record, the window of the instruction words, the trivial class parameters and
the guard report, outside the glue's provenance scope. -/

/-- The VOP3P modifier fields a matrix body reads (`inst_.op`, `neg`, `neg_hi`, `opsel`,
`opsel_hi`, `opsel_hi_2`, `clamp`, `src2`). -/
structure Vop3p where
  op : Nat
  neg : Nat
  negHi : Nat
  opsel : Nat
  opselHi : Nat
  opselHi2 : Nat
  clamp : Nat
  src2 : Nat

/-- The words of an instruction as one little-endian number. -/
def window (words : Array (BitVec 32)) : Nat := words.foldr (fun w acc => w.toNat + 2 ^ 32 * acc) 0

/-- No class guard. -/
def guardNone (_f : Vop3p) : Bool := false

/-- No static diagnostic flag. -/
def diagNone (_f : Vop3p) : Bool := false

/-- The `UnsupportedOperandValue` report of a rejected guard. -/
def rejected (pre : List RjIsa.Operand.Write := []) : Result :=
  { writes := pre ++ [.error .unsupportedOperandValue] }

end RjIsa.Exec.Cdna5.Wmma

namespace RjIsa.Glue.Cdna5.Wmma

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP getCell ownsVgpr)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Wmma RjArith
open RjArith.Amdgpu.Matrix (wmmaNegC wmmaAbsC wmmaInlineC wmmaMixedNegC wmmaMixedAbsC)
open RjArith.Matrix (wmmaClamp swmmacIndexKey1)

/-! ## Instruction fields -/

/-- The VOP3P fields of the VOP3P struct at word `k` (`Decode.Cdna5.vop3pField`): word 0 for the
WMMA classes, the scale struct at 0 and the matrix struct at 2 for VOP3PX2.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:80-93 @ e74d2436 -/
def vop3pAt (words : Array (BitVec 32)) (k : Nat) : Vop3p :=
  let g := Decode.Cdna5.vop3pField (window words) k
  { op := g "op", neg := g "neg", negHi := g "neg_hi", opsel := g "opsel", opselHi := g "opsel_hi",
    opselHi2 := g "opsel_hi_2", clamp := g "clamp", src2 := g "src2" }

/-- `Isa::resolved_vgpr_offset(wf, type, encoding_value, vgpr_msb_role())`: the VGPR offset of a
VGPR operand in its MSB bank, none for a scalar or constant.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:106-113 @ e74d2436 -/
def offsetP (o : Opnd) : Rd (Option Nat) := resolvedVgprOffsetP o.type o.ev o.role

/-! ## Flags, controls, guards and register counts -/

/-- `cu.arithmetic_flags()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1198 @ e74d2436 -/
def flagsPlain (_mode : BitVec 32) (arith : BitVec 64) : BitVec 64 := arith

/-- `cu.arithmetic_flags()` with `RJ_ARITH_FP16_OVFL` when `wf.fp16_ovfl()` (MODE bit 23).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1296-1299 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:686 @ e74d2436 -/
def flagsOvfl (mode : BitVec 32) (arith : BitVec 64) : BitVec 64 :=
  arith ||| (if mode.getLsbD WaveState.modeFp16OvflBit then fp16Ovfl else 0)

/-- `(inst_.neg & 4) ? RJ_ARITH_WMMA_NEG_C : 0`, `| RJ_ARITH_WMMA_ABS_C` for `neg_hi & 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1194-1197 @ e74d2436 -/
def ctlNegAbsC (f : Vop3p) : BitVec 64 :=
  (if f.neg &&& 4 != 0 then wmmaNegC else 0) ||| (if f.negHi &&& 4 != 0 then wmmaAbsC else 0)

/-- `matrix_a_fmt = inst_.opsel`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:874 @ e74d2436 -/
def aFmt (f : Vop3p) : Nat := f.opsel

/-- `matrix_b_fmt = (inst_.opsel_hi_2 << 2) | inst_.opsel_hi`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:875 @ e74d2436 -/
def bFmt (f : Vop3p) : Nat := (f.opselHi2 <<< 2) ||| f.opselHi

/-- `RJ_ARITH_WMMA_MIXED_NEG_C` when `neg`, `RJ_ARITH_WMMA_MIXED_ABS_C` when `abs`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:882-887 @ e74d2436 -/
def signs (neg abs : Bool) : BitVec 64 :=
  (if neg then wmmaMixedNegC else 0) ||| (if abs then wmmaMixedAbsC else 0)

/-- `RJ_ARITH_WMMA_MIXED_NEG_C` for `neg & 4`, `RJ_ARITH_WMMA_MIXED_ABS_C` for `neg_hi & 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:882-887 @ e74d2436 -/
def mixedSigns (f : Vop3p) : BitVec 64 := signs (f.neg &&& 4 != 0) (f.negHi &&& 4 != 0)

/-- `matrix_a_fmt | (uint64_t(matrix_b_fmt) << 3)` and the mixed signs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:881-887 @ e74d2436 -/
def ctlMixed (f : Vop3p) : BitVec 64 :=
  BitVec.ofNat 64 (aFmt f ||| (bFmt f <<< 3)) ||| mixedSigns f

/-- The FP4 32x16 controls: the mixed signs only (the formats are fixed).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:2950-2956 @ e74d2436 -/
def ctlMixedSigns (f : Vop3p) : BitVec 64 := mixedSigns f

/-- `(inst_.neg & 3) | ((inst_.opsel & 1u) ? RJ_ARITH_SWMMAC_INDEX_KEY_1 : 0)`, `|
RJ_ARITH_WMMA_CLAMP` for `clamp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:2127-2130 @ e74d2436 -/
def ctlIu8 (f : Vop3p) : BitVec 64 :=
  BitVec.ofNat 64 (f.neg &&& 3) ||| (if f.opsel % 2 == 1 then swmmacIndexKey1 else 0) |||
    (if f.clamp != 0 then wmmaClamp else 0)

/-- `(inst_.opsel & 1u) ? RJ_ARITH_SWMMAC_INDEX_KEY_1 : 0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1499 @ e74d2436 -/
def ctlIndexKey (f : Vop3p) : BitVec 64 := if f.opsel % 2 == 1 then swmmacIndexKey1 else 0

/-- `matrix_a_fmt > 4 || matrix_b_fmt > 4` reports `UnsupportedOperandValue`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:876-880 @ e74d2436 -/
def guardMixed (f : Vop3p) : Bool := aFmt f > 4 || bFmt f > 4

/-- `(inst_.neg | inst_.neg_hi) & 3u` reports `UnsupportedOperandValue`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1491-1495 @ e74d2436 -/
def guardHalfSigns (f : Vop3p) : Bool := (f.neg ||| f.negHi) &&& 3 != 0

/-! ## Static diagnostics

`execute_instruction_locked` runs `check_static_isa_diagnostics` before the class callback (and
the MMA issue path when it submits the instruction), from flags the class constructor sets; the
cdna5 step does not, so the class body reports them first. Of the static flags only
`INVALID_IU_MODIFIERS` is set by a matrix class (`V_WMMA_I32_16X16X64_IU8`). -/

/-- `V_WMMA_I32_16X16X64_IU8`'s constructor sets `INVALID_IU_MODIFIERS` for
`(inst_.neg & 4u) || inst_.neg_hi`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:3909-3911 @ e74d2436 -/
def diagIuModifiers (f : Vop3p) : Bool := f.neg &&& 4 != 0 || f.negHi != 0

/-- The reason `report_static_isa_diagnostics` gives `INVALID_IU_MODIFIERS`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2059-2061 @ e74d2436 -/
def iuModifiers : String := "undefined IU DOT/WMMA modifiers"

/-- `check_static_isa_diagnostics` for a class whose constructor flag is `diag`: one report when
the flag is set and EXEC is not zero.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:198-205 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1688 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2059-2061 @ e74d2436 -/
def staticUbP (c : WaveConfig) (diag : Vop3p → Bool) (f : Vop3p) : Rd (List Event) := do
  if !diag f then return []
  let exec ← execMaskP c
  return if exec != 0 then Diag.ub iuModifiers else []

/-- `registers_for(fmt)`: 16 VGPRs for FP8/BF8, 12 for FP6/BF6, 8 for FP4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:888 @ e74d2436 -/
def registersFor (fmt : Nat) : Nat := if fmt < 2 then 16 else if fmt < 4 then 12 else 8

/-- `registers_for(matrix_a_fmt) * 1`, `registers_for(matrix_b_fmt)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:892 @ e74d2436 -/
def regsMixed (f : Vop3p) : Nat × Nat := (registersFor (aFmt f) * 1, registersFor (bFmt f))

/-- `registers_for(4) * 2`, `registers_for(4)` (the FP4 32x16 form).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:2949-2961 @ e74d2436 -/
def regsF4 (_f : Vop3p) : Nat × Nat := (registersFor 4 * 2, registersFor 4)

/-- `dot_packed16::inline_word<Bf16>(raw, selector)`: the 16-bit encoding of an inline constant
in both halves: the low half of the raw word, for an FP32 inline float (selectors 240-248) its BF16
high half or its FP16 rounding (the discarded 13 fraction bits to even, the exponent rebiased).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dot_packed16.h:18-30 @ e74d2436 -/
def inlineWord (bf16 : Bool) (raw : BitVec 32) (sel : Nat) : BitVec 32 :=
  let bits : BitVec 16 :=
    if 240 ≤ sel && sel ≤ 248 then
      if bf16 then (raw >>> 16).setWidth 16
      else
        let rounded : BitVec 32 := (raw &&& 0x7fffffff) + 0xfff + ((raw >>> 13) &&& 1)
        (((raw >>> 16) &&& 0x8000) ||| ((rounded >>> 13) - ((127 - 15) <<< 10 : BitVec 32))).setWidth 16
    else raw.setWidth 16
  bits.setWidth 32 ||| (bits.setWidth 32 <<< 16)

/-! ## Regions and the result -/

/-- `RegisterAccess::read_vgpr_region` with `read_matrix_pointers` on a Wave32 wave: `count`
registers from `base`, the 32 lanes of each; all zeros when the range is outside the wave's
storage block (no owner). The WMMA lane masks are all 32 lanes, so the region is never unobserved.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1995-2009 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:755-764 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:23-33 @ e74d2436 -/
def regionP (c : WaveConfig) (base count : Nat) : Rd (Nat → Nat → BitVec 32) :=
  if !ownsVgpr c base count then pure fun _ _ => 0
  else do
    let rows ← (List.range count).mapM fun r =>
      (List.range 32).mapM fun l => getCell (.vgpr (base + r) l)
    let arr := (rows.map List.toArray).toArray
    pure fun r l => (arr.getD r #[]).getD l 0

/-- A complete Wave32 operand of `k` VGPRs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:51-52 @ e74d2436 -/
def regsOp (k : Nat) (f : Nat → Nat → BitVec 32) : RjArith.Operand :=
  .ofVgprs (Vector.ofFn (n := k) fun r => vgprOf32 (f r.val))

/-- The broadcast accumulator registers: the low 32 bits in every register, or for a wide (FP64)
accumulator the low word in even and the high word in odd registers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:58-74 @ e74d2436 -/
def constRegs (wide : Bool) (k : BitVec 64) : Nat → Nat → BitVec 32 :=
  fun r _ => if wide && r % 2 == 1 then k.extractLsb' 32 32 else k.setWidth 32

/-- Word `(r, l)` of a VGPR output (0 outside it).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:52-59 @ e74d2436 -/
def outRegLane {n : Nat} (v : OutOperand n) (r l : Nat) : BitVec 32 :=
  if h : r < v.layout.regs then (v.rep[r]'h).lane l else 0

/-- Whether `w` in register `r`, lane `l` of output `v` is allowed: the output with that word
replaced passes `OutOperand.laneAllowed` at lane `l`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_wmma.h:617-626 @ e74d2436 -/
def regLaneOk {n : Nat} (v : OutOperand n) (r l : Nat) (w : BitVec 32) : Bool :=
  if h : r < v.layout.regs ∧ l < n then
    v.laneAllowed (v.rep.set r ((v.rep[r]'h.1).set l w h.2) h.1) ⟨l, h.2⟩
  else false

/-- Some element overlapping word `r` of lane `l` is a NaN the output's freedom map frees: the
only words whose allowed set (`regLaneOk`) has more than the representative.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_wmma.h:617-626 @ e74d2436 -/
def wordFreeNaN {n : Nat} (v : OutOperand n) (r l : Nat) : Bool :=
  if h : l < n then
    let w := v.layout.fmt.width
    (List.range v.layout.count).any fun e =>
      decide (e * w < 32 * (r + 1)) && decide (32 * r < (e + 1) * w) &&
        v.free ⟨l, h⟩ e && v.layout.fmt.isNaN (v.layout.elem v.rep ⟨l, h⟩ e)
  else false

/-- The cells a Wave32 matrix result writes: the lanes of the VGPR write mask `wm` in `count`
registers from `dst`, nothing when the range is outside the wave's block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:37-61 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2011-2031 @ e74d2436 -/
def resultCells (c : WaveConfig) (wm : BitVec 64) (dst count : Nat) : List (Nat × Nat) :=
  if ownsVgpr c dst count then
    (List.range count).flatMap fun r => ((List.range 32).filter wm.getLsbD).map fun l => (r, l)
  else []

/-- Publish the first `count` registers of output `d` of a successful matrix call to the
registers from `dst` (`try_bulk_write_vgprs` with a full write mask, `commit_matrix_result`
otherwise), with the NaN allowances of the words whose element is a free NaN, each with its data
form (`nanSetOfV`, the FFI reply's). A tied BF16F32 accumulator output has more registers than
are published.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2058-2073 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:37-61 @ e74d2436 -/
def publish (c : WaveConfig) (name : String) (out : MirrorOut) (dst count : Nat)
    (pre : List Write) : Body := do
  match outVgpr? out "d" with
  | none => gap s!"{name}: the mirror has no output d"
  | some v =>
    if v.layout.regs < count || out.lanes != 32 then
      gap s!"{name}: output d has {v.layout.regs} registers of {out.lanes} lanes, expected {count} of 32"
    else
      let wm ← liftRd (vgprWriteMaskP c)
      let cells := resultCells c wm dst count
      return { writes := pre ++ cells.map fun (r, l) => Write.word (.vgpr (dst + r) l) (outRegLane v r l)
               allow := cells.filterMap fun (r, l) =>
                 if wordFreeNaN v r l then
                   some { cell := .vgpr (dst + r) l, ok := regLaneOk v r l,
                          wire := nanSetOfV out v r l }
                 else none }

/-! ## The bridge -/

/-- `exec_dense_fp_matrix<F, R, 32, Acc, Packed, Wide>`: after a failed read (`pre`) nothing; a
Wave64 wave or more A/B registers than `F` report `UnsupportedOperandValue`; otherwise the entry
runs on `aRegs` A and `bRegs` B registers and the accumulator (a constant: `INLINE_C` and one
broadcast register when Packed, `Acc` broadcast registers otherwise; else `Acc` registers from
`cBase`), and `R` result registers are published. `instr` passes the controls as
`instruction_flags` (the entries whose mirror frame has no `controls` word); `extra` holds
further mirror operands (block scales).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:23-96 @ e74d2436 -/
def execDense (c : WaveConfig) (name : String) (m : Mirror) (instr : Bool) (factor result acc : Nat)
    (packed wide : Bool) (flags ctl : BitVec 64) (dst a b cBase : Nat) (constC : Option (BitVec 64))
    (aRegs bRegs : Nat) (pre : List Write) (extra : List (String × RjArith.Operand) := []) :
    Body := do
  if failed pre then return { writes := pre }
  if c.waveSize != .w32 || aRegs > factor || bRegs > factor then
    return { writes := pre ++ [.error .unsupportedOperandValue] }
  let av ← liftRd (regionP c a aRegs)
  let bv ← liftRd (regionP c b bRegs)
  let (ctl, cOp) ← match constC with
    | some k =>
      pure (if packed then (ctl ||| wmmaInlineC, regsOp 1 fun _ _ => k.setWidth 32)
        else (ctl, regsOp acc (constRegs wide k)))
    | none => do
      let cv ← liftRd (regionP c cBase acc)
      pure (ctl, regsOp acc cv)
  let ops := [("a", regsOp aRegs av), ("b", regsOp bRegs bv), ("c", cOp)] ++ extra
  let frame : Frame :=
    if instr then .complete flags (some ctl) none ops
    else .complete flags none none (("controls", .ofWord ctl) :: ops)
  match ← callMirror name m frame with
  | none => return { writes := pre ++ [.error .unsupportedOperandValue] }
  | some out => publish c name out dst result pre

/-- `exec_sparse_matrix<A, B, D, Index, 32, C>`: a Wave64 wave reports `UnsupportedOperandValue`;
otherwise A, B, the index registers and the tied accumulator (`C` registers from the destination)
are read over all lanes, and the first `D` registers of the entry's `d` are published to the
destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:100-170 @ e74d2436 -/
def execSparse (c : WaveConfig) (name : String) (m : Mirror) (aRegs bRegs dRegs idxRegs cRegs : Nat)
    (flags ctl : BitVec 64) (dst a b idx : Nat) (pre : List Write) : Body := do
  if failed pre then return { writes := pre }
  if c.waveSize != .w32 then return { writes := pre ++ [.error .unsupportedOperandValue] }
  let av ← liftRd (regionP c a aRegs)
  let bv ← liftRd (regionP c b bRegs)
  let iv ← liftRd (regionP c idx idxRegs)
  let cv ← liftRd (regionP c dst cRegs)
  let frame : Frame := .complete flags none none
    [("controls", .ofWord ctl), ("d", regsOp cRegs cv), ("a", regsOp aRegs av),
     ("b", regsOp bRegs bv), ("index", regsOp idxRegs iv)]
  match ← callMirror name m frame with
  | none => return { writes := pre ++ [.error .unsupportedOperandValue] }
  | some out => publish c name out dst dRegs pre

/-! ## Body templates of `vop3p_exec.cpp` -/

/-- The dense WMMA body: the class's static diagnostic (`staticUbP`, `diag`) first; `vdst`, `src0`
and `src1` must resolve to VGPR offsets (otherwise `UnsupportedOperandValue`); a VGPR `src2` is the
accumulator base, otherwise `read_scalar(src2)` is the constant (with `constWord`, outside
Compatibility semantics, its packed 16-bit `inline_word<Bf16>`); the class `guard` rejects; then
`exec_dense_fp_matrix` with the class's flags, controls and A/B register counts (`regs`, by default
`factor`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:837-893 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1157-1202 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1251-1303 @ e74d2436 -/
def denseBody (c : WaveConfig) (entry : String) (m : Mirror) (instr : Bool)
    (factor result acc : Nat) (packed : Bool) (flags : BitVec 32 → BitVec 64 → BitVec 64)
    (controls : Vop3p → BitVec 64) (guard : Vop3p → Bool) (regs : Option (Vop3p → Nat × Nat))
    (constWord : Option Bool) (diag : Vop3p → Bool) (i : Inst) : Body := do
  let f := vop3pAt i.words 0
  let ev ← liftRd (staticUbP c diag f)
  Diag.addEvents ev do
    let src2 := opnd i.srcs 2
    let some dst ← liftRd (offsetP (opnd i.dsts 0)) | return rejected
    let some a ← liftRd (offsetP (opnd i.srcs 0)) | return rejected
    let some b ← liftRd (offsetP (opnd i.srcs 1)) | return rejected
    let s2 ← liftRd (offsetP src2)
    let (k, ws) ← if s2.isSome then pure (0, []) else liftRd (readScalar32P c src2)
    if guard f then return rejected ws
    let arith := c.arithmeticFlags
    let k := match constWord with
      | some bf16 =>
        if arith &&& semanticsMask != semCompatibility then inlineWord bf16 k f.src2 else k
      | none => k
    let mode ← liftRd (getCell .mode)
    let (aRegs, bRegs) := match regs with
      | some r => r f
      | none => (factor, factor)
    execDense c entry m instr factor result acc packed false (flags mode arith) (controls f) dst a b
      (s2.getD dst) (if s2.isSome then none else some (k.setWidth 64)) aRegs bRegs ws

/-- The sparse SWMMAC body: `vdst`, `src0`, `src1` and the index `src2` must resolve to VGPR
offsets (otherwise `UnsupportedOperandValue`); the class `guard` rejects; then
`exec_sparse_matrix` with the class's flags and controls.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:1456-1500 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:2464-2506 @ e74d2436 -/
def sparseBody (c : WaveConfig) (entry : String) (m : Mirror) (aRegs bRegs dRegs idxRegs cRegs : Nat)
    (flags : BitVec 32 → BitVec 64 → BitVec 64) (controls : Vop3p → BitVec 64)
    (guard : Vop3p → Bool) (i : Inst) : Body := do
  let f := vop3pAt i.words 0
  let some dst ← liftRd (offsetP (opnd i.dsts 0)) | return rejected
  let some a ← liftRd (offsetP (opnd i.srcs 0)) | return rejected
  let some b ← liftRd (offsetP (opnd i.srcs 1)) | return rejected
  let some idx ← liftRd (offsetP (opnd i.srcs 2)) | return rejected
  if guard f then return rejected
  let mode ← liftRd (getCell .mode)
  execSparse c entry m aRegs bRegs dRegs idxRegs cRegs (flags mode c.arithmeticFlags) (controls f)
    dst a b idx []

/-- A dense WMMA class (VALU).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.h:447-455 @ e74d2436 -/
def denseForm (name entry : String) (m : Mirror) (instr : Bool) (factor result acc : Nat)
    (packed : Bool) (flags : BitVec 32 → BitVec 64 → BitVec 64) (controls : Vop3p → BitVec 64)
    (guard : Vop3p → Bool) (regs : Option (Vop3p → Nat × Nat)) (constWord : Option Bool)
    (diag : Vop3p → Bool) : Form :=
  { name, isValu := true, isSalu := false
    kernel := .body fun c i =>
      denseBody c entry m instr factor result acc packed flags controls guard regs constWord diag i }

/-- A sparse SWMMAC class (VALU).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.h:447-455 @ e74d2436 -/
def sparseForm (name entry : String) (m : Mirror) (aRegs bRegs dRegs idxRegs cRegs : Nat)
    (flags : BitVec 32 → BitVec 64 → BitVec 64) (controls : Vop3p → BitVec 64)
    (guard : Vop3p → Bool) : Form :=
  { name, isValu := true, isSalu := false
    kernel := .body fun c i =>
      sparseBody c entry m aRegs bRegs dRegs idxRegs cRegs flags controls guard i }

/-! ## Hand bodies -/

/-- `V_WMMA_F64_16X16X4_F64` (gfx1251): a wave that is not Wave32 with all 32 lanes in EXEC
(`is_gfx1251_wmma_execution_state_valid`) reports `UnsupportedOperandValue`; then the dense body
with a wide accumulator, the constant from `read_scalar64(src2)`, controls `neg | neg_hi << 3` as
`instruction_flags`, and `exec_dense_fp_matrix<4, 16, 32, 16, false, true>`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3018-3064 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:750-752 @ e74d2436 -/
def f64Body (c : WaveConfig) (i : Inst) : Body := do
  let exec ← liftRd (execMaskP c)
  if !(c.waveSize == .w32 && exec == 0xFFFFFFFF) then return rejected
  let f := vop3pAt i.words 0
  let src2 := opnd i.srcs 2
  let some dst ← liftRd (offsetP (opnd i.dsts 0)) | return rejected
  let some a ← liftRd (offsetP (opnd i.srcs 0)) | return rejected
  let some b ← liftRd (offsetP (opnd i.srcs 1)) | return rejected
  let s2 ← liftRd (offsetP src2)
  let (k, ws) ← if s2.isSome then pure (0, []) else liftRd (readScalar64P c src2)
  let ctl := BitVec.ofNat 64 (f.neg ||| (f.negHi <<< 3))
  execDense c "rj_arith_v_wmma_f64_16x16x4_f64_w32" Api.rj_arith_v_wmma_f64_16x16x4_f64_w32 true
    4 16 16 false true c.arithmeticFlags ctl dst a b (s2.getD dst)
    (if s2.isSome then none else some k) 4 4 ws

/-- `scale_word` of one lane: the inline 0 (`OPR_SRC_SIMPLE_POS_INT_MIN`) is the neutral E8M0
scale `0x7f` in every byte; an SGPR (0-105) supplies its bits 7:0 in every byte; a VGPR its packed
per-block bytes (`read_lane64` for SCALE16, `read_lane` otherwise).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3139-3152 @ e74d2436 -/
def scaleWordP (c : WaveConfig) (o : Opnd) (scale16 : Bool) (l : Nat) :
    Rd (BitVec 64 × List Write) :=
  if o.ev == 128 then pure (0x7f7f7f7f7f7f7f7f, [])
  else if o.ev ≤ 105 then do
    let (w, ws) ← readLane32P c o l
    pure ((w &&& 0xff).setWidth 64 * 0x0101010101010101, ws)
  else if scale16 then readLane64P c o l
  else do
    let (w, ws) ← readLane32P c o l
    pure (w.setWidth 64, ws)

/-- The scale words of the consumed lanes (`use l`) of a wave of 32 lanes; 0 elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3161-3175 @ e74d2436 -/
def scalesP (c : WaveConfig) (o : Opnd) (scale16 : Bool) (use : Nat → Bool) :
    Rd ((Nat → BitVec 64) × List Write) :=
  let rec
    /-- The per-lane `scale_word` loop over the lanes `ls`.

    Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3161-3175 @ e74d2436 -/
    go : List Nat → Rd ((Nat → BitVec 64) × List Write)
    | [] => pure (fun _ => 0, [])
    | l :: ls => do
      let r ← if use l then scaleWordP c o scale16 l else pure (0, [])
      let rs ← go ls
      pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)
  go (List.range 32)

/-- A scale operand of `n` registers: the low words, then (SCALE16) the high words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3176-3177 @ e74d2436 -/
def scaleOp (n : Nat) (s : Nat → BitVec 64) : RjArith.Operand :=
  regsOp n fun r l => if r == 0 then (s l).setWidth 32 else (s l).extractLsb' 32 32

/-- The block-scaled controls: the formats unless F4 32x16 (`wide`), the mixed signs, the scale
formats in bits 9:8 and 11:10, the scale halves in bits 12 and 13.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3178-3188 @ e74d2436 -/
def scaleCtl (wide : Bool) (ma mb : Nat) (sgn : BitVec 64) (aSfmt bSfmt aHalf bHalf : Nat) :
    BitVec 64 :=
  (if wide then 0 else BitVec.ofNat 64 (ma ||| (mb <<< 3))) ||| sgn |||
    BitVec.ofNat 64 (aSfmt <<< 8) ||| BitVec.ofNat 64 (bSfmt <<< 10) |||
    BitVec.ofNat 64 (aHalf <<< 12) ||| BitVec.ofNat 64 (bHalf <<< 13)

/-- `V_WMMA_SCALE_F32_*` / `V_WMMA_SCALE16_F32_*` (VOP3PX2: the scale VOP3P struct at word 0, the
matrix struct at word 2; sources `src0`, `src1`, `src2`, `scale_src0`, `scale_src1`): an illegal
matrix/scale format pair reports `UnsupportedOperandValue`; `vdst`, `src0`, `src1` must resolve to
VGPR offsets; the register or constant accumulator; non-FP4 formats above 4 and scale format 3 of a
non-inline scale report `UnsupportedOperandValue`; the scale words of the consumed lanes; the
controls (formats unless F4 32x16, mixed signs, scale formats 9:8 and 11:10, scale halves 12 and
13), and `exec_dense_fp_matrix` with the block-scaled entry of the shape and scale width and the
scales as extra operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3066-3209 @ e74d2436 -/
def scaleBody (c : WaveConfig) (i : Inst) : Body := do
  let s := vop3pAt i.words 0
  let mi := vop3pAt i.words 2
  let wide := mi.op == 0x88
  let ma := if wide then 4 else mi.opsel
  let mb := if wide then 4 else (mi.opselHi2 <<< 2) ||| mi.opselHi
  let aSfmt := s.neg % 4
  let bSfmt := s.negHi % 4
  if !Decode.Cdna5.wmmaFmtPairLegal ma mb aSfmt bSfmt then return rejected
  let src2 := opnd i.srcs 2
  let sc0 := opnd i.srcs 3
  let sc1 := opnd i.srcs 4
  let some dst ← liftRd (offsetP (opnd i.dsts 0)) | return rejected
  let some a ← liftRd (offsetP (opnd i.srcs 0)) | return rejected
  let some b ← liftRd (offsetP (opnd i.srcs 1)) | return rejected
  let s2 ← liftRd (offsetP src2)
  let (k, ws) ← if s2.isSome then pure (0, []) else liftRd (readScalar32P c src2)
  let aScale := s.opsel % 2 ||| ((s.opsel >>> 2) % 2) <<< 1
  let bScale := s.opselHi % 2 ||| (s.opselHi2 % 2) <<< 1
  let scale16 := s.op == 0x3A
  let inl0 := sc0.ev == 128
  let inl1 := sc1.ev == 128
  if (!wide && (ma > 4 || mb > 4)) || (!inl0 && aSfmt == 3) || (!inl1 && bSfmt == 3) then
    return rejected ws
  let (sa, wsa) ← liftRd (scalesP c sc0 scale16 fun l => wide || l / 16 == aScale % 2)
  let (sb, wsb) ← liftRd (scalesP c sc1 scale16 fun l => l / 16 == bScale % 2)
  let ctl := scaleCtl wide ma mb (mixedSigns mi) (if inl0 then 0 else aSfmt)
    (if inl1 then 0 else bSfmt) (aScale % 2) (bScale % 2)
  let n := if scale16 then 2 else 1
  let extra := [("scale_a", scaleOp n sa), ("scale_b", scaleOp n sb)]
  let constC := if s2.isSome then none else some (k.setWidth 64)
  let pre := ws ++ wsa ++ wsb
  let arith := c.arithmeticFlags
  if wide then
    if scale16 then
      execDense c "rj_arith_v_wmma_scale16_f32_32x16x128_f4_w32"
        Api.rj_arith_v_wmma_scale16_f32_32x16x128_f4_w32 false 16 16 16 false false arith ctl dst a b
        (s2.getD dst) constC 16 8 pre extra
    else
      execDense c "rj_arith_v_wmma_scale_f32_32x16x128_f4_w32"
        Api.rj_arith_v_wmma_scale_f32_32x16x128_f4_w32 false 16 16 16 false false arith ctl dst a b
        (s2.getD dst) constC 16 8 pre extra
  else
    if scale16 then
      execDense c "rj_arith_v_wmma_scale16_f32_16x16x128_f8f6f4_w32"
        Api.rj_arith_v_wmma_scale16_f32_16x16x128_f8f6f4_w32 false 16 8 8 false false arith ctl dst
        a b (s2.getD dst) constC (registersFor ma) (registersFor mb) pre extra
    else
      execDense c "rj_arith_v_wmma_scale_f32_16x16x128_f8f6f4_w32"
        Api.rj_arith_v_wmma_scale_f32_16x16x128_f8f6f4_w32 false 16 8 8 false false arith ctl dst
        a b (s2.getD dst) constC (registersFor ma) (registersFor mb) pre extra

end RjIsa.Glue.Cdna5.Wmma
