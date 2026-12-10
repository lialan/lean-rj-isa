-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VintCompare
import RjIsa.Glue.Cdna5.VintLane
import RjIsa.Exec.Families.Cdna5.Dpp

/-!
# cdna5 VINT class descriptors and their interpreter (unit p8-vint)

The 539 gfx1250 VINT classes are a few mechanical shapes of the generated cdna5 bodies
(`vop{1,2,3,c}_exec*.cpp`, `ds_exec.cpp`). `tools/exec_gen/vint.py --arch cdna5` reads each
class's ExecSpec records (`inventory/isa/cdna5/execspec.jsonl`, bodies `impl` and `modifier`)
and emits a `Spec`: its glue shape with the static arguments of the C++ call (Wave32 entry,
modifier expression, operand slots, byte selections, commit), how `execute_impl` dispatches to
`execute_modifier_impl`, and the static choices of that modifier body (`Dpp.Spec`). The
descriptor types live in `RjIsa.Exec.Cdna5.Vint` (data, no provenance); `specBody` is the one
interpreter of those descriptors and `specForm` the `Cdna5.Form` the family table registers.

Modifier paths: `Dpp.body` runs the DPP16/DPP8 template of `execute_modifier_impl` around the
shape (`RjIsa.Exec.Families.Cdna5.Dpp`); the shape sees the plan through `Dpp.Ctx`: the floating
compares narrow their EXEC argument (`Ctx.execMask`), every compare its committed mask
(`Ctx.cmpResult`) and the carry ops their carry-out (`Ctx.carry`).
-/

namespace RjIsa.Exec.Cdna5.Vint

open RjArith (Mirror)

/-- Encoding fields a modifier term tests (`inst_.clamp`, `inst_.abs`, `inst_.neg`,
`amdgpu::vop3_opsel(inst_)`). -/
inductive Field where
  | clamp | abs | neg | opsel
  deriving DecidableEq, Repr

/-- An operand of the decoded instruction: source or destination position, or the full-word
operand of an e32 true16 half (`e32_word_operand`). -/
inductive Slot where
  | src (k : Nat)
  | dst (k : Nat)
  | srcWord (k : Nat)
  | dstWord (k : Nat)
  deriving DecidableEq, Repr

/-- One term of a modifier word. -/
inductive Term where
  /-- `(field & mask) ? bit : 0`. -/
  | bit (f : Field) (mask : Nat) (b : BitVec 64)
  /-- `(inst_.omod << 6) | (inst_.abs << 3) | inst_.neg` (BITOP3 truth table bits). -/
  | bitop3
  /-- `(e32_packed_vgpr_operand(op) && (op.encoding_value() & 0x80)) ? bit : 0`. -/
  | e32High (s : Slot) (b : BitVec 64)
  /-- `vop3_opsel(inst_) & mask` itself (the permlane FI/BOUND_CTRL controls). -/
  | opselBits (mask : Nat)
  deriving DecidableEq, Repr

/-- A byte selection argument. -/
inductive Bytes where
  | const (b : BitVec 4)
  /-- `modifiers & bit ? yes : no`. -/
  | mods (bit : BitVec 64) (yes no : BitVec 4)
  /-- `(opsel & mask) ? yes : no`. -/
  | opsel (mask : Nat) (yes no : BitVec 4)
  deriving DecidableEq, Repr

/-- A carry-in mask. -/
inductive CarryIn where
  | zero
  /-- `wf.exec() ? wf.vcc() : 0u`. -/
  | vcc
  /-- `wf.exec() ? read_wave_mask_scalar(s, wf) : 0u`. -/
  | sgpr (s : Slot)
  deriving DecidableEq, Repr

/-- A `v_cndmask` condition. -/
inductive Cond where
  /-- `wf.vcc_mask()`. -/
  | vcc
  /-- `read_wave_mask_scalar(s, wf)`. -/
  | sgpr (s : Slot)
  deriving DecidableEq, Repr

/-- The M0-relative moves: which operand is relative and how M0 splits. -/
inductive Rel where
  /-- `V_MOVRELD`: the destination at `M0`. -/
  | d
  /-- `V_MOVRELS`: the source at `M0` (v0 when out of range). -/
  | s
  /-- `V_MOVRELSD`: both at `M0`. -/
  | sd
  /-- `V_MOVRELSD_2`: the source at `M0[9:0]`, the destination at `M0[25:16]`. -/
  | sd2
  deriving DecidableEq, Repr

/-- The glue shape of a class, with the static arguments of its C++ call. -/
inductive Shape where
  | cmp (m : Mirror) (bitsA bitsB : Nat) (constant : Bool) (mods : List Term) (a b : Slot)
      (commit : MaskCommit) (sd : Slot)
  | fcmp (m : Mirror) (bits : Nat) (constant : Bool) (mods : List Term) (a b : Slot)
      (commit : MaskCommit) (sd : Slot)
  | unary (m : Mirror) (mods : List Term) (d a : Slot) (aB dB : Bytes)
  | binary (m : Mirror) (mods : List Term) (d a b : Slot) (dB aB : Bytes) (preserve : Bool)
  | binary64 (m : Mirror) (mods : List Term) (d a b : Slot)
  | ternary (m : Mirror) (mods : List Term) (d a b c : Slot) (aB bB : Bytes)
  | int16 (m : Mirror) (mods : List Term) (n : Nat) (zeroHigh full : Bool) (d a b c : Slot)
  | carry (m : Mirror) (mods : List Term) (d a b : Slot) (cin : CarryIn) (commit : MaskCommit)
      (sd : Slot)
  | cndmask (m : Mirror) (mods : List Term) (half : Bool) (d a b : Slot) (cond : Cond)
  | shift64 (m : Mirror) (mods : List Term) (d a b : Slot)
  | shiftAdd64 (m : Mirror) (mods : List Term) (d a b c : Slot)
  | mad64 (m : Mirror) (mods : List Term) (d a b c : Slot) (sd : Slot)
  | mad64nc (m : Mirror) (mods : List Term) (d a b c : Slot)
  | pairMove (d a : Slot)
  | qsad (m : Mirror) (mods : List Term) (d a b c : Slot) (packed : Bool)
  | packedPerm (m : Mirror) (bits : Nat) (d a b c : Slot)
  | permlane16 (m : Mirror) (cross isVar : Bool) (mods : List Term) (d a sel hi : Slot)
  | permlane64
  | groupPerm (m : Mirror) (k : PermKind) (d a sel width : Slot)
  | permlaneIdx (d a width : Slot)
  | readLane (first : Bool) (d a lane : Slot)
  | writeLane (d a sel : Slot)
  | swap (half : Bool) (d a : Slot)
  | permlaneSwap (d a : Slot)
  | dsPermute (m : Mirror) (fi : Bool) (d addr data : Slot)
  | dsSwizzle (d a : Slot)
  /-- `V_MOVREL*`: `execute_move32` (VOP1) or `execute_unary32` with `rj_arith_v_mov_b32` and the
  VOP3 ABS/NEG word, on the M0-relative registers of `vdst` (`d`) and `src0` (`a`). -/
  | movrel (r : Rel) (mods : List Term) (d a : Slot)
  /-- `V_SWAPREL_B32` on the M0-relative registers of `vdst` (`d`) and `src0` (`a`). -/
  | swaprel (d a : Slot)
  | nop

/-- How `execute_impl` reaches `execute_modifier_impl`. -/
inductive Dispatch where
  /-- No modifier path. -/
  | plain
  /-- `modifier_dispatch_dpp`: DPP16 only. -/
  | dpp16
  /-- `modifier_dispatch_dpp_dpp8`. -/
  | dpp
  deriving DecidableEq, Repr

/-- A generated class descriptor. -/
structure Spec where
  name : String
  /-- The Wave32 rj-arith entry point (gap messages). -/
  entry : String
  isValu : Bool
  dispatch : Dispatch
  dpp : Dpp.Spec := {}
  shape : Shape

end RjIsa.Exec.Cdna5.Vint

namespace RjIsa.Exec.Hand.Cdna5.Vint

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP vccRawP vccMaskP getCell)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vint
open RjIsa.Exec.Hand.Cdna5 RjArith
open RjIsa.Glue.Cdna5 (runMaskCommit)

/-! ## Interpreter -/

/-- An encoding field of a modifier term.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:732-740 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_cmp.cpp:968-972 @ e74d2436 -/
def fieldGet (d : Decode.Cdna5.DecodedInst) : Field → Nat
  | .clamp => d.get "clamp"
  | .abs => d.get "abs"
  | .neg => d.get "neg"
  | .opsel => Dpp.vop3Opsel d

/-- `e32_packed_vgpr_operand`: an undelegated 16-bit operand naming a VGPR half (`OPR_VGPR`, or
a VGPR-capable type with a selector at 256 or above).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:126-130 @ e74d2436 -/
def e32Packed (s : Src) : Bool :=
  s.staged.isNone && s.o.size == 16 && (s.o.type == .vgpr || (s.o.isVgpr && 256 ≤ s.o.ev))

/-- `e32_word_operand`: the full-word `OPR_VGPR` operand of an e32 true16 half (selector bits 6:0,
same VGPR-MSB role); any other operand, a staged one included, as it is.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:132-145 @ e74d2436 -/
def e32Word (s : Src) : Src :=
  if e32Packed s then ⟨{ type := .vgpr, size := 32, ev := s.o.ev % 128, role := s.o.role }, none⟩
  else s

/-- The operand in a slot: a position in the constructor's `src_operands_` (with its DPP
delegate) or `dst_operands_`, or the full-word operand of one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:4235-4242 @ e74d2436 -/
def slotSrc (ss : List Src) (dsts : List Opnd) : Slot → Src
  | .src k => srcAt ss k
  | .dst k => ⟨opnd dsts k, none⟩
  | .srcWord k => e32Word (srcAt ss k)
  | .dstWord k => e32Word ⟨opnd dsts k, none⟩

/-- A modifier term on a decoded instruction and its operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_cmp.cpp:968-972 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:4235-4242 @ e74d2436 -/
def termEval (d : Decode.Cdna5.DecodedInst) (ss : List Src) (dsts : List Opnd) : Term → BitVec 64
  | .bit f mask b => if fieldGet d f &&& mask != 0 then b else 0
  | .bitop3 => BitVec.ofNat 64 ((d.get "omod" <<< 6) ||| (d.get "abs" <<< 3) ||| d.get "neg")
  | .e32High s b =>
    let x := slotSrc ss dsts s
    if e32Packed x && x.o.ev &&& 0x80 != 0 then b else 0
  | .opselBits mask => BitVec.ofNat 64 (Dpp.vop3Opsel d &&& mask)

/-- A modifier word: the OR of its terms.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_cmp.cpp:968-972 @ e74d2436 -/
def evalMods (d : Decode.Cdna5.DecodedInst) (ss : List Src) (dsts : List Opnd) (ts : List Term) :
    BitVec 64 :=
  ts.foldl (fun acc t => acc ||| termEval d ss dsts t) 0

/-- A byte selection on a decoded instruction and its modifier word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:4235-4242 @ e74d2436 -/
def bytesEval (d : Decode.Cdna5.DecodedInst) (mods : BitVec 64) : Bytes → BitVec 4
  | .const b => b
  | .mods bit y n => if mods &&& bit != 0 then y else n
  | .opsel mask y n => if Dpp.vop3Opsel d &&& mask != 0 then y else n

/-- The carry-in mask and its reads: `wf.exec() ? wf.vcc() : 0u` (VOP2) or
`wf.exec() ? read_wave_mask_scalar(src2, wf) : 0u` (VOP3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1262 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_alu.cpp:6392 @ e74d2436 -/
def carryInRead (c : WaveConfig) (ss : List Src) (dsts : List Opnd) :
    CarryIn → Rd (BitVec 64 × List Write)
  | .zero => pure (0, [])
  | .vcc => do
    let exec ← execMaskP c
    if exec == 0 then pure (0, []) else do
      let v ← vccRawP c
      pure (v, [])
  | .sgpr s => do
    let exec ← execMaskP c
    if exec == 0 then pure (0, []) else readWaveMaskScalarP c (slotSrc ss dsts s).o

/-- The `v_cndmask` condition mask and its reads: `wf.vcc_mask()` (VOP2) or
`read_wave_mask_scalar(src2, wf)` (VOP3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:28-39 @ e74d2436 -/
def condRead (c : WaveConfig) (ss : List Src) (dsts : List Opnd) :
    Cond → Rd (BitVec 64 × List Write)
  | .vcc => do
    let v ← vccMaskP c
    pure (v, [])
  | .sgpr s => readWaveMaskScalarP c (slotSrc ss dsts s).o

/-- The byte offset of the LDS lane ops, `offset0 | offset1 << 8`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1254 @ e74d2436 -/
def dsOffset (d : Decode.Cdna5.DecodedInst) : Nat := d.get "offset0" ||| (d.get "offset1" <<< 8)

/-- The M0-relative moves (`V_MOVRELD`, `V_MOVRELS`, `V_MOVRELSD`, `V_MOVRELSD_2`): the relative
registers of the destination and source (`relativeP`); a destination out of range does nothing,
a source out of range reads v0; the relative source is staged under the DPP16/DPP8 selectors
(`stageOpndP`); then `execute_move32` (`execute_unary32` with `rj_arith_v_mov_b32` and no
modifiers) or, for VOP3, `execute_unary32` with the ABS/NEG word `mods`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:2430-2447 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_data.cpp:158-178 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:2484-2512 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:2648-2689 @ e74d2436 -/
def runMovrel (r : Rel) (mods : BitVec 64) (vd : Opnd) (s0 : Src) (c : WaveConfig)
    (d : Decode.Cdna5.DecodedInst) : Body := do
  let move := fun (dst : Opnd) (s : Src) => Glue.Cdna5.executeUnary32 c "rj_arith_v_mov_b32_w32"
    Api.rj_arith_v_mov_b32_w32 c.arithmeticFlags mods dst s 0xF 0xF
  let m0 := (← liftRd (getCell .m0)).toNat
  let (sOff, dOff) := if r == .sd2 then (m0 % 1024, (m0 >>> 16) % 1024) else (m0, m0)
  let dst? ← if r == .s then pure (some vd) else do
    let (v?, _) ← liftRd (Glue.Cdna5.relativeP c vd dOff)
    pure (v?.map (Glue.Cdna5.relOpnd vd.size))
  match dst? with
  | none => return { writes := [] }
  | some dst =>
    if r == .d then move dst s0
    else
      let (v?, _) ← liftRd (Glue.Cdna5.relativeP c s0.o sOff)
      let rs := Glue.Cdna5.relOpnd s0.o.size (v?.getD 0)
      let (st, pre) ← liftRd (Dpp.stageOpndP c d rs)
      Glue.DppSdwa.withPre pre (move dst ⟨rs, st⟩)

/-- `V_SWAPREL_B32`: the relative source at `M0[9:0]` and destination at `M0[25:16]`; either out
of range does nothing; then `execute_swap<false>`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:4170-4192 @ e74d2436 -/
def runSwaprel (vd s0 : Opnd) (c : WaveConfig) : Body := do
  let m0 := (← liftRd (getCell .m0)).toNat
  let (sv?, _) ← liftRd (Glue.Cdna5.relativeP c s0 (m0 % 1024))
  let (dv?, _) ← liftRd (Glue.Cdna5.relativeP c vd ((m0 >>> 16) % 1024))
  match sv?, dv? with
  | some si, some di =>
    Glue.Cdna5.executeSwap c false (Glue.Cdna5.relOpnd vd.size di) (Glue.Cdna5.relOpnd s0.size si)
  | _, _ => return { writes := [] }

/-! ## Diagnostics

The undefined-behaviour reports of the 64-bit sources (`VectorInput64` and the 64-bit compare
inputs, both `read_lane64`; `Glue.Cdna5.lane64Ub`), added around a shape's body with
`Glue.Cdna5.withSourceUb`. The Wave32 mask reads and commits (carry-in, condition, scalar mask
destination) read or write one SGPR and report nothing. -/

/-- The diagnostics of the 64-bit sources a shape reads on the lanes of EXEC (`sources`), or of
`EXEC & vgpr_write_mask` (`masked`: `execute_qsad`, `execute_packed_permutation`); none when that mask is empty.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:593-717 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:840-873 @ e74d2436 -/
def vector64UbP (c : WaveConfig) (sources : List Src) (masked : Bool := false) :
    Rd (List Event) := do
  let exec ← execMaskP c
  let wm ← vgprWriteMaskP c
  pure (Glue.Cdna5.vin64Ub c sources (if masked then exec &&& wm else exec))

/-- The sources `execute_packed_permutation<Bits>` reads as `VectorInput64`, in read order: A for
8-bit selectors, B for 6- and 8-bit ones, and C always.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:451-479 @ e74d2436 -/
def packedPerm64 (bits : Nat) (a b cc : Src) : List Src :=
  (if bits == 8 then [a] else []) ++ (if bits == 4 then [] else [b]) ++ [cc]

/-- The diagnostics of `with_compare_inputs` (`Glue.Cdna5.compareInputsP`): the 64-bit sources,
unless the predicate is constant (`skip`) or EXEC is empty.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:23-50 @ e74d2436 -/
def compareInputsUbP (c : WaveConfig) (a b : Src) (bitsA bitsB : Nat) (skip : Bool) :
    Rd (List Event) := do
  let exec ← execMaskP c
  pure (if skip || exec == 0 then []
    else (if bitsA == 64 then Glue.Cdna5.lane64Ub c a else []) ++
      (if bitsB == 64 then Glue.Cdna5.lane64Ub c b else []))

/-- The body of a shape on the decoded instruction, the DPP context and the operands: the shared
helper with the modifier word, byte selections and operands of the generated body. Compares and
carry ops narrow their commits by the context; `V_CNDMASK` returns on an empty EXEC before
reading its condition; `V_READLANE` reads its lane selector first; the LDS lane ops take
`offset0 | offset1 << 8`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopc_exec_cmp.cpp:810-819 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:28-39 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_data.cpp:499-519 @ e74d2436 -/
def runShape (sp : Shape) (x : Dpp.Ctx) (entry : String) (c : WaveConfig)
    (d : Decode.Cdna5.DecodedInst) (ss : List Src) (dsts : List Opnd) : Body :=
  let src := slotSrc ss dsts
  let op := fun s => (slotSrc ss dsts s).o
  let ev := evalMods d ss dsts
  let af := c.arithmeticFlags
  match sp with
  | .cmp m bA bB k mods a b commit sd =>
    Glue.Cdna5.withSourceUb c [src a, src b] (compareInputsUbP c (src a) (src b) bA bB k) <|
    Glue.Cdna5.executeCompare c entry m bA bB (ev mods) (src a) (src b) k
      (fun r => runMaskCommit c (op sd) commit (Dpp.Ctx.cmpResult x r))
  | .fcmp m bits k mods a b commit sd =>
    Glue.Cdna5.withSourceUb c [src a, src b] (compareInputsUbP c (src a) (src b) bits bits k) <|
    Glue.Cdna5.executeFloatCompare c entry m bits (ev mods) (src a) (src b) k (Dpp.Ctx.execMask x)
      (fun r => runMaskCommit c (op sd) commit (Dpp.Ctx.cmpResult x r))
  | .unary m mods dd a aB dB =>
    let mv := ev mods
    Glue.Cdna5.executeUnary32 c entry m af mv (op dd) (src a) (bytesEval d mv aB) (bytesEval d mv dB)
  | .binary m mods dd a b dB aB pres =>
    let mv := ev mods
    Glue.Cdna5.executeBinary32 c entry m af mv (op dd) (src a) (src b) (bytesEval d mv dB)
      (bytesEval d mv aB) pres
  | .binary64 m mods dd a b =>
    Glue.Cdna5.withSourceUb c [src a, src b] (vector64UbP c [src a, src b]) <|
    Glue.Cdna5.executeBinary64 c entry m af (ev mods) (op dd) (src a) (src b)
  | .ternary m mods dd a b cc aB bB =>
    let mv := ev mods
    Glue.Cdna5.executeTernary32 c entry m af mv (op dd) (src a) (src b) (src cc) (bytesEval d mv aB)
      (bytesEval d mv bB)
  | .int16 m mods n zh full dd a b cc =>
    Glue.Cdna5.executeInteger16 c entry m af (ev mods) n zh full (op dd) (src a) (src b) (src cc)
  | .carry m mods dd a b cin commit sd => do
    let (ci, rs) ← liftRd (carryInRead c ss dsts cin)
    Glue.Cdna5.executeCarry32 c entry m af (ev mods) (op dd) (src a) (src b) (cin != .zero) ci rs
      (fun r => runMaskCommit c (op sd) commit (Dpp.Ctx.carry x r))
  | .cndmask m mods half dd a b cond => do
    let exec ← liftRd (execMaskP c)
    if exec == 0 then return { writes := [] }
    let (cv, rs) ← liftRd (condRead c ss dsts cond)
    Glue.Cdna5.executeConditional c entry m af (ev mods) half (op dd) (src a) (src b) cv rs
  | .shift64 m mods dd a b =>
    Glue.Cdna5.withSourceUb c [src b] (vector64UbP c [src b]) <|
    Glue.Cdna5.executeShift64 c entry m af (ev mods) (op dd) (src a) (src b)
  | .shiftAdd64 m mods dd a b cc =>
    Glue.Cdna5.withSourceUb c [src a, src cc] (vector64UbP c [src a, src cc]) <|
    Glue.Cdna5.executeShiftAdd64 c entry m af (ev mods) (op dd) (src a) (src b) (src cc)
  | .mad64 m mods dd a b cc sd =>
    Glue.Cdna5.withSourceUb c [src cc] (vector64UbP c [src cc]) <|
    Glue.Cdna5.executeMad64 c entry m af (ev mods) (op dd) (src a) (src b) (src cc)
      (runMaskCommit c (op sd) .sdst)
  | .mad64nc m mods dd a b cc =>
    Glue.Cdna5.withSourceUb c [src cc] (vector64UbP c [src cc]) <|
    Glue.Cdna5.executeMad64Nc c entry m af (ev mods) (op dd) (src a) (src b) (src cc)
  | .pairMove dd a =>
    Glue.Cdna5.withSourceUb c [src a] (vector64UbP c [src a]) <|
    Glue.Cdna5.executePairMove c (op dd) (src a)
  | .qsad m mods dd a b cc packed =>
    Glue.Cdna5.withSourceUb c (if packed then [src a, src cc] else [src a])
      (vector64UbP c (if packed then [src a, src cc] else [src a]) (masked := true)) <|
    Glue.Cdna5.executeQsad c entry m af (ev mods) (op dd) (src a) (src b) (src cc) packed
  | .packedPerm m bits dd a b cc =>
    Glue.Cdna5.withSourceUb c (packedPerm64 bits (src a) (src b) (src cc))
      (vector64UbP c (packedPerm64 bits (src a) (src b) (src cc)) (masked := true)) <|
    Glue.Cdna5.executePackedPermutation c entry m bits (op dd) (src a) (src b) (src cc)
  | .permlane16 m cross var mods dd a sel hi =>
    Glue.Cdna5.executePermlane16 c entry m cross var (ev mods) (op dd) (src a) (src sel) (src hi)
  | .permlane64 => Glue.Cdna5.executePermlane64 c
  | .groupPerm m k dd a sel w =>
    Glue.Cdna5.executeGroupPermutation c entry m k (op dd) (src a) (src sel) (src w) (d.get "src2")
  | .permlaneIdx dd a w => Glue.Cdna5.executePermlaneIndex c (op dd) (src a) (src w)
  | .readLane first dd a lane =>
    if first then Glue.Cdna5.executeReadLane c true (op dd) (src a) 0 []
    else do
      let (l, rs) ← liftRd (srcScalar32P c (src lane))
      Glue.Cdna5.executeReadLane c false (op dd) (src a) l.toNat rs
  | .writeLane dd a sel => Glue.Cdna5.executeWriteLane c (op dd) (src a) (src sel)
  | .swap half dd a => Glue.Cdna5.executeSwap c half (op dd) (op a)
  | .permlaneSwap dd a => Glue.Cdna5.executePermlaneSwap16 c (op dd) (op a)
  | .dsPermute m fi dd addr data =>
    Glue.Cdna5.executeDsPermute c entry m fi (op dd) (src addr) (src data) (dsOffset d)
  | .dsSwizzle dd a => Glue.Cdna5.executeDsSwizzle c (op dd) (src a) (dsOffset d)
  | .movrel r mods dd a => runMovrel r (ev mods) (op dd) (src a) c d
  | .swaprel dd a => runSwaprel (op dd) (op a) c
  | .nop => return { writes := [] }

/-- The class body: `execute_impl` dispatching to `execute_modifier_impl` on the DPP selectors it
tests (`Dpp.body`), else the shape on the undelegated sources.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1402-1409 @ e74d2436 -/
def specBody (s : Spec) (c : WaveConfig) (i : Inst) : Body :=
  let d : Decode.Cdna5.DecodedInst := { cls := i.cls, words := i.words }
  match s.dispatch with
  | .plain => runShape s.shape Dpp.Ctx.plain s.entry c d (Src.ofList i.srcs) i.dsts
  | .dpp16 => Dpp.body s.name { s.dpp with dpp8 := false } c d i.srcs
      fun x ss => runShape s.shape x s.entry c d ss i.dsts
  | .dpp => Dpp.body s.name s.dpp c d i.srcs fun x ss => runShape s.shape x s.entry c d ss i.dsts

/-- The table entry of a descriptor.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1402-1409 @ e74d2436 -/
def specForm (s : Spec) : Cdna5.Form :=
  { name := s.name, isValu := s.isValu, isSalu := false, kernel := .body (specBody s) }

end RjIsa.Exec.Hand.Cdna5.Vint
