-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintLane
import RjIsa.Exec.Cdna4
import RjIsa.Perf.Vint

/-!
# U-VINT class descriptors and their interpreter (cdna4)

The 571 VINT classes are a few mechanical shapes of the generated cdna4 bodies
(`vop{1,2,3,c}_exec.cpp`, `ds_exec.cpp`). `tools/exec_gen/vint.py` reads each class's ExecSpec
record and emits a `Spec`: its glue shape with the static arguments of the C++ call (entry
point, modifier expression, operand slots, byte selections, commit). The descriptor types live in
`RjIsa.Exec.Vint` (data, no provenance); `specBody` is the one interpreter of those descriptors and
`specForm` the `Cdna4.Form` the family table registers.

Modifier paths: the VOP1, VOP2 and VOPC bodies route `src0 = SRC_DPP` (250) and `src0 = SRC_SDWA`
(249) to `execute_modifier_impl` or SDWA helpers, and the decoder gives such sources a DPP/SDWA
delegate. The Lean model has neither (unit U-DPPSDWA), so `specBody` answers a gap for those
encodings, in one place (`modPathGap?`), before the shape runs.
-/

namespace RjIsa.Exec.Vint

open RjArith

/-! ## Descriptors -/

/-- Encoding fields a modifier term tests (`inst_.clamp`, `inst_.abs`, `inst_.neg`,
`amdgpu::vop3_opsel(inst_)`). -/
inductive Field where
  | clamp | abs | neg | opsel

/-- One term of a modifier word. -/
inductive Term where
  /-- `(field & mask) ? bit : 0`. -/
  | bit (f : Field) (mask : Nat) (b : BitVec 64)
  /-- `(inst_.omod << 6) | (inst_.abs << 3) | inst_.neg` (BITOP3 truth table bits). -/
  | bitop3

/-- An operand of the decoded instruction: source or destination position. -/
inductive Slot where
  | src (k : Nat)
  | dst (k : Nat)

/-- A byte selection argument. -/
inductive Bytes where
  | full
  /-- `(opsel & mask) ? 0xC : 0x3`. -/
  | opselHalf (mask : Nat)
  /-- `modifiers & RJ_ARITH_ALU_HIGH_D ? 0xC : 0xF`. -/
  | highD

/-- A carry-in mask. -/
inductive CarryIn where
  | zero
  /-- `wf.exec() ? wf.vcc() : 0u`. -/
  | vcc
  /-- `wf.exec() ? read_wave_mask_scalar(s, wf) : 0u`. -/
  | sgpr (s : Slot)

/-- A `v_cndmask` condition. -/
inductive Cond where
  /-- `wf.vcc_mask()`. -/
  | vcc
  /-- `read_wave_mask_scalar(s, wf)`. -/
  | sgpr (s : Slot)

/-- The glue shape of a class, with the static arguments of its C++ call. -/
inductive Shape where
  | cmp (m : CmpMirror) (bitsA bitsB : Nat) (mods : List Term) (a b : Slot) (commit : MaskCommit)
      (sd : Slot)
  | fcmp (m : CmpMirror) (bits : Nat) (mods : List Term) (a b : Slot) (commit : MaskCommit)
      (sd : Slot)
  | unary (m : Mirror) (mods : List Term) (d a : Slot) (dBytes : Bytes)
  | binary (m : Mirror) (mods : List Term) (d a b : Slot)
  | ternary (m : Mirror) (mods : List Term) (d a b c : Slot) (aBytes bBytes : Bytes)
      (countByte : Bool)
  | int16 (m : Mirror) (mods : List Term) (n : Nat) (zeroHigh full : Bool) (d a b c : Slot)
  | carry (m : Mirror) (mods : List Term) (d a b : Slot) (cin : CarryIn) (commit : MaskCommit)
      (sd : Slot)
  | cndmask (m : Mirror) (mods : List Term) (d a b : Slot) (cond : Cond)
  | shift64 (m : Mirror) (mods : List Term) (d a b : Slot)
  | shiftAdd64 (m : Mirror) (mods : List Term) (d a b c : Slot)
  | mad64 (m : Mirror) (mods : List Term) (d a b c : Slot) (sd : Slot)
  | pairMove (d a : Slot)
  | qsad (m : Mirror) (mods : List Term) (d a b c : Slot) (packed : Bool)
  | perm (mods : List Term) (d a b c : Slot)
  | readLane (first : Bool) (d a lane : Slot)
  | writeLane (d a sel : Slot)
  | swap (d a : Slot)
  | permlaneSwap (stride : Nat) (d a : Slot)
  | dsPermute (m : Mirror) (d addr data : Slot)
  | dsSwizzle (d a : Slot)
  | nop
  | clrexcp

/-- Whether the body routes the DPP/SDWA encodings to modifier code. -/
inductive ModPath where
  | plain
  | dppSdwa

/-- A generated class descriptor. -/
structure Spec where
  name : String
  /-- The Wave64 rj-arith entry point (gap messages). -/
  entry : String
  isValu : Bool
  vskip : Bool
  modPath : ModPath
  shape : Shape

end RjIsa.Exec.Vint

namespace RjIsa.Exec.Hand.Cdna4.Vint

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vint RjIsa.Glue RjArith

/-! ## Interpreter -/

/-- An encoding field of a modifier term (`inst_.clamp`, `inst_.abs`, `inst_.neg`,
`vop3_opsel(inst_)`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:732-740 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2143-2147 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1126-1128 @ e74d2436 -/
def fieldGet (i : Decode.DecodedInst) : Field → Nat
  | .clamp => i.get "clamp"
  | .abs => i.get "abs"
  | .neg => i.get "neg"
  | .opsel => i.opSel

/-- A modifier term on a decoded instruction: `(field & mask) ? BIT : 0`, or the `V_BITOP3`
truth-table word `(omod << 6) | (abs << 3) | neg`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2144-2147 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2392-2398 @ e74d2436 -/
def termEval (i : Decode.DecodedInst) : Term → BitVec 64
  | .bit f mask b => if fieldGet i f &&& mask != 0 then b else 0
  | .bitop3 => BitVec.ofNat 64 ((i.get "omod" <<< 6) ||| (i.get "abs" <<< 3) ||| i.get "neg")

/-- A modifier word: the OR of its terms.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2144-2147 @ e74d2436 -/
def evalMods (i : Decode.DecodedInst) (ts : List Term) : BitVec 64 :=
  ts.foldl (fun acc t => acc ||| termEval i t) 0

/-- The operand in a slot: a position in the constructor's `src_operands_` or `dst_operands_`
(inert when absent, never for a decoded VINT form).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1.cpp:113-114 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1.cpp:4907-4910 @ e74d2436 -/
def slotGet (srcs dsts : List Opnd) : Slot → Opnd
  | .src k => Cdna4.opnd srcs k
  | .dst k => Cdna4.opnd dsts k

/-- A byte selection on a decoded instruction and its modifier word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2148-2150 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1041-1045 @ e74d2436 -/
def bytesEval (i : Decode.DecodedInst) (mods : BitVec 64) : Bytes → BitVec 4
  | .full => 0xF
  | .opselHalf mask => if i.opSel &&& mask != 0 then 0xC else 0x3
  | .highD => if mods &&& aluHighD != 0 then 0xC else 0xF

/-- `ModPath`: the gap of a DPP/SDWA encoding (`src0` is `SRC_DPP` or `SRC_SDWA`), detected in
this one place for every VINT class.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:2024-2028 @ e74d2436 -/
def modPathGap? (p : ModPath) (i : Decode.DecodedInst) : Option String :=
  match p with
  | .plain => none
  | .dppSdwa =>
    if isModifierSrc0 (i.get "src0") then some "DPP/SDWA modifier path is not modeled (U-DPPSDWA)"
    else none

/-- The carry-in mask and its reads: `wf.exec() ? wf.vcc() : 0u` (VOP2) or
`wf.exec() ? read_wave_mask_scalar(src2, wf) : 0u` (VOP3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:1594 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:7139 @ e74d2436 -/
def carryInRead (c : WaveConfig) (srcs dsts : List Opnd) : CarryIn → Rd (BitVec 64 × List Write)
  | .zero => pure (0, [])
  | .vcc => do
    let exec ← execMaskP c
    if exec == 0 then pure (0, []) else do
      let v ← vccRawP c
      pure (v, [])
  | .sgpr s => do
    let exec ← execMaskP c
    if exec == 0 then pure (0, []) else readWaveMaskScalarP c (slotGet srcs dsts s)

/-- The `v_cndmask` condition mask and its reads: `wf.vcc_mask()` (VOP2) or
`read_wave_mask_scalar(src2, wf)` (VOP3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:38-40 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1129-1131 @ e74d2436 -/
def condRead (c : WaveConfig) (srcs dsts : List Opnd) : Cond → Rd (BitVec 64 × List Write)
  | .vcc => do
    let v ← vccMaskP c
    pure (v, [])
  | .sgpr s => readWaveMaskScalarP c (slotGet srcs dsts s)

/-- The diagnostics of `carryInRead`: a VOP3 carry-in read on a non-empty EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:7139 @ e74d2436 -/
def carryInUbP (c : WaveConfig) (srcs dsts : List Opnd) : CarryIn → Rd (List Event)
  | .sgpr s => do
    let exec ← execMaskP c
    if exec == 0 then pure [] else Glue.Diag.maskSrcP c (slotGet srcs dsts s)
  | _ => pure []

/-- The diagnostics of `condRead`: a VOP3 condition read.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1129-1131 @ e74d2436 -/
def condUbP (c : WaveConfig) (srcs dsts : List Opnd) : Cond → Rd (List Event)
  | .sgpr s => Glue.Diag.maskSrcP c (slotGet srcs dsts s)
  | _ => pure []

/-- `b` with the diagnostics of its condition read (`condUbP`): only an SGPR-pair condition with
a crossing selector has any, so any other condition leaves `b` itself.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1129-1131 @ e74d2436 -/
def withCondUb (c : WaveConfig) (srcs dsts : List Opnd) : Cond → Body → Body
  | .sgpr s, b => Glue.Diag.withEventsIf c [slotGet srcs dsts s]
      (condUbP c srcs dsts (.sgpr s)) (fun _ => pure []) b
  | _, b => b

/-- The byte offset of the LDS lane ops, `offset0 | offset1 << 8`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1761 @ e74d2436 -/
def dsOffset (i : Decode.DecodedInst) : Nat := i.get "offset0" ||| (i.get "offset1" <<< 8)

/-- The body of a shape on the decoded instruction and its operands: the shared helper with the
modifier word, byte selections and operands of the generated body; `V_CNDMASK` returns on an
empty EXEC before reading its condition, `V_READLANE` reads its lane selector first, the LDS
lane ops take `offset0 | offset1 << 8`, `V_ALIGNBIT`/`V_ALIGNBYTE` count bytes from `opsel & 3`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:35-40 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:3573-3576 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1760-1763 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1836-1841 @ e74d2436 -/
def runShape (sp : Shape) (entry : String) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) : Body :=
  let op := slotGet srcs dsts
  let af := c.arithmeticFlags
  match sp with
  | .cmp m bA bB mods a b commit sd =>
    Diag.withEventsIf c (srcs ++ dsts) (compareInputsUbP c (op a) (op b) bA bB (cmpConstant m))
      (fun _ => commitUbP c (op sd) commit)
      (executeCompare c entry m bA bB (evalMods i mods) (op a) (op b) (cmpConstant m)
        (runMaskCommit c (op sd) commit))
  | .fcmp m bits mods a b commit sd =>
    Diag.withEventsIf c (srcs ++ dsts) (floatCompareInputsUbP c m bits (op a) (op b))
      (fun _ => commitUbP c (op sd) commit)
      (executeFloatCompare c entry m bits (evalMods i mods) (op a) (op b)
        (runMaskCommit c (op sd) commit))
  | .unary m mods d a dB =>
    let mv := evalMods i mods
    executeUnary32B c entry m af mv (op d) (op a) (bytesEval i mv dB)
  | .binary m mods d a b => executeBinary32 c entry m af (evalMods i mods) (op d) (op a) (op b)
  | .ternary m mods d a b cc aB bB cb =>
    let mv := evalMods i mods
    executeTernary32 c entry m af mv (op d) (op a) (op b) (op cc) (bytesEval i mv aB)
      (bytesEval i mv bB)
      (if cb then i.opSel % 4 else 0)
  | .int16 m mods n zh full d a b cc =>
    executeInteger16 c entry m af (evalMods i mods) n zh full (op d) (op a) (op b) (op cc)
  | .carry m mods d a b cin commit sd =>
    Diag.withEventsIf c (srcs ++ dsts) (carryInUbP c srcs dsts cin) (fun _ => commitUbP c (op sd) commit) do
      let (ci, rs) ← liftRd (carryInRead c srcs dsts cin)
      executeCarry32 c entry m af (evalMods i mods) (op d) (op a) (op b) ci rs
        (runMaskCommit c (op sd) commit)
  | .cndmask m mods d a b cond => do
    let exec ← liftRd (execMaskP c)
    if exec == 0 then return { writes := [] }
    withCondUb c srcs dsts cond do
      let (cv, rs) ← liftRd (condRead c srcs dsts cond)
      executeConditional c entry m af (evalMods i mods) (op d) (op a) (op b) cv rs
  | .shift64 m mods d a b =>
    Diag.withEventsIf c (srcs ++ dsts) (vector64UbP c [op b]) (fun _ => pure [])
      (executeShift64 c entry m af (evalMods i mods) (op d) (op a) (op b))
  | .shiftAdd64 m mods d a b cc =>
    Diag.withEventsIf c (srcs ++ dsts) (vector64UbP c [op a, op cc]) (fun _ => pure [])
      (executeShiftAdd64 c entry m af (evalMods i mods) (op d) (op a) (op b) (op cc))
  | .mad64 m mods d a b cc sd =>
    Diag.withEventsIf c (srcs ++ dsts) (vector64UbP c [op cc]) (fun _ => commitUbP c (op sd) .sdst)
      (executeMad64 c entry m af (evalMods i mods) (op d) (op a) (op b) (op cc)
        (runMaskCommit c (op sd) .sdst))
  | .pairMove d a =>
    Diag.withEventsIf c (srcs ++ dsts) (vector64UbP c [op a]) (fun _ => pure []) (executePairMove c (op d) (op a))
  | .qsad m mods d a b cc packed =>
    Diag.withEventsIf c (srcs ++ dsts) (vector64UbP c (if packed then [op a, op cc] else [op a]) (masked := true))
      (fun _ => pure [])
      (executeQsad c entry m af (evalMods i mods) (op d) (op a) (op b) (op cc) packed)
  | .perm mods d a b cc => executePermB32 c (evalMods i mods) (op d) (op a) (op b) (op cc)
  | .readLane first d a lane => do
    if first then executeReadLane c true (op d) (op a) 0 []
    else
      let (l, rs) ← liftRd (readScalar32P c (op lane))
      executeReadLane c false (op d) (op a) l.toNat rs
  | .writeLane d a sel => executeWriteLane c (op d) (op a) (op sel)
  | .swap d a => executeSwap c (op d) (op a)
  | .permlaneSwap stride d a => executePermlaneSwap c stride (op d) (op a)
  | .dsPermute m d addr data =>
    executeDsPermute c entry m (op d) (op addr) (op data) (dsOffset i)
  | .dsSwizzle d a => executeDsSwizzle c (op d) (op a) (dsOffset i)
  | .nop => done []
  | .clrexcp => executeClrexcp

/-- The class body: the modifier-path gap, else the shape.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:2024-2036 @ e74d2436 -/
def specBody (s : Spec) (c : WaveConfig) (i : Decode.DecodedInst) (srcs dsts : List Opnd) :
    Body :=
  match modPathGap? s.modPath i with
  | some r => gap s!"{s.name}: {r}"
  | none => runShape s.shape s.entry c i srcs dsts

/-- The table entry of a descriptor.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:2024-2036 @ e74d2436 -/
def specForm (s : Spec) : Cdna4.Form :=
  { name := s.name, isValu := s.isValu, isSalu := false, vskip := s.vskip, body := specBody s }

end RjIsa.Exec.Hand.Cdna4.Vint
