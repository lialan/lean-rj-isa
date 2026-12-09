-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintLane
import RjIsa.Exec.Cdna4

/-!
# U-VINT class descriptors and their interpreter (cdna4)

The 571 VINT classes are a few mechanical shapes of the generated cdna4 bodies
(`vop{1,2,3,c}_exec.cpp`, `ds_exec.cpp`). `tools/exec_gen/vint.py` reads each class's ExecSpec
record and emits a `Spec`: its glue shape with the static arguments of the C++ call (entry
point, modifier expression, operand slots, byte selections, commit). `Spec.body` is the one
interpreter of those descriptors; `Spec.form` the `Cdna4.Form` the family table registers.

Modifier paths: the VOP1, VOP2 and VOPC bodies route `src0 = SRC_DPP` (250) and `src0 = SRC_SDWA`
(249) to `execute_modifier_impl` or SDWA helpers, and the decoder gives such sources a DPP/SDWA
delegate. The Lean model has neither (unit U-DPPSDWA), so `Spec.body` answers a gap for those
encodings, in one place (`ModPath.gap?`), before the shape runs.
-/

namespace RjIsa.Exec.Hand.Cdna4.Vint

open RjIsa.Operand RjIsa.Exec RjIsa.Glue RjArith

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

/-! ## Interpreter -/

/-- An encoding field of a modifier term.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:732-740 @ e74d2436 -/
def Field.get (i : Decode.DecodedInst) : Field → Nat
  | .clamp => i.get "clamp"
  | .abs => i.get "abs"
  | .neg => i.get "neg"
  | .opsel => i.opSel

/-- A modifier term on a decoded instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2150-2156 @ e74d2436 -/
def Term.eval (i : Decode.DecodedInst) : Term → BitVec 64
  | .bit f mask b => if f.get i &&& mask != 0 then b else 0
  | .bitop3 => BitVec.ofNat 64 ((i.get "omod" <<< 6) ||| (i.get "abs" <<< 3) ||| i.get "neg")

/-- A modifier word: the OR of its terms.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2150-2156 @ e74d2436 -/
def evalMods (i : Decode.DecodedInst) (ts : List Term) : BitVec 64 :=
  ts.foldl (fun acc t => acc ||| t.eval i) 0

/-- The operand in a slot (inert when absent, never for a decoded VINT form).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/instruction.h:95-112 @ e74d2436 -/
def Slot.get (srcs dsts : List Opnd) : Slot → Opnd
  | .src k => Cdna4.opnd srcs k
  | .dst k => Cdna4.opnd dsts k

/-- A byte selection on a decoded instruction and its modifier word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2162-2165 @ e74d2436 -/
def Bytes.eval (i : Decode.DecodedInst) (mods : BitVec 64) : Bytes → BitVec 4
  | .full => 0xF
  | .opselHalf mask => if i.opSel &&& mask != 0 then 0xC else 0x3
  | .highD => if mods &&& aluHighD != 0 then 0xC else 0xF

/-- `ModPath`: the gap of a DPP/SDWA encoding (`src0` is `SRC_DPP` or `SRC_SDWA`), detected in
this one place for every VINT class.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:31-37 @ e74d2436 -/
def ModPath.gap? (p : ModPath) (i : Decode.DecodedInst) : Option String :=
  match p with
  | .plain => none
  | .dppSdwa =>
    if isModifierSrc0 (i.get "src0") then some "DPP/SDWA modifier path is not modeled (U-DPPSDWA)"
    else none

/-- The carry-in mask and its reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:386-404 @ e74d2436 -/
def CarryIn.read (c : WaveConfig) (srcs dsts : List Opnd) : CarryIn → Rd (BitVec 64 × List Write)
  | .zero => pure (0, [])
  | .vcc => do
    let exec ← execMaskP c
    if exec == 0 then pure (0, []) else do
      let v ← vccRawP c
      pure (v, [])
  | .sgpr s => do
    let exec ← execMaskP c
    if exec == 0 then pure (0, []) else readWaveMaskScalarP c (s.get srcs dsts)

/-- The `v_cndmask` condition mask and its reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2193-2205 @ e74d2436 -/
def Cond.read (c : WaveConfig) (srcs dsts : List Opnd) : Cond → Rd (BitVec 64 × List Write)
  | .vcc => do
    let v ← vccMaskP c
    pure (v, [])
  | .sgpr s => readWaveMaskScalarP c (s.get srcs dsts)

/-- The body of a shape on the decoded instruction and its operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1-40 @ e74d2436 -/
def Shape.run (sp : Shape) (entry : String) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) : Body :=
  let op := Slot.get srcs dsts
  let af := c.arithmeticFlags
  match sp with
  | .cmp m bA bB mods a b commit sd =>
    executeCompare c entry m bA bB (evalMods i mods) (op a) (op b) m.constant
      (commit.run c (op sd))
  | .fcmp m bits mods a b commit sd =>
    executeFloatCompare c entry m bits (evalMods i mods) (op a) (op b) (commit.run c (op sd))
  | .unary m mods d a dB =>
    let mv := evalMods i mods
    executeUnary32B c entry m af mv (op d) (op a) (dB.eval i mv)
  | .binary m mods d a b => executeBinary32 c entry m af (evalMods i mods) (op d) (op a) (op b)
  | .ternary m mods d a b cc aB bB cb =>
    let mv := evalMods i mods
    executeTernary32 c entry m af mv (op d) (op a) (op b) (op cc) (aB.eval i mv) (bB.eval i mv)
      (if cb then i.opSel % 4 else 0)
  | .int16 m mods n zh full d a b cc =>
    executeInteger16 c entry m af (evalMods i mods) n zh full (op d) (op a) (op b) (op cc)
  | .carry m mods d a b cin commit sd => do
    let (ci, rs) ← liftRd (cin.read c srcs dsts)
    executeCarry32 c entry m af (evalMods i mods) (op d) (op a) (op b) ci rs
      (commit.run c (op sd))
  | .cndmask m mods d a b cond => do
    let exec ← liftRd (execMaskP c)
    if exec == 0 then return { writes := [] }
    let (cv, rs) ← liftRd (cond.read c srcs dsts)
    executeConditional c entry m af (evalMods i mods) (op d) (op a) (op b) cv rs
  | .shift64 m mods d a b => executeShift64 c entry m af (evalMods i mods) (op d) (op a) (op b)
  | .shiftAdd64 m mods d a b cc =>
    executeShiftAdd64 c entry m af (evalMods i mods) (op d) (op a) (op b) (op cc)
  | .mad64 m mods d a b cc sd =>
    executeMad64 c entry m af (evalMods i mods) (op d) (op a) (op b) (op cc)
      (MaskCommit.sdst.run c (op sd))
  | .pairMove d a => executePairMove c (op d) (op a)
  | .qsad m mods d a b cc packed =>
    executeQsad c entry m af (evalMods i mods) (op d) (op a) (op b) (op cc) packed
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
    executeDsPermute c entry m (op d) (op addr) (op data) (i.get "offset0" ||| (i.get "offset1" <<< 8))
  | .dsSwizzle d a => executeDsSwizzle c (op d) (op a) (i.get "offset0" ||| (i.get "offset1" <<< 8))
  | .nop => done []
  | .clrexcp => executeClrexcp

/-- The class body: the modifier-path gap, else the shape.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:31-37 @ e74d2436 -/
def Spec.body (s : Spec) (c : WaveConfig) (i : Decode.DecodedInst) (srcs dsts : List Opnd) :
    Body :=
  match s.modPath.gap? i with
  | some r => gap s!"{s.name}: {r}"
  | none => s.shape.run s.entry c i srcs dsts

/-- The table entry of a descriptor.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:31-37 @ e74d2436 -/
def Spec.form (s : Spec) : Cdna4.Form :=
  { name := s.name, isValu := s.isValu, isSalu := false, vskip := s.vskip, body := s.body }

end RjIsa.Exec.Hand.Cdna4.Vint
