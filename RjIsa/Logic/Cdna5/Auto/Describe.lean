-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.SaluLanes
import RjIsa.Glue.Cdna5.Vopd

/-!
# Automated region proofs on gfx1250: instruction descriptions for the generator

`describe code` decodes a gfx1250 window the way the issue step does (`decodeWindow` at each
instruction start) and prints one JSON object per instruction: its class, words and size, whether
it is a plain ALU class (`PlainAlu`), its form, the VINT descriptor's entry and shape (for the
unary, binary and ternary shapes also the modifier word and byte selections the shape runs with,
and whether the encoding takes the DPP/SDWA modifier path), the `V_CNDMASK`, `V_CMP` and carry
operands (`cndInfo`, `cmpInfo`, `carryInfo`), the SALU entry and shape (`saluInfo`), the VFP
modifier facts (`vfpInfo`), the VOPD slots and operand check (`vopdInfo`), and for each operand the checks the family lemmas take (`vgprOf?`,
`sgprOf?`, `ssrcOf?`, `sdstOf?`, a state-independent value). `tools/isadiff/auto5.py` runs it to choose each instruction's family;
every choice is re-checked by the generated proof.
-/

namespace RjIsa.Logic.Cdna5.Auto.Describe

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Exec.Cdna5.Vint (Shape)

def jstr (s : String) : String := "\"" ++ s ++ "\""
def jnat? : Option Nat → String
  | some n => toString n
  | none => "null"
def jbool (b : Bool) : String := if b then "true" else "false"
def jhex (v : BitVec 32) : String := jstr ("0x" ++ String.ofList (Nat.toDigits 16 v.toNat))
def jhex64 (v : BitVec 64) : String := jstr ("0x" ++ String.ofList (Nat.toDigits 16 v.toNat))
def jlist (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

/-- The shape's constructor and the flags the families test. -/
def shapeTag : Shape → String
  | .unary .. => jstr "unary"
  | .binary _ _ _ _ _ _ _ preserve => "\"binary" ++ (if preserve then "_preserve" else "") ++ "\""
  | .ternary .. => jstr "ternary"
  | .cndmask .. => jstr "cndmask"
  | .cmp .. => jstr "cmp"
  | .fcmp .. => jstr "fcmp"
  | .carry .. => jstr "carry"
  | .permlane16 _ cross isVar .. =>
    "\"permlane16" ++ (if cross then "_x" else "") ++ (if isVar then "_var" else "") ++ "\""
  | .readLane first .. => jstr (if first then "readfirstlane" else "readlane")
  | .nop => jstr "nop"
  | _ => jstr "other"

def g0 : RjIsa.Operand.Loc → BitVec 64 := fun _ => 0
def g1 : RjIsa.Operand.Loc → BitVec 64 := fun _ => 0xFFFFFFFFFFFFFFFF#64
def g2 : RjIsa.Operand.Loc → BitVec 64 := fun _ => 0x123456789ABCDEF1#64

/-- A value every probe state reads on lanes 0, 5 and 31, with no writes. -/
def constOf? (o : Opnd) : Option (BitVec 32) :=
  let r := (readLane32P cfg o 0).run g0
  if r.2.isEmpty && [g1, g2].all (fun g => [0, 5, 31].all fun l =>
      ((readLane32P cfg o l).run g).1 == r.1 && ((readLane32P cfg o l).run g).2.isEmpty) then
    some r.1
  else none

/-- A value every probe state reads through the scalar read, with no writes. -/
def sconstOf? (o : Opnd) : Option (BitVec 32) :=
  let r := (readScalar32P cfg o).run g0
  if r.2.isEmpty && [g1, g2].all (fun g => ((readScalar32P cfg o).run g).1 == r.1 &&
      ((readScalar32P cfg o).run g).2.isEmpty) then
    some r.1
  else none

def jhex? : Option (BitVec 32) → String
  | some v => jhex v
  | none => "null"

def opnd (o : Opnd) : String :=
  "{\"vgpr\":" ++ jnat? (vgprOf? o) ++ ",\"sgpr\":" ++ jnat? (sgprOf? o) ++ ",\"ssrc\":" ++
    jnat? (ssrcOf? o) ++ ",\"const\":" ++ jhex? (constOf? o) ++ ",\"sdst\":" ++
    jnat? (sdstOf? o) ++ ",\"sconst\":" ++ jhex? (sconstOf? o) ++ ",\"vcclo\":" ++
    jbool (vccLoSrc o) ++ ",\"execlo\":" ++ jbool (execLoSrc o) ++ "}"

/-- The modifier word (`evalMods`) and byte selections (`bytesEval`) a unary, binary or ternary
shape runs with off the modifier path (PERMLANE16/X16: the modifier word, no bytes). -/
def shapeMods (d : Decode.Cdna5.DecodedInst) (i : Inst) : Shape → String
  | .unary _ mods _ _ aB dB => mb mods [aB, dB]
  | .binary _ mods _ _ _ dB aB _ => mb mods [dB, aB]
  | .ternary _ mods _ _ _ _ aB bB => mb mods [aB, bB]
  | .permlane16 _ _ _ mods _ _ _ _ => mb mods []
  | _ => "null"
where
  mb (mods : List RjIsa.Exec.Cdna5.Vint.Term) (bs : List RjIsa.Exec.Cdna5.Vint.Bytes) : String :=
    let mv := Hand.Cdna5.Vint.evalMods d (Src.ofList i.srcs) i.dsts mods
    "{\"mods\":" ++ jhex64 mv ++ ",\"bytes\":" ++
      jlist (bs.map fun b => toString (Hand.Cdna5.Vint.bytesEval d mv b).toNat) ++ "}"

/-- The `v_cndmask` operands: the modifier word, the 16-bit half flag, the destination and
sources, and the condition (`"vcc"` or the scalar source). -/
def cndInfo (d : Decode.Cdna5.DecodedInst) (i : Inst) : Shape → String
  | .cndmask _ mods half dd a b cond =>
    let ss := Src.ofList i.srcs
    let op := fun s => (Hand.Cdna5.Vint.slotSrc ss i.dsts s).o
    "{\"mods\":" ++ jhex64 (Hand.Cdna5.Vint.evalMods d ss i.dsts mods) ++ ",\"half\":" ++
      jbool half ++ ",\"d\":" ++ opnd (op dd) ++ ",\"a\":" ++ opnd (op a) ++ ",\"b\":" ++
      opnd (op b) ++ ",\"cond\":" ++ (match cond with
        | .vcc => jstr "vcc"
        | .sgpr sl => opnd (op sl)) ++ "}"
  | _ => "null"

/-- The `v_cmp` operands: the modifier word, the source widths, the constant flag, the commit
(`"vcc"`, `"exec"`, `"sdst"`), the sources and the scalar destination. -/
def cmpInfo (d : Decode.Cdna5.DecodedInst) (i : Inst) : Shape → String
  | .cmp _ bA bB k mods a b commit sd =>
    let ss := Src.ofList i.srcs
    let op := fun s => (Hand.Cdna5.Vint.slotSrc ss i.dsts s).o
    "{\"mods\":" ++ jhex64 (Hand.Cdna5.Vint.evalMods d ss i.dsts mods) ++ ",\"bits\":" ++
      jlist [toString bA, toString bB] ++ ",\"constant\":" ++ jbool k ++ ",\"commit\":" ++
      jstr (match commit with | .vcc => "vcc" | .exec => "exec" | .sdst => "sdst") ++
      ",\"a\":" ++ opnd (op a) ++ ",\"b\":" ++ opnd (op b) ++ ",\"sd\":" ++ opnd (op sd) ++ "}"
  | _ => "null"

/-- The carry-op operands: the modifier word, the destination and sources, the carry-in
(`"zero"`, `"vcc"` or the scalar source), the commit (`"vcc"`, `"exec"`, `"sdst"`) and the scalar
destination. -/
def carryInfo (d : Decode.Cdna5.DecodedInst) (i : Inst) : Shape → String
  | .carry _ mods dd a b cin commit sd =>
    let ss := Src.ofList i.srcs
    let op := fun s => (Hand.Cdna5.Vint.slotSrc ss i.dsts s).o
    "{\"mods\":" ++ jhex64 (Hand.Cdna5.Vint.evalMods d ss i.dsts mods) ++ ",\"d\":" ++
      opnd (op dd) ++ ",\"a\":" ++ opnd (op a) ++ ",\"b\":" ++ opnd (op b) ++ ",\"cin\":" ++
      (match cin with
        | .zero => jstr "zero"
        | .vcc => jstr "vcc"
        | .sgpr sl => opnd (op sl)) ++ ",\"commit\":" ++
      jstr (match commit with | .vcc => "vcc" | .exec => "exec" | .sdst => "sdst") ++
      ",\"sd\":" ++ opnd (op sd) ++ "}"
  | _ => "null"

def sshapeTag : SShape → String
  | .s1 => "s1" | .s1c => "s1c" | .s2 => "s2" | .s2c => "s2c" | .scmp => "scmp" | .sci => "sci"
  | .csel => "csel"

/-- A generated SALU class: its entry, `shapeOf` its spec, its body operands (`Entry.ops`) and
their encoding values (`S_MOVK_I32`'s immediate), whether an operand crosses a 64-bit selector
region (`runForm` takes `runUb`) and `noTtmp`. -/
def saluInfo (d : Decode.Cdna5.DecodedInst) (i : Inst) : String :=
  match Gen.Cdna5.Salu.entries.find? (·.cls == d.cls) with
  | some e =>
    let ops := e.ops.map (RjIsa.Exec.Cdna5.Salu.Slot.pick i.srcs i.dsts)
    "{\"entry\":" ++ jstr e.spec.entry ++ ",\"shape\":" ++ (match shapeOf e.spec with
      | some sh => jstr (sshapeTag sh)
      | none => "null") ++ ",\"ops\":" ++ jlist (ops.map opnd) ++ ",\"ev\":" ++
      jlist (ops.map fun o => toString o.ev) ++ ",\"cross\":" ++
      jbool (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) ++
      ",\"nottmp\":" ++ jbool (noTtmp i.dsts) ++ "}"
  | none => "null"

/-- The facts the FP32 binary VFP family checks: the modifier path and the VOP3 ABS, NEG, OMOD
and CLAMP fields (0 for an encoding without them). -/
def vfpInfo (d : Decode.Cdna5.DecodedInst) : String :=
  "{\"modpath\":" ++ jbool (Hand.Cdna5.Dpp.isModifierPath d) ++ ",\"fields\":" ++
    jlist (["abs", "neg", "omod", "clamp"].map fun n => toString (d.get n)) ++ "}"

/-- One VOPD slot (`Glue.Cdna5.Vopd.slots`): its opcode, whether it is 64-bit, `src2_imm`
(BITOP2's truth table), the VOPD3 negations, and its destination and sources. -/
def vopdSlot (x : RjIsa.Exec.Cdna5.Vopd.Slot) : String :=
  "{\"op\":" ++ toString x.op ++ ",\"wide\":" ++ jbool x.wide ++ ",\"imm\":" ++
    toString x.imm ++ ",\"neg\":" ++ toString x.neg ++ ",\"dst\":" ++ opnd x.dst ++
    ",\"src0\":" ++ opnd x.src0 ++ ",\"src1\":" ++ opnd x.src1 ++ "}"

/-- The VOPD class (`Glue.Cdna5.Vopd.pair`): the decode-time operand check
(`invalidOperands`) and the X and Y slots; null for the other classes. -/
def vopdInfo (d : Decode.Cdna5.DecodedInst) : String :=
  match Table.forms5 d.cls with
  | some f =>
    if f.name == "VOPD" then
      let (x, y) := Glue.Cdna5.Vopd.slots d.words
      "{\"invalid\":" ++ jbool (Glue.Cdna5.Vopd.invalidOperands d.words) ++ ",\"x\":" ++
        vopdSlot x ++ ",\"y\":" ++ vopdSlot y ++ "}"
    else "null"
  | none => "null"

/-- A state to run state-independent bodies on. -/
def s0 : WaveState cfg := WaveState.dispatchRaw cfg default 0

def inst (k n : Nat) (d : Decode.Cdna5.DecodedInst) : String :=
  let i := Step.Cdna5.instOfDecoded d
  let form := match Table.forms5 d.cls with
    | some f => "{\"name\":" ++ jstr f.name ++ ",\"salu\":" ++ jbool f.isSalu ++ ",\"body\":" ++
        jbool (match f.kernel with | .body _ => true | .full _ => false) ++ "}"
    | none => "null"
  let vint := match (Families.Cdna5.Gen.VintIndex.bucket (d.cls / 32)).lookup d.cls with
    | some sp => "{\"entry\":" ++ jstr sp.entry ++ ",\"shape\":" ++ shapeTag sp.shape ++
        ",\"mods\":" ++ shapeMods d i sp.shape ++ ",\"modpath\":" ++
        jbool (Hand.Cdna5.Dpp.isModifierPath d) ++ ",\"cnd\":" ++ cndInfo d i sp.shape ++
        ",\"cmp\":" ++ cmpInfo d i sp.shape ++
        ",\"carry\":" ++ carryInfo d i sp.shape ++ "}"
    | none => "null"
  let empty := match bodyRun d s0 with
    | .ok r => r.writes.isEmpty && r.causes == 0 && r.events.isEmpty
    | .error _ => false
  "{\"k\":" ++ toString k ++ ",\"n\":" ++ toString n ++ ",\"cls\":" ++ toString d.cls ++
    ",\"words\":" ++ jlist (d.words.toList.map jhex) ++ ",\"plain\":" ++ jbool (PlainAlu d.cls) ++
    ",\"form\":" ++ form ++ ",\"vint\":" ++ vint ++ ",\"salu\":" ++ saluInfo d i ++
    ",\"empty\":" ++ jbool empty ++ ",\"vfp\":" ++ vfpInfo d ++ ",\"vopd\":" ++ vopdInfo d ++
    ",\"srcs\":" ++ jlist (i.srcs.map opnd) ++ ",\"dsts\":" ++ jlist (i.dsts.map opnd) ++ "}"

/-- One JSON object per instruction of `code` (a decode error ends the list). -/
def describe (code : Array (BitVec 32)) : List String := Id.run do
  let mut out : List String := []
  let mut k := 0
  for _ in [0:code.size] do
    if k ≥ code.size then break
    match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) with
    | .ok (d, n) =>
      out := out ++ [inst k n d]
      k := k + (if n = 0 then 1 else n)
    | .error _ =>
      out := out ++ ["{\"k\":" ++ toString k ++ ",\"error\":\"decode\"}"]
      break
  return out

end RjIsa.Logic.Cdna5.Auto.Describe
