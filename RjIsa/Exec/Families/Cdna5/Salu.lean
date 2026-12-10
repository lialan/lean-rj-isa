-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Exec.Families.Cdna5.Gen.Salu
import RjIsa.Glue.Cdna5.ScalarHand

/-!
# cdna5 family SALU (Phase 8)

Owned by the p8-scalar unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to SALU in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Every SALU class is covered: the S_MOVREL classes 56-60 and S_ROUND_MODE / S_DENORM_MODE (147,
148) by the hand bodies of `RjIsa.Glue.Cdna5.ScalarHand`, the other 194 by the generated
`entry:scalar` bodies of `RjIsa.Exec.Gen.Cdna5.Salu` (`tools/exec_gen/salu.py --arch cdna5`), all
run by `RjIsa.Glue.Cdna5.Scalar.runForm` (`run` with its undefined-behaviour diagnostics).
Every form is SALU (the `Sop1`/`Sop2`/`Sopc`/`Sopk`/`Sopp` encodings set `SALU`).
-/

namespace RjIsa.Exec.Families.Cdna5.Salu

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Salu RjIsa.Glue.Cdna5.ScalarHand
open RjIsa.Operand.Cdna5 (Opnd)

/-- The form of a generated class: its `Spec` run on the decoder operands it uses. -/
def genForm (e : Entry) : Cdna5.Form where
  name := e.name
  isValu := false
  isSalu := true
  kernel := .body fun c i =>
    Glue.Cdna5.Scalar.runForm c e.spec (e.ops.map (Slot.pick i.srcs i.dsts))

/-- A hand-written SALU form on source slot 0 and destination slot 0 (`ssrc0`/`simm16`, `sdst`). -/
def handForm (name : String) (body : WaveConfig → Opnd → Opnd → Body) : Cdna5.Form where
  name := name
  isValu := false
  isSalu := true
  kernel := .body fun c i => body c (opnd i.srcs 0) (opnd i.dsts 0)

/-- The hand-written forms (S_MOVREL, S_ROUND_MODE, S_DENORM_MODE). SOP1 operands are
`srcs = [ssrc0]`, `dsts = [sdst]`; SOPP `srcs = [simm16]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def hand : Nat → Option Cdna5.Form
  | 56 => some (handForm "s_movrels_b32" fun c s d => sMovrelsB32Sop1 c s d)
  | 57 => some (handForm "s_movrels_b64" fun c s d => sMovrelsB64Sop1 c s d)
  | 58 => some (handForm "s_movreld_b32" fun c s d => sMovreldB32Sop1 c d s)
  | 59 => some (handForm "s_movreld_b64" fun c s d => sMovreldB64Sop1 c d s)
  | 60 => some (handForm "s_movrelsd_2_b32" fun c s d => sMovrelsd2B32Sop1 c d s)
  | 147 => some (handForm "s_round_mode" fun c s _ => sRoundModeSopp c s)
  | 148 => some (handForm "s_denorm_mode" fun c s _ => sDenormModeSopp c s)
  | _ => none

/-- The hand-written class ids. -/
def handClasses : List Nat := [56, 57, 58, 59, 60, 147, 148]

/-- The forms of this family, by cdna5 class id (the position of the class's callback in the
cdna5 dispatch table).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def table (k : Nat) : Option Cdna5.Form :=
  match hand k with
  | some f => some f
  | none => (Gen.Cdna5.Salu.entries.find? (·.cls == k)).map genForm

/-- The class ids `table` covers. -/
def classes : List Nat := handClasses ++ Gen.Cdna5.Salu.entries.map (·.cls)

end RjIsa.Exec.Families.Cdna5.Salu
