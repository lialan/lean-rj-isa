-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Gen.Cdna4.Salu
import RjIsa.Exec.Hand.Cdna4.Salu.Movrel

/-!
# Family U-SALU (plan §4 Phase 2): SOP1/SOP2/SOPC/SOPK through rj-arith (saveexec, movrel, bitset, getpc, SCC)

Owned by the U-SALU unit. `table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`);
`classes` lists exactly the ids `table` covers, all assigned to SALU in
`inventory/isa/cdna4/families.json` (`tools/inventory/families.py`). `RjIsa.Exec.Table` joins the families after the
pilot table and checks that the lists are disjoint and match the tables. Bodies and glue live in
their own modules (`RjIsa.Exec.Hand.Cdna4.*`, `RjIsa.Glue.*`) imported here; their per-class O1
budgets live in `tools/isarec/budgets/salu.json`.

Every SALU class except the pilot's 127 `s_add_u32` is covered: the S_MOVREL classes 42-45 by
the hand bodies of `RjIsa.Exec.Hand.Cdna4.Salu`, the other 129 by the generated `entry:scalar`
bodies of `RjIsa.Exec.Gen.Cdna4.Salu` (`tools/exec_gen/salu.py`), all run by
`RjIsa.Glue.Salu.runForm` (`RjIsa.Glue.Salu.run` with its undefined-behaviour diagnostics).
Every form is SALU and not VSKIP-affected (the `Sop1`/`Sop2`/`Sopc`/`Sopk` encodings set `SALU`
only).
-/

namespace RjIsa.Exec.Families.Salu

open RjIsa.Exec RjIsa.Exec.Salu RjIsa.Exec.Hand.Cdna4.Salu

/-- The form of a generated class: its `Spec` run on the decoder operands it uses. -/
def genForm (e : Entry) : Cdna4.Form where
  name := e.name
  isValu := false
  isSalu := true
  vskip := false
  body := fun c _ srcs dsts => Glue.Salu.runForm c e.spec (e.ops.map (Slot.pick srcs dsts))

/-- A hand-written SALU form on `ssrc0` (source slot 0) and `sdst` (destination slot 0). -/
def handForm (name : String) (body : WaveConfig → Operand.Opnd → Operand.Opnd → Body) :
    Cdna4.Form where
  name := name
  isValu := false
  isSalu := true
  vskip := false
  body := fun c _ srcs dsts => body c (Cdna4.opnd srcs 0) (Cdna4.opnd dsts 0)

/-- The hand-written forms (S_MOVREL). -/
def hand : Nat → Option Cdna4.Form
  | 42 => some (handForm "s_movrels_b32" fun c s d => sMovrelsB32Sop1 c s d)
  | 43 => some (handForm "s_movrels_b64" fun c s d => sMovrelsB64Sop1 c s d)
  | 44 => some (handForm "s_movreld_b32" fun c s d => sMovreldB32Sop1 c d s)
  | 45 => some (handForm "s_movreld_b64" fun c s d => sMovreldB64Sop1 c d s)
  | _ => none

/-- The hand-written class ids. -/
def handClasses : List Nat := [42, 43, 44, 45]

/-- The forms of this family. -/
def table (k : Nat) : Option Cdna4.Form :=
  match hand k with
  | some f => some f
  | none => (Gen.Cdna4.Salu.entries.find? (·.cls == k)).map genForm

/-- The class ids `table` covers. -/
def classes : List Nat := handClasses ++ Gen.Cdna4.Salu.entries.map (·.cls)

end RjIsa.Exec.Families.Salu
