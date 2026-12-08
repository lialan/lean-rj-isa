-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.FamilyAssign
import RjIsa.Exec.Families.Salu
import RjIsa.Exec.Families.Sctrl
import RjIsa.Exec.Families.Vint
import RjIsa.Exec.Families.Vfp
import RjIsa.Exec.Families.DppSdwa
import RjIsa.Exec.Families.Mfma

/-!
# The cdna4 execution table

`forms` is the table the O1 executor and the FFI backend run: the pilot forms
(`RjIsa.Exec.Cdna4.formsWith`, unchanged so its lemmas keep applying) first, then one table per
Phase 2 family (`RjIsa/Exec/Families/*.lean`). A family unit edits only its own file. The guards
check that no class is listed twice and that exactly the listed classes have a form.
-/

namespace RjIsa.Exec.Table

open RjIsa.Exec

/-- The family tables with their class lists, in lookup order after the pilot. -/
def families : List ((Nat → Option Cdna4.Form) × List Nat) :=
  [(Families.Salu.table, Families.Salu.classes),
   (Families.Sctrl.table, Families.Sctrl.classes),
   (Families.Vint.table, Families.Vint.classes),
   (Families.Vfp.table, Families.Vfp.classes),
   (Families.DppSdwa.table, Families.DppSdwa.classes),
   (Families.Mfma.table, Families.Mfma.classes)]

/-- The owning unit of each family table, in `families` order (`RjIsa.Exec.FamilyAssign`). -/
def familyNames : List String := ["SALU", "SCTRL", "VINT", "VFP", "DPPSDWA", "MFMA"]

/-- The table, with the pilot's seeded write mask (`Cdna4.formsWith`); only the O1 test executor
and the FFI test hook pass `some`. -/
def formsWith (wrongMask : Option (BitVec 64 → BitVec 64)) (cls : Nat) : Option Cdna4.Form :=
  match Cdna4.formsWith wrongMask cls with
  | some f => some f
  | none => families.findSome? fun (t, _) => t cls

/-- The production table. -/
def forms : Nat → Option Cdna4.Form := formsWith none

/-- Every covered class id. -/
def coveredClasses : List Nat := Cdna4.coveredClasses ++ families.flatMap (·.2)

/-- cdna4 class ids are 0-1509 (rocjitsu's dispatch table). -/
def classCount : Nat := 1510

-- Each family covers only the classes assigned to it (`inventory/isa/cdna4/families.json`).
#guard (families.zip familyNames).all fun ((_, cs), n) =>
  cs.all fun c => FamilyAssign.assigned c == some n
#guard Cdna4.coveredClasses.all fun c => FamilyAssign.assigned c == some "PILOT"
-- No class is listed twice.
#guard coveredClasses.eraseDups.length == coveredClasses.length
-- Exactly the listed classes have a form.
#guard (List.range classCount).all fun c => (forms c).isSome == coveredClasses.contains c

/-- The table agrees with the pilot table on the pilot's classes. -/
theorem forms_of_pilot {c : Nat} {f : Cdna4.Form} (h : Cdna4.forms c = some f) :
    forms c = some f := by
  simp only [Cdna4.forms] at h
  simp only [forms, formsWith, h]

end RjIsa.Exec.Table
