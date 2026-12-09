-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.FamilyAssign
import RjIsa.Exec.Families.Salu
import RjIsa.Exec.Families.Sctrl
import RjIsa.Exec.Families.Vint
import RjIsa.Exec.Families.Vfp
import RjIsa.Exec.Families.DppSdwa
import RjIsa.Exec.Families.Mfma
import RjIsa.Exec.Families.MemSmem
import RjIsa.Exec.Families.MemDs
import RjIsa.Exec.Families.MemFlat
import RjIsa.Exec.Families.MemBuf

/-!
# The cdna4 execution table

`forms` is the table the O1 executor and the FFI backend run: the pilot forms
(`RjIsa.Exec.Cdna4.formsWith`, unchanged so its lemmas keep applying) first, then one table per
Phase 2 family (`RjIsa/Exec/Families/*.lean`), then one table per Phase 3 memory sub-family
(`memFamilies`). A family unit edits only its own file. The guards check that no class is listed
twice and that exactly the listed classes have a form.

`coveredClasses` are the ALU classes; `memClasses` are the memory classes with a form, which the
O1 memory replay compares at the callback boundary (`RjIsaTest.O1.Mem.verdictMem`). The FFI
backend serves both (`RjIsaFfi.Cdna4.servedClasses`).

The DPP/SDWA modifier paths (`Families.DppSdwa`) are not classes: they are joined to the forms of
their classes (`Families.DppSdwa.compose`), the pilot forms and the VINT and VFP tables
(`Families.DppSdwa.withModifiers`).
-/

namespace RjIsa.Exec.Table

open RjIsa.Exec

/-- The family tables with their class lists, in lookup order after the pilot. -/
def families : List ((Nat → Option Cdna4.Form) × List Nat) :=
  [(Families.Salu.table, Families.Salu.classes),
   (Families.Sctrl.table, Families.Sctrl.classes),
   (Families.DppSdwa.withModifiers Families.Vint.table, Families.Vint.classes),
   (Families.DppSdwa.withModifiers Families.Vfp.table, Families.Vfp.classes),
   (Families.Mfma.table, Families.Mfma.classes)]

/-- The owning unit of each family table, in `families` order (`RjIsa.Exec.FamilyAssign`). -/
def familyNames : List String := ["SALU", "SCTRL", "VINT", "VFP", "MFMA"]

/-- The Phase 3 memory family tables with their class lists, in lookup order after the ALU
families. -/
def memFamilies : List ((Nat → Option Cdna4.Form) × List Nat) :=
  [(Families.MemSmem.table, Families.MemSmem.classes),
   (Families.MemDs.table, Families.MemDs.classes),
   (Families.MemFlat.table, Families.MemFlat.classes),
   (Families.MemBuf.table, Families.MemBuf.classes)]

/-- The owning unit of each memory family table, in `memFamilies` order. -/
def memFamilyNames : List String := ["MEM_SMEM", "MEM_DS", "MEM_FLAT", "MEM_BUF"]

/-- The table, with the pilot's seeded write mask (`Cdna4.formsWith`); only the O1 test executor
and the FFI test hook pass `some`. The memory families are a separate fallback so the ALU
families' lookup keeps its shape. -/
def formsWith (wrongMask : Option (BitVec 64 → BitVec 64)) (cls : Nat) : Option Cdna4.Form :=
  match Cdna4.formsWith wrongMask cls with
  | some f => some (Families.DppSdwa.compose cls f)
  | none =>
    match families.findSome? fun (t, _) => t cls with
    | some f => some f
    | none => memFamilies.findSome? fun (t, _) => t cls

/-- The production table. -/
def forms : Nat → Option Cdna4.Form := formsWith none

/-- Every covered ALU class id (served by the FFI backend, with `memClasses`). -/
def coveredClasses : List Nat := Cdna4.coveredClasses ++ families.flatMap (·.2)

/-- Every memory class id with a form. -/
def memClasses : List Nat := memFamilies.flatMap (·.2)

/-- cdna4 class ids are 0-1509 (rocjitsu's dispatch table). -/
def classCount : Nat := 1510

-- Each family covers only the classes assigned to it (`inventory/isa/cdna4/families.json`).
#guard (families.zip familyNames).all fun ((_, cs), n) =>
  cs.all fun c => FamilyAssign.assigned c == some n
#guard Cdna4.coveredClasses.all fun c => FamilyAssign.assigned c == some "PILOT"
#guard (memFamilies.zip memFamilyNames).all fun ((_, cs), n) =>
  cs.all fun c => FamilyAssign.assigned c == some n
-- No class is listed twice.
#guard (coveredClasses ++ memClasses).eraseDups.length == (coveredClasses ++ memClasses).length
-- Exactly the listed classes have a form.
#guard (List.range classCount).all fun c =>
  (forms c).isSome == (coveredClasses.contains c || memClasses.contains c)
-- Every modifier path joins a covered class: a VINT or VFP class (whose table is composed) or a
-- pilot class.
#guard Families.DppSdwa.classes.all fun c =>
  coveredClasses.contains c &&
    ((Families.Vint.table c).isSome || (Families.Vfp.table c).isSome ||
      (Cdna4.formsWith none c).isSome)

/-- The table holds the pilot form on the pilot's classes, with its modifier path joined. -/
theorem forms_of_pilot {c : Nat} {f : Cdna4.Form} (h : Cdna4.forms c = some f) :
    forms c = some (Families.DppSdwa.compose c f) := by
  simp only [Cdna4.forms] at h
  simp only [forms, formsWith, h]

end RjIsa.Exec.Table
