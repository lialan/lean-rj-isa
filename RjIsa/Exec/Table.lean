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
import RjIsa.Exec.Families.Cdna5Pilot
import RjIsa.Exec.Families.Cdna5Assign

/-!
# The execution tables (cdna4, cdna5)

`formsFor` selects the table of an ISA family: `forms` on cdna4, `forms5` on cdna5 (the last
section), none elsewhere.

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

/-! ## Family lookup

The guards above as one kernel-checked fact (`listed_tables`): a listed class has a form in its
own family table, none in the pilot table, and a form in exactly one family table. From it, on a
class of any family the production table is that family's table (`forms_of_family`,
`forms_of_memFamily`), the family table covers it (`family_covers`), the pilot table does not
(`family_pilot`), and another family's table has no form for it (`family_none`). These
lemmas name a family only by its membership in `families` or `memFamilies`, so lemmas stated
through them do not depend on the order of the families or on the other tables. -/

/-- Two members of a list that satisfy `P`, when at most one entry does, are equal. -/
theorem eq_of_countP_le_one {α : Type _} {P : α → Bool} :
    ∀ {l : List α} {p q : α}, p ∈ l → q ∈ l → P p = true → P q = true → l.countP P ≤ 1 → p = q
  | a :: l, p, q, hp, hq, hPp, hPq, h => by
    rw [List.countP_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · have := List.countP_pos_iff.2 ⟨q, hq', hPq⟩
      simp only [hPp, ↓reduceIte] at h
      omega
    · have := List.countP_pos_iff.2 ⟨p, hp', hPp⟩
      simp only [hPq, ↓reduceIte] at h
      omega
    · by_cases ha : P a = true
      · have := List.countP_pos_iff.2 ⟨q, hq', hPq⟩
        simp only [ha, ↓reduceIte] at h
        omega
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        exact eq_of_countP_le_one hp' hq' hPp hPq h

/-- `findSome?` returns the value of the only entry with one. -/
theorem findSome?_eq_of_countP {β α : Type _} {F : β → Option α} {l : List β} {p : β}
    (hp : p ∈ l) (hs : (F p).isSome = true) (h : l.countP (fun q => (F q).isSome) ≤ 1) :
    l.findSome? F = F p := by
  cases hf : l.findSome? F with
  | none =>
    rw [List.findSome?_eq_none_iff] at hf
    rw [hf p hp] at hs
    cases hs
  | some b =>
    obtain ⟨q, hq, hqb⟩ := List.exists_of_findSome?_eq_some hf
    rw [← eq_of_countP_le_one (P := fun q => (F q).isSome) hq hp (by simp [hqb]) hs h, hqb]

set_option maxRecDepth 100000 in
/-- Every listed class has a form in its own family table, none in the pilot table, and a form in
exactly one family table, ALU or memory (kernel-checked). -/
theorem listed_tables : (families ++ memFamilies).all (fun p => p.2.all fun c =>
    (p.1 c).isSome && (Cdna4.formsWith none c).isNone &&
      (families ++ memFamilies).countP (fun q => (q.1 c).isSome) == 1) = true := by
  decide +kernel

/-- `listed_tables` for one class of one family. -/
theorem listed {t : Nat → Option Cdna4.Form} {cs : List Nat}
    (hm : (t, cs) ∈ families ++ memFamilies) {c : Nat} (hc : c ∈ cs) :
    (t c).isSome = true ∧ Cdna4.formsWith none c = none ∧
      (families ++ memFamilies).countP (fun q => (q.1 c).isSome) = 1 := by
  have := List.all_eq_true.1 (List.all_eq_true.1 listed_tables _ hm) c hc
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- A class of a family has a form in its family table. -/
theorem family_covers {t : Nat → Option Cdna4.Form} {cs : List Nat}
    (hm : (t, cs) ∈ families ++ memFamilies) {c : Nat} (hc : c ∈ cs) : (t c).isSome = true :=
  (listed hm hc).1

/-- A class of a family has no pilot form. -/
theorem family_pilot {t : Nat → Option Cdna4.Form} {cs : List Nat}
    (hm : (t, cs) ∈ families ++ memFamilies) {c : Nat} (hc : c ∈ cs) :
    Cdna4.formsWith none c = none :=
  (listed hm hc).2.1

/-- A family table with a form for a class of a family is that family's table: no other family
covers the class. -/
theorem family_unique {t t' : Nat → Option Cdna4.Form} {cs cs' : List Nat}
    (hm : (t, cs) ∈ families ++ memFamilies) (hm' : (t', cs') ∈ families ++ memFamilies)
    {c : Nat} (hc : c ∈ cs) (h : (t' c).isSome = true) : (t', cs') = (t, cs) :=
  eq_of_countP_le_one (P := fun q => (q.1 c).isSome) hm' hm h (listed hm hc).1
    (Nat.le_of_eq (listed hm hc).2.2)

/-- Another family (one with a different class list) has no form for a class of a family. -/
theorem family_none {t t' : Nat → Option Cdna4.Form} {cs cs' : List Nat}
    (hm : (t, cs) ∈ families ++ memFamilies) (hm' : (t', cs') ∈ families ++ memFamilies)
    (hne : cs' ≠ cs) {c : Nat} (hc : c ∈ cs) : t' c = none := by
  cases h : t' c with
  | none => rfl
  | some f => exact absurd (congrArg Prod.snd (family_unique hm hm' hc (by simp [h]))) hne

/-- On a class of an ALU family the production table is the family's table. -/
theorem forms_of_family {t : Nat → Option Cdna4.Form} {cs : List Nat} (hm : (t, cs) ∈ families)
    {c : Nat} (hc : c ∈ cs) : forms c = t c := by
  obtain ⟨hs, hp, h1⟩ := listed (List.mem_append_left _ hm) hc
  have hle : families.countP (fun q => (q.1 c).isSome) ≤ 1 := by
    rw [List.countP_append] at h1
    omega
  have hf := findSome?_eq_of_countP (F := fun q : (Nat → Option Cdna4.Form) × List Nat => q.1 c)
    hm hs hle
  obtain ⟨f, ht⟩ := Option.isSome_iff_exists.1 hs
  show (match Cdna4.formsWith none c with
    | some f => some (Families.DppSdwa.compose c f)
    | none => match families.findSome? (fun q => q.1 c) with
      | some f => some f
      | none => memFamilies.findSome? fun q => q.1 c) = t c
  rw [hp, hf]
  dsimp only
  rw [ht]

/-- On a class of a memory family the production table is the family's table. -/
theorem forms_of_memFamily {t : Nat → Option Cdna4.Form} {cs : List Nat}
    (hm : (t, cs) ∈ memFamilies) {c : Nat} (hc : c ∈ cs) : forms c = t c := by
  obtain ⟨hs, hp, h1⟩ := listed (List.mem_append_right _ hm) hc
  have hpos := List.countP_pos_iff (p := fun q : (Nat → Option Cdna4.Form) × List Nat =>
    (q.1 c).isSome) |>.2 ⟨(t, cs), hm, hs⟩
  rw [List.countP_append] at h1
  have hn : families.findSome? (fun q => q.1 c) = none :=
    List.findSome?_eq_none_iff.2 fun q hq => by
      have hz : families.countP (fun q => (q.1 c).isSome) = 0 := by omega
      simpa using List.countP_eq_zero.1 hz q hq
  have hf := findSome?_eq_of_countP (F := fun q : (Nat → Option Cdna4.Form) × List Nat => q.1 c)
    hm hs (by omega)
  show (match Cdna4.formsWith none c with
    | some f => some (Families.DppSdwa.compose c f)
    | none => match families.findSome? (fun q => q.1 c) with
      | some f => some f
      | none => memFamilies.findSome? fun q => q.1 c) = t c
  rw [hp, hn, hf]

/-! ## The cdna5 (gfx1250) table

The same shape as the cdna4 table: the walking-skeleton forms (`Hand.Cdna5.pilot`,
`RjIsa/Exec/Families/Cdna5Pilot.lean`) first, then one table per family of
`inventory/isa/cdna5/families.json` (`Cdna5.FamilyAssign.families`). No family has a form yet,
so every class outside the skeleton is a reported gap (`Step.Cdna5.issue`). A family unit fills
its own entry of `families5`; the guards check that a family table covers only its assigned
classes and that exactly the listed classes have a form. cdna5 has no PILOT family: each skeleton
class keeps its own family, whose unit takes the skeleton form over. -/

/-- The cdna5 family tables with their class lists, in `Cdna5.FamilyAssign.families` order. -/
def families5 : List ((Nat → Option Cdna5.Form) × List Nat) :=
  Cdna5.FamilyAssign.families.map fun _ => (fun _ => none, [])

/-- The owning family of each cdna5 family table, in `families5` order. -/
def familyNames5 : List String := Cdna5.FamilyAssign.families

/-- The cdna5 table: the skeleton forms, then the family tables. -/
def forms5 (cls : Nat) : Option Cdna5.Form :=
  match Hand.Cdna5.pilot cls with
  | some f => some f
  | none => families5.findSome? fun (t, _) => t cls

/-- Every cdna5 class id with a form. -/
def coveredClasses5 : List Nat := Hand.Cdna5.pilotClasses ++ families5.flatMap (·.2)

/-- cdna5 class ids are 0-1622 (rocjitsu's cdna5 dispatch table, `inventory/isa/cdna5`). -/
def classCount5 : Nat := 1623

-- Every cdna5 class has a family, and only those.
#guard (List.range classCount5).all fun c => (Cdna5.FamilyAssign.assigned c).isSome
#guard (Cdna5.FamilyAssign.assigned classCount5).isNone
-- Each family table covers only the classes assigned to it.
#guard familyNames5.length == families5.length
#guard (families5.zip familyNames5).all fun ((_, cs), n) =>
  cs.all fun c => Cdna5.FamilyAssign.assigned c == some n
-- The skeleton classes and their families: VOPD; S_NOP, S_SET_VGPR_MSB, S_SETREG_B32,
-- S_SETREG_IMM32_B32 (SCTRL); S_ADD_CO_U32 (SALU); V_MOV_B32, V_ADD_NC_U32 (VINT).
#guard Hand.Cdna5.pilotClasses.map Cdna5.FamilyAssign.assigned ==
  [some "VOPD", some "SCTRL", some "SCTRL", some "SCTRL", some "SCTRL", some "SALU", some "VINT",
   some "VINT"]
-- No class is listed twice.
#guard coveredClasses5.eraseDups.length == coveredClasses5.length
-- Exactly the listed classes have a form.
#guard (List.range classCount5).all fun c => (forms5 c).isSome == coveredClasses5.contains c
-- No family has a form yet: the covered classes are the skeleton's.
#guard coveredClasses5 == Hand.Cdna5.pilotClasses

/-- A form of the cdna4 or the cdna5 table. -/
inductive AnyForm where
  | cdna4 (f : Cdna4.Form)
  | cdna5 (f : Cdna5.Form)

/-- The per-family execution table: the cdna4 table on cdna4, the cdna5 table on cdna5, nothing
on the families without one. -/
def formsFor : IsaFamily → Nat → Option AnyForm
  | .cdna4, cls => (forms cls).map .cdna4
  | .cdna5, cls => (forms5 cls).map .cdna5
  | _, _ => none

theorem formsFor_cdna4 (cls : Nat) : formsFor .cdna4 cls = (forms cls).map .cdna4 := rfl
theorem formsFor_cdna5 (cls : Nat) : formsFor .cdna5 cls = (forms5 cls).map .cdna5 := rfl

end RjIsa.Exec.Table
