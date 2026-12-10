-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.FlatSpec

/-!
# cdna5 family MEM_VFLAT (Phase 8)

Owned by the p8-mem2 unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to MEM_VFLAT in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: all 61 classes, each the form of its descriptor (`RjIsa.Mem.Cdna5.Flat.vflat`,
generated from the class bodies; `Flat.Spec.form`): loads (sign-extending, D16, monitor), stores
and atomics. A FLAT address may be private: gfx1250 encodes the lane in the address and
translates it only with a nonzero scratch lane size (`Flat.encodedLaneTranslate`), a wave field
outside the read locations, so these forms read it from the state they run on
(`RjIsa.Mem.Cdna5.memFormAt`: `Kernel.full` and `memAt`). (`FLAT_PREFETCH_B8`, class 1507, is
SCTRL's.)
-/

namespace RjIsa.Exec.Families.Cdna5.MemVflat

open RjIsa.Mem.Cdna5

/-- The forms of this family, by cdna5 class id. -/
def table (c : Nat) : Option RjIsa.Exec.Cdna5.Form := (Flat.vflat c).map Flat.Spec.form

/-- The class ids `table` covers. -/
def classes : List Nat := Flat.vflatClasses

end RjIsa.Exec.Families.Cdna5.MemVflat
