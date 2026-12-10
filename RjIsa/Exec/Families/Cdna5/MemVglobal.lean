-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.FlatSpec
import RjIsa.Mem.Cdna5.Cluster

/-!
# cdna5 family MEM_VGLOBAL (Phase 8)

Owned by the p8-mem2 unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to MEM_VGLOBAL in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: all 84 classes, each the form of its descriptor (`RjIsa.Mem.Cdna5.Flat.vglobal`,
generated from the class bodies; `Flat.Spec.form`): loads (sign-extending, D16, transpose,
monitor, cluster), stores, `ADDTID`, block, atomics, the async loads to LDS and stores from LDS
and the cluster multicast loads to LDS. Every form is a memory form with its request
(`RjIsa.Mem.Cdna5.memForm`); an async store's payload is a placeholder, its LDS bytes read at
issue through the lanes' LDS sources (`Flat.Spec.form`). A cluster multicast load completes
through `RjIsa.Mem.Cdna5.Cluster` (the deferred request).
-/

namespace RjIsa.Exec.Families.Cdna5.MemVglobal

open RjIsa.Mem.Cdna5

/-- The forms of this family, by cdna5 class id. -/
def table (c : Nat) : Option RjIsa.Exec.Cdna5.Form := (Flat.vglobal c).map Flat.Spec.form

/-- The class ids `table` covers. -/
def classes : List Nat := Flat.vglobalClasses

end RjIsa.Exec.Families.Cdna5.MemVglobal
