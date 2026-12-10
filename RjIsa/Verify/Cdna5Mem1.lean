-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Table
import RjIsa.Mem.Cdna5.Gen.Meta

/-!
# cdna5 MEM_VDS, MEM_SMEM, MEM_VBUFFER: issue guards

The cdna5 issue boundary (`RjIsa.Mem.Cdna5.Issue`) runs a class's memory body (`Form.mem`) and
reads its issue metadata (`RjIsa.Mem.Cdna5.Gen.Meta.classMeta`, the variant at the instruction's
TH); a class missing either is a gap there. `issue_ready` checks, by `decide +kernel` over every
class of the three families, that each has both and that its metadata has one variant per
selector value (one for `.none`, two for `.atomicReturns`), so `ClassMeta.variant` never reads
past the array. `class_counts` pins the family sizes (121, 20, 58).
-/

namespace RjIsa.Verify.Cdna5Mem1

open RjIsa.Exec.Families.Cdna5 RjIsa.Mem.Cdna5

/-- The three families' tables and class lists. -/
def families : List ((Nat → Option RjIsa.Exec.Cdna5.Form) × List Nat) :=
  [(MemVds.table, MemVds.classes), (MemSmem.table, MemSmem.classes),
   (MemVbuffer.table, MemVbuffer.classes)]

/-- A class's metadata has one variant per value of its selector. -/
def shaped (m : ClassMeta) : Bool :=
  match m.sel with
  | .none => m.variants.size == 1
  | .atomicReturns => m.variants.size == 2

/-- Every class of the three families has a memory body and well-shaped issue metadata. -/
theorem issue_ready : families.all (fun p => p.2.all fun c =>
    ((p.1 c).bind (·.mem)).isSome && (Gen.Meta.classMeta c).any shaped) := by
  decide +kernel

/-- The family sizes. -/
theorem class_counts : MemVds.classes.length = 121 ∧ MemSmem.classes.length = 20 ∧
    MemVbuffer.classes.length = 58 := by
  decide +kernel

end RjIsa.Verify.Cdna5Mem1
