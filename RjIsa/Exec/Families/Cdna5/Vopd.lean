-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.Vopd

/-!
# cdna5 family VOPD (Phase 8)

Owned by the p8-wmma unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to VOPD in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: class 0, every VOPDXY X/Y pair and every VOPD3 pair (`RjIsa.Glue.Cdna5.Vopd.pair`): the
26 slot operations of `Vopd::execute_impl`, 64-bit (FP64) slots included; Y reads X's destination
before the pair commits; each operand resolves in its own VGPR-MSB bank (the decoder's roles).
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5

/-- `kVopdMovB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:31 @ e74d2436 -/
def vopdMovB32 : Nat := Glue.Cdna5.Vopd.opMovB32

/-- `kVopdAddNcU32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:35 @ e74d2436 -/
def vopdAddNcU32 : Nat := Glue.Cdna5.Vopd.opAddNcU32

/-- `Vopd::execute_impl` on the window `words` (`RjIsa.Glue.Cdna5.Vopd.pair`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:51-307 @ e74d2436 -/
def vopd (c : WaveConfig) (words : Array (BitVec 32)) : Body := Glue.Cdna5.Vopd.pair c words

end RjIsa.Exec.Hand.Cdna5

namespace RjIsa.Exec.Families.Cdna5.Vopd

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- The forms of this family, by cdna5 class id (the position of the class's callback in the
cdna5 dispatch table: `Vopd` at 0). VOPD builds its own operands from the words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def table : Nat → Option Cdna5.Form
  | 0 => some { name := "VOPD", isValu := true, isSalu := false,
                kernel := .body fun c i => vopd c i.words }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [0]

end RjIsa.Exec.Families.Cdna5.Vopd
