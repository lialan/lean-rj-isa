-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjArith.Api.ScalarInt

/-!
# cdna5 family SALU (Phase 8)

Owned by the p8-scalar unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to SALU in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: the walking-skeleton form of class 189, `s_add_co_u32` (SOP2, `sAddCoU32Sop2`).
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `SAddCoU32Sop2::execute_impl`: read both sources; stop after a failed read; call
`rj_arith_s_add_co_u32` with the CU flags; an error code reports `UnsupportedOperandValue`;
otherwise write the sum to `sdst` and the carry to SCC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop2_exec.cpp:26-44 @ e74d2436 -/
def sAddCoU32Sop2 (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) : Body := do
  let (a, wa) ← liftRd (readScalar32P c ssrc0)
  let (b, wb) ← liftRd (readScalar32P c ssrc1)
  if failed (wa ++ wb) then return { writes := wa ++ wb }
  let out? ← callMirror "rj_arith_s_add_co_u32" RjArith.Api.rj_arith_s_add_co_u32
    (.complete c.arithmeticFlags (some 0) none
      [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
       ("scc", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeScalar32P c sdst (outWord out "d"))
    return { writes := wa ++ wb ++ ws ++ writeSccW (outWord out "scc" != 0) }

end RjIsa.Exec.Hand.Cdna5

namespace RjIsa.Exec.Families.Cdna5.Salu

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- The forms of this family, by cdna5 class id (the position of the class's callback in the
cdna5 dispatch table: `SAddCoU32Sop2` at 189). Operands follow the carrier's rocjitsu order: SOP2
`srcs = [ssrc0, ssrc1]`, `dsts = [sdst]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:241-244 @ e74d2436 -/
def table : Nat → Option Cdna5.Form
  | 189 => some { name := "s_add_co_u32", isValu := false, isSalu := true,
                  kernel := .body fun c i =>
                    sAddCoU32Sop2 c (opnd i.srcs 0) (opnd i.srcs 1) (opnd i.dsts 0) }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [189]

end RjIsa.Exec.Families.Cdna5.Salu
