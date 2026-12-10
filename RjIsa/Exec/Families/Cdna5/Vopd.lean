-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjArith.Api.Dual

/-!
# cdna5 family VOPD (Phase 8)

Owned by the p8-wmma unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to VOPD in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: the walking-skeleton form of class 0, VOPDXY with the `v_dual_mov_b32` and
`v_dual_add_nc_u32` slots (`vopd`); other slot operations and VOPD3 are model gaps.
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `kVopdMovB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:31 @ e74d2436 -/
def vopdMovB32 : Nat := 8

/-- `kVopdAddNcU32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:35 @ e74d2436 -/
def vopdAddNcU32 : Nat := 16

/-- One slot of the dual pair (`invoke` of `Vopd::execute_impl`): read the slot's sources on the
EXEC lanes and call its Wave32 dual entry. The reads and the entry's outputs (`none` for an error
code). Slot operations other than `V_DUAL_MOV_B32` and `V_DUAL_ADD_NC_U32` are a model gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:147-151 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:183-188 @ e74d2436 -/
def vopdSlot (c : WaveConfig) (op : Nat) (src0 src1 : Opnd) (exec : BitVec 64) :
    BodyM (List Operand.Write × Option MirrorOut) := do
  if op == vopdMovB32 then
    let (a, wa) ← liftRd (vectorInput32P c src0 exec)
    let out? ← callMirror "rj_arith_v_dual_mov_b32_w32" RjArith.Api.rj_arith_v_dual_mov_b32_w32
      (.complete c.arithmeticFlags (some 0) (some exec.toNat)
        [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 a))])
    return (wa, out?)
  else if op == vopdAddNcU32 then
    let (a, wa) ← liftRd (vectorInput32P c src0 exec)
    let (b, wb) ← liftRd (vectorInput32P c src1 exec)
    let out? ← callMirror "rj_arith_v_dual_add_nc_u32_w32"
      RjArith.Api.rj_arith_v_dual_add_nc_u32_w32
      (.complete c.arithmeticFlags (some 0) (some exec.toNat)
        [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 a)),
         ("b", .ofVgpr (vgprOf32 b))])
    return (wa ++ wb, out?)
  else gap s!"v_dual opcode {op} is not modeled"

/-- `Vopd::execute_impl` for VOPDXY: a Wave64 wave reports `InvalidInstructionEncoding`; then
`execute_dual_pair`: an empty EXEC does nothing; slot X then slot Y read pre-instruction storage
and call their entries (Y is not run after an X error code); an error code reports
`UnsupportedOperandValue` (unless a read already failed); a failed read commits nothing;
otherwise X's then Y's result is committed on `EXEC & vgpr_write_mask`. The two-inline-zero-move
fast path (`execute_dual_zero_moves`) commits the same lanes with the same values. VOPD3 is a gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:51-63 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:55-101 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:30-52 @ e74d2436 -/
def vopd (c : WaveConfig) (words : Array (BitVec 32)) : Body := do
  if c.waveSize != .w32 then return { writes := [.error .invalidInstructionEncoding] }
  let w0 := words.getD 0 0
  if w0 >>> 24 == 0xCF then gap "VOPD3 is not modeled"
  let v := VopdXy.ofWords w0 (words.getD 1 0) (words.getD 2 0)
  let ((dx, x0, x1), (dy, y0, y1)) := v.operands
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (wx, ox) ← vopdSlot c v.opx x0 x1 exec
  let some outX := ox
    | return { writes := wx ++ (if failed wx then [] else [.error .unsupportedOperandValue]) }
  let (wy, oy) ← vopdSlot c v.opy y0 y1 exec
  let reads := wx ++ wy
  let some outY := oy
    | return { writes := reads ++ (if failed reads then [] else [.error .unsupportedOperandValue]) }
  if failed reads then return { writes := reads }
  let cx ← liftRd (writeLanes32P c dx (exec &&& wm) (outLane outX "d"))
  if failed cx then return { writes := reads ++ cx }
  let cy ← liftRd (writeLanes32P c dy (exec &&& wm) (outLane outY "d"))
  return { writes := reads ++ cx ++ cy, allow := allowOf outX "d" cx ++ allowOf outY "d" cy }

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
