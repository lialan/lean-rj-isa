-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form

/-!
# Wave32 VALU helpers of the cdna5 walking skeleton

The rocjitsu VALU templates the skeleton's VALU forms run (`RjIsa.Exec.Families.Cdna5.Vint`), kept
out of any one family file so that other VALU families can use them: `execute_binary32` and
`execute_unary32` on a Wave32 wave, and the `src0` selectors of the DPP16/DPP8 modifier words.
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `src0` selectors of the DPP16 and DPP8 modifier words (`SRC_DPP`, `is_src_dpp8`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:430-432 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:511 @ e74d2436 -/
def isDppSrc0 (src0 : Nat) : Bool := src0 == 250 || src0 == 233 || src0 == 234

/-- `execute_binary32` on a Wave32 wave (the only gfx1250 wave size; Wave64 is a gap): an empty
EXEC does nothing; both sources are read on the EXEC lanes (`VectorInput32`); after a failed read
nothing is written; the Wave32 entry runs with the EXEC mask; an error code reports
`UnsupportedOperandValue`; otherwise `d` is written with `write_lane` on the EXEC lanes, which
narrows by the VGPR write mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1005-1030 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:365-410 @ e74d2436 -/
def executeBinary32 (c : WaveConfig) (name : String) (w32 : Mirror) (flags modifiers : BitVec 64)
    (dst a b : Opnd) : Body := do
  if c.waveSize != .w32 then gap s!"{name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  if failed (wa ++ wb) then return { writes := wa ++ wb }
  let out? ← callMirror name w32
    (.complete flags (some modifiers) (some exec.toNat)
      [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 va)),
       ("b", .ofVgpr (vgprOf32 vb))])
  match out? with
  | none => return { writes := wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst exec (outLane out "d"))
    return { writes := wa ++ wb ++ ws, allow := allowOf out "d" ws }

/-- `execute_unary32` on a Wave32 wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1032-1050 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:365-410 @ e74d2436 -/
def executeUnary32 (c : WaveConfig) (name : String) (w32 : Mirror) (flags modifiers : BitVec 64)
    (dst a : Opnd) : Body := do
  if c.waveSize != .w32 then gap s!"{name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  if failed wa then return { writes := wa }
  let out? ← callMirror name w32
    (.complete flags (some modifiers) (some exec.toNat)
      [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 va))])
  match out? with
  | none => return { writes := wa ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst exec (outLane out "d"))
    return { writes := wa ++ ws, allow := allowOf out "d" ws }

end RjIsa.Exec.Hand.Cdna5
