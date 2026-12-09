-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Sctrl

/-!
# SCTRL bodies: hardware registers (cdna4)

`s_getreg_b32`, `s_setreg_b32`, `s_setreg_imm32_b32` on the HWREG port (`RjIsa.Hwreg`), run on
the view of the wave and CU state it reads (`hwregViewP`, `cuViewP`). A failed access only logs
upstream: `s_getreg_b32` then writes 0, `s_setreg*` changes nothing.
-/

namespace RjIsa.Exec.Hand.Cdna4.Sctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Glue.Sctrl

/-- `SGetregB32Sopk::execute_impl`: `read_hwreg_field`, then `write_scalar(sdst, value)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:309-318 @ e74d2436 -/
def sGetregB32Sopk (c : WaveConfig) (simm16 : Nat) (sdst : Opnd) : Body := do
  let v ← liftRd (hwregViewP c)
  let cu ← liftRd cuViewP
  match Hwreg.getreg cu v (BitVec.ofNat 16 simm16) with
  | none => gap "the HWREG table of this family is not ported"
  | some (_, value) => return { writes := ← liftRd (writeScalar32P c sdst value) }

/-- `S_SETREG_B32` / `S_SETREG_IMM32_B32`: read the source, then `write_hwreg_field`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:320-338 @ e74d2436 -/
def sSetreg (c : WaveConfig) (simm16 : Nat) (src : Opnd) : Body := do
  let (value, w) ← liftRd (readScalar32P c src)
  let v ← liftRd (hwregViewP c)
  let cu ← liftRd cuViewP
  match Hwreg.setreg cu v (BitVec.ofNat 16 simm16) value with
  | none => gap "the HWREG table of this family is not ported"
  | some (_, t) =>
    let (ws, ev) := hwregDelta v t
    return { writes := w ++ ws, events := ev }

end RjIsa.Exec.Hand.Cdna4.Sctrl
