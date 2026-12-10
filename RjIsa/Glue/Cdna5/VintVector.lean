-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VintCore
import RjArith.Api.Register

/-!
# Integer VALU glue on cdna5 (unit p8-vint)

Ports of the shared integer helpers of `rj_arith_vector_exec.h` with Wave32 entries, over the
sources with their DPP read delegates (`RjIsa.Exec.Cdna5.Src`). Every helper publishes through
`vector32ResultP` or `vector64ResultP` (`RjIsa.Glue.Cdna5`).
-/

namespace RjIsa.Glue.Cdna5

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP byteBitMask)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5 RjArith

/-- `execute_unary32`: an empty EXEC does nothing; the source on EXEC with bytes `aB`; the
destination bytes `dB` (`0xF` admits the direct path).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1032-1050 @ e74d2436 -/
def executeUnary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a : Src) (aB dB : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput32BytesP c a exec aB)
  let (ws, _) ← vector32ResultP c name m flags mods dst exec wa [("a", lanes32 va)] (dB == 0xF)
    dB none
  return { writes := ws }

/-- `execute_binary32` (no packed negations): an empty EXEC does nothing; A (bytes `aB`) and B on
EXEC; the destination bytes `dB`, preserved when `preserve` (`preserve_destination`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1003-1030 @ e74d2436 -/
def executeBinary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b : Src) (dB : BitVec 4 := 0xF) (aB : BitVec 4 := 0xF)
    (preserve : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput32BytesP c a exec aB)
  let (vb, wb) ← liftRd (srcInput32P c b exec)
  let (ws, _) ← vector32ResultP c name m flags mods dst exec (wa ++ wb)
    [("a", lanes32 va), ("b", lanes32 vb)] (dB == 0xF || preserve) dB none preserve
  return { writes := ws }

/-- `execute_move32` without SDWA (cdna5 has none): `execute_unary32` with
`rj_arith_v_mov_b32_w32`, the CU flags and no modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1087-1121 @ e74d2436 -/
def executeMove32 (c : WaveConfig) (dst : Opnd) (a : Src) : Body :=
  executeUnary32 c "rj_arith_v_mov_b32_w32" Api.rj_arith_v_mov_b32_w32 c.arithmeticFlags 0 dst a
    0xF 0xF

end RjIsa.Glue.Cdna5
