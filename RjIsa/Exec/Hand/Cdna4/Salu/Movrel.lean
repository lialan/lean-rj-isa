-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Salu
import RjArith.Api.ScalarInt

/-!
# S_MOVRELS / S_MOVRELD (cdna4, hand-written)

The four M0-relative moves resolve their source or destination selector with
`relative_scalar_selector` (`RjIsa.Glue.Salu.relativeScalarSelector`) before the ordinary
`S_MOV_B32` / `S_MOV_B64` body (`RjIsa.Glue.Salu.run`):

| class | form | body |
|---|---|---|
| 42 | `s_movrels_b32` | `sMovrelsB32Sop1` |
| 43 | `s_movrels_b64` | `sMovrelsB64Sop1` |
| 44 | `s_movreld_b32` | `sMovreldB32Sop1` |
| 45 | `s_movreld_b64` | `sMovreldB64Sop1` |

The move's operands are `[source, destination]`: the M0-relative `OPR_SSRC` source and `sdst`
(S_MOVRELS), or `ssrc0` and the M0-relative `OPR_SDST` destination (S_MOVRELD).
-/

namespace RjIsa.Exec.Hand.Cdna4.Salu

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Salu RjIsa.Glue.Salu

/-- `S_MOV_B32` with operands `[source, destination]`: read the source, call
`rj_arith_s_mov_b32`, write the destination.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:491-517 @ e74d2436 -/
def movB32Spec : Spec where
  entry := "rj_arith_s_mov_b32"
  mirror := RjArith.Api.rj_arith_s_mov_b32
  ins := [.read32 0 32, .zero]
  args := [("d", 1, 32), ("a", 0, 32)]
  outs := [.scalar32 1 "d"]

/-- `S_MOV_B64` with operands `[source, destination]`.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:491-517 @ e74d2436 -/
def movB64Spec : Spec where
  entry := "rj_arith_s_mov_b64"
  mirror := RjArith.Api.rj_arith_s_mov_b64
  ins := [.read64 0, .zero]
  args := [("d", 1, 64), ("a", 0, 64)]
  outs := [.scalar64 1 "d"]

/-- `S_MOVRELS*` (`width` 1 or 2): read the M0-relative source as an `OPR_SSRC` operand (SGPR 0
when it does not resolve), then the ordinary move into `sdst`.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:461-488 @ e74d2436 -/
def movrels (c : WaveConfig) (sp : Spec) (width : Nat) (ssrc0 sdst : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  let sel := (relativeScalarSelector c ssrc0.ev m0 width false false).getD 0
  runForm c sp [Opnd.reg .ssrc (32 * width) sel, sdst]

/-- `S_MOVRELD*` (`width` 1 or 2): an M0-relative destination that does not resolve suppresses
the instruction; otherwise the ordinary move of `ssrc0` into it as an `OPR_SDST` operand.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:461-488 @ e74d2436 -/
def movreld (c : WaveConfig) (sp : Spec) (width : Nat) (sdst ssrc0 : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  match relativeScalarSelector c sdst.ev m0 width true false with
  | none => return { writes := [] }
  | some sel => runForm c sp [ssrc0, Opnd.reg .sdst (32 * width) sel]

/-- `SMovrelsB32Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:745-762 @ e74d2436 -/
def sMovrelsB32Sop1 (c : WaveConfig) (ssrc0 sdst : Opnd) : Body := movrels c movB32Spec 1 ssrc0 sdst

/-- `SMovrelsB64Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:764-781 @ e74d2436 -/
def sMovrelsB64Sop1 (c : WaveConfig) (ssrc0 sdst : Opnd) : Body := movrels c movB64Spec 2 ssrc0 sdst

/-- `SMovreldB32Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:783-803 @ e74d2436 -/
def sMovreldB32Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) : Body := movreld c movB32Spec 1 sdst ssrc0

/-- `SMovreldB64Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:805-825 @ e74d2436 -/
def sMovreldB64Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) : Body := movreld c movB64Spec 2 sdst ssrc0

end RjIsa.Exec.Hand.Cdna4.Salu
