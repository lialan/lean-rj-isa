-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.Scalar
import RjArith.Api.ScalarInt

/-!
# cdna5 SALU hand-written bodies

The gfx1250 SALU classes that are not plain `entry:scalar` bodies, as on cdna4
(`RjIsa.Exec.Hand.Cdna4.Salu`):

| class | form | body |
|---|---|---|
| 56 | `s_movrels_b32` | `sMovrelsB32Sop1` |
| 57 | `s_movrels_b64` | `sMovrelsB64Sop1` |
| 58 | `s_movreld_b32` | `sMovreldB32Sop1` |
| 59 | `s_movreld_b64` | `sMovreldB64Sop1` |
| 60 | `s_movrelsd_2_b32` | `sMovrelsd2B32Sop1` |
| 147 | `s_round_mode` | `sRoundModeSopp` |
| 148 | `s_denorm_mode` | `sDenormModeSopp` |

The S_MOVREL bodies resolve their M0-relative selector with `relative_scalar_selector`
(`RjIsa.Glue.Salu.relativeScalarSelector`, shared with cdna4 and keyed on the wave's family) and
then run the `S_MOV_B32` / `S_MOV_B64` body on the cdna5 operand layer. S_ROUND_MODE and
S_DENORM_MODE read MODE, call their entry with the immediate, and write MODE back
(`set_mode_raw`).
-/

namespace RjIsa.Glue.Cdna5.ScalarHand

open RjIsa.Operand (getCell)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5.Salu RjIsa.Glue.Cdna5.Scalar

/-- `S_MOV_B32` with operands `[source, destination]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1049-1066 @ e74d2436 -/
def movB32Spec : Spec where
  entry := "rj_arith_s_mov_b32"
  mirror := RjArith.Api.rj_arith_s_mov_b32
  ins := [.read32 0 32, .zero]
  args := [("d", 1, 32), ("a", 0, 32)]
  outs := [.scalar32 1 "d"]

/-- `S_MOV_B64` with operands `[source, destination]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1068-1085 @ e74d2436 -/
def movB64Spec : Spec where
  entry := "rj_arith_s_mov_b64"
  mirror := RjArith.Api.rj_arith_s_mov_b64
  ins := [.read64 0, .zero]
  args := [("d", 1, 64), ("a", 0, 64)]
  outs := [.scalar64 1 "d"]

/-- The M0-relative source of `S_MOVRELS*` as an `OPR_SSRC` operand of `width` registers (SGPR 0
when it does not resolve).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1050-1052 @ e74d2436 -/
def relSrc (c : WaveConfig) (m0 : BitVec 32) (width : Nat) (ssrc0 : Opnd) (split : Bool) : Opnd :=
  let sel := Glue.Salu.relativeScalarSelector c ssrc0.ev m0 width false split
  Opnd.reg .ssrc (32 * width) (sel.getD 0)

/-- `S_MOVRELS*` (`width` 1 or 2): the ordinary move from the M0-relative source into `sdst`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1049-1085 @ e74d2436 -/
def movrels (c : WaveConfig) (sp : Spec) (width : Nat) (ssrc0 sdst : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  runForm c sp [relSrc c m0 width ssrc0 false, sdst]

/-- `S_MOVRELD*` (`width` 1 or 2): an M0-relative destination that does not resolve suppresses
the instruction; otherwise the ordinary move of `ssrc0` into it as an `OPR_SDST` operand.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1087-1129 @ e74d2436 -/
def movreld (c : WaveConfig) (sp : Spec) (width : Nat) (sdst ssrc0 : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  match Glue.Salu.relativeScalarSelector c sdst.ev m0 width true false with
  | none => return { writes := [] }
  | some sel => runForm c sp [ssrc0, Opnd.reg .sdst (32 * width) sel]

/-- `SMovrelsB32Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1049-1066 @ e74d2436 -/
def sMovrelsB32Sop1 (c : WaveConfig) (ssrc0 sdst : Opnd) : Body :=
  movrels c movB32Spec 1 ssrc0 sdst

/-- `SMovrelsB64Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1068-1085 @ e74d2436 -/
def sMovrelsB64Sop1 (c : WaveConfig) (ssrc0 sdst : Opnd) : Body :=
  movrels c movB64Spec 2 ssrc0 sdst

/-- `SMovreldB32Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1087-1107 @ e74d2436 -/
def sMovreldB32Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) : Body :=
  movreld c movB32Spec 1 sdst ssrc0

/-- `SMovreldB64Sop1::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1109-1129 @ e74d2436 -/
def sMovreldB64Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) : Body :=
  movreld c movB64Spec 2 sdst ssrc0

/-- `SMovrelsd2B32Sop1::execute_impl`: the destination from M0[25:16] (none suppresses the
instruction), the source from M0[9:0] (SGPR 0 when it does not resolve), then the move.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1131-1154 @ e74d2436 -/
def sMovrelsd2B32Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  match Glue.Salu.relativeScalarSelector c sdst.ev m0 1 true true with
  | none => return { writes := [] }
  | some sel => runForm c movB32Spec [relSrc c m0 1 ssrc0 true, Opnd.reg .sdst 32 sel]

/-- S_ROUND_MODE / S_DENORM_MODE: read MODE, call the entry with the 16-bit immediate; a non-zero
status reports `UnsupportedOperandValue`, otherwise MODE is the entry's `mode` output.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:59-87 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:220-227 @ e74d2436 -/
def modeEntry (c : WaveConfig) (entry : String) (m : RjArith.Mirror) (simm16 : Opnd) : Body := do
  let mode ← liftRd (getCell .mode)
  let out? ← callMirror entry m (.complete c.arithmeticFlags (some 0) none
    [("immediate", .word (simm16.ev % 2 ^ 16)), ("mode", .ofWord mode)])
  match out? with
  | none => return { writes := [.error .unsupportedOperandValue] }
  | some out => return { writes := [.word .mode (outWord out "mode")] }

/-- `SRoundModeSopp::execute_impl`: `rj_arith_s_round_mode`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:59-72 @ e74d2436 -/
def sRoundModeSopp (c : WaveConfig) (simm16 : Opnd) : Body :=
  modeEntry c "rj_arith_s_round_mode" RjArith.Api.rj_arith_s_round_mode simm16

/-- `SDenormModeSopp::execute_impl`: `rj_arith_s_denorm_mode`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:74-87 @ e74d2436 -/
def sDenormModeSopp (c : WaveConfig) (simm16 : Opnd) : Body :=
  modeEntry c "rj_arith_s_denorm_mode" RjArith.Api.rj_arith_s_denorm_mode simm16

end RjIsa.Glue.Cdna5.ScalarHand
