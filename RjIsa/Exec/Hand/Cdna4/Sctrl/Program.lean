-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Sctrl

/-!
# SCTRL bodies: program control (cdna4)

The end of the program (`s_endpgm*`, `s_setkill`), waits and scheduling (`s_waitcnt`,
`s_sleep`, `s_wakeup`, `s_barrier`, `s_setprio`), halts and messages (`s_sethalt`, `s_sendmsg`,
`s_sendmsghalt`), `s_trap` (entered by the issue step, `RjIsa.Step.issue`), `s_icache_inv`,
`s_set_valu_coexec_mode`, GPR indexing (`s_set_gpr_idx_*`) and `s_setvskip`.

Everything outside the storage words is an event (`RjIsa.Exec.Event`, `docs/control.md`).
-/

namespace RjIsa.Exec.Hand.Cdna4.Sctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Glue.Sctrl

/-- `SEndpgmSopp::execute_impl` (and `_saved`, `_ordered_ps_done` with their reasons):
`wf.end(reason)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:24 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:156-158 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:168-170 @ e74d2436 -/
def sEndpgm (reason : EndReason) : Body := pure { writes := [], events := [.end_ reason] }

/-- `execute_s_setkill_sopp`: `SIMM16[0]` ends the program.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:705-709 @ e74d2436 -/
def sSetkillSopp (simm16 : Nat) : Body :=
  pure { writes := [], events := if simm16 % 2 == 1 then [.end_ .normal] else [] }

/-- The `s_waitcnt` thresholds: VM_CNT `SIMM16[3:0] | SIMM16[15:14] << 4`, EXP_CNT `[6:4]`,
LGKM_CNT `[11:8]` (`WAITCNT_LGKMCNT_MASK` 0xF); the other counters keep their defaults.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:86-89 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/isa.h:30 @ e74d2436 -/
def waitcntTarget (simm16 : Nat) : WaitTarget :=
  let i := BitVec.ofNat 16 simm16
  { vmcnt := ((i &&& 0xF) ||| ((i >>> 10) &&& 0x30)).setWidth 8
    expcnt := ((i >>> 4) &&& 7).setWidth 8
    lgkmcnt := ((i >>> 8) &&& 0xF).setWidth 8 }

/-- `SWaitcntSopp::execute_impl`: `set_wait_target(vm, lgkm, exp)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:85-91 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:810-812 @ e74d2436 -/
def sWaitcntSopp (simm16 : Nat) : Body :=
  pure { writes := [], events := [.waitFor (waitcntTarget simm16)] }

/-- `SSleepSopp::execute_impl`: 64 cycles per unit of `SIMM16[6:0]`, then a functional yield.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:97-102 @ e74d2436 -/
def sSleepSopp (simm16 : Nat) : Body :=
  pure { writes := [], events :=
    [.setSleepCycles (64 * (BitVec.ofNat 32 simm16 &&& 0x7F)), .requestFunctionalYield] }

/-- `execute_s_wakeup_sopp`: wake the workgroup's sleeping peers (not the issuer on CDNA).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:758-760 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1089-1107 @ e74d2436 -/
def sWakeupSopp : Body := pure { writes := [], events := [.wakeSleepingWorkgroup] }

/-- `execute_s_barrier_sopp`: `set_state(BARRIER)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:259-261 @ e74d2436 -/
def sBarrierSopp : Body := pure { writes := [], events := [.setState .barrier] }

/-- `execute_s_setprio_sopp`: STATUS.USER_PRIO (bits 4:3) from `SIMM16[1:0]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:712-714 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1047-1049 @ e74d2436 -/
def sSetprioSopp (simm16 : Nat) : Body :=
  done [.bits .status (3#32 <<< 3) ((BitVec.ofNat 32 simm16 &&& 3) <<< 3)]

/-- `execute_s_sethalt_sopp` on CDNA4 (`set_shader_halt`; SIMM16[2], FATAL_HALT, is ignored):
STATUS.HALT from `SIMM16[0]`; outside the trap handler a halt also latches self-halt and halts
for the debugger, and a resume clears a self-halt the wave raised itself (FATAL_HALT clear).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:700-702 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1011-1035 @ e74d2436 -/
def sSethaltSopp (simm16 : Nat) : Body := do
  let st ← liftRd (getCell .status)
  let inTrap ← liftRd (getFlag .inTrapHandler)
  let selfHalted ← liftRd (getFlag (.trapField .selfHalted))
  let halt := simm16 % 2 == 1
  let haltMask := WaveState.bitMask WaveState.statusHaltBit
  let st' := if halt then st ||| haltMask else st &&& ~~~haltMask
  let ev : List Event :=
    if halt && !inTrap then [.setSelfHalted true, .setDebugHalted true]
    else if !halt && selfHalted && !st'.getLsbD WaveState.statusFatalHaltBit &&
        (!st'.getLsbD WaveState.statusHaltBit || inTrap) then
      [.setSelfHalted false, .setDebugHalted false]
    else []
  return { writes := [.bits .status haltMask (if halt then haltMask else 0)], events := ev }

/-- `execute_s_sendmsg_sopp`: `MSG_INTERRUPT` (id 1) from the trap handler marks the interrupt
sent; the message goes to the CU with the live M0 (`deliver_sendmsg` succeeds on CDNA).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:593-602 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:377-383 @ e74d2436 -/
def sSendmsgSopp (simm16 : Nat) : Body := do
  let inTrap ← liftRd (getFlag .inTrapHandler)
  let m0 ← liftRd (getCell .m0)
  let msg := BitVec.ofNat 32 simm16
  return { writes := [], events :=
    (if inTrap && msg &&& 0xF == 1 then [.setTrapInterruptSent true] else []) ++ [.sendmsg msg m0] }

/-- `execute_s_sendmsghalt_sopp`: `s_sendmsg`, then STATUS.HALT, debug-halted and the self-halt
latch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:637-659 @ e74d2436 -/
def sSendmsghaltSopp (simm16 : Nat) : Body := do
  let r ← sSendmsgSopp simm16
  let haltMask := WaveState.bitMask WaveState.statusHaltBit
  return { writes := [.bits .status haltMask haltMask],
           events := r.events ++ [.setDebugHalted true, .setSelfHalted true] }

/-- An empty body: `execute_s_trap_sopp` (the issue step enters the handler),
`execute_s_set_valu_coexec_mode_sopp`, `execute_s_atc_probe(_buffer)_smem`, `execute_ds_nop_ds`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:733 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:696-697 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:252-256 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:53 @ e74d2436 -/
def emptyBody : Body := done []

/-- `execute_s_icache_inv_sopp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:336-338 @ e74d2436 -/
def sIcacheInvSopp : Body := pure { writes := [], events := [.cache .icacheInvalidateAll] }

/-- `execute_s_set_gpr_idx_off_sopp`: clear MODE.GPR_IDX_EN.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:675-678 @ e74d2436 -/
def sSetGprIdxOffSopp : Body :=
  done [.bits .mode (WaveState.bitMask WaveState.modeGprIdxEnBit) 0]

/-- `execute_s_set_gpr_idx_mode_sopp`: M0[15:12] from the immediate's low four bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:668-672 @ e74d2436 -/
def sSetGprIdxModeSopp (c : WaveConfig) (simm16 : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  let (v, w) ← liftRd (readScalar32P c simm16)
  return { writes := w ++ setM0W ((m0 &&& 0xFFFF0FFF) ||| ((v &&& 0xF) <<< 12)) }

/-- `execute_s_set_gpr_idx_idx_sop1`: M0[7:0] from `ssrc0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:662-665 @ e74d2436 -/
def sSetGprIdxIdxSop1 (c : WaveConfig) (ssrc0 : Opnd) : Body := do
  let m0 ← liftRd (getCell .m0)
  let (v, w) ← liftRd (readScalar32P c ssrc0)
  return { writes := w ++ setM0W ((m0 &&& 0xFFFFFF00) ||| (v &&& 0xFF)) }

/-- `execute_s_set_gpr_idx_on_sopc`: M0[7:0] from `ssrc0`, M0[15:12] from `ssrc1` (with M0[11:8]
cleared), then MODE.GPR_IDX_EN.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:681-687 @ e74d2436 -/
def sSetGprIdxOnSopc (c : WaveConfig) (ssrc0 ssrc1 : Opnd) : Body := do
  let (idx, w0) ← liftRd (readScalar32P c ssrc0)
  let (mode, w1) ← liftRd (readScalar32P c ssrc1)
  let m0 ← liftRd (getCell .m0)
  let en := WaveState.bitMask WaveState.modeGprIdxEnBit
  let m0' := (m0 &&& 0xFFFF0F00) ||| ((mode &&& 0xF) <<< 12) ||| (idx &&& 0xFF)
  return { writes := w0 ++ w1 ++ setM0W m0' ++ [.bits .mode en en] }

/-- `execute_s_setvskip_sopc`: MODE.VSKIP from bit `ssrc1 & 31` of `ssrc0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:717-722 @ e74d2436 -/
def sSetvskipSopc (c : WaveConfig) (ssrc0 ssrc1 : Opnd) : Body := do
  let (src, w0) ← liftRd (readScalar32P c ssrc0)
  let (bit, w1) ← liftRd (readScalar32P c ssrc1)
  let b := (src >>> (bit &&& 31).toNat) &&& 1
  return { writes := w0 ++ w1 ++
    [.bits .mode (WaveState.bitMask WaveState.modeVskipBit) (b <<< WaveState.modeVskipBit)] }

end RjIsa.Exec.Hand.Cdna4.Sctrl
