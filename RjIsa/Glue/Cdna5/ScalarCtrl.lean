-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.Scalar
import RjIsa.Glue.Sctrl
import RjIsa.Exec.Hand.Cdna4.Sctrl.Program

/-!
# cdna5 SCTRL hand-written bodies

The gfx1250 scalar control classes that are not `noop` bodies (those are generated:
`RjIsa.Exec.Gen.Cdna5.Sctrl`, `tools/exec_gen/sctrl.py --arch cdna5`), on the cdna5 operand layer:

* the PC: `s_set_pc_i64`, `s_swap_pc_i64`, `s_add_pc_i64`, `s_call_i64`, the SOPP branches
  (VCC and EXEC tested through `vcc_mask()` / `exec()`, the low word on Wave32), `s_rfe_i64`
  (GFX12 trap return: STATUS comes back from the saved STATUS with the handler's HALT decision);
  PC addresses are 57 bits (`kPcAddressMask` 0x01FFFFFFFFFFFFFF);
* the program end, waits and sleeps (`s_endpgm*`, `s_wait_*`, `s_sleep`, `s_sleep_var` with the
  gfx1250 wakeup credit), halts and messages (`s_sethalt` with FATAL_HALT, `s_sendmsg*`,
  `s_sendmsg_rtn_*`), `s_getreg_b32`, the cache requests, and the empty bodies;
* `s_trap` and `s_code_end` bodies (`s_trap` empty, `s_code_end` an illegal instruction); the
  issue step enters the trap handler (`RjIsa.Step.Cdna5.issue`).

Bodies write the PC as the target minus the instruction size; the issue step adds the size. The
bodies shared with cdna4 (`execute_shared.h` helpers) call the cdna4 ports
(`RjIsa.Exec.Hand.Cdna4.Sctrl`).

CU values that `CuView` does not carry are `CuInputs`; the family table uses the defaults, a CU
without an engine or a doorbell resolver at model time 0 (the O1 recorder's CU).
-/

namespace RjIsa.Glue.Cdna5.ScalarCtrl

open RjIsa.Operand (Rd Write getCell getFlag get64 sccP execMaskP vccMaskP writeSccW runRead)
open RjIsa.Operand.Cdna5 (Opnd readScalar32P readScalar64P writeScalar32P writeScalar64P)
open RjIsa.Exec RjIsa.Glue.Cdna5.Scalar
open RjIsa.Glue.Sctrl (pcP setPcW jumpW branchTarget returnFromTrapP)

variable {c : WaveConfig}

/-! ## PC -/

/-- `kPcAddressMask` of gfx1250: the 57 PC address bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1171 @ e74d2436 -/
def pcAddressMask5 : BitVec 64 := 0x01FFFFFFFFFFFFFF

/-- The return address of `s_swap_pc_i64`/`s_call_i64`: `(pc + size) & kPcAddressMask`, with bit
56 copied into the upper bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1178-1182 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopk_exec.cpp:134-138 @ e74d2436 -/
def returnAddress5 (pc : BitVec 64) (size : Nat) : BitVec 64 :=
  let next := (pc + BitVec.ofNat 64 size) &&& pcAddressMask5
  if next.getLsbD 56 then next ||| ~~~pcAddressMask5 else next

/-- `SSetPcI64Sop1::execute_impl`: jump to the source's address bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1170-1175 @ e74d2436 -/
def sSetPcI64Sop1 (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) : Body := do
  let (enc, w) ← liftRd (readScalar64P c ssrc0)
  let ub ← liftRd (src64UbP c ssrc0)
  return { writes := w ++ jumpW (enc &&& pcAddressMask5) size, events := ub }

/-- `SSwapPcI64Sop1::execute_impl`: the return address (from the PC before the jump) into `sdst`,
then the jump to the source's address bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1177-1187 @ e74d2436 -/
def sSwapPcI64Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) (size : Nat) : Body := do
  let pc ← liftRd pcP
  let (enc, w) ← liftRd (readScalar64P c ssrc0)
  let ub0 ← liftRd (src64UbP c ssrc0)
  let ub1 ← liftRd (dst64UbP c sdst)
  let wd ← liftRd (writeScalar64P c sdst (returnAddress5 pc size))
  return { writes := w ++ jumpW (enc &&& pcAddressMask5) size ++ wd, events := ub0 ++ ub1 }

/-- `SAddPcI64Sop1::execute_impl`: `pc += source` (the issue step then adds the size).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1220-1222 @ e74d2436 -/
def sAddPcI64Sop1 (c : WaveConfig) (ssrc0 : Opnd) : Body := do
  let pc ← liftRd pcP
  let (v, w) ← liftRd (readScalar64P c ssrc0)
  let ub ← liftRd (src64UbP c ssrc0)
  return { writes := w ++ setPcW (pc + v), events := ub }

/-- `SCallI64Sopk::execute_impl`: the return address into `sdst`, then the branch to
`pc + 4 + int16(simm16) * 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopk_exec.cpp:133-142 @ e74d2436 -/
def sCallI64Sopk (c : WaveConfig) (sdst : Opnd) (simm16 size : Nat) : Body := do
  let pc ← liftRd pcP
  let ub ← liftRd (dst64UbP c sdst)
  let wd ← liftRd (writeScalar64P c sdst (returnAddress5 pc size))
  return { writes := wd ++ jumpW (branchTarget pc simm16) size, events := ub }

/-- A SOPP branch: when `take` holds, jump to `pc + 4 + int16(simm16) * 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:99-146 @ e74d2436 -/
def branchIf (take : Rd Bool) (simm16 size : Nat) : Body := do
  if ← liftRd take then
    let pc ← liftRd pcP
    done (jumpW (branchTarget pc simm16) size)
  else done []

/-- The condition of a SOPP branch class: always (`s_branch`), SCC clear / set, `vcc_mask()` zero /
non-zero, `exec()` zero / non-zero. `vcc_mask()` and `exec()` are the live lanes: the low word on
Wave32.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:99-146 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:572 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:628 @ e74d2436 -/
def branchCond (c : WaveConfig) : Nat → Rd Bool
  | 153 => (!·) <$> sccP
  | 154 => sccP
  | 155 => (· == 0) <$> vccMaskP c
  | 156 => (· != 0) <$> vccMaskP c
  | 157 => (· == 0) <$> execMaskP c
  | 158 => (· != 0) <$> execMaskP c
  | _ => pure true

/-! ## Trap return -/

/-- `SRfeI64Sop1::execute_impl`: jump to the saved PC's address bits; in the trap handler (GFX12
separate trap control) STATUS comes back from the saved STATUS with the handler's STATUS.HALT; then
`return_from_trap` and the HALT handling (`returnFromTrapP`, which reads the same pre-instruction
STATUS.HALT).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1189-1218 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:193-195 @ e74d2436 -/
def sRfeI64Sop1 (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) : Body := do
  let (saved, w) ← liftRd (readScalar64P c ssrc0)
  let ub ← liftRd (src64UbP c ssrc0)
  let status ← liftRd (getCell .status)
  let inTrap ← liftRd (getFlag .inTrapHandler)
  let savedStatus ← liftRd (get64 (.trapField .savedStatus))
  let halt := WaveState.bitMask WaveState.statusHaltBit
  let keep := status.getLsbD WaveState.statusHaltBit
  let s0 := savedStatus.setWidth 32
  let restore : List Write :=
    if inTrap then [.word .status (if keep then s0 ||| halt else s0 &&& ~~~halt)] else []
  let (ws, ev) ← liftRd (returnFromTrapP c)
  return { writes := w ++ jumpW (saved &&& pcAddressMask5) size ++ restore ++ ws,
           events := ub ++ ev }

/-! ## CU inputs, messages, clocks -/

/-- CU values the gfx1250 SCTRL bodies read that `CuView` does not carry: the engine's global time
(`s_get_shader_cycles_u64`), the doorbell resolver's answer (`GET_DOORBELL`) and the real-time
timestamp in nanoseconds (`GET_REALTIME`). The defaults are a CU without an engine or a doorbell
resolver at model time 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:132-136 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:414-441 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:247-252 @ e74d2436 -/
structure CuInputs where
  globalTime : BitVec 64 := 0
  doorbell : BitVec 64 := 0xbad
  realtimeNs : BitVec 64 := 0
  deriving Repr

/-- `SGetShaderCyclesU64Sop1::execute_impl`: the engine's global time (0 without an engine).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:132-136 @ e74d2436 -/
def sGetShaderCyclesU64Sop1 (c : WaveConfig) (inp : CuInputs) (sdst : Opnd) : Body := do
  let ub ← liftRd (dst64UbP c sdst)
  let w ← liftRd (writeScalar64P c sdst inp.globalTime)
  return { writes := w, events := ub }

/-- `InstructionComputeUnitView::return_message`: `GET_DOORBELL` (0x80), `GET_DDID` (0x81, the
dispatch id), `GET_TMA` (0x82, the TMA in 256-byte units), `GET_REALTIME` (0x83), `GET_TBA`
(0x85, the TBA with bit 63 set, 0 without a handler); `SAVE_WAVE` (0x84) in the trap handler fails
(`none`: `MissingExecutionBackend`), elsewhere it and every other message return 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:414-441 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1075-1081 @ e74d2436 -/
def returnMessage (inp : CuInputs) (dispatchId : BitVec 32) (tba tma : BitVec 64) (inTrap : Bool)
    (msg : Nat) : Option (BitVec 64) :=
  match msg with
  | 0x80 => some inp.doorbell
  | 0x81 => some (dispatchId.setWidth 64)
  | 0x82 => some (tma >>> 8)
  | 0x83 => some inp.realtimeNs
  | 0x84 => if inTrap then none else some 0
  | 0x85 => some (if tba != 0 then tba ||| (1#64 <<< 63) else 0)
  | _ => some 0

/-- `execute_s_sendmsg_rtn_b32_sop1` / `_b64_sop1`: the message is the `ssrc0` field; a failed
message writes nothing, otherwise the value goes to `sdst` (64 bits for a 64-bit `sdst`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:605-635 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1224-1230 @ e74d2436 -/
def sSendmsgRtn (c : WaveConfig) (inp : CuInputs) (dispatchId : BitVec 32) (sdst ssrc0 : Opnd) :
    Body := do
  let tba ← liftRd (get64 (.cu .tba))
  let tma ← liftRd (get64 (.cu .tma))
  let inTrap ← liftRd (getFlag .inTrapHandler)
  match returnMessage inp dispatchId tba tma inTrap ssrc0.ev with
  | none => done [.error .missingExecutionBackend]
  | some v =>
    if sdst.size == 64 then do
      let ub ← liftRd (dst64UbP c sdst)
      let w ← liftRd (writeScalar64P c sdst v)
      return { writes := w, events := ub }
    else done (← liftRd (writeScalar32P c sdst (v.setWidth 32)))

/-- `execute_s_sendmsg_sopp` (`deliver_sendmsg` succeeds on gfx1250).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:160-162 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:377-383 @ e74d2436 -/
def sSendmsgSopp (simm16 : Nat) : Body := Hand.Cdna4.Sctrl.sSendmsgSopp simm16

/-- `execute_s_sendmsghalt_sopp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:164-166 @ e74d2436 -/
def sSendmsghaltSopp (simm16 : Nat) : Body := Hand.Cdna4.Sctrl.sSendmsghaltSopp simm16

/-! ## Program end, halts, priority -/

/-- `SEndpgmSopp` (`reason = normal`) and `SEndpgmSavedSopp` (`saved`): `wf.end(reason)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:148-152 @ e74d2436 -/
def sEndpgm (reason : EndReason) : Body := Hand.Cdna4.Sctrl.sEndpgm reason

/-- `execute_s_sethalt_sopp` on gfx1250 (`set_shader_halt`): `SIMM16[2]` selects FATAL_HALT
(STATUS bit 23), which outside the trap handler is ignored (separate trap control); otherwise
STATUS.HALT (bit 13). A halt in the handler's fatal form or outside the handler latches self-halt
and halts for the debugger; a resume clears a self-halt the wave raised itself.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:26-28 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1011-1035 @ e74d2436 -/
def sSethaltSopp (simm16 : Nat) : Body := do
  let st ← liftRd (getCell .status)
  let inTrap ← liftRd (getFlag .inTrapHandler)
  let selfHalted ← liftRd (getFlag (.trapField .selfHalted))
  let ctrl := BitVec.ofNat 16 simm16
  let halt := ctrl.getLsbD 0
  let fatal := ctrl.getLsbD 2
  if fatal && !inTrap then return { writes := [] }
  let m := WaveState.bitMask (if fatal then WaveState.statusFatalHaltBit else
    WaveState.statusHaltBit)
  let st' := if halt then st ||| m else st &&& ~~~m
  let ev : List Event :=
    if halt && (fatal || !inTrap) then [.setSelfHalted true, .setDebugHalted true]
    else if !halt && selfHalted && !st'.getLsbD WaveState.statusFatalHaltBit &&
        (!st'.getLsbD WaveState.statusHaltBit || inTrap) then
      [.setSelfHalted false, .setDebugHalted false]
    else []
  return { writes := [.bits .status m (if halt then m else 0)], events := ev }

/-- `execute_s_setprio_sopp`: STATUS.USER_PRIO from `SIMM16[1:0]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:156-158 @ e74d2436 -/
def sSetprioSopp (simm16 : Nat) : Body := Hand.Cdna4.Sctrl.sSetprioSopp simm16

/-- `execute_s_wakeup_sopp`: wake the workgroup's sleeping peers (the issuer is not a recipient
on gfx1250).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:154 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1100-1102 @ e74d2436 -/
def sWakeupSopp : Body := Hand.Cdna4.Sctrl.sWakeupSopp

/-! ## Waits and sleeps -/

/-- `set_wait_all`: every counter's threshold 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:795-806 @ e74d2436 -/
def waitAll : WaitTarget :=
  { vmcnt := 0, lgkmcnt := 0, expcnt := 0, vscnt := 0, dscnt := 0, kmcnt := 0, tensorcnt := 0,
    asynccnt := 0, samplecnt := 0, bvhcnt := 0 }

/-- A field of the 16-bit wait immediate: `(imm >> shift) & mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:182-224 @ e74d2436 -/
def waitField (simm16 shift mask : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (((simm16 % 2 ^ 16) >>> shift) &&& mask)

/-- The `wait_for` target of an `S_WAIT_*` class (the other counters keep `WaitTarget`'s
defaults): `s_wait_loadcnt` (171), `_storecnt` (172), `_dscnt` (174), `_kmcnt` (175),
`_loadcnt_dscnt` (176), `_storecnt_dscnt` (177), `_asynccnt` (178), `_tensorcnt` (179);
`s_wait_idle` (145) waits for every counter.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:182-224 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:749-751 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:53-60 @ e74d2436 -/
def waitTarget (cls simm16 : Nat) : WaitTarget :=
  match cls with
  | 171 => { vmcnt := waitField simm16 0 63 }
  | 172 => { vscnt := waitField simm16 0 63 }
  | 174 => { dscnt := waitField simm16 0 63 }
  | 175 => { kmcnt := waitField simm16 0 31 }
  | 176 => { vmcnt := waitField simm16 8 63, dscnt := waitField simm16 0 63 }
  | 177 => { vscnt := waitField simm16 8 63, dscnt := waitField simm16 0 63 }
  | 178 => { asynccnt := waitField simm16 0 63 }
  | 179 => { tensorcnt := waitField simm16 0 63 }
  | _ => waitAll

/-- An `S_WAIT_*` body: `wait_for(waitTarget cls simm16)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:182-224 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:787-792 @ e74d2436 -/
def sWaitSopp (cls simm16 : Nat) : Body :=
  pure { writes := [], events := [.waitFor (waitTarget cls simm16)] }

/-- `issue_sleep_with_credit(delay)` then `request_functional_yield`: after a failed operand read
nothing changes; otherwise the sleep is the delay, or 0 when a wakeup credit is pending, and the
credit is spent.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:994-1001 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:725-731 @ e74d2436 -/
def sleepWithCredit (s : WaveState c) (delay : BitVec 32) : Except Gap (WaveState c × Result) :=
  if s.execError.isSome then .ok (s, { writes := [], events := [.requestFunctionalYield] })
  else
    let n := if s.sleep.wakeup then 0 else delay
    .ok ({ s with sleep := { cycles := n, wakeup := false } },
      { writes := [], events := [.setSleepCycles n, .requestFunctionalYield] })

/-- `SSleepSopp::execute_impl`: `SIMM16[15]` sleeps forever, otherwise 64 cycles per unit of
`SIMM16[6:0]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:30-35 @ e74d2436 -/
def sSleepSopp (simm16 : Nat) (s : WaveState c) : Except Gap (WaveState c × Result) :=
  let ctrl := BitVec.ofNat 32 simm16
  sleepWithCredit s (if ctrl.getLsbD 15 then 0xFFFFFFFF else 64 * (ctrl &&& 0x7F))

/-- `execute_s_sleep_var_sop1`: 64 cycles per unit of `ssrc0[6:0]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:725-731 @ e74d2436 -/
def sSleepVarSop1 (c : WaveConfig) (ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (v, t) := runRead s (readScalar32P c ssrc0)
  sleepWithCredit t (64 * (v &&& 0x7F))

/-! ## HWREG, caches, empty bodies -/

/-- `SGetregB32Sopk::execute_impl`: `read_hwreg_field` on the wave (a failed read only logs and
yields its value), then `write_scalar(sdst, value)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopk_exec.cpp:102-111 @ e74d2436 -/
def sGetregB32Sopk (c : WaveConfig) (simm16 : Nat) (sdst : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  match Hwreg.getreg s.cu s (BitVec.ofNat 16 simm16) with
  | none => .error { reason := "the HWREG table of this family is not ported" }
  | some (_, v) => runBody (do done (← liftRd (writeScalar32P c sdst v))) s

/-- `SDcacheInvSmem::execute_impl`: `l1_scalar().invalidate_all()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem_exec.cpp:448 @ e74d2436 -/
def sDcacheInvSmem : Body := pure { writes := [], events := [.cache .scalarInvalidateAll] }

/-- `execute_s_icache_inv_sopp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:176-178 @ e74d2436 -/
def sIcacheInvSopp : Body := Hand.Cdna4.Sctrl.sIcacheInvSopp

/-- `GlobalInvVglobal::execute_impl`: scope 0 does nothing; any other scope invalidates the vector
L1 (`vectorInvalidateAll`). Scopes 2 and 3 also call `l2->invalidate_for_scope(scope == 3)`,
which no `CacheOp` names: that request is not reported. The scope is bits 51:50 of the encoding.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:531-542 @ e74d2436 -/
def globalInvVglobal (words : Array (BitVec 32)) : Body :=
  let scope := (words.getD 1 0 >>> 18) &&& 3
  pure { writes := [], events := if scope == 0 then [] else [.cache .vectorInvalidateAll] }

/-- An empty body: `GlobalWbinvVglobal` (`l1_vector().flush_all()`, a cache request no `CacheOp`
names, so nothing is reported), `execute_s_alloc_vgpr_sop1`, `execute_s_delay_alu_sopp`,
`execute_s_wait_alu_sopp`, `execute_s_version_sopk`, `execute_ds_nop_vds` and `execute_s_trap_sopp`
(the issue step enters the trap handler).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1442 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:59-62 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:312 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:739-740 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:736-737 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:56 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:733 @ e74d2436 -/
def emptyBody : Body := done []

/-- `execute_s_code_end_sopp`: report `IllegalInstruction` (the issue step handles `s_code_end`
without running the body).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:307-310 @ e74d2436 -/
def sCodeEndSopp : Body := done [.error .illegalInstruction]

end RjIsa.Glue.Cdna5.ScalarCtrl
