-- SPDX-License-Identifier: MIT
import RjIsa.State.Hwreg
import RjIsa.Env

/-!
# State smoke tests

Executable checks, evaluated when the module is built: dispatch, register access, the wave32
upper-half rules, gfx942 aliasing, and `S_GETREG`/`S_SETREG` outcomes on gfx950 with concrete
CU topology. Expected values are worked out by hand from the cited rocjitsu code.
-/

namespace RjIsa.StateSmoke

open WaveState

/-! ## gfx950, wave64, full allocation, slot 5 -/

def cfg : ValidConfig := ⟨WaveConfig.gfx950Full, WaveConfig.gfx950Full_valid⟩

def ident : WaveIdent := { slot := 5, sgprBase := 112 * 5, vgprBase := 512 * 5 }

def s0 : WaveState cfg.1 := WaveState.dispatch cfg ident 0x1000

#guard ident.Placed cfg.1
#guard s0.Valid
#guard s0.execMask == BitVec.allOnes 64
#guard s0.ident.generation == 1
#guard s0.run == .running
#guard s0.status == 0

-- SGPRs: in-block writes are read back, writes past the 112-word block are dropped.
#guard (s0.writeSgpr 5 7).readSgpr 5 == 7
#guard (s0.writeSgpr 5 7).readSgpr 6 == 0
#guard (s0.writeSgpr 112 7).readSgpr 112 == 0
#guard (s0.writeSgpr64 10 0x1122334455667788).readSgpr 11 == 0x11223344
#guard (s0.writeSgpr64 10 0x1122334455667788).readSgpr64 10 == 0x1122334455667788
#guard (s0.writeSgpr64 111 0x1122334455667788).readSgpr 111 == 0

-- VGPRs: requested lanes, narrowed by the write mask; AccVGPR n is VGPR 256 + n.
def v1 : RjArith.Vgpr 64 := Vector.ofFn fun i => BitVec.ofNat 32 (i.1 + 100)

#guard (s0.writeVgpr 3 0xF v1).readVgprLane 3 2 == 102
#guard (s0.writeVgpr 3 0xF v1).readVgprLane 3 4 == 0
#guard ((s0.setVgprWriteMask 0x1).writeVgpr 3 0xF v1).readVgprLane 3 0 == 100
#guard ((s0.setVgprWriteMask 0x1).writeVgpr 3 0xF v1).readVgprLane 3 1 == 0
#guard (s0.writeAgpr 1 (BitVec.allOnes 64) v1).readVgprLane 257 63 == 163
#guard (s0.writeVgpr 512 (BitVec.allOnes 64) v1).readVgprLane 512 0 == 0
#guard ((s0.setVgprWriteMask 0x2).writeVgprLane 7 0 9).readVgprLane 7 0 == 0
#guard ((s0.setVgprWriteMask 0x2).writeVgprLane 7 1 9).readVgprLane 7 1 == 9

-- EXEC and VCC in wave64; VCC and FLAT_SCRATCH are wave-owned on gfx950.
#guard (s0.setExec 0x5).execMask == 5
#guard (s0.writeExecHi 0xFFFF).execRaw == 0x0000FFFFFFFFFFFF
#guard (s0.setVcc 0xF0).vccRaw == 0xF0
#guard (s0.setVcc 0xF0).vcc == 0xF0
#guard (s0.setFlatScratch 0x123456789).scratch.flatScratch == 0x123456789

-- STATUS, SCC, MODE fields.
#guard (s0.writeScc true).readScc
#guard (s0.writeScc true).status == 1
#guard ((s0.writeScc true).writeScc false).status == 0
#guard (s0.setStatusHalt true).status == 0x2000
#guard (s0.setFpRoundMode 0x1B).mode == 0xB
#guard (s0.setFpDenormMode 0xF).mode == 0xF0
#guard (s0.setCondStackPtr 0xD).condStackPtr == 5
#guard (s0.setVgprMsbMode 0x41).mode == 0x5000
#guard (s0.setVgprMsbMode 0x41).vgprMsbMode == 0x41
#guard (s0.setModeRaw (1#32 <<< 27)).gprIdxEn
#guard (s0.setModeRaw (0x7F#32 <<< 12)).aluExceptionTrapEnables == 0x7F

-- GPR indexing: M0[7:0] offset, M0[15:12] role enables.
#guard ((s0.setModeRaw (1#32 <<< 27)).setM0 0x1005).applyGprIdx 10 .src0 == 15
#guard ((s0.setModeRaw (1#32 <<< 27)).setM0 0x1005).applyGprIdx 10 .src1 == 10
#guard (s0.setM0 0x1005).applyGprIdx 10 .src0 == 10

-- TTMPs, TRAPSTS and the trap handler.
#guard (s0.setTtmp 3 0xAB).readTtmp 3 == 0xAB
#guard (s0.setTtmp 16 0xAB).readTtmp 16 == 0
#guard !s0.shaderCanAccessTtmp
#guard (s0.setInTrapHandler true).shaderCanAccessTtmp
#guard (s0.setInTrapHandler true).status == 0x20
#guard (s0.setInTrapHandler true).returnFromTrap.status == 0
#guard s0.latchMemoryViolation.trapsts == 0x100

/-! ## HWREG on gfx950 -/

def cu : CuView :=
  { shaderEngineId := 2, shaderArrayCuId := 3, cusPerShaderArray := 8, shaderEngineCuCount := 8,
    xccId := some 1, tba := 0x123456789A00, tma := 0x00FF000000001200 }

/-- `hwreg(id, offset, size)` as `S_GETREG`/`S_SETREG` encode it. -/
def hw (id offset size : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (id ||| (offset <<< 6) ||| ((size - 1) <<< 11))

-- MODE: user writable, round trip.
#guard match Hwreg.setreg cu s0 (hw 1 0 4) 0xA with
  | some (.success, t) => t.mode == 0xA && Hwreg.getreg cu t (hw 1 0 4) == some (.success, 0xA)
  | _ => false
-- HW_ID: WAVE_ID 5/4 = 1, SIMD_ID 5%4 = 1, CU_ID 3, SE_ID 2; reads of unbacked bits refused.
#guard Hwreg.getreg cu s0 (hw 4 0 6) == some (.success, 0x11)
#guard Hwreg.getreg cu s0 (hw 4 8 8) == some (.success, 0x43)
#guard Hwreg.getreg cu s0 (hw 4 0 32) == some (.unsupported, 0)
#guard Hwreg.getreg { cu with shaderEngineCuCount := 16 } s0 (hw 4 8 4) == some (.unsupported, 0)
#guard match Hwreg.setreg cu s0 (hw 4 0 6) 1 with
  | some (.readOnly, t) => t.mode == s0.mode && t.status == s0.status
  | _ => false
-- GPR_ALLOC: VGPR_BASE 640 mod 64, VGPR_SIZE 127 mod 64, ACCV_OFF unbacked.
#guard Hwreg.getreg cu s0 (hw 5 0 12) == some (.success, 0xFC0)
#guard Hwreg.getreg cu s0 (hw 5 18 10) == some (.success, 0x186)
#guard Hwreg.getreg cu s0 (hw 5 12 6) == some (.unsupported, 0)
-- LDS_ALLOC, IB_STS.
#guard Hwreg.getreg cu { s0 with lds := { base := 0x2000, size := 0x10000 } } (hw 6 0 32) ==
  some (.success, 0x100020)
#guard Hwreg.getreg cu { s0 with wait := (s0.wait.increment .vmcnt).increment .lgkmcnt }
  (hw 7 0 32) == some (.success, 0x101)
-- TBA/TMA: gfx950 masks the address to 48 bits before the shift.
#guard Hwreg.getreg cu s0 (hw 16 0 32) == some (.success, 0x3456789A)
#guard Hwreg.getreg cu s0 (hw 17 0 32) == some (.success, 0x12)
#guard Hwreg.getreg cu s0 (hw 19 0 32) == some (.success, 0)
-- XCC_ID, unknown id.
#guard Hwreg.getreg cu s0 (hw 20 0 32) == some (.success, 1)
#guard Hwreg.getreg { cu with xccId := none } s0 (hw 20 0 32) == some (.unsupported, 0)
#guard Hwreg.getreg cu s0 (hw 30 0 32) == some (.unsupported, 0)
-- STATUS read computes TRAP_EN, VCCZ and VALID; writes need the trap handler.
#guard Hwreg.getreg cu s0 (hw 2 0 32) == some (.success, 0x10440)
#guard match Hwreg.setreg cu s0 (hw 2 0 1) 1 with
  | some (.privileged, t) => t.status == s0.status
  | _ => false
-- A STATUS write inside the handler stores the computed bits it read back.
#guard match Hwreg.setreg cu (s0.setInTrapHandler true) (hw 2 0 1) 1 with
  | some (.success, t) => t.status == 0x10461 && t.readScc
  | _ => false
#guard Hwreg.accessesScc s0 (hw 2 0 1) false == some true
#guard Hwreg.accessesScc s0 (hw 2 0 1) true == some false
#guard Hwreg.name .cdna4 (hw 7 0 32) == some "IB_STS"

/-! ## gfx942: VCC and FLAT_SCRATCH alias the SGPR block -/

def cfg942 : WaveConfig :=
  { arch := .gfx942, waveSize := .w64, numSgprs := 40, numVgprs := 512, accumOffset := 256,
    semantics := .compatibility, hostFlags := 0 }

#guard cfg942.Valid
#guard cfg942.sgprAliasEnd == 48

def s942 : WaveState cfg942 := WaveState.dispatchRaw cfg942 {} 0

#guard (s942.setVccRaw 0x0000000100000002).readSgpr 46 == 2
#guard (s942.setVccRaw 0x0000000100000002).readSgpr 47 == 1
#guard (s942.writeSgpr 43 9).flatScratch == 0x900000000
#guard (s942.setFlatScratch 0x500000006).readSgpr64 42 == 0x500000006
-- gfx942 TBA_HI is not masked to 48 bits.
#guard Hwreg.getreg cu s942 (hw 19 0 32) == some (.success, 0xFF00)

/-! ## gfx1250, wave32 -/

def cfg1250 : WaveConfig :=
  { arch := .gfx1250, waveSize := .w32, numSgprs := 106, numVgprs := 256, accumOffset := 0,
    semantics := .compatibility, hostFlags := 0 }

#guard cfg1250.Valid
#guard !({ WaveConfig.gfx950Full with waveSize := .w32 } : WaveConfig).Valid

def s1250 : WaveState cfg1250 := WaveState.dispatchRaw cfg1250 {} 0

#guard s1250.execRaw == 0xFFFFFFFF
#guard (s1250.writeExecHi 0xDEAD).execMask == 0xFFFFFFFF
#guard (s1250.writeExecHi 0xDEAD).execRaw == 0x0000DEADFFFFFFFF
#guard ((s1250.writeExecHi 0xDEAD).setExec 0x3).execRaw == 0x0000DEAD00000003
#guard ((s1250.setVccRaw 0x0000BEEF00000000).setVcc 0x1).vccRaw == 0x0000BEEF00000001
#guard (s1250.setVgprWriteMask (BitVec.allOnes 64)).vgprWriteMask == 0xFFFFFFFF

/-! ### gfx1250 HWREG -/

def cu1250 : CuView := { shaderArrayCuId := 3, cusPerShaderArray := 8, tba := 0x1000 }

#guard !s1250.ext.setregVgprMsbHazard
#guard Hwreg.getreg cu1250 s1250 (hw 1 0 32) == some (.success, 0)
-- Native gate (MSB fixup): S_SETREG_IMM32_B32 hwreg(MODE,0,4), 0x9003: the field takes 3 and
-- MODE[19:12] takes 0x09 from the unshifted source = S_SET_VGPR_MSB 0x42 (dst 1, src0 2).
#guard match Hwreg.setregKind cu1250 s1250 (hw 1 0 4) 0x9003 .setregImm32 with
  | some (.success, t) => t.mode == 0x9003 && t.vgprMsbMode == 0x42 &&
      t.vgprMsbForRole .dst == 1 && t.vgprMsbForRole .src0 == 2 && t.ext.setregVgprMsbHazard
  | _ => false
-- Native gate: hwreg(MODE,12,8) with source 0x9 leaves the MSB selectors 0.
#guard match Hwreg.setregKind cu1250 s1250 (hw 1 12 8) 0x9 .setregImm32 with
  | some (.success, t) => t.mode == 0 && t.vgprMsbMode == 0 && t.ext.setregVgprMsbHazard
  | _ => false
-- S_SETREG_B32 applies the fixup but never arms the latch.
#guard match Hwreg.setregKind cu1250 s1250 (hw 1 0 4) 0x9003 .setreg with
  | some (.success, t) => t.vgprMsbMode == 0x42 && !t.ext.setregVgprMsbHazard
  | _ => false
-- gfx1251 has no fixup: the ordinary field insertion, no latch.
#guard match Hwreg.setregKind cu1250 (WaveState.dispatchRaw { cfg1250 with arch := .gfx1251 } {} 0)
    (hw 1 12 8) 0x9 .setregImm32 with
  | some (.success, t) => t.vgprMsbMode == 0x42 && !t.ext.setregVgprMsbHazard
  | _ => false
-- STATUS is read-only on gfx1250; its read derives VCCZ (bit 10), TRAP_EN (6) and VALID (16).
#guard Hwreg.getreg cu1250 s1250 (hw 2 0 32) == some (.success, 0x10440)
#guard match Hwreg.setreg cu1250 s1250 (hw 2 0 1) 1 with
  | some (.readOnly, t) => t.status == s1250.status
  | _ => false
-- SCC is STATE_PRIV[9] on GFX12, not STATUS[0].
#guard Hwreg.accessesScc s1250 (hw 2 0 1) false == some false
#guard Hwreg.accessesScc s1250 (hw 4 9 1) false == some true
#guard Hwreg.getreg cu1250 (s1250.writeScc true) (hw 4 9 1) == some (.success, 1)
#guard match Hwreg.setreg cu1250 (s1250.setInTrapHandler true) (hw 4 9 1) 1 with
  | some (.success, t) => t.readScc
  | _ => false
-- TRAP_CTRL is privileged and holds the ALU exception enables.
#guard match Hwreg.setreg cu1250 s1250 (hw 19 0 7) 0x7F with
  | some (.privileged, t) => t.ext.gfx12TrapCtrl == 0
  | _ => false
#guard match Hwreg.setreg cu1250 (s1250.setInTrapHandler true) (hw 19 0 7) 0x7F with
  | some (.success, t) => t.aluExceptionTrapEnables == 0x7F &&
      Hwreg.getreg cu1250 t (hw 19 0 32) == some (.success, 0x7F)
  | _ => false
-- EXCP_FLAG_USER: TRAPSTS[6:0] plus the two texture flags kept apart.
#guard match Hwreg.setreg cu1250 s1250 (hw 18 0 32) 0xC0000005 with
  | some (.success, t) => t.trapsts == 5 &&
      Hwreg.getreg cu1250 t (hw 18 0 32) == some (.success, 0xC0000005)
  | _ => false
-- EXCP_FLAG_PRIV is a TRAPSTS view: bit 4 is TRAPSTS[8] (MEM_VIOL), bit 0 is TRAPSTS[7].
#guard Hwreg.getreg cu1250 s1250.latchMemoryViolation (hw 17 4 1) == some (.success, 1)
#guard Hwreg.getreg cu1250 (s1250.setTrapsts 0x80) (hw 17 0 1) == some (.success, 1)
#guard match Hwreg.setreg cu1250 (s1250.setInTrapHandler true) (hw 17 0 32) 0x10 with
  | some (.success, t) => t.trapsts == 0x100
  | _ => false
-- IB_STS2: in-cluster flag, cluster rank 2, the constant 3 in bits 29:28.
#guard Hwreg.getreg cu1250 { s1250 with ident := s1250.ident.setClusterInfo 2 4 } (hw 28 0 32) ==
  some (.success, 0x30400040)
-- HW_ID1: only WGP_ID[13:10] is backed.
#guard Hwreg.getreg cu1250 s1250 (hw 23 10 4) == some (.success, 3)
#guard Hwreg.getreg cu1250 s1250 (hw 23 0 32) == some (.unsupported, 0)
#guard Hwreg.getreg cu1250 s1250 (hw 5 0 32) == some (.unsupported, 0)
#guard Hwreg.getreg cu1250 s1250 (hw 3 0 32) == some (.unsupported, 0)

/-! ## Environment -/

#guard (Env.default.nextVm {}).1 == .complete
#guard (Env.default.nextShaderCycles { shaderCycles := 7 }).1 == 7
#guard ((Env.replay [5, 9] [] [.faulted] []).nextShaderCycles
  (Env.replay [5, 9] [] [.faulted] [] |>.nextShaderCycles {}).2).1 == 9
#guard ((Env.replay [] [] [.faulted] []).nextVm {}).1 == .faulted

end RjIsa.StateSmoke
