-- SPDX-License-Identifier: MIT
import RjIsa.State.Wave

/-!
# Register and special-register accessors

The accessors of `amdgpu::Wavefront` and the wave-bound register paths of `ComputeUnitCore`,
with the same masking and the same out-of-range behaviour. Register indices are wave-relative
physical indices (SGPR `i` is word `i` of the wave's block, VGPR `r` is unified register `r`);
operand-level checks against the logical allocation (`WaveConfig.sgprRangeAddressable`,
`WaveConfig.unifiedVgprRangeIsAllocated`) belong to operand resolution, not to storage.

Wave32: EXEC_HI and VCC_HI are scalar scratch. `setExec`/`setVcc` (vector-result writes) keep the
non-lane bits, `writeExec`/`setVccRaw` (scalar-result writes) replace both words, and the
lane-masked views `execMask`/`vccMask` drop the upper word.

Diagnostic side channels of the upstream accessors are not state here: `exec_written_words_`
(the per-instruction EXEC write log), activity counters updated by `set_status_raw`, and plugin
observation callbacks.
-/

namespace RjIsa

namespace WaveState

variable {c : WaveConfig} (s : WaveState c)

/-! ## SGPRs -/

/-- Wave-bound `read_sgpr`: word `i` of the wave's SGPR block, 0 outside it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1330-1337 @ e74d2436 -/
def readSgpr (i : Nat) : BitVec 32 := s.readCell (.sgpr i)

/-- Wave-bound `write_sgpr`: a no-op outside the wave's block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1339-1346 @ e74d2436 -/
def writeSgpr (i : Nat) (v : BitVec 32) : WaveState c := s.writeCell (.sgpr i) v

/-- An aligned or unaligned SGPR pair `{s[i+1], s[i]}`, each word read as by `readSgpr`. -/
def readSgpr64 (i : Nat) : BitVec 64 := pack (s.readSgpr (i + 1)) (s.readSgpr i)

/-- Wave-bound `write_sgpr64`: both words, or nothing when the pair leaves the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1348-1356 @ e74d2436 -/
def writeSgpr64 (i : Nat) (v : BitVec 64) : WaveState c :=
  if i + 2 ≤ c.sgprBlock then (s.writeSgpr i (lo32 v)).writeSgpr (i + 1) (hi32 v) else s

/-! ## VGPRs and AccVGPRs -/

/-- Lane `l` of unified VGPR `r` (`read_vgpr_storage_bounded`): 0 outside the block or past the
stored lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2568-2573 @ e74d2436 -/
def readVgprLane (r l : Nat) : BitVec 32 := s.readCell (.vgpr r l)

/-- All stored lanes of unified VGPR `r`, zero outside the block. -/
def readVgpr (r : Nat) : RjArith.Vgpr c.vgprLanes := vget s.vgpr r (zeroVgpr _)

/-- Lanes an instruction's VGPR write actually commits: the requested lanes, narrowed by the
execution-local write mask, inside the wave (`lane_mask &= vgpr_write_mask()`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2022-2024 @ e74d2436 -/
def vgprCommitMask (lanes : BitVec 64) : BitVec 64 := lanes &&& s.vgprWriteMask &&& c.laneMask

/-- An instruction's write of VGPR `r` (`RegisterAccess::write_vgpr_region` for one register):
lanes in `vgprCommitMask lanes` take `v`, the others keep their value; outside the block nothing
changes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2011-2033 @ e74d2436 -/
def writeVgpr (r : Nat) (lanes : BitVec 64) (v : RjArith.Vgpr c.vgprLanes) : WaveState c :=
  let m := s.vgprCommitMask lanes
  let old := s.readVgpr r
  let new : RjArith.Vgpr c.vgprLanes :=
    Vector.ofFn fun l : Fin c.vgprLanes => if m.getLsbD l.1 then v[l] else old[l]
  { s with vgpr := s.vgpr.setIfInBounds r new }

/-- An instruction's single-lane VGPR write: skipped when the lane is outside the write mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1419-1420 @ e74d2436 -/
def writeVgprLane (r l : Nat) (v : BitVec 32) : WaveState c :=
  if (s.vgprWriteMask &&& c.laneMask).getLsbD l then s.writeCell (.vgpr r l) v else s

/-- VM-level storage write of one lane (dispatch setup, memory completion): no write mask. -/
def setVgprLaneRaw (r l : Nat) (v : BitVec 32) : WaveState c := s.writeCell (.vgpr r l) v

/-- AccVGPR `n` is unified VGPR `256 + n` (`ACC_VGPR_OFFSET`) on CDNA1-4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/accvgpr_layout.h:14 @ e74d2436 -/
def accVgprIndex (n : Nat) : Nat := IsaFamily.accVgprOffset + n

def readAgprLane (n l : Nat) : BitVec 32 := s.readVgprLane (accVgprIndex n) l
def readAgpr (n : Nat) : RjArith.Vgpr c.vgprLanes := s.readVgpr (accVgprIndex n)
def writeAgpr (n : Nat) (lanes : BitVec 64) (v : RjArith.Vgpr c.vgprLanes) : WaveState c :=
  s.writeVgpr (accVgprIndex n) lanes v
def writeAgprLane (n l : Nat) (v : BitVec 32) : WaveState c := s.writeVgprLane (accVgprIndex n) l v

/-! ## EXEC -/

/-- `exec_raw()`: both words, including wave32 scalar scratch in EXEC_HI.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:579 @ e74d2436 -/
def execRaw : BitVec 64 := s.exec

/-- `exec()`: the active lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:572 @ e74d2436 -/
def execMask : BitVec 64 := s.exec &&& c.laneMask

/-- `set_exec`: replace the lane bits, keep the non-lane bits (wave32 EXEC_HI).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:586-589 @ e74d2436 -/
def setExec (v : BitVec 64) : WaveState c := { s with exec := maskedUpdate s.exec v c.laneMask }

/-- `write_exec`: a scalar result replacing both words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:592-595 @ e74d2436 -/
def writeExec (v : BitVec 64) : WaveState c := { s with exec := v }

/-- `write_exec_lo`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:598-601 @ e74d2436 -/
def writeExecLo (v : BitVec 32) : WaveState c := s.writeCell .execLo v

/-- `write_exec_hi` (scalar scratch in wave32).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:604-607 @ e74d2436 -/
def writeExecHi (v : BitVec 32) : WaveState c := s.writeCell .execHi v

/-- `set_exec_raw`: restore both words (no instruction write is recorded upstream; the write log
is not modelled, so this equals `writeExec`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:610 @ e74d2436 -/
def setExecRaw (v : BitVec 64) : WaveState c := s.writeExec v

/-! ## VCC and FLAT_SCRATCH -/

/-- `vcc()`: the raw pair, read from the SGPR alias on gfx942.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:624 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1553-1555 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:225-230 @ e74d2436 -/
def vccRaw : BitVec 64 := pack (s.readCell (c.vccCell true)) (s.readCell (c.vccCell false))

/-- `vcc_mask()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:628 @ e74d2436 -/
def vccMask : BitVec 64 := s.vccRaw &&& c.laneMask

/-- `set_vcc_raw`: both words, through the SGPR alias on gfx942.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:640 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1556-1562 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:232-239 @ e74d2436 -/
def setVccRaw (v : BitVec 64) : WaveState c :=
  (s.writeCell (c.vccCell false) (lo32 v)).writeCell (c.vccCell true) (hi32 v)

/-- `set_vcc` (and `set_vcc_mask`): wave64 replaces the pair, wave32 keeps VCC_HI.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:635-637 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:648 @ e74d2436 -/
def setVcc (v : BitVec 64) : WaveState c :=
  s.setVccRaw (match c.waveSize with
    | .w64 => v
    | .w32 => maskedUpdate s.vccRaw v c.laneMask)

/-- `scratch_base()`: FLAT_SCRATCH, read from the SGPR alias on gfx942.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:720 @ e74d2436 -/
def flatScratch : BitVec 64 :=
  pack (s.readCell (c.flatScratchCell true)) (s.readCell (c.flatScratchCell false))

/-- `set_scratch_base`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:724 @ e74d2436 -/
def setFlatScratch (v : BitVec 64) : WaveState c :=
  (s.writeCell (c.flatScratchCell false) (lo32 v)).writeCell (c.flatScratchCell true) (hi32 v)

/-! ## M0, PC, STATUS, SCC -/

def readM0 : BitVec 32 := s.readCell .m0

/-- `set_m0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:656 @ e74d2436 -/
def setM0 (v : BitVec 32) : WaveState c := s.writeCell .m0 v

def setPc (v : BitVec 64) : WaveState c := { s with pc := v }

/-- STATUS bits used by the accessors (`kStatus*Mask`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:674-681 @ e74d2436 -/
def statusExportReadyBit : Nat := 8
def statusParamReadyBit : Nat := 25
def statusInTgBit : Nat := 11
def statusPrivBit : Nat := 5
def statusPerfEnBit : Nat := 19
def statusTraceEnBit : Nat := 7
def statusFatalHaltBit : Nat := 23
def statusHaltBit : Nat := 13

/-- One-bit mask of a 32-bit register (`1u << i`). -/
def bitMask (i : Nat) : BitVec 32 := fieldMask32 i 1

def statusRaw : BitVec 32 := s.readCell .status

/-- `set_status_raw` (the activity-count bookkeeping it does on HALT/FATAL_HALT/PRIV changes is
not state).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:199-211 @ e74d2436 -/
def setStatusRaw (v : BitVec 32) : WaveState c := s.writeCell .status v

/-- `read_scc`: STATUS bit 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:822 @ e74d2436 -/
def readScc : Bool := s.status.getLsbD 0

/-- `write_scc`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:826-829 @ e74d2436 -/
def writeScc (b : Bool) : WaveState c :=
  s.setStatusRaw (if b then s.status ||| bitMask 0 else s.status &&& ~~~bitMask 0)

/-- `status_halt`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:837 @ e74d2436 -/
def statusHalt : Bool := s.status.getLsbD statusHaltBit

/-- `set_status_halt`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:841-844 @ e74d2436 -/
def setStatusHalt (b : Bool) : WaveState c :=
  s.setStatusRaw
    (if b then s.status ||| bitMask statusHaltBit else s.status &&& ~~~bitMask statusHaltBit)

/-! ## MODE -/

/-- MODE fields (`DX10_CLAMP_BIT` ... `FP_DENORM_MASK`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:658-670 @ e74d2436 -/
def modeDx10ClampBit : Nat := 8
def modeIeeeBit : Nat := 9
def modeGprIdxEnBit : Nat := 27
def modeVskipBit : Nat := 28
def modeFp16OvflBit : Nat := 23
def modeCspShift : Nat := 29
def modeCspMask : BitVec 32 := fieldMask32 29 3
def modeFpRoundMask : BitVec 32 := 0xF#32
def modeFpDenormMask : BitVec 32 := 0xF#32 <<< 4

/-- `VGPR_MSB_MODE_SHIFT`, `VGPR_MSB_MODE_MASK`: MODE[19:12] holds the gfx1250 VGPR high-bank
selectors (the ALU exception enables on earlier targets).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h:28-29 @ e74d2436 -/
def vgprMsbModeShift : Nat := 12
def vgprMsbModeMask : BitVec 32 := fieldMask32 12 8

def modeRaw : BitVec 32 := s.readCell .mode

/-- `set_mode_raw` (the cached `vgpr_msb_mode_` is derived from MODE here, see `vgprMsbMode`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:223-227 @ e74d2436 -/
def setModeRaw (v : BitVec 32) : WaveState c := s.writeCell .mode v

/-- `set_vgpr_msb_to_mode_layout`: rotate left by two within the byte.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h:174-176 @ e74d2436 -/
def setVgprMsbToModeLayout (v : BitVec 8) : BitVec 8 := (v <<< 2) ||| (v >>> 6)

/-- `mode_layout_to_set_vgpr_msb`: rotate right by two within the byte.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h:179-181 @ e74d2436 -/
def modeLayoutToSetVgprMsb (v : BitVec 8) : BitVec 8 := (v >>> 2) ||| (v <<< 6)

/-- `vgpr_msb_mode()`: the `S_SET_VGPR_MSB`-format selectors. Upstream caches this in
`vgpr_msb_mode_` and keeps it equal to this function of MODE in both setters.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:223-230 @ e74d2436 -/
def vgprMsbMode : BitVec 8 := modeLayoutToSetVgprMsb ((s.mode >>> vgprMsbModeShift).setWidth 8)

/-- `set_vgpr_msb_mode`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:233-238 @ e74d2436 -/
def setVgprMsbMode (v : BitVec 8) : WaveState c :=
  s.writeCell .mode
    ((s.mode &&& ~~~vgprMsbModeMask) ||| ((setVgprMsbToModeLayout v).setWidth 32 <<< vgprMsbModeShift))

/-- MODE flag accessors.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:683-686 @ e74d2436 -/
def dx10Clamp : Bool := s.mode.getLsbD modeDx10ClampBit
def ieeeMode : Bool := s.mode.getLsbD modeIeeeBit
def gprIdxEn : Bool := c.family.modeHasGprIdxEn && s.mode.getLsbD modeGprIdxEnBit
def fp16Ovfl : Bool := s.mode.getLsbD modeFp16OvflBit
def vskip : Bool := s.mode.getLsbD modeVskipBit

/-- `cond_stack_ptr`: MODE.CSP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:689 @ e74d2436 -/
def condStackPtr : BitVec 32 := (s.mode &&& modeCspMask) >>> modeCspShift

/-- `set_cond_stack_ptr`: the shift drops all but the low three bits of `csp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:693-695 @ e74d2436 -/
def setCondStackPtr (csp : BitVec 32) : WaveState c :=
  s.setModeRaw ((s.mode &&& ~~~modeCspMask) ||| (csp <<< modeCspShift))

/-- `set_fp_round_mode`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:700-702 @ e74d2436 -/
def setFpRoundMode (v : BitVec 32) : WaveState c :=
  s.setModeRaw ((s.mode &&& ~~~modeFpRoundMask) ||| (v &&& modeFpRoundMask))

/-- `set_fp_denorm_mode`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:707-709 @ e74d2436 -/
def setFpDenormMode (v : BitVec 32) : WaveState c :=
  s.setModeRaw ((s.mode &&& ~~~modeFpDenormMask) ||| ((v <<< 4) &&& modeFpDenormMask))

/-- Rounding and denormal mode fields.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:711-714 @ e74d2436 -/
def fpRoundModeF32 : BitVec 32 := s.mode &&& 3#32
def fpRoundModeF16F64 : BitVec 32 := (s.mode >>> 2) &&& 3#32
def fpDenormModeF32 : BitVec 32 := (s.mode >>> 4) &&& 3#32
def fpDenormModeF16F64 : BitVec 32 := (s.mode >>> 6) &&& 3#32

/-- `alu_exception_trap_enables`: MODE[18:12] on legacy layouts, TRAP_CTRL[6:0] on gfx12+.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/alu_exceptions.h:13-27 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:193-195 @ e74d2436 -/
def aluExceptionTrapEnables : BitVec 32 :=
  match c.family.waveStateLayout with
  | .legacy => (s.mode &&& (0x7F#32 <<< 12)) >>> 12
  | _ => s.ext.gfx12TrapCtrl &&& 0x7F#32

/-! ## GPR indexing -/

/-- `gpr_idx_offset`, `gpr_idx_mode`: M0[7:0] and M0[15:12].

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:715-716 @ e74d2436 -/
def gprIdxOffset : BitVec 32 := s.m0 &&& 0xFF#32
def gprIdxMode : BitVec 32 := (s.m0 >>> 12) &&& 0xF#32

/-- Operand roles of the VGPR high-bank and GPR-index selectors (`VgprMsbRole`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h:20-26 @ e74d2436 -/
inductive _root_.RjIsa.VgprMsbRole where
  | none | src0 | src1 | src2 | dst
  deriving DecidableEq, Repr

/-- `vgpr_msb_role_index`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h:41-55 @ e74d2436 -/
def _root_.RjIsa.VgprMsbRole.index : VgprMsbRole → Option Nat
  | .src0 => some 0 | .src1 => some 1 | .src2 => some 2 | .dst => some 3 | .none => Option.none

/-- `gpr_idx_role_enabled`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1731-1734 @ e74d2436 -/
def gprIdxRoleEnabled (mode : BitVec 32) (role : VgprMsbRole) : Bool :=
  match role.index with
  | some i => mode.getLsbD i
  | Option.none => false

/-- `apply_gpr_idx`: the unified VGPR an operand role names under S_SET_GPR_IDX. On CDNA2
AccVGPR selectors are not indexed and an indexed source outside the allocation reads v0. Indices
are naturals: upstream's `uint32_t` sum cannot wrap for an operand below 1024 and an offset below
256.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1737-1753 @ e74d2436 -/
def applyGprIdx (vgprOff : Nat) (role : VgprMsbRole) : Nat :=
  let cdna2 := c.family == .cdna2
  if cdna2 && decide (IsaFamily.accVgprOffset ≤ vgprOff) then vgprOff
  else
    let offset := if s.gprIdxEn && gprIdxRoleEnabled s.gprIdxMode role
      then vgprOff + s.gprIdxOffset.toNat else vgprOff
    if cdna2 && role != .dst && role != .none &&
        (decide (IsaFamily.accVgprOffset ≤ offset) || !c.unifiedVgprRangeIsAllocated offset 1)
    then 0 else offset

/-! ## TRAPSTS, TTMPs and the trap handler -/

/-- `trapsts`, `set_trapsts`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1093 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1109 @ e74d2436 -/
def trapstsRaw : BitVec 32 := s.readCell .trapsts
def setTrapsts (v : BitVec 32) : WaveState c := s.writeCell .trapsts v

/-- `latch_memory_violation`: TRAPSTS.MEM_VIOL.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1096 @ e74d2436 -/
def latchMemoryViolation : WaveState c := s.setTrapsts (s.trapsts ||| bitMask 8)

/-- `ttmp`: 0 past TTMP15.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:952 @ e74d2436 -/
def readTtmp (i : Nat) : BitVec 32 := s.readCell (.ttmp i)

/-- `set_ttmp`: ignored past TTMP15.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:955-959 @ e74d2436 -/
def setTtmp (i : Nat) (v : BitVec 32) : WaveState c := s.writeCell (.ttmp i) v

/-- `shader_can_write_ttmp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1008-1010 @ e74d2436 -/
def shaderCanWriteTtmp : Bool := s.trap.inTrapHandler || s.status.getLsbD statusPrivBit

/-- `shader_can_access_ttmp`: gfx942, gfx950 and GFX11 restrict TTMP access to the handler or
privileged code.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1041-1046 @ e74d2436 -/
def shaderCanAccessTtmp : Bool :=
  !c.family.restrictsTtmpAccess || s.trap.inTrapHandler || s.status.getLsbD statusPrivBit

/-- `set_in_trap_handler`: entering sets STATUS.PRIV; leaving restores PRIV from the saved
STATUS and applies a debugger-edited EXEC through `set_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:171-186 @ e74d2436 -/
def setInTrapHandler (v : Bool) : WaveState c :=
  if s.trap.inTrapHandler == v then s
  else
    let s1 := if !v && s.trap.resumeExecEdited then s.setExec s.trap.savedExec else s
    let priv := bitMask statusPrivBit
    { s1 with
      trap := { s1.trap with resumeExecEdited := false, inTrapHandler := v }
      status := if v then s1.status ||| priv
        else (s1.status &&& ~~~priv) ||| (s1.trap.savedStatus &&& priv) }

/-- `return_from_trap`: leave the handler, then clear PRIV.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:188-191 @ e74d2436 -/
def returnFromTrap : WaveState c :=
  let s1 := s.setInTrapHandler false
  s1.setStatusRaw (s1.status &&& ~~~bitMask statusPrivBit)

/-! ## Run state, errors, write mask -/

/-- `set_state` (state-count bookkeeping is not state).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:867-871 @ e74d2436 -/
def setRunState (r : RunState) : WaveState c := { s with run := r }

/-- `is_halted`: the slot is free.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:876 @ e74d2436 -/
def isHalted : Bool := s.run == .halted

/-- `debug_stopped`, `debug_paused`: whether a debugger, runtime or STATUS halt keeps the wave from
issuing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1181-1193 @ e74d2436 -/
def debugStopped : Bool := s.trap.debugHalted || s.trap.debugSuspended
def debugPaused : Bool :=
  if s.debugStopped || s.trap.runtimeSuspended then true
  else if !(s.status.getLsbD statusHaltBit || s.status.getLsbD statusFatalHaltBit) then false
  else s.status.getLsbD statusFatalHaltBit ||
    (!s.trap.inTrapHandler && !s.status.getLsbD statusPrivBit)

/-- `report_instruction_execution_error` (the detail text is diagnostic and dropped).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:885-889 @ e74d2436 -/
def reportExecError (e : ExecError) : WaveState c := { s with execError := some e }

/-- `clear_instruction_execution_error`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:912-916 @ e74d2436 -/
def clearExecError : WaveState c := { s with execError := none }

/-- `vgpr_write_mask()`: the stored mask restricted to the wave's lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:617 @ e74d2436 -/
def vgprWriteMaskView : BitVec 64 := s.vgprWriteMask &&& c.laneMask

/-- `set_vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:620 @ e74d2436 -/
def setVgprWriteMask (v : BitVec 64) : WaveState c := { s with vgprWriteMask := v &&& c.laneMask }

end WaveState

/-- Smart constructor: dispatch a wave of a valid configuration (`dispatchRaw`). For a valid
slot identity the result satisfies `WaveState.Valid` (`WaveState.dispatch_valid`). -/
def WaveState.dispatch (c : ValidConfig) (ident : WaveIdent) (pc : BitVec 64)
    (scratch : ScratchState := {}) : WaveState c.1 :=
  WaveState.dispatchRaw c.1 ident pc scratch

end RjIsa
