-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Guard

/-!
# Operand smoke tests

Executable checks of the operand layer on gfx950, evaluated when the module is built: every
scalar selector class, literal widening, inline floats in 16/32/64-bit reads, VGPR/AccVGPR
selectors, the out-of-allocation redirect, M0 GPR indexing on and off, destination write-back
and the instruction guards. Expected values are worked out by hand from the cited rocjitsu code.
-/

namespace RjIsa.Operand.Smoke

open WaveState

/-! ## Setup: gfx950, wave64, 102 SGPRs (rounded to 112), 512 VGPRs split at 256 -/

def cfg : ValidConfig := ⟨WaveConfig.gfx950Full, WaveConfig.gfx950Full_valid⟩

def ident : WaveIdent := { slot := 5, sgprBase := 112 * 5, vgprBase := 512 * 5 }

/-- VGPR `k` holds `k * 1000 + lane` in every lane. -/
def lanesV (k : Nat) : RjArith.Vgpr 64 := Vector.ofFn fun i => BitVec.ofNat 32 (k * 1000 + i.1)

/-- Seed a dispatched state: s[i] = 0x100 + i, s104/s105 marked, VGPRs from `lanesV`, VCC, M0,
FLAT_SCRATCH, TTMP2/3, apertures. -/
def seed {c : WaveConfig} (s : WaveState c) : WaveState c :=
  let s := (List.range 20).foldl (fun s i => s.writeSgpr i (BitVec.ofNat 32 (0x100 + i))) s
  let s := (s.writeSgpr 104 0xAAAA0104).writeSgpr 105 0xAAAA0105
  let regs := [0, 1, 2, 3, 4, 5, 8, 9, 10, 63, 64, 100, 255, 256, 259, 262, 319, 320, 511]
  let s := regs.foldl (fun s r =>
    s.writeVgpr r (BitVec.allOnes 64) (Vector.ofFn fun i => BitVec.ofNat 32 (r * 1000 + i.1))) s
  let s := ((s.setVccRaw 0x0000000180000000).setM0 0x1234).setFlatScratch 0x0000004200001000
  let s := (s.setTtmp 2 0xEE02).setTtmp 3 0xEE03
  { s with scratch := { s.scratch with
      sharedApertureBase := 0x0001000000000000, sharedApertureLimit := 0x0001FFFFFFFFFFFF,
      privateApertureBase := 0x0002000000000000, privateApertureLimit := 0x0002FFFFFFFFFFFF } }

def s1 : WaveState cfg.1 := seed (WaveState.dispatch cfg ident 0x1000)

/-- Privileged code (STATUS.PRIV) may access TTMPs. -/
def sPriv : WaveState cfg.1 := s1.setStatusRaw (s1.status ||| bitMask statusPrivBit)

def ssrc (ev : Nat) : Opnd := .reg .ssrc 32 ev
def ssrc64 (ev : Nat) : Opnd := .reg .ssrc 64 ev
def src (ev : Nat) (role : VgprMsbRole := .src0) : Opnd := .reg .src 32 ev role
def src64 (ev : Nat) (role : VgprMsbRole := .src0) : Opnd := .reg .src 64 ev role
def src16 (ev : Nat) (fmt : LaneFloatFormat) : Opnd := .reg .src 16 ev .src0 fmt
def sdst (ev : Nat) : Opnd := .reg .sdst 32 ev
def sdst64 (ev : Nat) : Opnd := .reg .sdst 64 ev
def vdst (r : Nat) (size : Nat := 32) : Opnd := .reg .vgpr size r .dst

def rs (s : WaveState cfg.1) (o : Opnd) : BitVec 32 := (readScalar32 s o).1
def rs64 (s : WaveState cfg.1) (o : Opnd) : BitVec 64 := (readScalar64 s o).1
def rl (s : WaveState cfg.1) (o : Opnd) (l : Nat) : BitVec 32 := (readLane32 s o l).1
def rl64 (s : WaveState cfg.1) (o : Opnd) (l : Nat) : BitVec 64 := (readLane64 s o l).1
def rsErr (s : WaveState cfg.1) (o : Opnd) : Option ExecError := (readScalar32 s o).2.execError
def rs64Err (s : WaveState cfg.1) (o : Opnd) : Option ExecError := (readScalar64 s o).2.execError

#guard s1.Valid

/-! ## 32-bit scalar selectors -/

-- SGPRs; 102/103 are FLAT_SCRATCH on gfx950; 104/105 are SGPR storage inside the 112 rounding.
#guard rs s1 (ssrc 0) == 0x100
#guard rs s1 (ssrc 19) == 0x113
#guard rs s1 (ssrc 101) == 0
#guard rs s1 (ssrc 102) == 0x00001000
#guard rs s1 (ssrc 103) == 0x42
#guard rs s1 (ssrc 104) == 0xAAAA0104
#guard rs s1 (ssrc 105) == 0xAAAA0105
-- VCC words.
#guard rs s1 (ssrc 106) == 0x80000000
#guard rs s1 (ssrc 107) == 1
-- TTMPs: 0 for an unprivileged shader on gfx950, the register when privileged.
#guard rs s1 (ssrc 110) == 0
#guard rs sPriv (ssrc 110) == 0xEE02
#guard rs { s1 with trap := { s1.trap with inTrapHandler := true } } (ssrc 111) == 0xEE03
-- M0 is 124; 125 is reserved on cdna4 and reports an encoding error.
#guard rs s1 (ssrc 124) == 0x1234
#guard rs s1 (ssrc 125) == 0
#guard rsErr s1 (ssrc 125) == some .invalidInstructionEncoding
#guard rsErr s1 (ssrc 124) == none
-- EXEC words.
#guard rs s1 (ssrc 126) == 0xFFFFFFFF
#guard rs (s1.writeExec 0x0000000300000005) (ssrc 127) == 3
-- Inline integers.
#guard rs s1 (ssrc 128) == 0
#guard rs s1 (ssrc 192) == 64
#guard rs s1 (ssrc 193) == 0xFFFFFFFF
#guard rs s1 (ssrc 208) == 0xFFFFFFF0
-- Reserved 209-229 and 232-234.
#guard rsErr s1 (ssrc 209) == some .invalidInstructionEncoding
#guard rsErr s1 (ssrc 229) == some .invalidInstructionEncoding
#guard rsErr s1 (ssrc 234) == some .invalidInstructionEncoding
-- 230/231 (gfx12 FLAT_SCRATCH_BASE) resolve unconditionally in the shared resolver.
#guard rs s1 (ssrc 230) == 0x00001000
#guard rs s1 (ssrc 231) == 0x42
-- Apertures: the high word on gfx950.
#guard rs s1 (ssrc 235) == 0x00010000
#guard rs s1 (ssrc 236) == 0x0001FFFF
#guard rs s1 (ssrc 237) == 0x00020000
#guard rs s1 (ssrc 238) == 0x0002FFFF
-- POPS_EXITING_WAVE_ID and 250 read 0.
#guard rs s1 (ssrc 239) == 0
#guard rs s1 (ssrc 250) == 0
#guard rsErr s1 (ssrc 250) == none
-- Inline floats (F32).
#guard rs s1 (ssrc 240) == 0x3F000000
#guard rs s1 (ssrc 243) == 0xBF800000
#guard rs s1 (ssrc 248) == 0x3E22F983
-- VCCZ, EXECZ, SCC.
#guard rs s1 (ssrc 251) == 0
#guard rs (s1.setVccRaw 0) (ssrc 251) == 1
#guard rs s1 (ssrc 252) == 0
#guard rs (s1.setExec 0) (ssrc 252) == 1
#guard rs s1 (ssrc 253) == 0
#guard rs (s1.writeScc true) (ssrc 253) == 1
-- 249 and 254 are reserved.
#guard rsErr s1 (ssrc 249) == some .invalidInstructionEncoding
#guard rsErr s1 (ssrc 254) == some .invalidInstructionEncoding
-- A read without an error leaves the state alone.
#guard (readScalar32 s1 (ssrc 5)).2.sgpr == s1.sgpr

/-! ## 64-bit scalar selectors -/

#guard rs64 s1 (ssrc64 4) == 0x0000010500000104
#guard rs64 s1 (ssrc64 102) == 0x0000004200001000
#guard rs64 s1 (ssrc64 104) == 0xAAAA0105AAAA0104
#guard rs64 s1 (ssrc64 106) == 0x0000000180000000
#guard rs64 sPriv (ssrc64 110) == 0x0000EE030000EE02
#guard rs64 s1 (ssrc64 110) == 0
#guard rs64 s1 (ssrc64 126) == 0xFFFFFFFFFFFFFFFF
-- Region-crossing pairs read 0 without an error.
#guard rs64 s1 (ssrc64 105) == 0
#guard rs64 s1 (ssrc64 101) == 0
#guard rs64 s1 (ssrc64 103) == 0
#guard rs64Err s1 (ssrc64 105) == none
-- M0 widens with zeros; inline integers sign-extend; F64 inline constants.
#guard rs64 s1 (ssrc64 124) == 0x1234
#guard rs64 s1 (ssrc64 130) == 2
#guard rs64 s1 (ssrc64 193) == 0xFFFFFFFFFFFFFFFF
#guard rs64 s1 (ssrc64 240) == 0x3FE0000000000000
#guard rs64 s1 (ssrc64 247) == 0xC010000000000000
#guard rs64 s1 (ssrc64 248) == 0x3FC45F306DC9C882
-- Full 64-bit apertures; 239 and 251-253 through the 32-bit path.
#guard rs64 s1 (ssrc64 235) == 0x0001000000000000
#guard rs64 s1 (ssrc64 238) == 0x0002FFFFFFFFFFFF
#guard rs64 (s1.setExec 0) (ssrc64 252) == 1
-- 250 is 0 in 32-bit reads but an encoding error in 64-bit reads.
#guard rs64Err s1 (ssrc64 250) == some .invalidInstructionEncoding
#guard rs64Err s1 (ssrc64 125) == some .invalidInstructionEncoding

/-! ## SGPR allocation: 16 SGPRs, rounded to 16 -/

def cfgS16 : ValidConfig := ⟨{ WaveConfig.gfx950Full with numSgprs := 16 }, by decide⟩
def sS16 : WaveState cfgS16.1 := seed (WaveState.dispatch cfgS16 ident 0x1000)

-- s16-s19 are outside the rounded allocation: sources read s0, destinations are dropped.
#guard (readScalar32 sS16 (ssrc 19)).1 == 0x100
#guard (readScalar32 sS16 (ssrc 15)).1 == 0x10F
#guard (readScalar64 sS16 (ssrc64 15)).1 == 0x0000010100000100
#guard (writeScalar32 sS16 (sdst 19) 7).readSgpr 19 == 0x113
#guard (writeScalar32 sS16 (sdst 15) 7).readSgpr 15 == 7
-- FLAT_SCRATCH (102) is exempt from the rounding check below cdna4 only; on cdna4 it is not an
-- SGPR at all.
#guard (readScalar32 sS16 (ssrc 102)).1 == 0x00001000

/-! ## Literals and widening -/

-- A 32-bit literal reads its payload; 64-bit reads apply the operand's widening policy.
#guard rs s1 (Opnd.literal32 32 "FMT_NUM_B32" 0xDEADBEEF) == 0xDEADBEEF
#guard rl s1 (Opnd.literal32 32 "FMT_NUM_F32" 0x40490FDB) 7 == 0x40490FDB
#guard rs64 s1 (Opnd.literal32 64 "FMT_NUM_F64" 0x40490FDB) == 0x40490FDB00000000
#guard rs64 s1 (Opnd.literal32 64 "FMT_NUM_I64" 0x80000000) == 0xFFFFFFFF80000000
#guard rs64 s1 (Opnd.literal32 64 "FMT_NUM_U64" 0x80000000) == 0x0000000080000000
#guard rs64 s1 (Opnd.literal32 64 "FMT_NUM_B64" 0x80000000) == 0x0000000080000000
#guard rs64 s1 (Opnd.literal32 64 "FMT_NUM_PK2_F32" 0x3F800000) == 0x3F8000003F800000
#guard rl64 s1 (Opnd.literal32 64 "FMT_NUM_F64" 0x3FF00000) 3 == 0x3FF0000000000000
#guard (Opnd.literal32 128 "FMT_NUM_PK2_F64" 1).widening == some .f64HighBits
-- An output literal or an unlisted format keeps the plain SIMM32 operand (zero-extended).
#guard (Opnd.literal32 64 "FMT_NUM_F64" 1 (isInput := false)).widening == none
#guard rs64 s1 (Opnd.literal32 64 "FMT_NUM_F64" 0x80000000 (isInput := false)) == 0x80000000
-- 16-bit operands keep the low half, except the high-half reader (S_CVT_HI_F32_F16).
#guard rl s1 (Opnd.literal32 16 "FMT_NUM_F16" 0x12345678) 0 == 0x5678
#guard rs s1 (Opnd.literal32 16 "FMT_NUM_F16" 0x12345678 (readsHighHalf := true)) == 0x12345678
-- Non-SIMM32 immediates sign-extend in 64-bit reads.
#guard rs64 s1 (Opnd.imm .simm16 16 0xFFFFFFFF) == 0xFFFFFFFFFFFFFFFF
#guard rs64 s1 (Opnd.imm .simm32 32 0xFFFFFFFF) == 0x00000000FFFFFFFF

/-! ## Inline floats in 16/32/64-bit lane reads -/

#guard rl s1 (src16 240 .f16) 0 == 0x3800
#guard rl s1 (src16 248 .f16) 0 == 0x3118
#guard rl s1 (src16 242 .bf16) 0 == 0x3F80
#guard rl s1 (src16 248 .bf16) 0 == 0x3E22
#guard rl s1 (src16 240 .f32) 0 == 0x3F000000
#guard rl s1 (src 240) 9 == 0x3F000000
#guard rl s1 (src 247) 9 == 0xC0800000
#guard rl64 s1 (src64 240) 9 == 0x3FE0000000000000
#guard rl64 s1 (src64 248) 9 == 0x3FC45F306DC9C882
-- Integer inlines and registers keep their raw carrier in 16-bit reads.
#guard rl s1 (src16 193 .f16) 0 == 0xFFFFFFFF
#guard rl s1 (src16 5 .bf16) 0 == 0x105

/-! ## VGPR and AccVGPR selectors -/

-- 9-bit source fields: 256 + n is v[n].
#guard rl s1 (src 261) 3 == 5003
#guard rl s1 (src 511) 63 == 255063
#guard rl s1 (.reg .vgpr 32 5 .src0) 3 == 5003
-- 64-bit VGPR pairs.
#guard rl64 s1 (src64 260) 1 == 0x0000138900000FA1
-- AccVGPRs: the acc bit adds 512; a[n] is unified 256 + n.
#guard rl s1 (.reg .vgprOrAccvgpr 32 (encVgprOrAcc 3 true) .src0) 7 == 259007
#guard rl s1 (.reg .accvgpr 32 (encAccvgpr 6) .src0) 1 == 262001
#guard rl s1 (.reg .srcAccvgpr 32 (encSrcAccvgpr 259) .src0) 2 == 259002
-- An `OPR_SRC_ACCVGPR` field below 256 is kept, and still names a[field].
#guard rl s1 (.reg .srcAccvgpr 32 (encSrcAccvgpr 3) .src0) 2 == 259002
#guard rl s1 (.reg .srcVgprOrAccvgpr 32 (encSrcVgprOrAcc 259 true) .src0) 2 == 259002
#guard rl s1 (.reg .srcVgprOrAccvgprOrConst 32 (encMfmaSrc2 259 true) .src2) 2 == 259002
#guard rl s1 (.reg .srcVgprOrAccvgprOrConst 32 (encMfmaSrc2 259 false) .src2) 2 == 3002
#guard rl s1 (.reg .srcVgprOrAccvgprOrConst 32 (encMfmaSrc2 240 true) .src2) 2 == 0x3F000000
-- `read_scalar` of a VGPR selector resolves it in scalar selector space: an error for 256+.
#guard rsErr s1 (src 261) == some .invalidInstructionEncoding
#guard rs s1 (.reg .vgpr 32 5 .src0) == 0x105

/-! ## Out-of-allocation VALU sources (cdna4 redirect to the bank base) -/

-- v255 as a 64-bit source: the high word leaves the ordinary bank and reads v0.
#guard rl64 s1 (src64 511) 2 == 0x000000020003E41A
-- Without a VALU role there is no redirect: the pair reads v255 and unified 256 (a0).
#guard rl64 s1 (src64 511 .none) 2 == 0x0003E8020003E41A

/-- 128 VGPRs split at 64: v0-v63 and a0-a63. -/
def cfgV : ValidConfig :=
  ⟨{ WaveConfig.gfx950Full with numVgprs := 128, accumOffset := 64 }, by decide⟩
def sV : WaveState cfgV.1 := seed (WaveState.dispatch cfgV ident 0x1000)

#guard (readLane32 sV (src 356) 4).1 == 4
#guard (readLane32 sV (src 356 .none) 4).1 == 100004
#guard (readLane32 sV (src 319) 4).1 == 63004
#guard (readLane32 sV (.reg .vgprOrAccvgpr 32 (encVgprOrAcc 64 true) .src0) 4).1 == 256004
#guard (readLane32 sV (.reg .vgprOrAccvgpr 32 (encVgprOrAcc 63 true) .src0) 4).1 == 319004

/-! ## M0 GPR indexing -/

/-- MODE.GPR_IDX_EN with M0 = offset 3, roles from `modes` (bit 0 src0 ... bit 3 dst). -/
def sIdx (modes : Nat) : WaveState cfg.1 :=
  (s1.setModeRaw (s1.mode ||| bitMask modeGprIdxEnBit)).setM0 (BitVec.ofNat 32 (modes * 4096 + 3))

#guard rl (sIdx 1) (src 261) 0 == 8000
#guard rl (sIdx 1) (src 261 .src1) 0 == 5000
#guard rl (sIdx 2) (src 261 .src1) 0 == 8000
-- Off: M0 alone does nothing.
#guard rl (s1.setM0 0x1003) (src 261) 0 == 5000
-- Inline constants and SGPRs are not indexed.
#guard rl (sIdx 1) (src 5) 0 == 0x105
-- gfx950 also offsets AccVGPR selectors.
#guard rl (sIdx 1) (.reg .vgprOrAccvgpr 32 (encVgprOrAcc 3 true) .src0) 0 == 262000
-- Destinations: role Dst (bit 3); a write with role None is indexed as Dst.
#guard (writeLane32 (sIdx 8) (vdst 5) 0 77).readVgprLane 8 0 == 77
#guard (writeLane32 (sIdx 8) (vdst 5) 0 77).readVgprLane 5 0 == 5000
#guard (writeLane32 (sIdx 8) (.reg .vgpr 32 5 .none) 0 77).readVgprLane 8 0 == 77
#guard (writeLane32 (sIdx 1) (vdst 5) 0 77).readVgprLane 5 0 == 77

/-! ## Scalar destinations -/

#guard (writeScalar32 s1 (sdst 7) 0xDEAD).readSgpr 7 == 0xDEAD
#guard (writeScalar32 s1 (sdst 102) 0xABCD).flatScratch == 0x000000420000ABCD
#guard (writeScalar32 s1 (sdst 103) 0xABCD).flatScratch == 0x0000ABCD00001000
#guard (writeScalar32 s1 (sdst 106) 7).vccRaw == 0x0000000100000007
#guard (writeScalar32 s1 (sdst 107) 7).vccRaw == 0x0000000780000000
#guard (writeScalar32 s1 (sdst 110) 7).readTtmp 2 == 0xEE02
#guard (writeScalar32 sPriv (sdst 110) 7).readTtmp 2 == 7
#guard (writeScalar32 s1 (sdst 124) 9).m0 == 9
#guard (writeScalar32 s1 (sdst 126) 0).exec == 0xFFFFFFFF00000000
#guard (writeScalar32 s1 (sdst 127) 0).exec == 0x00000000FFFFFFFF
#guard (writeScalar32 s1 (sdst 125) 0).execError == some .invalidInstructionEncoding
#guard (writeScalar64 s1 (sdst64 10) 0x1122334455667788).readSgpr64 10 == 0x1122334455667788
#guard (writeScalar64 s1 (sdst64 102) 0x1122334455667788).flatScratch == 0x1122334455667788
#guard (writeScalar64 s1 (sdst64 106) 0x1122334455667788).vccRaw == 0x1122334455667788
#guard (writeScalar64 s1 (sdst64 126) 0x5).exec == 5
#guard (writeScalar64 sPriv (sdst64 112) 0x1122334455667788).readTtmp 5 == 0x11223344
-- Crossing pairs are dropped; 124 has no 64-bit form.
#guard (writeScalar64 s1 (sdst64 105) 1).readSgpr 105 == 0xAAAA0105
#guard (writeScalar64 s1 (sdst64 124) 1).execError == some .invalidInstructionEncoding
#guard (writeScalar64 s1 (sdst64 124) 1).m0 == 0x1234
-- An inert (fieldless) operand writes nothing and reads 0.
#guard (writeScalar32 s1 (Opnd.inert .sdst 32 7) 1).readSgpr 7 == 0x107
#guard rs s1 (Opnd.inert .ssrc 32 7) == 0
-- Wave-mask destinations: wave64 writes the pair.
#guard (exec (writeWaveMaskScalarP cfg.1 (sdst64 20) 0x500000003) s1).readSgpr64 20 == 0x500000003

/-! ## Lane destinations -/

def vals (l : Nat) : BitVec 32 := BitVec.ofNat 32 (900 + l)

-- EXEC-style lane mask 0b1011: lanes 0, 1, 3 written, lane 2 unchanged.
#guard (writeLanes32 s1 (vdst 9) 0xB vals).readVgprLane 9 0 == 900
#guard (writeLanes32 s1 (vdst 9) 0xB vals).readVgprLane 9 2 == 9002
#guard (writeLanes32 s1 (vdst 9) 0xB vals).readVgprLane 9 3 == 903
-- The VGPR write mask narrows further.
#guard (writeLanes32 (s1.setVgprWriteMask 1) (vdst 9) 0xB vals).readVgprLane 9 1 == 9001
#guard (writeLanes32 (s1.setVgprWriteMask 1) (vdst 9) 0xB vals).readVgprLane 9 0 == 900
-- A non-VGPR destination reports UnsupportedOperandValue.
#guard (writeLane32 s1 (sdst 7) 0 1).execError == some .unsupportedOperandValue
-- A byte-window destination (as for an op_sel VOP3 destination) writing bytes 2-3 and keeping
-- bytes 0-1 (9001 = 0x2329).
#guard (writeLane32 s1 { vdst 9 with preserveBytes := true, byteMask := 0xC } 1 0x12345678
  ).readVgprLane 9 1 == 0x12342329
-- 64-bit lane writes; a pair leaving the block is dropped.
#guard (writeLane64 s1 (vdst 20 64) 5 0x1122334455667788).readVgprLane 21 5 == 0x11223344
#guard (writeLane64 s1 (vdst 511 64) 5 0x1122334455667788).readVgprLane 511 5 == 511005
-- AccVGPR destination.
#guard (writeLane32 s1 (.reg .accvgpr 32 (encAccvgpr 3) .dst) 0 5).readAgprLane 3 0 == 5

/-! ## Guards -/

/-- A VALU body writing v100 lane 0 and VCC. -/
def body100 (c : WaveConfig) : Eff := do
  let w ← writeLane32P c (vdst 100) 0 1
  pure (w ++ setVccW c 0)

-- 128 VGPRs split at 64: v100 is not allocated, the result is discarded (nothing written).
#guard (exec (lockedP cfgV.1 true false [vdst 100] (body100 cfgV.1)) sV).vccRaw == sV.vccRaw
#guard (exec (lockedP cfgV.1 true false [vdst 100] (body100 cfgV.1)) sV).readVgprLane 100 0 ==
  100000
-- Allocated in the full configuration.
#guard (exec (lockedP cfg.1 true false [vdst 100] (body100 cfg.1)) s1).readVgprLane 100 0 == 1
-- GPR indexing moves the destination out of the bank.
#guard (exec (lockedP cfgV.1 true false [vdst 62] (body100 cfgV.1))
  ((sV.setModeRaw (sV.mode ||| bitMask modeGprIdxEnBit)).setM0 0x8003)).vccRaw == sV.vccRaw

/-- A SALU body writing TTMP2 and setting SCC. -/
def bodyTtmp (c : WaveConfig) : Eff := do
  let w ← writeScalar32P c (sdst 110) 7
  pure (w ++ writeSccW true)

-- Unprivileged: TTMP2 unchanged and SCC preserved; privileged: both written.
#guard !(exec (lockedP cfg.1 false true [sdst 110] (bodyTtmp cfg.1)) s1).readScc
#guard (exec (lockedP cfg.1 false true [sdst 110] (bodyTtmp cfg.1)) s1).readTtmp 2 == 0xEE02
#guard (exec (lockedP cfg.1 false true [sdst 110] (bodyTtmp cfg.1)) sPriv).readScc
#guard (exec (lockedP cfg.1 false true [sdst 110] (bodyTtmp cfg.1)) sPriv).readTtmp 2 == 7
-- An SGPR destination does not preserve SCC.
#guard (exec (lockedP cfg.1 false true [sdst 5]
  (do let w ← writeScalar32P cfg.1 (sdst 5) 7; pure (w ++ writeSccW true))) s1).readScc
-- The instruction starts by clearing the error.
#guard (exec (lockedP cfg.1 false true [sdst 5] (pure [])) (s1.reportExecError .decodeFailure)
  ).execError == none

/-! ## Slices -/

-- The slice of a read holds the locations it reads (MODE and M0 for GPR indexing, once for the
-- base check and once in the backend), and running on it agrees.
#guard (project s1 (readLane32P cfg.1 (src 261) 3)).map Prod.fst ==
  [.cell .mode, .cell .m0, .cell .mode, .cell .m0, .cell (.vgpr 5 3)]
#guard ((readLane32P cfg.1 (src 261) 3).run (project s1 (readLane32P cfg.1 (src 261) 3)).get).1 ==
  5003
#guard (project s1 (readScalar32P cfg.1 (ssrc 192))).isEmpty

end RjIsa.Operand.Smoke
