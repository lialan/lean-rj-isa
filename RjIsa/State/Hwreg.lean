-- SPDX-License-Identifier: MIT
import RjIsa.State.Cdna5

/-!
# Hardware registers (`S_GETREG_B32`, `S_SETREG_B32`, `S_SETREG_IMM32_B32`)

A port of rocjitsu's HWREG layer for the CDNA1-4 and gfx1250 (`cdna5`) register tables: the
descriptor tables, operand decoding, the computed registers (HW_ID, GPR_ALLOC, LDS_ALLOC, IB_STS,
TBA/TMA, XCC_ID, the live STATUS bits; on gfx1250 the GFX12 views STATE_PRIV, EXCP_FLAG_PRIV/USER,
TRAP_CTRL, the XNACK words, WAVE_SCHED_MODE, IB_STS/IB_STS2 and HW_ID1.WGP_ID), the field read and
the read-modify-write field write with its policy checks and the gfx1250 MODE VGPR-MSB fixup.

Outcomes follow upstream exactly: a read that fails yields `(result, 0)` and `S_GETREG_B32`
still writes that 0 to its destination; a write that fails leaves the wave unchanged and
`S_SETREG*` only logs a warning. The RDNA1-4 tables are not ported; for those families every
entry point returns `none`, meaning "not modelled", never a guessed outcome.

GFX12 keeps rocjitsu's legacy internal representation: STATE_PRIV is a view of STATUS (SCC,
priority, HALT) plus the sleep wake-up and workgroup-barrier flags, EXCP_FLAG_PRIV/USER are views
of TRAPSTS (the two EXCP_FLAG_USER texture flags without a TRAPSTS slot live in `ArchExtState`),
and TRAP_CTRL, WAVE_SCHED_MODE and the XNACK words are wave-owned words of `ArchExtState`.

CU-supplied inputs (topology, trap handler addresses, multiwave workgroup) come from `CuView`.
-/

namespace RjIsa

/-- Result of a HWREG access (`HwregAccessResult`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.h:43-48 @ e74d2436 -/
inductive HwregResult where
  | success | unsupported | readOnly | privileged
  deriving DecidableEq, Repr, Inhabited

/-- Which instruction writes the register (`HwregWriteKind`). Only the gfx1250 MODE fixup looks
at it, so on CDNA1-4 it does not affect the outcome.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.h:51-55 @ e74d2436 -/
inductive HwregWriteKind where
  | generic | setreg | setregImm32
  deriving DecidableEq, Repr

/-- Backing of a HWREG id: the subset of `HwregState` the CDNA1-4 and gfx1250 tables use.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:22-76 @ e74d2436 -/
inductive HwregState where
  | unsupported | mode | status | trapsts
  | simdIdCdna2 | locationCdna3_4 | xccIdCdna3_4
  | gprAllocGfx9_10 | gprAllocCdna3_4 | ldsAllocCdna | ibStsCdna
  | tbaLo | tbaHi | tmaLo | tmaHi
  | statePrivGfx12 | excpFlagPrivGfx12 | excpFlagUserGfx12 | trapCtrlGfx12
  | xnackStatePrivGfx1250 | xnackMaskGfx1250 | waveSchedMode
  | ibStsGfx1250 | ibSts2Gfx1250 | wgpIdGfx1250
  deriving DecidableEq, Repr

/-- Who may write a HWREG through `S_SETREG*` (`HwregWritePolicy`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:78-85 @ e74d2436 -/
inductive HwregWritePolicy where
  | readOnly | userWritable | privileged
  deriving DecidableEq, Repr

/-- One table row (`HwregDescriptor`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:87-92 @ e74d2436 -/
structure HwregDescriptor where
  id : Nat
  name : String
  state : HwregState
  writePolicy : HwregWritePolicy
  deriving DecidableEq, Repr

namespace Hwreg

open HwregState HwregWritePolicy

/-- `CDNA1_2_HWREGS<Cdna2>`: HW_ID is backed (SIMD_ID only) on CDNA2 alone.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:219-244 @ e74d2436 -/
def cdna12Table (cdna2 : Bool) : List HwregDescriptor :=
  [⟨1, "MODE", mode, userWritable⟩,
   ⟨2, "STATUS", status, privileged⟩,
   ⟨3, "TRAPSTS", trapsts, userWritable⟩,
   ⟨4, "HW_ID", if cdna2 then simdIdCdna2 else unsupported, readOnly⟩,
   ⟨5, "GPR_ALLOC", gprAllocGfx9_10, readOnly⟩,
   ⟨6, "LDS_ALLOC", ldsAllocCdna, readOnly⟩,
   ⟨7, "IB_STS", ibStsCdna, readOnly⟩,
   ⟨8, "PC_LO", unsupported, readOnly⟩,
   ⟨9, "PC_HI", unsupported, readOnly⟩,
   ⟨10, "INST_DW0", unsupported, readOnly⟩,
   ⟨11, "INST_DW1", unsupported, readOnly⟩,
   ⟨12, "IB_DBG0", unsupported, readOnly⟩,
   ⟨13, "IB_DBG1", unsupported, readOnly⟩,
   ⟨14, "FLUSH_IB", unsupported, userWritable⟩,
   ⟨15, "SH_MEM_BASES", unsupported, userWritable⟩,
   ⟨16, "SQ_SHADER_TBA_LO", tbaLo, readOnly⟩,
   ⟨17, "SQ_SHADER_TBA_HI", tbaHi, readOnly⟩,
   ⟨18, "SQ_SHADER_TMA_LO", tmaLo, readOnly⟩,
   ⟨19, "SQ_SHADER_TMA_HI", tmaHi, readOnly⟩]

/-- `CDNA3_4_HWREGS` (gfx942, gfx950).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:246-275 @ e74d2436 -/
def cdna34Table : List HwregDescriptor :=
  [⟨1, "MODE", mode, userWritable⟩,
   ⟨2, "STATUS", status, privileged⟩,
   ⟨3, "TRAPSTS", trapsts, userWritable⟩,
   ⟨4, "HW_ID", locationCdna3_4, readOnly⟩,
   ⟨5, "GPR_ALLOC", gprAllocCdna3_4, readOnly⟩,
   ⟨6, "LDS_ALLOC", ldsAllocCdna, readOnly⟩,
   ⟨7, "IB_STS", ibStsCdna, readOnly⟩,
   ⟨8, "PC_LO", unsupported, readOnly⟩,
   ⟨9, "PC_HI", unsupported, readOnly⟩,
   ⟨10, "INST_DW0", unsupported, readOnly⟩,
   ⟨11, "INST_DW1", unsupported, readOnly⟩,
   ⟨12, "IB_DBG0", unsupported, readOnly⟩,
   ⟨13, "IB_DBG1", unsupported, readOnly⟩,
   ⟨14, "FLUSH_IB", unsupported, userWritable⟩,
   ⟨15, "SH_MEM_BASES", unsupported, userWritable⟩,
   ⟨16, "SQ_SHADER_TBA_LO", tbaLo, readOnly⟩,
   ⟨17, "SQ_SHADER_TBA_HI", tbaHi, readOnly⟩,
   ⟨18, "SQ_SHADER_TMA_LO", tmaLo, readOnly⟩,
   ⟨19, "SQ_SHADER_TMA_HI", tmaHi, readOnly⟩,
   ⟨20, "XCC_ID", xccIdCdna3_4, readOnly⟩,
   ⟨21, "SQ_PERF_SNAPSHOT_DATA", unsupported, readOnly⟩,
   ⟨22, "SQ_PERF_SNAPSHOT_DATA1", unsupported, readOnly⟩,
   ⟨23, "SQ_PERF_SNAPSHOT_PC_LO", unsupported, readOnly⟩,
   ⟨24, "SQ_PERF_SNAPSHOT_PC_HI", unsupported, readOnly⟩]

/-- `GFX1250_HWREGS` (gfx1250, gfx1251): the RDNA4/GFX12 naming, with TRAP_CTRL, the XNACK words,
the gfx1250 IB_STS/IB_STS2 layouts and HW_ID1 backed by WGP_ID only.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:396-424 @ e74d2436 -/
def gfx1250Table : List HwregDescriptor :=
  [⟨1, "WAVE_MODE", mode, userWritable⟩,
   ⟨2, "WAVE_STATUS", status, readOnly⟩,
   ⟨4, "WAVE_STATE_PRIV", statePrivGfx12, privileged⟩,
   ⟨5, "WAVE_GPR_ALLOC", unsupported, readOnly⟩,
   ⟨6, "WAVE_LDS_ALLOC", unsupported, readOnly⟩,
   ⟨7, "IB_STS", ibStsGfx1250, readOnly⟩,
   ⟨10, "PERF_SNAPSHOT_DATA", unsupported, readOnly⟩,
   ⟨11, "PERF_SNAPSHOT_PC_LO", unsupported, readOnly⟩,
   ⟨12, "PERF_SNAPSHOT_PC_HI", unsupported, readOnly⟩,
   ⟨14, "FLUSH_IB", unsupported, userWritable⟩,
   ⟨15, "PERF_SNAPSHOT_DATA1", unsupported, readOnly⟩,
   ⟨16, "PERF_SNAPSHOT_DATA2", unsupported, readOnly⟩,
   ⟨17, "WAVE_EXCP_FLAG_PRIV", excpFlagPrivGfx12, privileged⟩,
   ⟨18, "WAVE_EXCP_FLAG_USER", excpFlagUserGfx12, userWritable⟩,
   ⟨19, "WAVE_TRAP_CTRL", trapCtrlGfx12, privileged⟩,
   ⟨20, "WAVE_SCRATCH_BASE_LO", unsupported, privileged⟩,
   ⟨21, "WAVE_SCRATCH_BASE_HI", unsupported, privileged⟩,
   ⟨23, "WAVE_HW_ID1", wgpIdGfx1250, readOnly⟩,
   ⟨24, "WAVE_HW_ID2", unsupported, readOnly⟩,
   ⟨26, "WAVE_SCHED_MODE", waveSchedMode, userWritable⟩,
   ⟨28, "IB_STS2", ibSts2Gfx1250, readOnly⟩,
   ⟨33, "WAVE_XNACK_STATE_PRIV", xnackStatePrivGfx1250, privileged⟩,
   ⟨34, "WAVE_XNACK_MASK", xnackMaskGfx1250, privileged⟩]

/-- `table_for_arch`, for the ported families; `none` = table not ported (model gap).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:430-458 @ e74d2436 -/
def table : IsaFamily → Option (List HwregDescriptor)
  | .cdna1 => some (cdna12Table false)
  | .cdna2 => some (cdna12Table true)
  | .cdna3 | .cdna4 => some cdna34Table
  | .cdna5 => some gfx1250Table
  | _ => none

/-- `find_descriptor` within a table.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:460-468 @ e74d2436 -/
def find (tbl : List HwregDescriptor) (id : Nat) : Option HwregDescriptor :=
  tbl.find? (·.id == id)

/-- A decoded `simm16` HWREG operand (`DecodedHwreg`). -/
structure Decoded where
  id : Nat
  offset : Nat
  size : Nat
  mask : BitVec 32
  deriving DecidableEq, Repr

/-- `hwreg_id`: bits 5:0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:953 @ e74d2436 -/
def hwregId (h : BitVec 16) : Nat := (h &&& 0x3F#16).toNat

/-- `decode_hwreg`: id 5:0, offset 10:6, size-1 15:11, the size clamped to the register.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:470-480 @ e74d2436 -/
def decode (h : BitVec 16) : Decoded :=
  let offset := ((h >>> 6) &&& 0x1F#16).toNat
  let size0 := ((h >>> 11) &&& 0x1F#16).toNat + 1
  let size := if offset + size0 > 32 then 32 - offset else size0
  { id := hwregId h, offset, size
    mask := if size = 32 then BitVec.allOnes 32 else (1#32 <<< size) - 1 }

/-- `field_intersects`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:482-484 @ e74d2436 -/
def fieldIntersects (d : Decoded) (offset size : Nat) : Bool :=
  d.offset < offset + size && offset < d.offset + d.size

/-- `field_value(value, shift, bits)`: the low `bits` bits of `value` placed at `shift`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:106-115 @ e74d2436 -/
def fieldValue (value shift bits : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (if bits ≥ 32 then value else value % 2 ^ bits) <<< shift

/-- `blocks_minus_one`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:117-122 @ e74d2436 -/
def blocksMinusOne (count blockSize : Nat) : Nat :=
  if count = 0 then 0 else (count + blockSize - 1) / blockSize - 1

/-- `insert_hwreg_field`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:880-883 @ e74d2436 -/
def insertField (raw src : BitVec 32) (d : Decoded) : BitVec 32 :=
  (raw &&& ~~~(d.mask <<< d.offset)) ||| ((src &&& d.mask) <<< d.offset)

variable {c : WaveConfig}

/-- `cdna2_4_simd_id_raw`: HW_ID.SIMD_ID, slots assigned cyclically to four SIMDs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:138-143 @ e74d2436 -/
def simdIdRaw (s : WaveState c) : BitVec 32 := fieldValue (s.ident.slot % 4) 4 2

/-- `gfx9_10_gpr_alloc_raw` (CDNA1/2 GPR_ALLOC).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:145-150 @ e74d2436 -/
def gprAllocGfx9_10Raw (s : WaveState c) : BitVec 32 :=
  fieldValue (s.ident.vgprBase / 4) 0 6 ||| fieldValue (blocksMinusOne c.numVgprs 4) 8 6 |||
    fieldValue (s.ident.sgprBase / 8) 16 6 ||| fieldValue (blocksMinusOne c.numSgprs 8) 24 4

/-- `cdna3_4_gpr_alloc_raw`: ACCV_OFF (bits 17:12) reads as 0 here and field reads touching it are
refused by `readField`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:152-160 @ e74d2436 -/
def gprAllocCdna3_4Raw (s : WaveState c) : BitVec 32 :=
  fieldValue (s.ident.vgprBase / 4) 0 6 ||| fieldValue (blocksMinusOne c.numVgprs 4) 6 6 |||
    fieldValue 0 12 6 ||| fieldValue (s.ident.sgprBase / 8) 18 6 |||
    fieldValue (blocksMinusOne c.numSgprs 16) 24 4

/-- STATUS bits computed on read on legacy layouts: TRAP_EN (TBA configured), EXECZ, VCCZ, IN_TG,
IN_BARRIER, VALID.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:606-610 @ e74d2436 -/
def statusDynamicBits : BitVec 32 := (1#32 <<< 6) ||| (7#32 <<< 9) ||| (1#32 <<< 12) ||| (1#32 <<< 16)

/-- The bit `b` at position `i`. -/
def flag (b : Bool) (i : Nat) : BitVec 32 := (if b then 1#32 else 0#32) <<< i

/-- Bit `i` of `v`, placed at bit `j`. -/
def bitTo (v : BitVec 32) (i j : Nat) : BitVec 32 := ((v >>> i) &&& 1#32) <<< j

/-- The families with the GFX12 STATUS layout (`arch == Rdna4 || arch == Cdna5` in the STATUS
read and in `field_aliases_scc`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:488-497 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:590-593 @ e74d2436 -/
def gfx12Status (f : IsaFamily) : Bool := f == .rdna4 || f == .cdna5

/-- STATUS bits a GFX12 read keeps from the internal word (`external_bits`); the others are
derived from live state.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:597-598 @ e74d2436 -/
def gfx12StatusExternalBits : BitVec 32 :=
  (1#32 <<< 8) ||| (1#32 <<< 14) ||| (1#32 <<< 18) ||| (1#32 <<< 23) ||| (0xF#32 <<< 24) |||
    (1#32 <<< 30)

/-- `gfx12_state_priv_from_status`: STATE_PRIV from the internal STATUS word, the scratch enable,
the sleep wake-up credit and the workgroup-barrier completion bit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:887-895 @ e74d2436 -/
def statePrivFromStatus (status : BitVec 32) (scratchEnabled sleepWakeup wgBarrier : Bool) :
    BitVec 32 :=
  bitTo status 0 9 ||| (((status >>> 1) &&& 0xF#32) <<< 10) ||| bitTo status 13 14 |||
    flag scratchEnabled 18 ||| bitTo status 19 19 ||| bitTo status 7 20 |||
    flag sleepWakeup 1 ||| flag wgBarrier 2

/-- `update_status_from_gfx12_state_priv`: the STATUS bits STATE_PRIV maps (SCC, the four
priority bits, bit 7, HALT and bit 19) replaced from a STATE_PRIV word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:902-912 @ e74d2436 -/
def statusFromStatePriv (status sp : BitVec 32) : BitVec 32 :=
  let mapped : BitVec 32 := 1#32 ||| (0xF#32 <<< 1) ||| (1#32 <<< 7) ||| (1#32 <<< 13) |||
    (1#32 <<< 19)
  (status &&& ~~~mapped) ||| bitTo sp 9 0 ||| (((sp >>> 10) &&& 0xF#32) <<< 1) |||
    bitTo sp 14 13 ||| bitTo sp 19 19 ||| bitTo sp 20 7

/-- `gfx12_excp_flag_priv_from_trapsts`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:914-928 @ e74d2436 -/
def excpFlagPrivFromTrapsts (t : BitVec 32) : BitVec 32 :=
  bitTo t 7 0 ||| (((t >>> 12) &&& 7#32) <<< 1) ||| bitTo t 8 4 ||| bitTo t 10 5 |||
    bitTo t 11 6 ||| bitTo t 22 7 ||| bitTo t 23 8 ||| bitTo t 24 9 ||| bitTo t 26 10 |||
    bitTo t 25 11 ||| bitTo t 28 12 ||| (t &&& (3#32 <<< 30))

/-- `update_trapsts_from_gfx12_excp_flag_priv`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:930-947 @ e74d2436 -/
def trapstsFromExcpFlagPriv (t e : BitVec 32) : BitVec 32 :=
  let mapped : BitVec 32 := (1#32 <<< 7) ||| (1#32 <<< 8) ||| (1#32 <<< 10) ||| (1#32 <<< 11) |||
    (7#32 <<< 12) ||| (0x1F#32 <<< 22) ||| (1#32 <<< 28) ||| (3#32 <<< 30)
  (t &&& ~~~mapped) ||| bitTo e 0 7 ||| (((e >>> 1) &&& 7#32) <<< 12) ||| bitTo e 4 8 |||
    bitTo e 5 10 ||| bitTo e 6 11 ||| bitTo e 7 22 ||| bitTo e 8 23 ||| bitTo e 9 24 |||
    bitTo e 10 26 ||| bitTo e 11 25 ||| bitTo e 12 28 ||| (e &&& (3#32 <<< 30))

/-- `gfx1250_ib_sts_raw`: DSCNT, VMCNT and VSCNT.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:170-174 @ e74d2436 -/
def ibStsGfx1250Raw (w : WaitCounters) : BitVec 32 :=
  fieldValue w.dscnt.toNat 3 6 ||| fieldValue w.vmcnt.toNat 9 6 ||| fieldValue w.vscnt.toNat 24 6

/-- `gfx1250_ib_sts2_raw`: KMCNT, the in-cluster flag, ASYNCCNT, TENSORCNT (saturated at 3), the
cluster rank and the constant 3 in bits 29:28.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:162-168 @ e74d2436 -/
def ibSts2Gfx1250Raw (w : WaitCounters) (i : WaveIdent) : BitVec 32 :=
  fieldValue w.kmcnt.toNat 0 5 ||| fieldValue (if i.clusterSize.toNat > 1 then 1 else 0) 6 4 |||
    fieldValue w.asynccnt.toNat 12 6 ||| fieldValue (min w.tensorcnt.toNat 3) 18 2 |||
    fieldValue i.clusterRank.toNat 21 4 ||| fieldValue 3 28 2

/-- The GFX12 (RDNA4, gfx1250) STATUS read: the external bits of the internal word, plus PRIV
(in the trap handler), TRAP_EN (a TBA is configured: `trap_message_address(0x85)` is the TBA),
EXECZ, VCCZ, IN_WG, the workgroup trap-barrier completion, VALID and WAVE64.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:590-606 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1075-1081 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:331-333 @ e74d2436 -/
def gfx12StatusRaw (cu : CuView) (s : WaveState c) : BitVec 32 :=
  (s.status &&& gfx12StatusExternalBits) ||| flag s.trap.inTrapHandler 5 |||
    flag (cu.tba != 0) 6 ||| flag (s.execMask == 0) 9 ||| flag (s.vccMask == 0) 10 |||
    flag cu.multiwaveWorkgroup 11 ||| flag (s.barrier.complete.get ⟨2, by decide⟩) 15 |||
    flag (!s.isHalted) 16 ||| flag (c.waveSize == .w64) 29

/-- `read_raw_hwreg` for the CDNA and gfx1250 states; `none` is `Unsupported` (the only failure
it reports).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:529-533 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:590-612 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:660-677 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:684-755 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:192-200 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:327-329 @ e74d2436 -/
def readRaw (cu : CuView) (s : WaveState c) : HwregState → Option (BitVec 32)
  | .mode => some s.mode
  | .status => some <|
      if gfx12Status c.family then gfx12StatusRaw cu s
      else
        (s.status &&& ~~~statusDynamicBits) ||| flag (cu.tba != 0) 6 ||| flag (s.execMask == 0) 9 |||
          flag (s.vccMask == 0) 10 ||| flag cu.multiwaveWorkgroup 11 |||
          flag (s.run == .barrier) 12 ||| flag (!s.isHalted) 16
  | .trapsts => some s.trapsts
  | .simdIdCdna2 => some (simdIdRaw s)
  | .locationCdna3_4 => some <|
      simdIdRaw s ||| fieldValue (s.ident.slot / 4) 0 4 ||| fieldValue cu.shaderArrayCuId 8 4 |||
        fieldValue cu.shaderEngineId 13 3
  | .xccIdCdna3_4 => match cu.xccId with
      | some x => if x > 15 then none else some (BitVec.ofNat 32 x)
      | none => none
  | .gprAllocGfx9_10 => some (gprAllocGfx9_10Raw s)
  | .ldsAllocCdna => some <|
      ((s.lds.base >>> 8) &&& 0x1FF#32) ||| (((s.lds.size >>> 8) &&& 0x3FF#32) <<< 12)
  | .ibStsCdna => some <|
      let w := s.wait
      (w.vmcnt.setWidth 32 &&& 0xF#32) ||| ((w.expcnt.setWidth 32 &&& 7#32) <<< 4) |||
        ((w.lgkmcnt.setWidth 32 &&& 0xF#32) <<< 8) ||| ((w.vmcnt.setWidth 32 &&& 0x30#32) <<< 18)
  | .gprAllocCdna3_4 => some (gprAllocCdna3_4Raw s)
  | .tbaLo => some ((cu.tba >>> 8).setWidth 32)
  | .tbaHi => some (fieldValue ((cu.tba >>> 8) >>> 32).toNat 0 16)
  | .tmaLo => some ((cu.tma >>> 8).setWidth 32)
  | .tmaHi => some (fieldValue ((cu.tma >>> 8) >>> 32).toNat 0 16)
  | .statePrivGfx12 => some <|
      statePrivFromStatus s.status (s.flatScratch != 0) s.sleep.wakeup
        (s.barrier.complete.get ⟨1, by decide⟩)
  | .excpFlagPrivGfx12 => some (excpFlagPrivFromTrapsts s.trapsts)
  | .excpFlagUserGfx12 => some ((s.trapsts &&& 0x7F#32) ||| s.ext.gfx12ExcpFlagUserExtra)
  | .trapCtrlGfx12 => some s.ext.gfx12TrapCtrl
  | .xnackStatePrivGfx1250 => some s.ext.gfx1250XnackStatePriv
  | .xnackMaskGfx1250 => some s.ext.gfx1250XnackMask
  | .waveSchedMode => some s.ext.waveSchedMode
  | .ibStsGfx1250 => some (ibStsGfx1250Raw s.wait)
  | .ibSts2Gfx1250 => some (ibSts2Gfx1250Raw s.wait s.ident)
  | .wgpIdGfx1250 =>
      if cu.cusPerShaderArray == 0 || cu.cusPerShaderArray > 16 then none
      else some (fieldValue cu.shaderArrayCuId 10 4)
  | .unsupported => none

/-- The states `write_raw_hwreg` of the CDNA1-4 tables reaches (all but the gfx1250 ones). -/
def _root_.RjIsa.HwregState.legacy : HwregState → Bool
  | .statePrivGfx12 | .excpFlagPrivGfx12 | .excpFlagUserGfx12 | .trapCtrlGfx12
  | .xnackStatePrivGfx1250 | .xnackMaskGfx1250 | .waveSchedMode
  | .ibStsGfx1250 | .ibSts2Gfx1250 | .wgpIdGfx1250 => false
  | _ => true

/-- `write_raw_hwreg` for the CDNA and gfx1250 states: MODE, TRAPSTS, and STATUS (which also
clears the self-halt latch); on gfx1250 STATE_PRIV (the STATUS view plus the sleep wake-up and
workgroup-barrier flags; it also clears the self-halt latch), EXCP_FLAG_PRIV/USER (TRAPSTS views;
USER keeps its two texture flags apart), TRAP_CTRL, the XNACK words and WAVE_SCHED_MODE. Every
other state is `Unsupported` and leaves the wave unchanged (IB_STS, IB_STS2 and HW_ID1 are
read-only in the gfx1250 table, so their writes never get here).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:757-764 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:771-775 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:805-832 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:852-878 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:180-210 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:897-900 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:949-951 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:335-337 @ e74d2436 -/
def writeRaw (s : WaveState c) : HwregState → BitVec 32 → HwregResult × WaveState c
  | .mode, v => (.success, s.setModeRaw v)
  | .trapsts, v => (.success, s.setTrapsts v)
  | .status, v =>
    let s1 := s.setStatusRaw v
    (.success, { s1 with trap := { s1.trap with selfHalted := false } })
  | .statePrivGfx12, v =>
    let s1 := s.setStatusRaw (statusFromStatePriv s.status v)
    (.success, { s1 with
      sleep := { s1.sleep with wakeup := v.getLsbD 1 }
      barrier := { s1.barrier with
        complete := s1.barrier.complete.set 1 (v.getLsbD 2) }
      trap := { s1.trap with selfHalted := false } })
  | .excpFlagPrivGfx12, v => (.success, s.setTrapsts (trapstsFromExcpFlagPriv s.trapsts v))
  | .excpFlagUserGfx12, v =>
    let s1 := s.setTrapsts ((s.trapsts &&& ~~~0x7F#32) ||| (v &&& 0x7F#32))
    (.success, { s1 with ext := { s1.ext with gfx12ExcpFlagUserExtra := v &&& (3#32 <<< 30) } })
  | .trapCtrlGfx12, v => (.success, { s with ext := { s.ext with gfx12TrapCtrl := v } })
  | .xnackStatePrivGfx1250, v =>
    (.success, { s with ext := { s.ext with gfx1250XnackStatePriv := v } })
  | .xnackMaskGfx1250, v => (.success, { s with ext := { s.ext with gfx1250XnackMask := v } })
  | .waveSchedMode, v => (.success, { s with ext := { s.ext with waveSchedMode := v } })
  | _, _ => (.unsupported, s)

/-- `read_hwreg_field`: the outcome and the value an `S_GETREG_B32` writes to its destination
(0 on failure). `none`: the family's table is not ported.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:974-1059 @ e74d2436 -/
def readField (cu : CuView) (s : WaveState c) (h : BitVec 16) : Option (HwregResult × BitVec 32) :=
  let d := decode h
  (table c.family).map fun tbl =>
    match find tbl d.id with
    | none => (.unsupported, 0)
    | some desc =>
      if c.family == .cdna4 && 16 ≤ d.id && d.id ≤ 19 then
        let address := ((if d.id < 18 then cu.tba else cu.tma) &&& 0x0000FFFFFFFFFFFF#64) >>> 8
        let word : BitVec 32 := (address >>> (d.id % 2 * 32)).setWidth 32
        (.success, (word >>> d.offset) &&& d.mask)
      else if desc.state == .simdIdCdna2 && (d.offset < 4 || d.offset + d.size > 6) then
        (.unsupported, 0)
      else if desc.state == .locationCdna3_4 &&
          ((d.mask <<< d.offset) &&& ~~~0xFF3F#32 != 0 ||
            (fieldIntersects d 0 4 && 64 ≤ s.ident.slot) ||
            (fieldIntersects d 8 4 && (cu.cusPerShaderArray == 0 || cu.cusPerShaderArray > 16 ||
              cu.shaderEngineCuCount != cu.cusPerShaderArray)) ||
            (fieldIntersects d 13 3 && cu.shaderEngineId > 7)) then
        (.unsupported, 0)
      else if desc.state == .gprAllocCdna3_4 && fieldIntersects d 12 6 then
        (.unsupported, 0)
      else if desc.state == .wgpIdGfx1250 && (d.offset < 10 || d.offset + d.size > 14) then
        (.unsupported, 0)
      else match readRaw cu s desc.state with
        | none => (.unsupported, 0)
        | some raw => (.success, (raw >>> d.offset) &&& d.mask)

/-- The gfx1250 MODE fixup (`SetregVGPRMSBFixup`): MODE[19:12], the VGPR-MSB selectors, come
from the unshifted source whatever slice the instruction names.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:1126-1134 @ e74d2436 -/
def modeVgprMsbFixup (updated src : BitVec 32) : BitVec 32 :=
  (updated &&& ~~~WaveState.vgprMsbModeMask) ||| (src &&& WaveState.vgprMsbModeMask)

/-- `write_hwreg_field`: policy checks, then read-modify-write of the field. On a target with
`setreg_vgpr_msb_fixup` (gfx1250) an `S_SETREG*` write to MODE takes MODE[19:12] from the
unshifted source, and an `S_SETREG_IMM32_B32` one also arms the `S_SET_VGPR_MSB` drop latch. The
wave is unchanged unless the result is `success`. `none`: the family's table is not ported.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:1071-1141 @ e74d2436 -/
def writeField (cu : CuView) (s : WaveState c) (h : BitVec 16) (src : BitVec 32)
    (kind : HwregWriteKind := .generic) : Option (HwregResult × WaveState c) :=
  let d := decode h
  (table c.family).map fun tbl =>
    match find tbl d.id with
    | none => (.unsupported, s)
    | some desc =>
      if desc.writePolicy == .readOnly then (.readOnly, s)
      else if desc.writePolicy == .privileged && !s.trap.inTrapHandler then (.privileged, s)
      else match readRaw cu s desc.state with
        | none => (.unsupported, s)
        | some raw =>
          if desc.state == .mode && kind != .generic && c.arch.setregVgprMsbFixup then
            let t := (s.setModeRaw (modeVgprMsbFixup (insertField raw src d) src))
            (.success, if kind == .setregImm32 then t.armSetregVgprMsbHazard else t)
          else writeRaw s desc.state (insertField raw src d)

/-- `field_aliases_scc`: SCC is STATE_PRIV bit 9 on GFX12 and STATUS bit 0 on the other
families.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:486-497 @ e74d2436 -/
def fieldAliasesScc (f : IsaFamily) (st : HwregState) (d : Decoded) : Bool :=
  if st == .statePrivGfx12 then fieldIntersects d 9 1
  else st == .status && !gfx12Status f && fieldIntersects d 0 1

/-- `hwreg_accesses_scc`: whether a read (or permitted write) of the field touches SCC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:486-497 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:1061-1069 @ e74d2436 -/
def accessesScc (s : WaveState c) (h : BitVec 16) (write : Bool) : Option Bool :=
  let d := decode h
  (table c.family).map fun tbl =>
    match find tbl d.id with
    | none => false
    | some desc =>
      if fieldAliasesScc c.family desc.state d then
        !write || (desc.writePolicy != .readOnly &&
          (desc.writePolicy != .privileged || s.trap.inTrapHandler))
      else false

/-- `hwreg_name`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:955-958 @ e74d2436 -/
def name (f : IsaFamily) (h : BitVec 16) : Option String :=
  (table f).map fun tbl => ((find tbl (hwregId h)).map (·.name)).getD "unknown"

/-- `S_GETREG_B32` on the wave: the destination value (0 after a logged failure) and the outcome.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:309-318 @ e74d2436 -/
def getreg (cu : CuView) (s : WaveState c) (h : BitVec 16) : Option (HwregResult × BitVec 32) :=
  readField cu s h

/-- `S_SETREG_B32` / `S_SETREG_IMM32_B32` on the wave: a failure is only logged.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:320-338 @ e74d2436 -/
def setreg (cu : CuView) (s : WaveState c) (h : BitVec 16) (src : BitVec 32) :
    Option (HwregResult × WaveState c) :=
  writeField cu s h src

/-- The gfx1250 `S_SETREG_B32` (`kind = setreg`) and `S_SETREG_IMM32_B32` (`kind = setregImm32`):
`write_hwreg_field` with the instruction's write kind, which the MODE fixup and the hazard latch
look at.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopk_exec.cpp:113-131 @ e74d2436 -/
def setregKind (cu : CuView) (s : WaveState c) (h : BitVec 16) (src : BitVec 32)
    (kind : HwregWriteKind) : Option (HwregResult × WaveState c) :=
  writeField cu s h src kind

end Hwreg

end RjIsa
