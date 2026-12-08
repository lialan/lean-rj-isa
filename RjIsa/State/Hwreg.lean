-- SPDX-License-Identifier: MIT
import RjIsa.State.Access

/-!
# Hardware registers (`S_GETREG_B32`, `S_SETREG_B32`, `S_SETREG_IMM32_B32`)

A port of rocjitsu's HWREG layer for the CDNA1-4 register tables: the descriptor tables, operand
decoding, the computed registers (HW_ID, GPR_ALLOC, LDS_ALLOC, IB_STS, TBA/TMA, XCC_ID, the live
STATUS bits), the field read and the read-modify-write field write with its policy checks.

Outcomes follow upstream exactly: a read that fails yields `(result, 0)` and `S_GETREG_B32`
still writes that 0 to its destination; a write that fails leaves the wave unchanged and
`S_SETREG*` only logs a warning. The tables of RDNA1-4 and gfx12 (`cdna5`) are not ported yet;
for those families every entry point returns `none`, meaning "not modelled", never a guessed
outcome.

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

/-- Backing of a HWREG id: the subset of `HwregState` the CDNA1-4 tables use.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:22-76 @ e74d2436 -/
inductive HwregState where
  | unsupported | mode | status | trapsts
  | simdIdCdna2 | locationCdna3_4 | xccIdCdna3_4
  | gprAllocGfx9_10 | gprAllocCdna3_4 | ldsAllocCdna | ibStsCdna
  | tbaLo | tbaHi | tmaLo | tmaHi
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

/-- `table_for_arch`, for the ported families; `none` = table not ported (model gap).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:430-458 @ e74d2436 -/
def table : IsaFamily → Option (List HwregDescriptor)
  | .cdna1 => some (cdna12Table false)
  | .cdna2 => some (cdna12Table true)
  | .cdna3 | .cdna4 => some cdna34Table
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

/-- `read_raw_hwreg` for the CDNA states; `none` is `Unsupported` (the only failure it reports).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:529-533 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:590-612 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:684-737 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:751-755 @ e74d2436 -/
def readRaw (cu : CuView) (s : WaveState c) : HwregState → Option (BitVec 32)
  | .mode => some s.mode
  | .status => some <|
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
  | .unsupported => none

/-- `write_raw_hwreg` for the CDNA states: MODE, TRAPSTS, and STATUS (which also clears the
self-halt latch); every other state is `Unsupported` and leaves the wave unchanged.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:757-761 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:771-775 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:805-814 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:852-878 @ e74d2436 -/
def writeRaw (s : WaveState c) : HwregState → BitVec 32 → HwregResult × WaveState c
  | .mode, v => (.success, s.setModeRaw v)
  | .trapsts, v => (.success, s.setTrapsts v)
  | .status, v =>
    let s1 := s.setStatusRaw v
    (.success, { s1 with trap := { s1.trap with selfHalted := false } })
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
      else match readRaw cu s desc.state with
        | none => (.unsupported, 0)
        | some raw => (.success, (raw >>> d.offset) &&& d.mask)

/-- `write_hwreg_field`: policy checks, then read-modify-write of the field. The wave is unchanged
unless the result is `success`. `none`: the family's table is not ported.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:1071-1141 @ e74d2436 -/
def writeField (cu : CuView) (s : WaveState c) (h : BitVec 16) (src : BitVec 32)
    (_kind : HwregWriteKind := .generic) : Option (HwregResult × WaveState c) :=
  let d := decode h
  (table c.family).map fun tbl =>
    match find tbl d.id with
    | none => (.unsupported, s)
    | some desc =>
      if desc.writePolicy == .readOnly then (.readOnly, s)
      else if desc.writePolicy == .privileged && !s.trap.inTrapHandler then (.privileged, s)
      else match readRaw cu s desc.state with
        | none => (.unsupported, s)
        | some raw => writeRaw s desc.state (insertField raw src d)

/-- `hwreg_accesses_scc`: whether a read (or permitted write) of the field touches SCC, STATUS
bit 0 on CDNA.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:488-497 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:1061-1069 @ e74d2436 -/
def accessesScc (s : WaveState c) (h : BitVec 16) (write : Bool) : Option Bool :=
  let d := decode h
  (table c.family).map fun tbl =>
    match find tbl d.id with
    | none => false
    | some desc =>
      if desc.state == .status && fieldIntersects d 0 1 then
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

end Hwreg

end RjIsa
