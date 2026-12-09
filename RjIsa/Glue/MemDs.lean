-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemVector

/-!
# Memory glue: DS addresses and payloads (U-ADDR DS)

**One address** (`ds_calculate_addresses`, the `offset1:offset0` byte offset): read phase
(`dsInputsP`: EXEC, LDS base, workgroup and wave ids, the ADDR VGPR) and pure address phase
(`dsAddresses`). The address of an active lane is `lds_base + u32(addr + offset)`
(`ds_address`). The ADDR VGPR outside the wave's VGPR allocation reads the allocation's first
register (`ds_source_vgpr`). The encoding fields and the read-phase values are
`RjIsa.Mem.DsFields` and `RjIsa.Mem.DsInputs` (`RjIsa/Mem/Fields.lean`).

**Two addresses** (`write2`, `read2`, `wrxchg2`, and their `st64` forms; the bodies compute them
inline): `ds2InputsP` reads the ADDR VGPR through the compute unit, without `ds_source_vgpr`;
`ds2Addresses` puts `offset0 * scale` in `per_lane_addr` and `offset1 * scale` in
`ds2_per_lane_addr`.

**M0 forms**: `dsAddtidAddresses` (`*_addtid_b32`: a 64 KiB window at `M0 + offset`, lane `l` at
`4 * l`, 32-bit sum) and `dsAppendAddresses` (`ds_append`, `ds_consume`: one 64-bit address
`lds_base + M0 + offset` for every EXEC lane). `dsCondxchgAddresses` is the
`ds_condxchg32_rtn_b64` rewrite of every lane to an 8-byte slot in the 64 KiB above the base.

**Payloads.** The DS bodies read their data VGPRs through the compute unit
(`RegisterAccess(cu).read_vgpr`), lane by lane: `dsCuLanesP`, `dsPayloadP`, `dsBytePayloadP`.
*Single-wave assumption:* through the compute unit a register is read from the wave that owns it.
The model holds one wave, so a register outside the wave's block reads 0; on a compute unit with
other waves it would read the owner's value. The region stores (`write_b32`, `write_b64`,
`write_b96`, `write_b128`, `write_addtid_b32`) read the wave's own region first and fall back to
the per-lane reads when the wave does not own it whole; both give the same bytes, so they share
`dsPayloadP`.

Not modeled (no cdna4 class body reaches them): GDS requests (`gds`, `gds_m0`: every cdna4 GDS
form reports `UnimplementedInstruction` before preparing a request), and the cdna4 LDS
transpose checks after the address calculation, which only log undefined-behavior diagnostics
(not part of the callback effects).
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- `Wavefront::ds_source_vgpr`: a register outside the VGPR allocation reads its first one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:559-561 @ e74d2436 -/
def dsSourceVgpr (c : WaveConfig) (reg : Nat) : Nat := if reg < c.numVgprs then reg else 0

/-- `ds_address`: the allocation base plus the 32-bit sum of the VGPR and the offset.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_allocation.h:12-14 @ e74d2436 -/
def dsAddress (base vgpr offset : BitVec 32) : BitVec 64 := base.setWidth 64 + (vgpr + offset).setWidth 64

/-- The read phase.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:177-198 @ e74d2436 -/
def dsInputsP (c : WaveConfig) (i : DsFields) : Rd DsInputs := do
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let base ← get64 .ldsBase
  let a ← regionLanesP c (dsSourceVgpr c i.addr) 1 exec 0
  pure { exec, lanes := c.lanes, ldsBase := base.setWidth 32, wgId := wg.toNat, wfId := wf.toNat,
         addr := a }

/-- The address phase: lane and EXEC masks, wave size, workgroup and wave ids, and the address
of every EXEC lane (a full EXEC addresses every lane, which is the same set).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:177-224 @ e74d2436 -/
def dsAddresses (i : DsFields) (inp : DsInputs) (d : VectorReq) : VectorReq :=
  let offset : BitVec 32 := BitVec.ofNat 32 ((i.offset1 % 256) * 256 + i.offset0 % 256)
  { d with
    laneMask := inp.exec, execMask := inp.exec, wfSize := inp.lanes, wgId := inp.wgId,
    wfId := inp.wfId
    perLaneAddr := Vector.ofFn fun l =>
      if l.val < inp.lanes && inp.exec.getLsbD l then dsAddress inp.ldsBase (inp.addr l) offset
      else d.perLaneAddr[l] }

/-- `ds_calculate_addresses` (cdna4, a request without `gds`). The cdna4 wrapper's LDS transpose
checks (`transpose` 3, 5, 8, 9: a partial EXEC, or a misaligned B64 address) only report
undefined behavior and leave the request as it is (`dsTransposeUbP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:39-74 @ e74d2436 -/
def dsCalculateAddressesP (c : WaveConfig) (i : DsFields) (d : VectorReq) : Rd VectorReq :=
  (dsAddresses i · d) <$> dsInputsP c i

/-- `std::format("{:#x}", n)`, as in the transpose alignment reason.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:69-71 @ e74d2436 -/
def hexString (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The reason of the transpose EXEC check.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:54 @ e74d2436 -/
def dsTransposeExec : String := "LDS transpose load requires a full or empty EXEC mask"

/-- The diagnostics of the cdna4 `ds_calculate_addresses` on the request `d` it computed: for the
B64 transposes (`CDNA4_TR_B4` 8, `B64_TR_B8` 3, `B64_TR_B16` 5) and `CDNA4_TR_B6` (9) with a
non-empty EXEC, one report for an EXEC other than the full wave; for the B64 forms, one more for
the first EXEC lane whose address, less the LDS base, is not 8-byte aligned.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:39-74 @ e74d2436 -/
def dsTransposeUbP (c : WaveConfig) (d : VectorReq) : Rd (List Exec.Event) := do
  let b64 := d.transpose == 8 || d.transpose == 3 || d.transpose == 5
  if (!b64 && d.transpose != 9) || d.execMask == 0 then return []
  let full : BitVec 64 := BitVec.allOnes 64 >>> (64 - c.lanes)
  let e1 : List Exec.Event :=
    if d.execMask != full then [.undefinedBehavior dsTransposeExec] else []
  if !b64 then return e1
  let lds ← get64 .ldsBase
  let rel (l : Nat) : BitVec 64 := d.perLaneAddr.toArray.getD l 0 - lds
  pure (match (List.range c.lanes).find? (fun l => d.execMask.getLsbD l && rel l &&& 7 != 0) with
    | none => e1
    | some l =>
      let a := hexString (rel l).toNat
      e1 ++ [.undefinedBehavior
        s!"LDS transpose load requires an 8-byte-aligned address (lane {l} address={a})"])

/-! ## Payloads -/

/-- Every lane of one VGPR read through the compute unit (`RegisterAccess(cu).read_vgpr(reg,
lane)`, and `read_vgpr_region(reg, 1, mask).lanes()` on the lanes of a non-empty mask): the wave's
lane values when it owns `reg`, else 0 (no owner, `vgpr_owner_for_range`; single-wave assumption,
module doc). A byte mask clears the bytes outside it and the bodies keep only bytes inside it, so
the unmasked value serves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1995-2009 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:756-776 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:140-148 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2607-2615 @ e74d2436 -/
def dsCuLanesP (c : WaveConfig) (reg : Nat) : Rd (Nat → BitVec 32) :=
  if ownsVgpr c reg 1 then readVgprLanesP reg (List.range c.lanes) else pure fun _ => 0

/-- The DS payload of the registers `regs` on the lanes of `mask`: dword `r` of lane `l` at byte
`(l * regs.length + r) * 4`, 0 on the other lanes; `wf_size * 4 * regs.length` bytes. This is
the bodies' per-lane `read_vgpr` loop into zeroed `store_data`. The region stores read the wave's
region and `copy_dwords_lane_major` it when the wave owns it whole, which reads the same
values, and otherwise run the same per-lane loop.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:32-58 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:399-434 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:791-828 @ e74d2436 -/
def dsPayloadP (c : WaveConfig) (regs : List Nat) (mask : BitVec 64) : Rd (Array (BitVec 8)) := do
  let vs ← regs.mapM (dsCuLanesP c)
  pure (laneMajorBytes c.lanes regs.length mask fun r l => (vs.getD r fun _ => 0) l)

/-- The sub-dword store payload: bytes `shift .. shift + n` of register `reg` for each lane of
`mask` at byte `l * n`, 0 on the other lanes (`read_vgpr(reg, lane, byte_mask)`, then `>> 16`
for the `d16_hi` forms).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:830-882 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2508-2562 @ e74d2436 -/
def dsBytePayloadP (c : WaveConfig) (reg shift n : Nat) (mask : BitVec 64) :
    Rd (Array (BitVec 8)) := do
  let v ← dsCuLanesP c reg
  pure ((List.range c.lanes).flatMap fun l =>
    if mask.getLsbD l then ((le32 (v l)).drop shift).take n else List.replicate n 0).toArray

/-! ## Two addresses -/

/-- The read phase of the two-address forms: EXEC, the LDS base, and the ADDR VGPR
`vgpr_alloc().base + addr` through the compute unit (`dsCuLanesP`; no `ds_source_vgpr`). The
workgroup and wave ids are not read (0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:436-494 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1293-1336 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1599-1642 @ e74d2436 -/
def ds2InputsP (c : WaveConfig) (i : DsFields) : Rd DsInputs := do
  let exec ← execMaskP c
  let base ← get64 .ldsBase
  let a ← dsCuLanesP c i.addr
  pure { exec, lanes := c.lanes, ldsBase := base.setWidth 32, wgId := 0, wfId := 0, addr := a }

/-- The two addresses: lane and EXEC masks, and for every EXEC lane `per_lane_addr` at
`offset0 * scale` and, when `second`, `ds2_per_lane_addr` at `offset1 * scale` (`scale`: 4 or 8
for the element, 256 or 512 for `st64`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:436-494 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1293-1336 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1599-1642 @ e74d2436 -/
def ds2Addresses (i : DsFields) (scale : Nat) (second : Bool) (inp : DsInputs) (d : VectorReq) :
    VectorReq :=
  let addrAt (o : Nat) (l : Fin 64) : BitVec 64 :=
    dsAddress inp.ldsBase (inp.addr l) (BitVec.ofNat 32 (o % 256 * scale))
  { d with
    laneMask := inp.exec, execMask := inp.exec
    perLaneAddr := Vector.ofFn fun l =>
      if l.val < inp.lanes && inp.exec.getLsbD l then addrAt i.offset0 l else d.perLaneAddr[l]
    ds2PerLaneAddr := Vector.ofFn fun l =>
      if second && l.val < inp.lanes && inp.exec.getLsbD l then addrAt i.offset1 l
      else d.ds2PerLaneAddr[l] }

/-- `uses_data1`: the second address and datum are used when the offsets differ.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds.h:204 @ e74d2436 -/
def dsUsesData1 (i : DsFields) : Bool := i.offset0 % 256 != i.offset1 % 256

/-! ## M0 forms -/

/-- The read phase of the M0 forms: EXEC, the LDS base and the workgroup and wave ids (no ADDR
VGPR; `addr` is 0). The bodies read M0 themselves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:778-828 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3663-3690 @ e74d2436 -/
def dsM0InputsP (c : WaveConfig) : Rd DsInputs := do
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let base ← get64 .ldsBase
  pure { exec, lanes := c.lanes, ldsBase := base.setWidth 32, wgId := wg.toNat, wfId := wf.toNat,
         addr := fun _ => 0 }

/-- The `*_addtid_b32` addresses: lane and EXEC masks, workgroup and wave ids, and for every EXEC
lane the zero-extended 32-bit sum `((M0 + offset) & 0xffff) + 4 * lane + lds_base`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:789-805 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3583-3599 @ e74d2436 -/
def dsAddtidAddresses (i : DsFields) (m0 : BitVec 32) (inp : DsInputs) (d : VectorReq) :
    VectorReq :=
  let offset : BitVec 32 := BitVec.ofNat 32 ((i.offset1 % 256) * 256 + i.offset0 % 256)
  let byteBase := (m0 + offset) &&& 0xffff
  { d with
    laneMask := inp.exec, execMask := inp.exec, wgId := inp.wgId, wfId := inp.wfId
    perLaneAddr := Vector.ofFn fun l =>
      if l.val < inp.lanes && inp.exec.getLsbD l then
        (byteBase + BitVec.ofNat 32 (l.val * 4) + inp.ldsBase).setWidth 64
      else d.perLaneAddr[l] }

/-- The `ds_append` / `ds_consume` address: lane and EXEC masks, workgroup and wave ids, and the
64-bit sum `lds_base + M0 + offset` for every EXEC lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3676-3688 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3705-3717 @ e74d2436 -/
def dsAppendAddresses (i : DsFields) (m0 : BitVec 32) (inp : DsInputs) (d : VectorReq) :
    VectorReq :=
  let a : BitVec 64 := inp.ldsBase.setWidth 64 + m0.setWidth 64 +
    BitVec.ofNat 64 ((i.offset1 % 256) * 256 + i.offset0 % 256)
  { d with
    laneMask := inp.exec, execMask := inp.exec, wgId := inp.wgId, wfId := inp.wfId
    perLaneAddr := Vector.ofFn fun l =>
      if l.val < inp.lanes && inp.exec.getLsbD l then a else d.perLaneAddr[l] }

/-- The `ds_condxchg32_rtn_b64` rewrite: every lane of the wave, EXEC or not, moves to
`lds_base + ((addr - lds_base) & 0xfff8)` (64-bit arithmetic).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3551-3554 @ e74d2436 -/
def dsCondxchgAddresses (lanes : Nat) (base : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with
    perLaneAddr := Vector.ofFn fun l =>
      if l.val < lanes then base.setWidth 64 + ((d.perLaneAddr[l] - base.setWidth 64) &&& 0xfff8)
      else d.perLaneAddr[l] }

/-! ## Floating-point atomic fields -/

/-- `Wavefront::fp_denorm_mode_f32`: MODE bits 4-5.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:713 @ e74d2436 -/
def fpDenormModeF32 (mode : BitVec 32) : Nat := ((mode >>> 4) &&& 3).toNat

/-- `Wavefront::fp_denorm_mode_f16_f64`: MODE bits 6-7.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:714 @ e74d2436 -/
def fpDenormModeF16F64 (mode : BitVec 32) : Nat := ((mode >>> 6) &&& 3).toNat

/-- The integer, bitwise and exchange DS forms set no floating-point field.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:32-58 @ e74d2436 -/
def dsFpNone (_mode : BitVec 32) (d : VectorReq) : VectorReq := d

/-- `ds_cmpst_f32`, `ds_cmpst_rtn_f32`: both denorm modes from FP32 MODE, no legacy min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:599-602 @ e74d2436 -/
def dsFpCmpF32 (mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with atomicDenormMode := fpDenormModeF32 mode, atomicLdsDenormMode := fpDenormModeF32 mode,
           atomicLegacyMinmax := false }

/-- `ds_min_f32`, `ds_max_f32` and their `rtn` forms: as `dsFpCmpF32`, and a signaling NaN wins.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:633-638 @ e74d2436 -/
def dsFpMinMaxF32 (mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { dsFpCmpF32 mode d with atomicMinmaxSnanWins := true }

/-- `ds_add_f32`, `ds_add_rtn_f32`: denorm mode 2 (unused by the LDS route), the LDS denorm mode
from FP32 MODE, no legacy min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:700-703 @ e74d2436 -/
def dsFpAddF32 (mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with atomicDenormMode := 2, atomicLdsDenormMode := fpDenormModeF32 mode,
           atomicLegacyMinmax := false }

/-- `ds_pk_add_f16`, `ds_pk_add_bf16` and their `rtn` forms: the packed denorm mode from
FP16/FP64 MODE.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:731-732 @ e74d2436 -/
def dsFpPk (mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with packedDenormMode := fpDenormModeF16F64 mode }

/-- `ds_cmpst_f64`, `ds_cmpst_rtn_f64`: both denorm modes from FP16/FP64 MODE, no legacy min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2412-2415 @ e74d2436 -/
def dsFpCmpF64 (mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with atomicDenormMode := fpDenormModeF16F64 mode,
           atomicLdsDenormMode := fpDenormModeF16F64 mode, atomicLegacyMinmax := false }

/-- `ds_min_f64`, `ds_max_f64` and their `rtn` forms: denorm mode 3, the LDS denorm mode from
FP16/FP64 MODE, no legacy min/max, and a signaling NaN wins.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2451-2455 @ e74d2436 -/
def dsFpMinMaxF64 (mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with atomicDenormMode := 3, atomicLdsDenormMode := fpDenormModeF16F64 mode,
           atomicLegacyMinmax := false, atomicMinmaxSnanWins := true }

/-- `ds_add_f64`, `ds_add_rtn_f64`: both denorm modes 3, no legacy min/max (MODE is not read).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2685-2688 @ e74d2436 -/
def dsFpAddF64 (_mode : BitVec 32) (d : VectorReq) : VectorReq :=
  { d with atomicDenormMode := 3, atomicLdsDenormMode := 3, atomicLegacyMinmax := false }

end RjIsa.Glue.Mem
