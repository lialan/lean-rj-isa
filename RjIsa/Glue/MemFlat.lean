-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemScalar
import RjIsa.Glue.MemVector

/-!
# Memory glue: FLAT/GLOBAL/SCRATCH addresses (U-ADDR FLAT)

`flat_calculate_addresses` in the cdna4 (`VectorEnable`) mode, split into a read phase
(`flatInputsP`: EXEC, FLAT_SCRATCH, the SADDR operand, the address VGPRs, the private aperture)
and a pure address phase (`flatAddresses`), so the request's lane masks and per-lane addresses
are functions of the values read (`RjIsa.Verify.MemAddr`). The encoding fields and the read-phase values are
`RjIsa.Mem.FlatFields` and `RjIsa.Mem.FlatInputs` (`RjIsa/Mem/Fields.lean`).

Segments (SEG): 1 SCRATCH, 2 GLOBAL, otherwise FLAT.
* SCRATCH: private offset `vaddr + saddr + offset` (VADDR when the encoding's LDS bit, the cdna4
  SVE, is set; SADDR sign-extended unless 0x7F), swizzled into the dword-interleaved scratch
  backing at FLAT_SCRATCH; every active lane is a scratch lane.
* GLOBAL: `saddr + zext(vaddr32) + offset` with SADDR, else `vaddr64 + offset`.
* FLAT: `vaddr64 + offset`; an address in the private aperture (its high dword equals the
  aperture base's) is swizzled like SCRATCH and marked a scratch lane
  (`capture_flat_private_address`, `translate_flat_address` in the interleaved layout).

The immediate is the signed 13-bit `OFFSET | PAD_12 << 12` for SCRATCH and GLOBAL and the
unsigned 12-bit `OFFSET` for FLAT. A SADDR operand that does not resolve rejects the request
(`reject_vector_memory_access`).

`check_private_lane` accepts every lane outside CDNA1/2 and RDNA1/2, and `flat_pointer32` is only
set on RDNA1 (`ComputeUnitCore::set_flat_pointer32`); the bodies are cdna4's, so both are fixed
here and the FLAT form refuses other families with a model gap. On cdna3/4 the address phase
therefore does not depend on the element size or count.

The data and LDS pieces of the FLAT bodies:
* `subDwordStoreDataP`: the payload of `FLAT_STORE_BYTE`/`_SHORT` and their `_D16_HI` forms;
* `atomicDataP`: the payload of a FLAT atomic, read one register and lane at a time through the
  compute unit (`RegisterAccess(cu).read_vgpr`, `cuVgprLanesP`), not as a region of the wave;
* `flatLdsOffset`: the LDS offset `(M0 & 0x3fffc) + sext13(offset)` of the `*_LOAD_LDS` forms;
* `modeDenormF32`, `modeDenormF16F64`: the MODE denormal fields some FP atomics copy.
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- The immediate offset: signed 13-bit for SCRATCH/GLOBAL, unsigned 12-bit for FLAT.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:115-137 @ e74d2436 -/
def flatOffset (i : FlatFields) : BitVec 64 :=
  if i.seg != 0 then (BitVec.ofNat 13 (i.offset % 4096 + (i.pad12 % 2) * 4096)).signExtend 64
  else BitVec.ofNat 64 (i.offset % 4096)

/-- `scratch_lane_address`: private byte `off` of `lane` in the dword-interleaved backing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/flat_address.h:35-38 @ e74d2436 -/
def scratchLaneAddress (base off : BitVec 64) (lane waveSize : Nat) : BitVec 64 :=
  base + (off / 4) * BitVec.ofNat 64 (waveSize * 4) + BitVec.ofNat 64 (lane * 4) + off % 4

/-- `translate_flat_address` in the interleaved layout without `flat_pointer32`: the private
offset of a generic address in the private aperture (high dword equal to the aperture base's,
which is not 0), or `none`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/flat_address.h:59-95 @ e74d2436 -/
def flatPrivateOffset (privateBase addr : BitVec 64) : Option (BitVec 64) :=
  let hi := hi32 privateBase
  if hi == 0 || hi32 addr != hi then none else some ((lo32 addr).setWidth 64)

/-- `add_private_scratch_lanes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:35-40 @ e74d2436 -/
def addPrivateScratchLanes (d : VectorReq) (waveSize : Nat) (lanes : BitVec 64) : VectorReq :=
  { d with scratchSwizzle := true, requiresScratchBacking := true,
           scratchAddrStride := waveSize * 4, scratchLaneMask := d.scratchLaneMask ||| lanes }

/-- The read phase: EXEC; for SCRATCH FLAT_SCRATCH, SADDR (`try_read_scalar_selector`) and the
VADDR region (one VGPR, when SVE); for GLOBAL SADDR (`try_read_scalar_selector64`) and one VGPR
with SADDR, two without; for FLAT two VGPRs and the private aperture base. A SADDR that does not
resolve stops the reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:107-114,139-247 @ e74d2436 -/
def flatInputsP (c : WaveConfig) (i : FlatFields) : Rd FlatInputs := do
  let exec ← execMaskP c
  let base : FlatInputs := { exec, lanes := c.lanes }
  if i.seg == 1 then
    let sb ← flatScratchP c
    let s? ← if i.saddr != 0x7F then (·.map (·.setWidth 64)) <$> tryReadScalarSelectorP c i.saddr
      else pure (some 0)
    match s? with
    | none => pure { base with scratchBase := sb, saddr := none }
    | some s =>
      let v0 ← if i.lds == 1 then regionLanesP c i.addr 1 exec 0 else pure fun _ => 0
      pure { base with scratchBase := sb, saddr := some s, v0 }
  else if i.seg == 2 then
    let s? ← if i.saddr != 0x7F then tryReadScalarSelector64P c i.saddr else pure (some 0)
    match s? with
    | none => pure { base with saddr := none }
    | some s =>
      let n := if i.saddr != 0x7F then 1 else 2
      let v0 ← regionLanesP c i.addr n exec 0
      let v1 ← if n == 2 then regionLanesP c i.addr 2 exec 1 else pure fun _ => 0
      pure { base with saddr := some s, v0, v1 }
  else
    let sb ← flatScratchP c
    let v0 ← regionLanesP c i.addr 2 exec 0
    let v1 ← regionLanesP c i.addr 2 exec 1
    let pb ← get64 .privateApertureBase
    pure { base with scratchBase := sb, v0, v1, privateBase := pb }

/-- Lane `l`'s address and whether it is a private (scratch) lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:139-247 @ e74d2436 -/
def flatLaneAddress (i : FlatFields) (inp : FlatInputs) (s : BitVec 64) (l : Nat) :
    BitVec 64 × Bool :=
  let off := flatOffset i
  if i.seg == 1 then
    -- `saddr_val` is the SADDR dword sign-extended (`static_cast<int32_t>`).
    let priv := (inp.v0 l).setWidth 64 + (s.setWidth 32).signExtend 64 + off
    (scratchLaneAddress inp.scratchBase priv l inp.lanes, true)
  else if i.seg == 2 then
    let vaddr := if i.saddr != 0x7F then (inp.v0 l).setWidth 64 else pack (inp.v1 l) (inp.v0 l)
    (s + vaddr + off, false)
  else
    let a := pack (inp.v1 l) (inp.v0 l) + off
    match flatPrivateOffset inp.privateBase a with
    | some p => (scratchLaneAddress inp.scratchBase p l inp.lanes, true)
    | none => (a, false)

/-- The lanes of `exec` among the first `lanes` whose address is private.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:82-93 @ e74d2436 -/
def flatScratchLanes (i : FlatFields) (inp : FlatInputs) (s : BitVec 64) : BitVec 64 :=
  (List.range inp.lanes).foldl (fun m l =>
    if inp.exec.getLsbD l && (flatLaneAddress i inp s l).2 then m ||| BitVec.twoPow 64 l else m) 0

/-- The address phase of `flat_calculate_addresses` on the values read: lane and EXEC masks,
wave size, the per-lane addresses of the EXEC lanes and the scratch layout (SCRATCH: all EXEC
lanes; FLAT: the private ones); a SADDR that did not resolve rejects the request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:107-247 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:82-93 @ e74d2436 -/
def flatAddresses (i : FlatFields) (inp : FlatInputs) (d : VectorReq) : VectorReq :=
  let d := { d with laneMask := inp.exec, execMask := inp.exec, wfSize := inp.lanes }
  match inp.saddr with
  | none => rejectVectorMemoryAccess d
  | some s =>
    let scratch := if i.seg == 1 then inp.exec else flatScratchLanes i inp s
    let d := if i.seg == 1 || scratch != 0 then addPrivateScratchLanes d inp.lanes scratch else d
    { d with perLaneAddr := Vector.ofFn fun l =>
        if l.val < inp.lanes && inp.exec.getLsbD l then (flatLaneAddress i inp s l).1
        else d.perLaneAddr[l] }

/-- `flat_calculate_addresses` (cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:24-27 @ e74d2436 -/
def flatCalculateAddressesP (c : WaveConfig) (i : FlatFields) (d : VectorReq) : Rd VectorReq :=
  (flatAddresses i · d) <$> flatInputsP c i

/-! ## Store and atomic data, LDS destination -/

/-- The payload of a sub-dword store: the data VGPR read as a one-register region under `exec`
(`regionLanesP`), then for each EXEC lane the low `bytes` bytes of its value shifted right by
`shift` (16 for the `_D16_HI` forms) at byte `lane * bytes`, 0 for the other lanes
(`store_data.resize(wf_size * bytes)`). The region's byte mask (`0x1`, `0x4`, `0x3`, `0xc`) keeps
exactly the bytes stored, so it does not change the payload.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:154-164,178-189 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:203-213,227-238 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:767-776 @ e74d2436 -/
def subDwordStoreDataP (c : WaveConfig) (reg bytes shift : Nat) (exec : BitVec 64) :
    Rd (Array (BitVec 8)) := do
  let v ← regionLanesP c reg 1 exec 0
  pure ((List.range c.lanes).flatMap fun l =>
    if exec.getLsbD l then (le32 (v l >>> shift)).take bytes
    else List.replicate bytes 0).toArray

/-- Every lane of `reg` as `RegisterAccess(cu).read_vgpr(reg, lane)` reads it: a one-register
region with a one-lane mask (always observed) through the compute unit, valid when the register
lies in its owner's block (`ComputeUnitCore::vgpr_owner_for_range`). The register indices of a
body are within the wave's own block (`vgpr_alloc().base` plus at most 511), so the owner is the
wave and the check is `ownsVgpr` per register, not per tuple.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1995-2009 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2271-2277 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2607-2615 @ e74d2436 -/
def cuVgprLanesP (c : WaveConfig) (reg : Nat) : Rd (Nat → BitVec 32) :=
  if ownsVgpr c reg 1 then readVgprLanesP reg (List.range c.lanes) else pure fun _ => 0

/-- The payload of a FLAT atomic: for each EXEC lane its `count` data VGPRs from `reg`, each read
on its own (`cuVgprLanesP`), little-endian at byte `(lane * count + k) * 4`; 0 for the other
lanes (`store_data.resize(wf_size * count * 4)`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:426-436 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:974-990 @ e74d2436 -/
def atomicDataP (c : WaveConfig) (reg count : Nat) (exec : BitVec 64) : Rd (Array (BitVec 8)) := do
  let mut regs : List (Nat → BitVec 32) := []
  for k in List.range count do
    regs := regs ++ [← cuVgprLanesP c (reg + k)]
  pure (laneMajorBytes c.lanes count exec fun r l => (regs.getD r fun _ => 0) l)

/-- The signed 13-bit immediate `OFFSET | PAD_12 << 12` as an integer.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1314 @ e74d2436 -/
def flatOffset13 (i : FlatFields) : Int :=
  (BitVec.ofNat 13 (i.offset % 4096 + (i.pad12 % 2) * 4096)).toInt

/-- The LDS offset of a `*_LOAD_LDS` form: `(M0 & 0x3fffc) + sext13(OFFSET | PAD_12 << 12)`,
relative to the LDS allocation base.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1314-1316 @ e74d2436 -/
def flatLdsOffset (i : FlatFields) (m0 : BitVec 32) : Int :=
  ((m0 &&& 0x3fffc).toNat : Int) + flatOffset13 i

/-- `fp_denorm_mode_f32`: MODE bits 4-5.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:669,713 @ e74d2436 -/
def modeDenormF32 (mode : BitVec 32) : Nat := ((mode >>> 4) &&& 3).toNat

/-- `fp_denorm_mode_f16_f64`: MODE bits 6-7.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:669,714 @ e74d2436 -/
def modeDenormF16F64 (mode : BitVec 32) : Nat := ((mode >>> 6) &&& 3).toNat

end RjIsa.Glue.Mem
