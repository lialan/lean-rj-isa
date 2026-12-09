-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemVector

/-!
# Memory glue: DS addresses (U-ADDR DS)

`ds_calculate_addresses` for one address (the `offset1:offset0` byte offset): read phase
(`dsInputsP`: EXEC, LDS base, workgroup and wave ids, the ADDR VGPR) and pure address phase
(`dsAddresses`). The address of an active lane is `lds_base + u32(addr + offset)`
(`ds_address`). The ADDR VGPR outside the wave's VGPR allocation reads the allocation's first
register (`ds_source_vgpr`).

Not modeled (no cdna4 class body reaches them): GDS requests (`gds`, `gds_m0`: every cdna4 GDS
form reports `UnimplementedInstruction` before preparing a request), and the cdna4 LDS
transpose checks after the address calculation, which only log undefined-behavior diagnostics.
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- The DS encoding fields (`DsMachineInst`, cdna4). -/
structure DsFields where
  offset0 : Nat
  offset1 : Nat
  gds : Nat
  op : Nat
  acc : Nat
  addr : Nat
  data0 : Nat
  data1 : Nat
  vdst : Nat
  deriving Repr, Inhabited

/-- `Wavefront::ds_source_vgpr`: a register outside the VGPR allocation reads its first one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:559-561 @ e74d2436 -/
def dsSourceVgpr (c : WaveConfig) (reg : Nat) : Nat := if reg < c.numVgprs then reg else 0

/-- `ds_address`: the allocation base plus the 32-bit sum of the VGPR and the offset.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_allocation.h:12-14 @ e74d2436 -/
def dsAddress (base vgpr offset : BitVec 32) : BitVec 64 := base.setWidth 64 + (vgpr + offset).setWidth 64

/-- What `ds_calculate_addresses` reads. -/
structure DsInputs where
  exec : BitVec 64
  lanes : Nat
  ldsBase : BitVec 32
  wgId : Nat
  wfId : Nat
  /-- The ADDR VGPR's lanes (0 for an invalid or unobserved region). -/
  addr : Nat → BitVec 32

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

/-- `ds_calculate_addresses` (cdna4, a request without `gds`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:39-43 @ e74d2436 -/
def dsCalculateAddressesP (c : WaveConfig) (i : DsFields) (d : VectorReq) : Rd VectorReq :=
  (dsAddresses i · d) <$> dsInputsP c i

end RjIsa.Glue.Mem
