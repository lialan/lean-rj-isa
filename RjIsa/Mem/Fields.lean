-- SPDX-License-Identifier: MIT

/-!
# Memory address inputs

The data the memory glue (`RjIsa.Glue.Mem*`) works on, outside the glue's provenance scope:

* the encoding fields a memory body reads (`SmemFields`, `FlatFields`, `DsFields`,
  `MubufFields`): the cdna4 machine-instruction bitfields by name, as natural numbers;
* the values an address calculation reads (`FlatInputs`, `DsInputs`, `MubufInputs`): the result
  of its read phase, the argument of its pure address phase;
* the buffer-resource fields that shape a MUBUF address (`Gfx9BufferResource`).
-/

namespace RjIsa.Mem

/-- The SMEM encoding fields (`SmemMachineInst`, CDNA).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/machine_insts_cdna.h:36-49 @ e74d2436 -/
structure SmemFields where
  sbase : Nat
  sdata : Nat
  soffsetEn : Nat
  glc : Nat
  imm : Nat
  op : Nat
  offset : Nat
  soffset : Nat
  deriving Repr, Inhabited

/-- The FLAT encoding fields (`FlatMachineInst`, cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:104-119 @ e74d2436 -/
structure FlatFields where
  offset : Nat
  pad12 : Nat
  lds : Nat
  seg : Nat
  sc0 : Nat
  nt : Nat
  op : Nat
  sc1 : Nat
  addr : Nat
  data : Nat
  saddr : Nat
  acc : Nat
  vdst : Nat
  deriving Repr, Inhabited

/-- The DS encoding fields (`DsMachineInst`, cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:54-65 @ e74d2436 -/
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

/-- The MUBUF encoding fields (`MubufMachineInst`, cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:67-84 @ e74d2436 -/
structure MubufFields where
  offset : Nat
  offen : Nat
  idxen : Nat
  sc0 : Nat
  sc1 : Nat
  lds : Nat
  nt : Nat
  op : Nat
  vaddr : Nat
  vdata : Nat
  srsrc : Nat
  acc : Nat
  soffset : Nat
  deriving Repr, Inhabited

/-- What `flat_calculate_addresses` reads (`RjIsa.Glue.Mem.flatInputsP`). -/
structure FlatInputs where
  exec : BitVec 64
  lanes : Nat
  scratchBase : BitVec 64 := 0
  /-- The SADDR value (SCRATCH: 32-bit, zero-extended here; GLOBAL: 64-bit); `none` when SADDR
  does not resolve; 0 for SADDR = 0x7F. -/
  saddr : Option (BitVec 64) := some 0
  /-- The address VGPRs' lanes (0 when not read). -/
  v0 : Nat → BitVec 32 := fun _ => 0
  v1 : Nat → BitVec 32 := fun _ => 0
  privateBase : BitVec 64 := 0

/-- What `ds_calculate_addresses` reads (`RjIsa.Glue.Mem.dsInputsP`). -/
structure DsInputs where
  exec : BitVec 64
  lanes : Nat
  ldsBase : BitVec 32
  wgId : Nat
  wfId : Nat
  /-- The ADDR VGPR's lanes (0 for an invalid or unobserved region). -/
  addr : Nat → BitVec 32

/-- `Gfx9BufferResource`: the V# fields that shape the address.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:132-141 @ e74d2436 -/
structure Gfx9BufferResource where
  stride : Nat
  swizzleEnable : Bool
  addTidWhenIndexed : Bool
  dataFormat : Nat
  indexStride : Nat
  addTidEnable : Bool
  deriving Repr, Inhabited

/-- What `mubuf_calculate_addresses` reads (`RjIsa.Glue.Mem.mubufInputsP`); `words` or `soffset`
is `none` when it does not resolve. -/
structure MubufInputs where
  exec : BitVec 64
  lanes : Nat
  wgId : Nat
  wfId : Nat
  words : Option (Vector (BitVec 32) 4) := none
  soffset : Option (BitVec 32) := none
  index : Nat → BitVec 32 := fun _ => 0
  voffset : Nat → BitVec 32 := fun _ => 0

end RjIsa.Mem
