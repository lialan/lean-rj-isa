-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.Request
import RjIsa.Glue.MemFlat

/-!
# cdna5 VGLOBAL, VFLAT and VSCRATCH bodies

The gfx1250 global, flat and scratch class bodies (`generated/cdna5/{vglobal,vflat,vscratch}_exec.cpp`)
as one generic body over a per-class descriptor (`Spec`, the tables in
`RjIsa.Mem.Cdna5.FlatSpec`). Every body fills the request's fixed fields (element size and count,
load or store, wait counter, `mtype_from_flags_gfx12(scope, th)`, `non_temporal = 0`, the class
flags), runs the segment's address calculation and then its shape's data part:

* **Addresses.** `flat_global_calculate_addresses` for VGLOBAL (`decode_flat_private = false`)
  and VFLAT (`true`), `flat_calculate_addresses(VscratchMachineInst)` for VSCRATCH, the inline
  base-plus-lane-id addresses of the `ADDTID` forms (`globalAddressesP`, `scratchAddressesP`,
  `addtidAddressesP`). SADDR is `NULL` (124) or read through `read_sreg64_operand` /
  `read_sreg_m0_operand`; selectors past M0 report `UnimplementedInstruction` and, like a SADDR
  that does not resolve, reject the request (`reject_vector_memory_access`). A VGLOBAL transpose
  load runs with every wave32 lane on a nonzero EXEC and skips the address phase on EXEC 0.
* **Private FLAT addresses.** gfx1250 encodes the lane in the address (`FlatPrivateLayout::
  EncodedLane`): with a nonzero scratch lane size, an address whose lane-free part lies within
  4 GiB above the scratch base is swizzled into the dword-interleaved backing of the lane in bits
  56:52 (`encodedLaneTranslate`). The scratch lane size is a wave field outside the read
  locations (`Env.scratchLaneSize`); a VFLAT form reads it from the state (`Spec.form`).
* **Data.** Stores of a dword or more copy a register region lane-major
  (`copy_dwords_lane_major`, `storeDataP`), sub-dword stores the low bytes of one register
  (`subDwordStoreDataP`), atomics and `ADDTID` stores read register by register through the
  compute unit (`atomicDataP`). The block forms capture M0 as the dword mask
  (`setBlockDwordMask`) and a block store reads each enabled dword's register, the wave's VGPR 0
  when the register is outside its block (`blockStoreDataP`).
* **Async LDS.** The async loads (and the cluster multicast loads) record each EXEC lane's LDS
  destination (`asyncLdsLaneAddress`); the async stores record each lane's LDS source and copy
  its bytes from the LDS (`asyncLdsLaneSource`, `Env.ldsByte`). The LDS bytes are CU memory, not
  a read location: the register-level form runs with an all-zero LDS, which does not change its
  register effect (`Spec.form`), and the O1 replay passes the record's LDS image.

Register indices are relative to the wave's VGPR allocation (`RjIsa.Mem.Request`); a field's
register is the field plus 256 times the MSB bank of its role (VADDR `Src0`, VSRC `Src1`, VDST
`Dst`, for every class of the three encodings).
-/

namespace RjIsa.Mem.Cdna5.Flat

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Glue.Mem
open RjIsa.Operand.Cdna5 (resolvedVgprOffsetP)

/-! ## Encoding fields -/

/-- The fields of a VGLOBAL, VFLAT or VSCRATCH instruction (one layout for the three).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:151-206 @ e74d2436 -/
structure Fields where
  saddr : Nat
  vdst : Nat
  scaleOffset : Bool
  sve : Bool
  scope : Nat
  th : Nat
  vsrc : Nat
  vaddr : Nat
  ioffset : Nat
  deriving Repr, DecidableEq

/-- The fields of an instruction's words (word 0 bits 0-31, word 1 bits 32-63, word 2 bits
64-95).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:151-206 @ e74d2436 -/
def Fields.ofWords (w : Array (BitVec 32)) : Fields :=
  let w0 := (w.getD 0 0).toNat
  let w1 := (w.getD 1 0).toNat
  let w2 := (w.getD 2 0).toNat
  { saddr := w0 % 128, vdst := w1 % 256, scaleOffset := (w1 / 2 ^ 16) % 2 == 1,
    sve := (w1 / 2 ^ 17) % 2 == 1, scope := (w1 / 2 ^ 18) % 4, th := (w1 / 2 ^ 20) % 8,
    vsrc := (w1 / 2 ^ 23) % 256, vaddr := w2 % 256, ioffset := w2 / 2 ^ 8 }

/-- `signed_ioffset`: the 24-bit immediate sign-extended.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.h:39 @ e74d2436 -/
def signedIoffset (f : Fields) : BitVec 64 := (BitVec.ofNat 24 f.ioffset).signExtend 64

/-- `mtype_from_flags_gfx12`: `TH_NT` (1) is non-temporal, otherwise the scope decides.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx12_cache_flags.h:132-134 @ e74d2436 -/
def mtypeFromFlagsGfx12 (scope th : Nat) : Mtype := mtypeFromScopeNt scope (th == 1)

/-- `gfx12_atomic_returns`: TH bit 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx12_cache_flags.h:137-139 @ e74d2436 -/
def atomicReturns (th : Nat) : Bool := th % 2 == 1

/-- `has_saddr`: SADDR is not `NULL`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:38 @ e74d2436 -/
def hasSaddr (f : Fields) : Bool := f.saddr != Sel.modernNull

/-! ## Operand reads -/

/-- `Isa::resolved_vgpr_offset(wf, OPR_VGPR, field, role)`: the field plus 256 times the role's
MSB bank (an `OPR_VGPR` field always resolves).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:65-69 @ e74d2436 -/
def vgprP (field : Nat) (role : VgprMsbRole) : Rd Nat :=
  (·.getD 0) <$> resolvedVgprOffsetP .vgpr field role

/-- `read_sreg_m0_operand`: a selector up to M0 through `try_read_scalar_selector`; past it the
read reports `UnimplementedInstruction` and fails.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:42-51 @ e74d2436 -/
def readSregM0OperandP (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 32) × List Write) :=
  if sel ≤ Sel.modernM0 then (·, []) <$> tryReadScalarSelectorP c sel
  else pure (none, [.error .unimplementedInstruction])

/-- `read_sreg64_operand`: a selector up to `NULL` through `try_read_scalar_selector64`, others
as two `read_sreg_m0_operand` dwords (both read).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:53-63 @ e74d2436 -/
def readSreg64OperandP (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 64) × List Write) :=
  if sel ≤ Sel.modernNull then (·, []) <$> tryReadScalarSelector64P c sel
  else do
    let (lo, e1) ← readSregM0OperandP c sel
    let (hi, e2) ← readSregM0OperandP c (sel + 1)
    pure ((match lo, hi with
      | some l, some h => some (pack h l)
      | _, _ => none), e1 ++ e2)

/-! ## Requests -/

/-- `reject_vector_memory_access` on a gfx1250 request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:728-731 @ e74d2436 -/
def reject (d : VectorReq) : VectorReq :=
  { d with toVectorReq := rejectVectorMemoryAccess d.toVectorReq }

/-- `init_vector_mem_state`: both masks the lane-masked EXEC, the wave size and ids.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:71-78 @ e74d2436 -/
def initP (c : WaveConfig) (d : VectorReq) : Rd VectorReq := do
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  pure { d with laneMask := exec, execMask := exec, wfSize := c.lanes, wgId := wg.toNat,
                wfId := wf.toNat }

/-- Whether lane `l` is one of the wave's lanes in `exec`. -/
def active (c : WaveConfig) (exec : BitVec 64) (l : Nat) : Bool := l < c.lanes && exec.getLsbD l

/-- `wave32_exec_all_if_nonzero`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:76-78 @ e74d2436 -/
def wave32ExecAllIfNonzero (exec : BitVec 64) : BitVec 64 := if exec != 0 then 0xffffffff else 0

/-- `translate_flat_address` in the `EncodedLane` layout (gfx1250) without a segment offset: with
a nonzero scratch lane size, the lane-free part of `addr` (lane in bits 56:52 on wave32, 56:51
on wave64) within 4 GiB above the lane-free scratch base is private byte `offset` of that lane,
swizzled from the full scratch base; otherwise `none` (the address is unchanged).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/flat_address.h:59-95 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/flat_address.h:35-38 @ e74d2436 -/
def encodedLaneTranslate (lanes : Nat) (laneSize : BitVec 32) (scratchBase addr : BitVec 64) :
    Option (BitVec 64) :=
  if laneSize == 0 then none
  else
    let shift := if lanes == 64 then 51 else 52
    let mask : BitVec 64 := BitVec.ofNat 64 ((lanes - 1) * 2 ^ shift)
    let base := scratchBase &&& ~~~mask
    let without := addr &&& ~~~mask
    if without.toNat < base.toNat || without.toNat - base.toNat > 0xFFFFFFFF then none
    else
      let offset := BitVec.ofNat 64 ((without.toNat - base.toNat) % 2 ^ 32)
      let lane := (addr &&& mask).toNat / 2 ^ shift
      some (scratchLaneAddress scratchBase offset lane lanes)

/-- The wave state a body reads outside the read locations: the scratch lane size (the private
FLAT translation) and the LDS bytes by absolute address (the async stores' source). -/
structure Env where
  scratchLaneSize : BitVec 32 := 0
  ldsByte : Nat → BitVec 8 := fun _ => 0

/-- `flat_global_calculate_addresses` (`flat` is `decode_flat_private`: VFLAT): EXEC, the
transpose rule of VGLOBAL, SADDR, the VADDR region (one register with SADDR, two without) and
each EXEC lane's address `saddr + vaddr + ioffset`, where with SADDR the VGPR is a signed 32-bit
offset, scaled by the access size under `scale_offset`; VFLAT translates private addresses
(`encodedLaneTranslate`) and marks their lanes as scratch lanes. The writes are the SADDR read's
errors.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:109-180 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:31-36 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:240-248 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/flat_address.h:97-100 @ e74d2436 -/
def globalAddressesP (c : WaveConfig) (env : Env) (f : Fields) (flat : Bool) (d : VectorReq) :
    Rd (VectorReq × List Write) := do
  let d ← initP c d
  let d := if !flat && d.transpose != 0 then
      { d with execMask := wave32ExecAllIfNonzero d.execMask,
               laneMask := wave32ExecAllIfNonzero d.execMask }
    else d
  if d.transpose != 0 && d.execMask == 0 then return (d, [])
  let exec := d.execMask
  let present := hasSaddr f
  let (saddr?, errs) ← if present then readSreg64OperandP c f.saddr else pure (some 0, [])
  match saddr? with
  | none => pure (reject d, errs)
  | some sv =>
    let scale := if present && f.scaleOffset then d.elemSize * d.numElems else 1
    let vbase ← vgprP f.vaddr .src0
    let v0 ← regionLanesP c vbase (if present then 1 else 2) exec 0
    let v1 ← if present then pure fun _ => 0 else regionLanesP c vbase 2 exec 1
    let sb ← if flat then flatScratchP c else pure 0
    let addr (l : Nat) : BitVec 64 :=
      let va := if present then (v0 l).signExtend 64 * BitVec.ofNat 64 scale
        else pack (v1 l) (v0 l)
      sv + va + signedIoffset f
    let tr (l : Nat) : Option (BitVec 64) :=
      if flat then encodedLaneTranslate c.lanes env.scratchLaneSize sb (addr l) else none
    let priv : BitVec 64 := (List.range c.lanes).foldl (fun m l =>
      if active c exec l && (tr l).isSome then m ||| BitVec.twoPow 64 l else m) 0
    let d := if priv != 0 then
        { d with scratchSwizzle := true, requiresScratchBacking := true,
                 scratchAddrStride := c.lanes * 4, scratchLaneMask := d.scratchLaneMask ||| priv }
      else d
    let addrs := Vector.ofFn fun (l : Fin 64) =>
      if active c exec l.val then (tr l.val).getD (addr l.val) else d.perLaneAddr[l]
    pure ({ d with perLaneAddr := addrs }, errs)

/-- `flat_calculate_addresses(VscratchMachineInst)`: SADDR (`read_sreg_m0_operand`, signed), the
VADDR register when SVE (signed, scaled under `scale_offset`), every EXEC lane a scratch lane
and its private offset `vaddr + saddr + ioffset` swizzled from FLAT_SCRATCH
(`scratch_base`). The writes are the SADDR read's errors.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:288-339 @ e74d2436 -/
def scratchAddressesP (c : WaveConfig) (f : Fields) (d : VectorReq) :
    Rd (VectorReq × List Write) := do
  let d ← initP c d
  let exec := d.execMask
  let sb ← flatScratchP c
  let (s?, errs) ← if hasSaddr f then
      (fun (v, e) => (v.map (·.signExtend 64), e)) <$> readSregM0OperandP c f.saddr
    else pure (some 0, [])
  match s? with
  | none => pure (reject d, errs)
  | some sv =>
    let scale := if f.scaleOffset then d.elemSize * d.numElems else 1
    let vbase ← if f.sve then vgprP f.vaddr .src0 else pure 0
    let v0 ← if f.sve then regionLanesP c vbase 1 exec 0 else pure fun _ => 0
    let po (l : Nat) : BitVec 64 :=
      (if f.sve then (v0 l).signExtend 64 * BitVec.ofNat 64 scale else 0) + sv + signedIoffset f
    let d := { d with scratchSwizzle := true, requiresScratchBacking := true,
                      scratchLaneMask := exec, scratchAddrStride := c.lanes * 4 }
    let addrs := Vector.ofFn fun (l : Fin 64) =>
      if active c exec l.val then scratchLaneAddress sb (po l.val) l.val c.lanes
      else d.perLaneAddr[l]
    pure ({ d with perLaneAddr := addrs }, errs)

/-- The `ADDTID` addresses: the inline `init_vector_mem_state`, SADDR as a 64-bit scalar operand
(`RegisterAccess::read_scalar64`) and each EXEC lane's `saddr + ioffset + 4 * lane`. The writes
are the operand read's.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:469-485 @ e74d2436 -/
def addtidAddressesP (c : WaveConfig) (f : Fields) (d : VectorReq) :
    Rd (VectorReq × List Write) := do
  let d ← initP c d
  let exec := d.execMask
  let (base, errs) ← readScalar64P c (Opnd.reg .sreg 64 f.saddr)
  let addrs := Vector.ofFn fun (l : Fin 64) =>
    if active c exec l.val then base + signedIoffset f + BitVec.ofNat 64 (l.val * 4)
    else d.perLaneAddr[l]
  pure ({ d with perLaneAddr := addrs }, errs)

/-! ## Block transfers -/

/-- `kBlockDwordCount`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/block_memory.h:12 @ e74d2436 -/
def blockDwordCount : Nat := 32

/-- `VectorMemState::set_block_dword_mask`: a block transfer with dword mask `m` (M0), one element
mask per dword (the lane mask for an enabled dword, 0 otherwise), and no lane when `m` is 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:591-610 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/block_memory.h:16-18 @ e74d2436 -/
def setBlockDwordMask (d : VectorReq) (m : BitVec 32) : VectorReq :=
  { d with isBlockTransfer := true, blockDwordMask := m,
           elementLaneMasks := ((List.range blockDwordCount).map fun i =>
             if m.getLsbD i then d.laneMask else 0).toArray,
           laneMask := if m == 0 then 0 else d.laneMask }

/-- `RegisterAccess::block_store_source_vgpr`: the register when the wave owns it, else the
wave's VGPR 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1204-1206 @ e74d2436 -/
def blockStoreSource (c : WaveConfig) (reg : Nat) : Nat := if ownsVgpr c reg 1 then reg else 0

/-- The payload of a block store: for each enabled dword `i`, its source register
(`blockStoreSource (reg + i)`) read as a one-register region under the request's lane mask, at
byte `lane * 128 + i * 4` of the lanes of that mask; 0 elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1574-1593 @ e74d2436 -/
def blockStoreDataP (c : WaveConfig) (reg : Nat) (d : VectorReq) : Rd (Array (BitVec 8)) := do
  let mut regs : List (Nat → BitVec 32) := []
  for i in List.range blockDwordCount do
    if d.blockDwordMask.getLsbD i then
      regs := regs ++ [← regionLanesP c (blockStoreSource c (reg + i)) 1 d.laneMask 0]
    else
      regs := regs ++ [fun _ => 0]
  pure (laneMajorBytes c.lanes blockDwordCount d.laneMask fun r l => (regs.getD r fun _ => 0) l)

/-! ## Async LDS transfers -/

/-- The relative LDS address of an async lane: the 32-bit operand plus the immediate, wrapping
in 32 bits. -/
def asyncRelative (f : Fields) (v : BitVec 32) : Nat := (v + (signedIoffset f).setWidth 32).toNat

/-- `async_lds_lane_address`: the absolute LDS destination of a lane whose `size` bytes fit the
allocation, below `UINT32_MAX`; `kInvalidLdsAddress` otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:250-264 @ e74d2436 -/
def asyncLdsLaneAddress (f : Fields) (ldsBase ldsSize : Nat) (v : BitVec 32) (size : Nat) :
    BitVec 32 :=
  let rel := asyncRelative f v
  if rel + size > ldsSize then invalidLdsAddress
  else if ldsBase + rel ≥ 0xFFFFFFFF then invalidLdsAddress
  else BitVec.ofNat 32 (ldsBase + rel)

/-- `async_lds_lane_source`: the absolute LDS source of a lane and the leading bytes read from it
(those inside the allocation); `(kInvalidLdsAddress, 0)` when none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:266-286 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.h:60-63 @ e74d2436 -/
def asyncLdsLaneSource (f : Fields) (ldsBase ldsSize : Nat) (v : BitVec 32) (size : Nat) :
    BitVec 32 × Nat :=
  let rel := asyncRelative f v
  if rel ≥ ldsSize || size == 0 then (invalidLdsAddress, 0)
  else
    let bytes := min size (ldsSize - rel)
    if bytes == 0 || ldsBase + rel + bytes > 0xFFFFFFFF then (invalidLdsAddress, 0)
    else (BitVec.ofNat 32 (ldsBase + rel), bytes)

/-- The async load's LDS part: each EXEC lane's destination (`asyncLdsLaneAddress`) from its LDS
address register `reg`, read through the compute unit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1864-1876 @ e74d2436 -/
def asyncLoadLdsP (c : WaveConfig) (f : Fields) (reg size : Nat) (d : VectorReq) :
    Rd VectorReq := do
  let exec ← execMaskP c
  let v ← cuVgprLanesP c reg
  let base ← get64 .ldsBase
  let lsize ← get64 .ldsSize
  let addrs := Vector.ofFn fun (l : Fin 64) =>
    if active c exec l.val then asyncLdsLaneAddress f base.toNat lsize.toNat (v l.val) size
    else d.perLaneLdsAddr[l]
  pure { d with perLaneLdsAddr := addrs }

/-- The async store's LDS part: each EXEC lane's source and byte count (`asyncLdsLaneSource`, the
other lanes keep `kInvalidLdsAddress` and 0) and the payload, `size` bytes per lane, the source's
leading bytes from the LDS (`Env.ldsByte`) and zeros after them.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1981-1999 @ e74d2436 -/
def asyncStoreLdsP (c : WaveConfig) (env : Env) (f : Fields) (reg size : Nat) (d : VectorReq) :
    Rd VectorReq := do
  let exec ← execMaskP c
  let v ← cuVgprLanesP c reg
  let base ← get64 .ldsBase
  let lsize ← get64 .ldsSize
  let src (l : Nat) := asyncLdsLaneSource f base.toNat lsize.toNat (v l) size
  let addrs := Vector.ofFn fun (l : Fin 64) =>
    if active c exec l.val then (src l.val).1 else d.perLaneLdsAddr[l]
  let counts := Vector.ofFn fun (l : Fin 64) =>
    if active c exec l.val then BitVec.ofNat 8 (src l.val).2 else d.perLaneLdsSrcBytes[l]
  let bytes := ((List.range c.lanes).flatMap fun l => (List.range size).map fun k =>
    if active c exec l && k < (src l).2 then env.ldsByte ((src l).1.toNat + k) else 0).toArray
  pure { d with perLaneLdsAddr := addrs, perLaneLdsSrcBytes := counts, storeData := bytes }

/-! ## Class descriptors -/

/-- The address calculation of a class: its encoding's segment. -/
inductive Seg where
  | global | flat | scratch
  deriving DecidableEq, Repr

/-- The body shape of a class (the part after the fixed fields and the addresses). -/
inductive Shape where
  /-- A load into VDST (plain, sign-extending, D16, transpose, monitor, cluster). -/
  | load
  /-- `*_LOAD_BLOCK`: a load with the M0 dword mask. -/
  | loadBlock
  /-- `GLOBAL_LOAD_ADDTID_B32`. -/
  | loadAddtid
  /-- An async (or cluster multicast) load into LDS of `size` bytes per lane. -/
  | asyncLoad (size : Nat)
  /-- A store of `dwords` data registers (`copy_dwords_lane_major`). -/
  | store (dwords : Nat)
  /-- A sub-dword store: the low `bytes` bytes of the data register shifted right by `shift`. -/
  | storeSub (bytes shift : Nat)
  /-- `*_STORE_BLOCK`. -/
  | storeBlock
  /-- `GLOBAL_STORE_ADDTID_B32`. -/
  | storeAddtid
  /-- An async store from LDS of `size` bytes per lane. -/
  | asyncStore (size : Nat)
  /-- An atomic with `dwords` data registers per lane. -/
  | atomic (dwords : Nat)
  deriving DecidableEq, Repr

/-- A class: its name, segment, shape and the request fields its body sets beyond the ones every
body sets. -/
structure Spec where
  name : String
  seg : Seg
  shape : Shape
  elemSize : Nat
  numElems : Nat
  signExtend : Bool := false
  d16Lo : Bool := false
  d16Hi : Bool := false
  atomicOp : AtomicOp := .none
  /-- `atomic_legacy_minmax` (the FP atomics clear it). -/
  legacyMinmax : Bool := true
  transpose : Nat := 0
  /-- `request_force_l1_bypass` (the cluster loads). -/
  forceL1Bypass : Bool := false
  /-- `cluster_multicast` with `cluster_mcast_mask = M0 & 0xffff`. -/
  cluster : Bool := false
  deriving Repr

namespace Spec

/-- `is_load`: loads, and the atomics that return (`gfx12_atomic_returns`). -/
def isLoad (s : Spec) (th : Nat) : Bool :=
  match s.shape with
  | .load | .loadBlock | .loadAddtid | .asyncLoad _ => true
  | .atomic _ => atomicReturns th
  | _ => false

/-- `wait_counter_type`: `ASYNCCNT` for the async transfers, `LOADCNT` for the loads and the
returning atomics, `STORECNT` otherwise. -/
def waitCounter (s : Spec) (th : Nat) : RjIsa.WaitCounterType :=
  match s.shape with
  | .asyncLoad _ | .asyncStore _ => .asynccnt
  | _ => if s.isLoad th then .loadcnt else .storecnt

/-- The shapes that set `dst_reg_base` (VDST): the loads into VGPRs and the atomics. -/
def setsDst (s : Spec) : Bool :=
  match s.shape with
  | .load | .loadBlock | .loadAddtid | .atomic _ => true
  | _ => false

/-- The fields every body sets before its address calculation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:29-43 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1851-1863 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1967-1979 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:2162-2177 @ e74d2436 -/
def baseReq (s : Spec) (f : Fields) : VectorReq :=
  let lds := match s.shape with | .asyncLoad _ => true | _ => false
  let src := match s.shape with | .asyncStore _ => true | _ => false
  { VectorReq.init .global with
    elemSize := s.elemSize, numElems := s.numElems, isLoad := s.isLoad f.th,
    waitCounterType := s.waitCounter f.th, signExtend := s.signExtend, d16Lo := s.d16Lo,
    d16Hi := s.d16Hi, atomicOp := s.atomicOp, atomicLegacyMinmax := s.legacyMinmax,
    transpose := s.transpose, mtype := mtypeFromFlagsGfx12 f.scope f.th, nonTemporal := false,
    requestForceL1Bypass := s.forceL1Bypass, clusterMulticast := s.cluster,
    ldsDst := lds, ldsPerLaneAddr := lds || src, ldsSrc := src,
    perLaneLdsAddr := if src then Vector.replicate 64 invalidLdsAddress
      else Vector.replicate 64 0 }

/-- The transpose loads' EXEC check (`report_undefined_behavior` on a partial EXEC).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1680-1683 @ e74d2436 -/
def transposeEventsP (s : Spec) (c : WaveConfig) : Rd (List Event) :=
  if s.transpose == 0 then pure []
  else do
    let e ← execMaskP c
    pure (if e != 0 && e != BitVec.ofNat 64 (2 ^ c.lanes - 1) then
      [.undefinedBehavior "global transpose load requires a full or empty EXEC mask"] else [])

/-- A class body on the encoding fields: the fixed fields, VDST, the LDS window and M0 where the
shape reads them, the addresses, the data part; the request is handed over on the global
pipeline with the address reads' errors and the transpose diagnostic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:1546-1595 @ e74d2436 -/
def run (s : Spec) (env : Env) (c : WaveConfig) (f : Fields) : Rd Res := do
  let d := s.baseReq f
  let d ← if s.setsDst then (fun r => { d with dstRegBase := some r }) <$> vgprP f.vdst .dst
    else pure d
  let d ← match s.shape with
    | .asyncLoad _ => (fun b => { d with ldsBase := b.setWidth 32 }) <$> get64 .ldsBase
    | _ => pure d
  let d ← if s.cluster then (fun m => { d with clusterMcastMask := m &&& 0xffff }) <$> getCell .m0
    else pure d
  let evs ← s.transposeEventsP c
  let (d, errs) ← match s.shape, s.seg with
    | .loadAddtid, _ | .storeAddtid, _ => addtidAddressesP c f d
    | _, .scratch => scratchAddressesP c f d
    | _, .global => globalAddressesP c env f false d
    | _, .flat => globalAddressesP c env f true d
  let d ← match s.shape with
    | .loadBlock => setBlockDwordMask d <$> getCell .m0
    | .storeBlock => do
      let d := setBlockDwordMask d (← getCell .m0)
      let r ← vgprP f.vsrc .src1
      pure { d with storeData := ← blockStoreDataP c r d }
    | .store n => do
      let e ← execMaskP c
      let r ← vgprP f.vsrc .src1
      pure { d with storeData := ← storeDataP c r n e }
    | .storeSub b sh => do
      let e ← execMaskP c
      let r ← vgprP f.vsrc .src1
      pure { d with storeData := ← subDwordStoreDataP c r b sh e }
    | .atomic n => do
      let e ← execMaskP c
      let r ← vgprP f.vsrc .src1
      pure { d with storeData := ← atomicDataP c r n e }
    | .storeAddtid => do
      let e ← execMaskP c
      let r ← vgprP f.vsrc .src1
      pure { d with storeData := ← atomicDataP c r 1 e }
    | .asyncLoad n => do asyncLoadLdsP c f (← vgprP f.vdst .dst) n d
    | .asyncStore n => do asyncStoreLdsP c env f (← vgprP f.vsrc .src1) n d
    | .load | .loadAddtid => pure d
  pure { result := { writes := errs, events := evs }, req := some (.global d) }

/-- The class body with the outside state `env`. -/
def body (s : Spec) (env : Env) : WaveConfig → Inst → Body :=
  fun c i => liftRd (s.run env c (Fields.ofWords i.words))

/-- Whether the body reads state outside the read locations: VFLAT the scratch lane size, the
async stores the LDS bytes. -/
def needsEnv (s : Spec) : Bool :=
  s.seg == .flat || (match s.shape with | .asyncStore _ => true | _ => false)

/-- The form of a class. A body that reads no outside state is a memory form: not VALU, not
SALU, its kernel the body at register level (`Body.toBody`), as `RjIsa.Mem.Cdna5.memForm` builds
it. VFLAT runs on the whole state, reading the scratch lane size from it. An async store runs
at register level with an all-zero LDS (it writes no register, so its register effect does not
depend on the LDS); its payload is LDS bytes, outside the read locations. -/
def form (s : Spec) : Form :=
  if s.seg == .flat then
    { name := s.name, isValu := false, isSalu := false,
      kernel := .full fun c i st =>
        runBody (Body.toBody (s.body { scratchLaneSize := st.scratch.laneSize } c i)) st }
  else
    { name := s.name, isValu := false, isSalu := false,
      kernel := .body fun c i => Body.toBody (s.body {} c i) }

end Spec

end RjIsa.Mem.Cdna5.Flat
