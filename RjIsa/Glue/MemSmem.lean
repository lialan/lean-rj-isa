-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemScalar
import RjIsa.Glue.MemVector

/-!
# Memory glue: SMEM addresses (U-ADDR SMEM)

`smem_calculate_address` (cdna4 passes `check_negative_offset = true`) with the scalar-buffer path
(`scalar_buffer_address`, `scalar_buffer_load_mask`): the address of a scalar request, or `none`
when the base, the register offset or the buffer's record count does not resolve (the body then
hands over no request). The negative-offset check only reports an undefined-behavior diagnostic
(`report_undefined_behavior`); `smemNegativeOffsetUbP` computes it for the bodies' events.

The stores and atomics also read their SDATA range: `scalarStoreDataP` fills the request's store
data, and `scalarWriteRangeP` (`scalar_write_range`) turns an atomic's data range into its
destination.

The encoding fields are `RjIsa.Mem.SmemFields` (`RjIsa/Mem/Fields.lean`).
-/

namespace RjIsa.Glue.Mem

open RjIsa.Operand RjIsa.Mem

/-- `smem_is_buffer_load_op`, `gfx9_smem_is_buffer_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:83-88 @ e74d2436 -/
def gfx9SmemIsBufferOp (op : Nat) : Bool :=
  (8 ≤ op && op ≤ 12) || (24 ≤ op && op ≤ 26) || (64 ≤ op && op ≤ 76) || (96 ≤ op && op ≤ 108)

/-- `smem_is_scratch_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:97-99 @ e74d2436 -/
def smemIsScratchOp (op : Nat) : Bool := (5 ≤ op && op ≤ 7) || (21 ≤ op && op ≤ 23)

/-- `scalar_buffer_load_mask`: bit `i` for each of the `num_dwords` dwords whose first byte
`offset + 4 i` is in `[0, bound)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:35-46 @ e74d2436 -/
def scalarBufferLoadMask (numDwords : Nat) (offset : Int) (bound : Nat) : BitVec 16 :=
  (List.range numDwords).foldl (fun m (i : Nat) =>
    let part := offset + 4 * (i : Int)
    if 0 ≤ part && part.toNat < bound then m ||| BitVec.twoPow 16 i else m) 0

/-- `scalar_buffer_address`: the record count from the descriptor's third dword, the dword mask
of the access, the canonical address with the low `alignMask` bits cleared, and an atomic's
all-or-nothing mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:62-80 @ e74d2436 -/
def scalarBufferAddressP (c : WaveConfig) (selector : Nat) (base : BitVec 64) (offset : BitVec 64)
    (d : ScalarReq) (alignMask sizeAlignMask : BitVec 64) : Rd (Option (BitVec 64 × ScalarReq)) := do
  match ← tryReadScalarSelectorP c (selector + 2) with
  | none => pure none
  | some records =>
    let stride := (base >>> 48).toNat % 0x4000
    let bound := (BitVec.ofNat 64 (records.toNat * (if stride == 0 then 1 else stride))) &&&
      ~~~sizeAlignMask
    let mask := scalarBufferLoadMask d.numDwords offset.toInt bound.toNat
    let address := bufferVirtualAddress (base + offset) &&& ~~~alignMask
    let mask :=
      if d.atomicOp != .none then
        let element := BitVec.ofNat 16 (2 ^ d.numDwords - 1)
        let aligned := d.elemSize != 0 && address.toNat % d.elemSize == 0
        if mask == element || !aligned then element else 0
      else mask
    pure (some (address, { d with loadDwordMask := mask }))

/-- The SBASE selector: `sbase * 2`, or s0 for an SGPR pair past the rounded allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:116-120 @ e74d2436 -/
def smemBaseSelector (c : WaveConfig) (i : SmemFields) : Nat :=
  let sel0 := i.sbase * 2
  if sel0 ≤ Sel.sgprLast && exceedsRoundedSgprAllocation c sel0 2 then 0 else sel0

/-- `smem_calculate_address`: `SGPR[sbase*2] & ~3` (`smemBaseSelector`), plus the signed 21-bit
immediate when IMM, plus the register offset (SOFFSET when SOE, else `OFFSET[6:0]` when not IMM;
times 64 for `s_scratch_*`), both with the low two bits cleared; buffer ops go through
`scalar_buffer_address`. `none` when a read does not resolve.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:110-168 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:19-22 @ e74d2436 -/
def smemCalculateAddressP (c : WaveConfig) (i : SmemFields) (d : ScalarReq) :
    Rd (Option (BitVec 64) × ScalarReq) := do
  let baseSel := smemBaseSelector c i
  match ← tryReadScalarSelector64P c baseSel with
  | none => pure (none, d)
  | some base =>
    let base := base &&& ~~~3
    let instOffset : BitVec 64 :=
      if i.imm != 0 then (BitVec.ofNat 21 i.offset).signExtend 64 else 0
    let reg? ← if i.soffsetEn != 0 || i.imm == 0 then
        tryReadScalarSelectorP c (if i.soffsetEn != 0 then i.soffset else i.offset % 128)
      else pure (some 0)
    match reg? with
    | none => pure (none, d)
    | some rv =>
      let reg : BitVec 64 := rv.setWidth 64
      let reg := if smemIsScratchOp i.op then reg * 64 else reg
      let instOffset := instOffset &&& ~~~3
      let reg := reg &&& ~~~3
      if gfx9SmemIsBufferOp i.op then
        match ← scalarBufferAddressP c baseSel base (instOffset + reg) d 3 3 with
        | none => pure (none, d)
        | some (a, d) => pure (some a, d)
      else pure (some (base + instOffset + reg), d)

/-- The reason of the negative-offset diagnostic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:148 @ e74d2436 -/
def smemNegativeOffset : String := "negative combined scalar-memory offset"

/-- The diagnostics of `smem_calculate_address` (cdna4: `check_negative_offset`): once SBASE and
the register offset resolve, a non-buffer access whose immediate (signed 21 bits when IMM) plus
register offset (zero-extended, times 64 for `s_scratch_*`), before the dword alignment, is
negative reports undefined behaviour once. The reads are those of `smemCalculateAddressP`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:121-149 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:19-22 @ e74d2436 -/
def smemNegativeOffsetUbP (c : WaveConfig) (i : SmemFields) : Rd (List Exec.Event) := do
  if gfx9SmemIsBufferOp i.op then return []
  match ← tryReadScalarSelector64P c (smemBaseSelector c i) with
  | none => pure []
  | some _ =>
    let instOffset : Int :=
      if i.imm != 0 then ((BitVec.ofNat 21 i.offset).signExtend 64).toInt else 0
    let reg? ← if i.soffsetEn != 0 || i.imm == 0 then
        tryReadScalarSelectorP c (if i.soffsetEn != 0 then i.soffset else i.offset % 128)
      else pure (some 0)
    match reg? with
    | none => pure []
    | some rv =>
      let reg : Int := (rv.toNat * (if smemIsScratchOp i.op then 64 else 1) : Nat)
      pure (if instOffset + reg < 0 then [.undefinedBehavior smemNegativeOffset] else [])

/-- `scalar_write_range`: a TTMP range the shader may not write becomes `DISCARD`; the atomics
apply it to their separately resolved data range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:135-142 @ e74d2436 -/
def scalarWriteRangeP (r : ScalarRange) : Rd ScalarRange :=
  if r.storage == .ttmp then do
    let w ← shaderCanWriteTtmpP
    pure (if w then r else { r with storage := .discard })
  else pure r

/-- Dwords `0 ..< k` of a scalar request's store data: `store_data[j] =
read_scalar_register(range, j)` for `j < n`; the others keep the initializer 0. Defined by
well-founded recursion, so it is irreducible and unification does not unroll the sixteen reads
(the proofs use its equations).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:314-316 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:205 @ e74d2436 -/
def scalarStoreWordsP (c : WaveConfig) (r : ScalarRange) (n : Nat) :
    Nat → Rd (Vector (BitVec 32) 16)
  | 0 => pure (Vector.replicate 16 0)
  | k + 1 => do
    let v ← scalarStoreWordsP c r n k
    if k < n then do
      let w ← readScalarRegisterP c r k
      pure (v.setIfInBounds k w)
    else pure v
termination_by k => k

/-- The store data of a scalar request: the first `n` dwords of the range, the rest 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:314-316 @ e74d2436 -/
def scalarStoreDataP (c : WaveConfig) (r : ScalarRange) (n : Nat) : Rd (Vector (BitVec 32) 16) :=
  scalarStoreWordsP c r n 16

end RjIsa.Glue.Mem
