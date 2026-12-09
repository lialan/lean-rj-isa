-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common
import RjIsa.Perf.Mem

/-!
# FLAT bodies (cdna4)

Every MEM_FLAT class (FLAT/GLOBAL/SCRATCH by SEG, and the `GLOBAL_LOAD_LDS_*`/`SCRATCH_LOAD_LDS_*`
forms) sets the request's fields, calls `flat_calculate_addresses` (`flatCalculateAddressesP`)
and hands the request over. The classes differ only in the fields and the data they collect, so
each is one line on a shape body:

| shape | classes | what it adds |
|---|---|---|
| `flatLoad n` | `flat_load_dword`, `_dwordx2`-`_dwordx4` | `n` dwords to `vdst` |
| `flatLoadSub elem sext hi lo` | byte/short loads, their `_d16`/`_d16_hi` forms | one `elem`-byte element to `vdst`, sign extension, d16 half |
| `flatStore n` | `flat_store_dword`, `_dwordx2`-`_dwordx4` | `n` data dwords (region read) |
| `flatStoreSub elem shift` | `flat_store_byte`, `_short`, their `_d16_hi` forms | the low `elem` bytes of `data >> shift` |
| `flatAtomic op elem k fp` | `flat_atomic_*` | the atomic op, `is_load = SC0`, `k` data dwords read lane by lane, FP fields |
| `flatLoadLds elem n sext payload stride` | `*_load_lds_*` | an LDS destination at `M0 + offset` (`prepareLdsDestination`) |

Destination checks: a load (and a returning atomic, SC0 set) has the `vdst` operand, whose width
(bits / 32: 1 for the byte, short and d16 forms, `n` for `dwordxn`, `elem / 4` for an atomic)
`emptyMaskIfOutOfRange` checks; stores, non-returning atomics and the LDS forms have no VGPR
destination operand. The cdna4 qualification after the body (`qualifyCdna4MemoryDestination`)
sizes the destination as `destination_vgpr_count` (`max 1 ⌈bytes / 4⌉`, of one element
for an atomic), which is the same width for every form here; it skips stores, non-returning
atomics (`is_load` false) and the LDS forms (`lds_dst`).

The 64-bit FLAT atomics to private memory are rejected at issue (`memory_pipeline.cpp`), not by
the body: at the callback boundary their request is the ordinary one.

| class | form | body | shape |
|---|---|---|---|
| 1444 | `flat_load_ubyte` | `flatLoadUbyte` | `flatLoadSub` |
| 1445 | `flat_load_sbyte` | `flatLoadSbyte` | `flatLoadSub` |
| 1446 | `flat_load_ushort` | `flatLoadUshort` | `flatLoadSub` |
| 1447 | `flat_load_sshort` | `flatLoadSshort` | `flatLoadSub` |
| 1448 | `flat_load_dword` | `flatLoadDword` | `flatLoad` |
| 1449-1451 | `flat_load_dwordx2`-`x4` | `flatLoadDwordx2`-`x4` | `flatLoad` |
| 1452-1455 | `flat_store_byte`, `_byte_d16_hi`, `_short`, `_short_d16_hi` | `flatStoreByte`, ... | `flatStoreSub` |
| 1456 | `flat_store_dword` | `flatStoreDword` | `flatStore` |
| 1457-1459 | `flat_store_dwordx2`-`x4` | `flatStoreDwordx2`-`x4` | `flatStore` |
| 1460-1465 | `flat_load_{ubyte,sbyte,short}_d16{,_hi}` | `flatLoadUbyteD16`, ... | `flatLoadSub` |
| 1466-1484 | `flat_atomic_*` (32-bit, FP) | `flatAtomicSwap`, ... | `flatAtomic` |
| 1485-1497 | `flat_atomic_*_x2` | `flatAtomicSwapX2`, ... | `flatAtomic` |
| 1498-1504 | `global_load_lds_*` | `globalLoadLdsUbyte`, ... | `flatLoadLds` |
| 1505-1509 | `scratch_load_lds_*` | `scratchLoadLdsUbyte`, ... | `flatLoadLds` |
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-- The FLAT glue fixes the cdna4 private-lane check and `flat_pointer32` (`RjIsa.Glue.MemFlat`):
other families are a model gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_flat.h:44-51 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1087 @ e74d2436 -/
def flatFamilyGuard (c : WaveConfig) : BodyM Unit :=
  if c.family == .cdna4 || c.family == .cdna3 then pure ()
  else gap "FLAT address calculation is ported for CDNA3/4 only"

/-- The GFX940 Mtype and the non-temporal bit of a FLAT request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:96-97 @ e74d2436 -/
def flatCache (i : FlatFields) (d : VectorReq) : VectorReq :=
  { d with mtype := mtypeFromFlagsGfx940 (i.sc0 != 0) (i.sc1 != 0) (i.nt != 0),
           nonTemporal := i.nt != 0 }

/-- The FLAT load body: `n` dwords to `vdst` (AccVGPR with ACC), VMCNT, the addresses, the
request; with EXEC 0 when `vdst` is out of range (`emptyMaskIfOutOfRange`, the `vdst` operand is
`n` registers).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:88-100 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat.cpp:317-328 @ e74d2436 -/
def flatLoad (c : WaveConfig) (n : Nat) (i : FlatFields) : Body :=
  emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdst, n)] do
    flatFamilyGuard c
    let d := flatCache i { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := 4, numElems := n,
      isLoad := true, waitCounterType := .vmcnt }
    let d ← liftRd (flatCalculateAddressesP c i d)
    pure (vectorResult .global d)

/-- The FLAT store body: `n` dwords, VMCNT, the addresses, then the `data` VGPRs (AccVGPRs with
ACC) of the EXEC lanes as the lane-major payload.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:242-260 @ e74d2436 -/
def flatStore (c : WaveConfig) (n : Nat) (i : FlatFields) : Body := do
  flatFamilyGuard c
  let d := flatCache i { VectorReq.init .global with
    elemSize := 4, numElems := n, isLoad := false, waitCounterType := .vmcnt }
  let d ← liftRd (flatCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let data ← liftRd (storeDataP c (unifiedVgpr i.acc i.data) n exec)
  pure (vectorResult .global { d with storeData := data })

/-- The sub-dword FLAT load body: one `elem`-byte element to `vdst` (AccVGPR with ACC), with
`sign_extend` and the d16 half (`d16_hi`, `d16_lo`) as the class sets them, VMCNT, the addresses,
the request; with EXEC 0 when `vdst` (a 32-bit operand, one register) is out of range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:30-86 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:322-412 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat.cpp:17-28 @ e74d2436 -/
def flatLoadSub (c : WaveConfig) (elem : Nat) (sext d16Hi d16Lo : Bool) (i : FlatFields) : Body :=
  emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdst, 1)] do
    flatFamilyGuard c
    let d := flatCache i { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := elem, numElems := 1,
      isLoad := true, waitCounterType := .vmcnt, signExtend := sext, d16Hi, d16Lo }
    let d ← liftRd (flatCalculateAddressesP c i d)
    pure (vectorResult .global d)

/-- The sub-dword FLAT store body: one `elem`-byte element, VMCNT, the addresses, then the payload
of the `data` VGPR (AccVGPR with ACC) shifted right by `shift` (`subDwordStoreDataP`). The only
destination operand is memory.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:144-240 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat.cpp:630 @ e74d2436 -/
def flatStoreSub (c : WaveConfig) (elem shift : Nat) (i : FlatFields) : Body := do
  flatFamilyGuard c
  let d := flatCache i { VectorReq.init .global with
    elemSize := elem, numElems := 1, isLoad := false, waitCounterType := .vmcnt }
  let d ← liftRd (flatCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let data ← liftRd (subDwordStoreDataP c (unifiedVgpr i.acc i.data) elem shift exec)
  pure (vectorResult .global { d with storeData := data })

/-- The FLAT atomic body: one `elem`-byte element to `vdst` (AccVGPR with ACC), `is_load` = SC0
(a returning atomic), the operation `op`, the FP fields `fp` sets, VMCNT, the addresses, then
the `k` data VGPRs of the EXEC lanes (`atomicDataP`). With SC0 the constructor adds `vdst`
(`elem / 4` registers) to the destination operands, so EXEC is 0 when it is out of range;
without SC0 the only destination is memory.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:414-1300 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat.cpp:1682,1698,1706-1708 @ e74d2436 -/
def flatAtomic (c : WaveConfig) (op : AtomicOp) (elem k : Nat) (fp : Rd (VectorReq → VectorReq))
    (i : FlatFields) : Body :=
  emptyMaskIfOutOfRange c
      (if i.sc0 != 0 then [(unifiedVgpr i.acc i.vdst, elem / 4)] else []) do
    flatFamilyGuard c
    let f ← liftRd fp
    let d := flatCache i (f { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := elem, numElems := 1,
      isLoad := i.sc0 != 0, atomicOp := op, waitCounterType := .vmcnt })
    let d ← liftRd (flatCalculateAddressesP c i d)
    let exec ← liftRd (execMaskP c)
    let data ← liftRd (atomicDataP c (unifiedVgpr i.acc i.data) k exec)
    pure (vectorResult .global { d with storeData := data })

/-- `FLAT_ATOMIC_ADD_F32`'s FP fields: source NaN first, denormal mode 3, the LDS denormal mode
from MODE (`fp_denorm_mode_f32`), IEEE min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:762-765 @ e74d2436 -/
def atomicAddF32Fields : Rd (VectorReq → VectorReq) := do
  let mode ← getCell .mode
  pure fun d =>
    { d with atomicSourceNanFirst := true, atomicDenormMode := 3,
             atomicLdsDenormMode := modeDenormF32 mode, atomicLegacyMinmax := false }

/-- `FLAT_ATOMIC_PK_ADD_F16`'s and `_BF16`'s FP field: source NaN first.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:792 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:915 @ e74d2436 -/
def atomicPkAddFields : Rd (VectorReq → VectorReq) :=
  pure fun d => { d with atomicSourceNanFirst := true }

/-- `FLAT_ATOMIC_ADD_F64`'s FP fields: source NaN first, both denormal modes 3, IEEE min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:819-822 @ e74d2436 -/
def atomicAddF64Fields : Rd (VectorReq → VectorReq) :=
  pure fun d =>
    { d with atomicSourceNanFirst := true, atomicDenormMode := 3, atomicLdsDenormMode := 3,
             atomicLegacyMinmax := false }

/-- `FLAT_ATOMIC_MIN_F64`'s and `_MAX_F64`'s FP fields: denormal mode 3, the LDS denormal mode
from MODE (`fp_denorm_mode_f16_f64`), IEEE min/max, a signalling NaN wins.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:851-854 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:883-886 @ e74d2436 -/
def atomicMinMaxF64Fields : Rd (VectorReq → VectorReq) := do
  let mode ← getCell .mode
  pure fun d =>
    { d with atomicDenormMode := 3, atomicLdsDenormMode := modeDenormF16F64 mode,
             atomicLegacyMinmax := false, atomicMinmaxSnanWins := true }

/-- The `*_LOAD_LDS` body: `n` elements of `elem` bytes (sign-extended as the class says),
VMCNT, the addresses, then an LDS destination (dword-extended) at
`(M0 & 0x3fffc) + sext13(offset)` in the wave's LDS window with `payload` bytes per lane `stride`
apart (`prepareLdsDestination`). There is no VGPR destination operand, so no empty-mask check;
the cdna4 qualification skips LDS destinations.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1302-1520 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat.cpp:4444 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:425,477,652 @ e74d2436 -/
def flatLoadLds (c : WaveConfig) (elem n : Nat) (sext : Bool) (payload stride : Nat)
    (i : FlatFields) : Body := do
  flatFamilyGuard c
  let d := flatCache i { VectorReq.init .global with
    elemSize := elem, numElems := n, isLoad := true, waitCounterType := .vmcnt,
    signExtend := sext }
  let d ← liftRd (flatCalculateAddressesP c i d)
  let m0 ← liftRd (getCell .m0)
  let base ← liftRd (get64 .ldsBase)
  let size ← liftRd (get64 .ldsSize)
  pure (vectorResult .global
    (prepareLdsDestination { d with ldsDst := true, ldsDwordExtend := true } (base.setWidth 32)
      (size.setWidth 32) (flatLdsOffset i m0) payload stride))

/-! ## Classes -/

/-- `FlatLoadDwordFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:88-100 @ e74d2436 -/
def flatLoadDword (c : WaveConfig) (i : FlatFields) : Body := flatLoad c 1 i

/-- `FlatStoreDwordFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:242-260 @ e74d2436 -/
def flatStoreDword (c : WaveConfig) (i : FlatFields) : Body := flatStore c 1 i

/-- `FlatLoadUbyteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:30-42 @ e74d2436 -/
def flatLoadUbyte (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 1 false false false i

/-- `FlatLoadSbyteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:44-57 @ e74d2436 -/
def flatLoadSbyte (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 1 true false false i

/-- `FlatLoadUshortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:59-71 @ e74d2436 -/
def flatLoadUshort (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 2 false false false i

/-- `FlatLoadSshortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:73-86 @ e74d2436 -/
def flatLoadSshort (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 2 true false false i

/-- `FlatLoadDwordx2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:102-114 @ e74d2436 -/
def flatLoadDwordx2 (c : WaveConfig) (i : FlatFields) : Body := flatLoad c 2 i

/-- `FlatLoadDwordx3Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:116-128 @ e74d2436 -/
def flatLoadDwordx3 (c : WaveConfig) (i : FlatFields) : Body := flatLoad c 3 i

/-- `FlatLoadDwordx4Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:130-142 @ e74d2436 -/
def flatLoadDwordx4 (c : WaveConfig) (i : FlatFields) : Body := flatLoad c 4 i

/-- `FlatStoreByteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:144-166 @ e74d2436 -/
def flatStoreByte (c : WaveConfig) (i : FlatFields) : Body := flatStoreSub c 1 0 i

/-- `FlatStoreByteD16HiFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:168-191 @ e74d2436 -/
def flatStoreByteD16Hi (c : WaveConfig) (i : FlatFields) : Body := flatStoreSub c 1 16 i

/-- `FlatStoreShortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:193-215 @ e74d2436 -/
def flatStoreShort (c : WaveConfig) (i : FlatFields) : Body := flatStoreSub c 2 0 i

/-- `FlatStoreShortD16HiFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:217-240 @ e74d2436 -/
def flatStoreShortD16Hi (c : WaveConfig) (i : FlatFields) : Body := flatStoreSub c 2 16 i

/-- `FlatStoreDwordx2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:262-280 @ e74d2436 -/
def flatStoreDwordx2 (c : WaveConfig) (i : FlatFields) : Body := flatStore c 2 i

/-- `FlatStoreDwordx3Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:282-300 @ e74d2436 -/
def flatStoreDwordx3 (c : WaveConfig) (i : FlatFields) : Body := flatStore c 3 i

/-- `FlatStoreDwordx4Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:302-320 @ e74d2436 -/
def flatStoreDwordx4 (c : WaveConfig) (i : FlatFields) : Body := flatStore c 4 i

/-- `FlatLoadUbyteD16Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:322-335 @ e74d2436 -/
def flatLoadUbyteD16 (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 1 false false true i

/-- `FlatLoadUbyteD16HiFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:337-350 @ e74d2436 -/
def flatLoadUbyteD16Hi (c : WaveConfig) (i : FlatFields) : Body :=
  flatLoadSub c 1 false true false i

/-- `FlatLoadSbyteD16Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:352-366 @ e74d2436 -/
def flatLoadSbyteD16 (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 1 true false true i

/-- `FlatLoadSbyteD16HiFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:368-382 @ e74d2436 -/
def flatLoadSbyteD16Hi (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 1 true true false i

/-- `FlatLoadShortD16Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:384-397 @ e74d2436 -/
def flatLoadShortD16 (c : WaveConfig) (i : FlatFields) : Body := flatLoadSub c 2 false false true i

/-- `FlatLoadShortD16HiFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:399-412 @ e74d2436 -/
def flatLoadShortD16Hi (c : WaveConfig) (i : FlatFields) : Body :=
  flatLoadSub c 2 false true false i

/-- `FlatAtomicSwapFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:414-438 @ e74d2436 -/
def flatAtomicSwap (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .swap 4 1 (pure id) i

/-- `FlatAtomicCmpswapFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:440-466 @ e74d2436 -/
def flatAtomicCmpswap (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .cmpswap 4 2 (pure id) i

/-- `FlatAtomicAddFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:468-492 @ e74d2436 -/
def flatAtomicAdd (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .add 4 1 (pure id) i

/-- `FlatAtomicSubFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:494-518 @ e74d2436 -/
def flatAtomicSub (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .sub 4 1 (pure id) i

/-- `FlatAtomicSminFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:520-544 @ e74d2436 -/
def flatAtomicSmin (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .smin 4 1 (pure id) i

/-- `FlatAtomicUminFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:546-570 @ e74d2436 -/
def flatAtomicUmin (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .umin 4 1 (pure id) i

/-- `FlatAtomicSmaxFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:572-596 @ e74d2436 -/
def flatAtomicSmax (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .smax 4 1 (pure id) i

/-- `FlatAtomicUmaxFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:598-622 @ e74d2436 -/
def flatAtomicUmax (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .umax 4 1 (pure id) i

/-- `FlatAtomicAndFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:624-648 @ e74d2436 -/
def flatAtomicAnd (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .and 4 1 (pure id) i

/-- `FlatAtomicOrFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:650-674 @ e74d2436 -/
def flatAtomicOr (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .or 4 1 (pure id) i

/-- `FlatAtomicXorFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:676-700 @ e74d2436 -/
def flatAtomicXor (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .xor 4 1 (pure id) i

/-- `FlatAtomicIncFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:702-726 @ e74d2436 -/
def flatAtomicInc (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .inc 4 1 (pure id) i

/-- `FlatAtomicDecFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:728-752 @ e74d2436 -/
def flatAtomicDec (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .dec 4 1 (pure id) i

/-- `FlatAtomicAddF32Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:754-782 @ e74d2436 -/
def flatAtomicAddF32 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .fadd 4 1 atomicAddF32Fields i

/-- `FlatAtomicPkAddF16Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:784-809 @ e74d2436 -/
def flatAtomicPkAddF16 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .pkAddF16 4 1 atomicPkAddFields i

/-- `FlatAtomicAddF64Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:811-841 @ e74d2436 -/
def flatAtomicAddF64 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .fadd 8 2 atomicAddF64Fields i

/-- `FlatAtomicMinF64Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:843-873 @ e74d2436 -/
def flatAtomicMinF64 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .fmin 8 2 atomicMinMaxF64Fields i

/-- `FlatAtomicMaxF64Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:875-905 @ e74d2436 -/
def flatAtomicMaxF64 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .fmax 8 2 atomicMinMaxF64Fields i

/-- `FlatAtomicPkAddBf16Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:907-932 @ e74d2436 -/
def flatAtomicPkAddBf16 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .pkAddBf16 4 1 atomicPkAddFields i

/-- `FlatAtomicSwapX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:934-960 @ e74d2436 -/
def flatAtomicSwapX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .swap 8 2 (pure id) i

/-- `FlatAtomicCmpswapX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:962-992 @ e74d2436 -/
def flatAtomicCmpswapX2 (c : WaveConfig) (i : FlatFields) : Body :=
  flatAtomic c .cmpswap 8 4 (pure id) i

/-- `FlatAtomicAddX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:994-1020 @ e74d2436 -/
def flatAtomicAddX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .add 8 2 (pure id) i

/-- `FlatAtomicSubX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1022-1048 @ e74d2436 -/
def flatAtomicSubX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .sub 8 2 (pure id) i

/-- `FlatAtomicSminX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1050-1076 @ e74d2436 -/
def flatAtomicSminX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .smin 8 2 (pure id) i

/-- `FlatAtomicUminX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1078-1104 @ e74d2436 -/
def flatAtomicUminX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .umin 8 2 (pure id) i

/-- `FlatAtomicSmaxX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1106-1132 @ e74d2436 -/
def flatAtomicSmaxX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .smax 8 2 (pure id) i

/-- `FlatAtomicUmaxX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1134-1160 @ e74d2436 -/
def flatAtomicUmaxX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .umax 8 2 (pure id) i

/-- `FlatAtomicAndX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1162-1188 @ e74d2436 -/
def flatAtomicAndX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .and 8 2 (pure id) i

/-- `FlatAtomicOrX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1190-1216 @ e74d2436 -/
def flatAtomicOrX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .or 8 2 (pure id) i

/-- `FlatAtomicXorX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1218-1244 @ e74d2436 -/
def flatAtomicXorX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .xor 8 2 (pure id) i

/-- `FlatAtomicIncX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1246-1272 @ e74d2436 -/
def flatAtomicIncX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .inc 8 2 (pure id) i

/-- `FlatAtomicDecX2Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1274-1300 @ e74d2436 -/
def flatAtomicDecX2 (c : WaveConfig) (i : FlatFields) : Body := flatAtomic c .dec 8 2 (pure id) i

/-- `GlobalLoadLdsUbyteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1302-1318 @ e74d2436 -/
def globalLoadLdsUbyte (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 1 1 false 4 4 i

/-- `GlobalLoadLdsSbyteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1320-1337 @ e74d2436 -/
def globalLoadLdsSbyte (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 1 1 true 4 4 i

/-- `GlobalLoadLdsUshortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1339-1355 @ e74d2436 -/
def globalLoadLdsUshort (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 2 1 false 4 4 i

/-- `GlobalLoadLdsSshortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1357-1374 @ e74d2436 -/
def globalLoadLdsSshort (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 2 1 true 4 4 i

/-- `GlobalLoadLdsDwordFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1376-1392 @ e74d2436 -/
def globalLoadLdsDword (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 4 1 false 4 4 i

/-- `GlobalLoadLdsDwordx4Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1394-1410 @ e74d2436 -/
def globalLoadLdsDwordx4 (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 4 4 false 16 16 i

/-- `GlobalLoadLdsDwordx3Flat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1412-1428 @ e74d2436 -/
def globalLoadLdsDwordx3 (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 4 3 false 12 16 i

/-- `ScratchLoadLdsUbyteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1430-1446 @ e74d2436 -/
def scratchLoadLdsUbyte (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 1 1 false 4 4 i

/-- `ScratchLoadLdsSbyteFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1448-1465 @ e74d2436 -/
def scratchLoadLdsSbyte (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 1 1 true 4 4 i

/-- `ScratchLoadLdsUshortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1467-1483 @ e74d2436 -/
def scratchLoadLdsUshort (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 2 1 false 4 4 i

/-- `ScratchLoadLdsSshortFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1485-1502 @ e74d2436 -/
def scratchLoadLdsSshort (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 2 1 true 4 4 i

/-- `ScratchLoadLdsDwordFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:1504-1520 @ e74d2436 -/
def scratchLoadLdsDword (c : WaveConfig) (i : FlatFields) : Body := flatLoadLds c 4 1 false 4 4 i

end RjIsa.Exec.Hand.Cdna4.Mem
