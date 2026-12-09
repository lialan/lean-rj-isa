-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# MUBUF/MTBUF bodies (cdna4)

Shape-level bodies, one per kind of buffer access, and one-line class bodies on top of them:

| shape | classes |
|---|---|
| `mubufLoad` (pilot) | `buffer_load_dword` (1374) |
| `mubufLoadRaw` | the other raw loads: bytes, shorts, dwordx2-x4, the D16 byte/short loads |
| `mubufStoreDwords` | `buffer_store_dword*` |
| `mubufStorePart` | `buffer_store_byte*`, `buffer_store_short*` |
| `mubufAtomic` | `buffer_atomic_*` |
| `bufFormatLoad` | `buffer_load_format_*`, `tbuffer_load_format_*` |
| `bufFormatStore` | `buffer_store_format_*`, `tbuffer_store_format_*` |

The format shapes take the address calculation (`mubufCalculateAddressesP`,
`mtbufCalculateAddressesP`) and the explicit format (MTBUF's `dfmt | nfmt << 4`, `none` for
MUBUF's descriptor format); an MTBUF instruction runs on `mtbufAsMubuf` of its fields, which has
no LDS bit. A format the instruction cannot use (`prepare_buffer_format` fails) reports
`UnsupportedOperandValue` and hands over no request.

Destination operands (`emptyMaskIfOutOfRange`) follow the constructors: `vdata` of a load
without LDS (its declared width: the dword count, one register for bytes and shorts, half the
components rounded up for D16 formats), MTBUF loads always, and of an atomic with SC0 (GLC), the
return width (one register for CMPSWAP, two for CMPSWAP_X2).
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-- The GFX940 Mtype and the non-temporal bit of a MUBUF request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:559-560,574-575 @ e74d2436 -/
def mubufCache (i : MubufFields) (d : VectorReq) : VectorReq :=
  { d with mtype := mtypeFromFlagsGfx940 (i.sc0 != 0) (i.sc1 != 0) (i.nt != 0),
           nonTemporal := i.nt != 0 }

/-- The raw MUBUF load body for `n` dwords. With LDS: an LDS-destination request (dword-extended,
no sign extension), the addresses, then `prepare_lds_destination` at `(M0 & 0x3ffff) + OFFSET`
with `payload` bytes per lane `stride` apart. Without: `n` dwords to `vdata` (AccVGPR with ACC)
and the addresses, with EXEC 0 when `vdata` (the only destination operand, `n` registers) is out
of range (`emptyMaskIfOutOfRange`). VMCNT, the GFX940 Mtype.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:548-578 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf.cpp:979-1004 @ e74d2436 -/
def mubufLoad (c : WaveConfig) (n payload stride : Nat) (i : MubufFields) : Body := do
  if i.lds != 0 then
    let d := mubufCache i { VectorReq.init .global with
      elemSize := 4, numElems := n, isLoad := true, waitCounterType := .vmcnt, ldsDst := true,
      ldsDwordExtend := true, signExtend := false }
    let d ← liftRd (mubufCalculateAddressesP c i d)
    let m0 ← liftRd (getCell .m0)
    let base ← liftRd (get64 .ldsBase)
    let size ← liftRd (get64 .ldsSize)
    let offset : Int := ((m0 &&& 0x3ffff).toNat : Int) + i.offset
    pure (vectorResult .global
      (prepareLdsDestination d (base.setWidth 32) (size.setWidth 32) offset payload stride))
  else emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdata, n)] do
    let d := mubufCache i { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdata), elemSize := 4, numElems := n, isLoad := true,
      waitCounterType := .vmcnt }
    let d ← liftRd (mubufCalculateAddressesP c i d)
    pure (vectorResult .global d)

/-- `BufferLoadDwordMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:548-578 @ e74d2436 -/
def bufferLoadDword (c : WaveConfig) (i : MubufFields) : Body := mubufLoad c 1 4 4 i

/-! ## Shapes -/

/-- `prepare_lds_destination` of a MUBUF load into LDS: the destination is
`(M0 & 0x3ffff) + OFFSET` in the wave's LDS window, `payload` bytes per lane `stride` apart.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:50-53 @ e74d2436 -/
def mubufLdsDestination (i : MubufFields) (payload stride : Nat) (d : VectorReq) : BodyM VectorReq := do
  let m0 ← liftRd (getCell .m0)
  let base ← liftRd (get64 .ldsBase)
  let size ← liftRd (get64 .ldsSize)
  let offset : Int := ((m0 &&& 0x3ffff).toNat : Int) + i.offset
  pure (prepareLdsDestination d (base.setWidth 32) (size.setWidth 32) offset payload stride)

/-- The raw MUBUF load body: `numElems` elements of `elemSize` bytes. With LDS: an
LDS-destination request (dword-extended, sign-extended for the signed forms), the addresses, then
`prepare_lds_destination` (`payload` bytes per lane, `stride` apart). Without: the result goes to
`vdata` (AccVGPR with ACC; `dstRegs` registers, the operand's width) with the sign extension and
D16 half of the form, and the body runs with EXEC 0 when `vdata` is out of range
(`emptyMaskIfOutOfRange`). VMCNT, the GFX940 Mtype.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1016-1048 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf.cpp:767-806 @ e74d2436 -/
def mubufLoadRaw (c : WaveConfig) (elemSize numElems dstRegs : Nat) (signExtend d16Lo d16Hi : Bool)
    (payload stride : Nat) (i : MubufFields) : Body := do
  if i.lds != 0 then
    let d := mubufCache i { VectorReq.init .global with
      elemSize, numElems, isLoad := true, waitCounterType := .vmcnt, ldsDst := true,
      ldsDwordExtend := true, signExtend }
    let d ← liftRd (mubufCalculateAddressesP c i d)
    let d ← mubufLdsDestination i payload stride d
    pure (vectorResult .global d)
  else emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdata, dstRegs)] do
    let d := mubufCache i { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdata), elemSize, numElems, isLoad := true,
      waitCounterType := .vmcnt, signExtend, d16Lo, d16Hi }
    let d ← liftRd (mubufCalculateAddressesP c i d)
    pure (vectorResult .global d)

/-- The dword store body: `n` dwords, VMCNT, the addresses, then the EXEC lanes' `vdata` registers
(AccVGPRs with ACC) as the lane-major payload, each register read on its own
(`perRegStoreDataP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:878-914 @ e74d2436 -/
def mubufStoreDwords (c : WaveConfig) (n : Nat) (i : MubufFields) : Body := do
  let d := mubufCache i { VectorReq.init .global with
    elemSize := 4, numElems := n, isLoad := false, waitCounterType := .vmcnt }
  let d ← liftRd (mubufCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let data ← liftRd (perRegStoreDataP c (unifiedVgpr i.acc i.vdata) n exec)
  pure (vectorResult .global { d with storeData := data })

/-- The byte and short store body: one `size`-byte element, VMCNT, the addresses, then bytes
`[off, off + size)` of the EXEC lanes' `vdata` register (`partStoreDataP`; `off` 2 for the D16_HI
forms).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:702-725 @ e74d2436 -/
def mubufStorePart (c : WaveConfig) (size off : Nat) (i : MubufFields) : Body := do
  let d := mubufCache i { VectorReq.init .global with
    elemSize := size, numElems := 1, isLoad := false, waitCounterType := .vmcnt }
  let d ← liftRd (mubufCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let data ← liftRd (partStoreDataP c (unifiedVgpr i.acc i.vdata) off size exec)
  pure (vectorResult .global { d with storeData := data })

/-- The request flags of the integer atomics: none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1180-1204 @ e74d2436 -/
def atomicIntFlags (d : VectorReq) : Rd VectorReq := pure d

/-- The request flags of `BUFFER_ATOMIC_ADD_F32`: source NaN first, denormal mode 3, the LDS
denormal mode from MODE (`fp_denorm_mode_f32`), non-legacy min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1528-1531 @ e74d2436 -/
def atomicAddF32Flags (d : VectorReq) : Rd VectorReq := do
  let m ← fpDenormModeP 4
  pure { d with atomicSourceNanFirst := true, atomicDenormMode := 3, atomicLdsDenormMode := m,
                atomicLegacyMinmax := false }

/-- The request flags of the packed 16-bit adds: source NaN first.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1558 @ e74d2436 -/
def atomicPkAddFlags (d : VectorReq) : Rd VectorReq :=
  pure { d with atomicSourceNanFirst := true }

/-- The request flags of `BUFFER_ATOMIC_ADD_F64`: source NaN first, denormal modes 3,
non-legacy min/max.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1585-1588 @ e74d2436 -/
def atomicAddF64Flags (d : VectorReq) : Rd VectorReq :=
  pure { d with atomicSourceNanFirst := true, atomicDenormMode := 3, atomicLdsDenormMode := 3,
                atomicLegacyMinmax := false }

/-- The request flags of `BUFFER_ATOMIC_MIN/MAX_F64`: denormal mode 3, the LDS denormal mode from
MODE (`fp_denorm_mode_f16_f64`), non-legacy min/max, signaling NaN wins.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1617-1620 @ e74d2436 -/
def atomicMinMaxF64Flags (d : VectorReq) : Rd VectorReq := do
  let m ← fpDenormModeP 6
  pure { d with atomicDenormMode := 3, atomicLdsDenormMode := m, atomicLegacyMinmax := false,
                atomicMinmaxSnanWins := true }

/-- The atomic body: one `elemSize`-byte element, `is_load` = SC0 (GLC, the returning form), the
operation and its request flags (`flags`), the result base `vdata` (set for both forms), VMCNT,
the addresses, then the EXEC lanes' `dataRegs` data registers (source, then compare for
CMPSWAP) as the lane-major payload, each register read on its own. With SC0 the return operand
(`retRegs` registers) is a destination, so the body runs with EXEC 0 when it is out of range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1206-1232 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf.cpp:2015-2052 @ e74d2436 -/
def mubufAtomic (c : WaveConfig) (elemSize dataRegs retRegs : Nat) (op : AtomicOp)
    (flags : VectorReq → Rd VectorReq) (i : MubufFields) : Body :=
  emptyMaskIfOutOfRange c (if i.sc0 != 0 then [(unifiedVgpr i.acc i.vdata, retRegs)] else []) do
    let d := mubufCache i { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdata), elemSize, numElems := 1,
      isLoad := i.sc0 != 0, atomicOp := op, waitCounterType := .vmcnt }
    let d ← liftRd (flags d)
    let d ← liftRd (mubufCalculateAddressesP c i d)
    let exec ← liftRd (execMaskP c)
    let data ← liftRd (perRegStoreDataP c (unifiedVgpr i.acc i.vdata) dataRegs exec)
    pure (vectorResult .global { d with storeData := data })

/-- The format load request (MUBUF `*_FORMAT_*` and MTBUF): a load to `vdata` (the result base
is set also with LDS), `lds_dst` from the LDS bit, the D16 flags; `prepare_buffer_format` with
the format and the component count; a failure reports `UnsupportedOperandValue` and hands over
nothing; the addresses only when it is ready (`addrs`), and with LDS `prepare_lds_destination`
in any case.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:218-243 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:202-223 @ e74d2436 -/
def bufFormatLoadReq (c : WaveConfig) (addrs : VectorReq → Rd VectorReq) (format : Option Nat)
    (components : Nat) (d16 d16Hi : Bool) (payload stride : Nat) (i : MubufFields) : Body := do
  let d := mubufCache i { VectorReq.init .global with
    isLoad := true, waitCounterType := .vmcnt, ldsDst := i.lds != 0, bufferD16 := d16, d16Hi,
    dstRegBase := some (unifiedVgpr i.acc i.vdata) }
  let p ← liftRd (prepareBufferFormatP c (i.srsrc * 4) format components true)
  if p.result == .failure then return { writes := [.error .unsupportedOperandValue] }
  let d := withPrep p d
  let d ← if p.result == .ready then liftRd (addrs d) else pure d
  let d ← if d.ldsDst then mubufLdsDestination i payload stride d else pure d
  pure (vectorResult .global d)

/-- The format load body (MUBUF `*_FORMAT_*` and MTBUF): `bufFormatLoadReq`; without LDS `vdata`
(`dstRegs` registers) is the destination operand, so the body runs with EXEC 0 when it is out of
range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf.cpp:29-65 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf.cpp:29-56 @ e74d2436 -/
def bufFormatLoad (c : WaveConfig) (addrs : VectorReq → Rd VectorReq) (format : Option Nat)
    (components dstRegs : Nat) (d16 d16Hi : Bool) (payload stride : Nat) (i : MubufFields) :
    Body :=
  let body := bufFormatLoadReq c addrs format components d16 d16Hi payload stride i
  if i.lds != 0 then body else emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdata, dstRegs)] body

/-- The format store body (MUBUF `*_FORMAT_*` and MTBUF): a store with the D16 flags;
`prepare_buffer_format` with the format and the component count; a failure reports
`UnsupportedOperandValue` and hands over nothing; the addresses only when it is ready (`addrs`);
then `capture_buffer_format_store` of the `vdata` tuple (`formatStoreDataP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:326-347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:294-316 @ e74d2436 -/
def bufFormatStore (c : WaveConfig) (addrs : VectorReq → Rd VectorReq) (format : Option Nat)
    (components : Nat) (d16 d16Hi : Bool) (i : MubufFields) : Body := do
  let d := mubufCache i { VectorReq.init .global with
    isLoad := false, waitCounterType := .vmcnt, bufferD16 := d16, d16Hi }
  let p ← liftRd (prepareBufferFormatP c (i.srsrc * 4) format components false)
  if p.result == .failure then return { writes := [.error .unsupportedOperandValue] }
  let d := withPrep p d
  let d ← if p.result == .ready then liftRd (addrs d) else pure d
  let data ← liftRd (formatStoreDataP c (unifiedVgpr i.acc i.vdata) { prep := p, d16, d16Hi }
    d.laneMask)
  pure (vectorResult .global { d with storeData := data })

/-- `MtbufMachineInst` of a decoded MTBUF instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:86-102 @ e74d2436 -/
def mtbufFields (i : Decode.DecodedInst) : MtbufFields :=
  { offset := fld i "offset", offen := fld i "offen", idxen := fld i "idxen", sc0 := fld i "sc0",
    op := fld i "op", dfmt := fld i "dfmt", nfmt := fld i "nfmt", vaddr := fld i "vaddr",
    vdata := fld i "vdata", srsrc := fld i "srsrc", sc1 := fld i "sc1", nt := fld i "nt",
    acc := fld i "acc", soffset := fld i "soffset" }

/-- The explicit format of an MTBUF instruction: `dfmt | nfmt << 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:38-39 @ e74d2436 -/
def mtbufFormat (i : MtbufFields) : Option Nat := some (i.dfmt ||| (i.nfmt <<< 4))

/-- An MTBUF format load: `bufFormatLoad` with the MTBUF addresses and explicit format.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:30-49 @ e74d2436 -/
def mtbufLoad (c : WaveConfig) (components dstRegs : Nat) (d16 : Bool) (i : MtbufFields) : Body :=
  bufFormatLoad c (mtbufCalculateAddressesP c i) (mtbufFormat i) components dstRegs d16 false 0 0
    (mtbufAsMubuf i)

/-- An MTBUF format store: `bufFormatStore` with the MTBUF addresses and explicit format.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:114-134 @ e74d2436 -/
def mtbufStore (c : WaveConfig) (components : Nat) (d16 : Bool) (i : MtbufFields) : Body :=
  bufFormatStore c (mtbufCalculateAddressesP c i) (mtbufFormat i) components d16 false
    (mtbufAsMubuf i)

/-- A MUBUF format load: `bufFormatLoad` with the MUBUF addresses and the descriptor's format.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:32-55 @ e74d2436 -/
def mubufFormatLoad (c : WaveConfig) (components dstRegs : Nat) (d16 d16Hi : Bool)
    (payload stride : Nat) (i : MubufFields) : Body :=
  bufFormatLoad c (mubufCalculateAddressesP c i) none components dstRegs d16 d16Hi payload stride i

/-- A MUBUF format store: `bufFormatStore` with the MUBUF addresses and the descriptor's format.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:134-153 @ e74d2436 -/
def mubufFormatStore (c : WaveConfig) (components : Nat) (d16 d16Hi : Bool) (i : MubufFields) :
    Body :=
  bufFormatStore c (mubufCalculateAddressesP c i) none components d16 d16Hi i

/-! ## Classes -/

/-- `BufferLoadFormatXMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:32-55 @ e74d2436 -/
def bufferLoadFormatX (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 1 1 false false 4 4 i

/-- `BufferLoadFormatXyMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:57-80 @ e74d2436 -/
def bufferLoadFormatXy (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 2 2 false false 8 8 i

/-- `BufferLoadFormatXyzMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:82-106 @ e74d2436 -/
def bufferLoadFormatXyz (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 3 3 false false 12 16 i

/-- `BufferLoadFormatXyzwMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:108-132 @ e74d2436 -/
def bufferLoadFormatXyzw (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 4 4 false false 16 16 i

/-- `BufferStoreFormatXMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:134-153 @ e74d2436 -/
def bufferStoreFormatX (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 1 false false i

/-- `BufferStoreFormatXyMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:155-174 @ e74d2436 -/
def bufferStoreFormatXy (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 2 false false i

/-- `BufferStoreFormatXyzMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:176-195 @ e74d2436 -/
def bufferStoreFormatXyz (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 3 false false i

/-- `BufferStoreFormatXyzwMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:197-216 @ e74d2436 -/
def bufferStoreFormatXyzw (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 4 false false i

/-- `BufferLoadFormatD16XMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:218-243 @ e74d2436 -/
def bufferLoadFormatD16X (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 1 1 true false 4 4 i

/-- `BufferLoadFormatD16XyMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:245-270 @ e74d2436 -/
def bufferLoadFormatD16Xy (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 2 1 true false 4 4 i

/-- `BufferLoadFormatD16XyzMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:272-297 @ e74d2436 -/
def bufferLoadFormatD16Xyz (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 3 2 true false 8 8 i

/-- `BufferLoadFormatD16XyzwMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:299-324 @ e74d2436 -/
def bufferLoadFormatD16Xyzw (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 4 2 true false 8 8 i

/-- `BufferStoreFormatD16XMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:326-347 @ e74d2436 -/
def bufferStoreFormatD16X (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 1 true false i

/-- `BufferStoreFormatD16XyMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:349-370 @ e74d2436 -/
def bufferStoreFormatD16Xy (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 2 true false i

/-- `BufferStoreFormatD16XyzMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:372-393 @ e74d2436 -/
def bufferStoreFormatD16Xyz (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 3 true false i

/-- `BufferStoreFormatD16XyzwMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:395-416 @ e74d2436 -/
def bufferStoreFormatD16Xyzw (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 4 true false i

/-- `BufferLoadUbyteMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:418-448 @ e74d2436 -/
def bufferLoadUbyte (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 1 1 1 false false false 4 4 i

/-- `BufferLoadSbyteMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:450-481 @ e74d2436 -/
def bufferLoadSbyte (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 1 1 1 true false false 4 4 i

/-- `BufferLoadUshortMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:483-513 @ e74d2436 -/
def bufferLoadUshort (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 2 1 1 false false false 4 4 i

/-- `BufferLoadSshortMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:515-546 @ e74d2436 -/
def bufferLoadSshort (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 2 1 1 true false false 4 4 i

/-- `BufferLoadDwordx2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:580-610 @ e74d2436 -/
def bufferLoadDwordx2 (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 4 2 2 false false false 8 8 i

/-- `BufferLoadDwordx3Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:612-643 @ e74d2436 -/
def bufferLoadDwordx3 (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 4 3 3 false false false 12 16 i

/-- `BufferLoadDwordx4Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:645-676 @ e74d2436 -/
def bufferLoadDwordx4 (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 4 4 4 false false false 16 16 i

/-- `BufferStoreByteMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:678-700 @ e74d2436 -/
def bufferStoreByte (c : WaveConfig) (i : MubufFields) : Body := mubufStorePart c 1 0 i

/-- `BufferStoreByteD16HiMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:702-725 @ e74d2436 -/
def bufferStoreByteD16Hi (c : WaveConfig) (i : MubufFields) : Body := mubufStorePart c 1 2 i

/-- `BufferStoreShortMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:727-749 @ e74d2436 -/
def bufferStoreShort (c : WaveConfig) (i : MubufFields) : Body := mubufStorePart c 2 0 i

/-- `BufferStoreShortD16HiMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:751-774 @ e74d2436 -/
def bufferStoreShortD16Hi (c : WaveConfig) (i : MubufFields) : Body := mubufStorePart c 2 2 i

/-- `BufferStoreDwordMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:776-806 @ e74d2436 -/
def bufferStoreDword (c : WaveConfig) (i : MubufFields) : Body := mubufStoreDwords c 1 i

/-- `BufferStoreDwordx2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:808-840 @ e74d2436 -/
def bufferStoreDwordx2 (c : WaveConfig) (i : MubufFields) : Body := mubufStoreDwords c 2 i

/-- `BufferStoreDwordx3Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:842-876 @ e74d2436 -/
def bufferStoreDwordx3 (c : WaveConfig) (i : MubufFields) : Body := mubufStoreDwords c 3 i

/-- `BufferStoreDwordx4Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:878-914 @ e74d2436 -/
def bufferStoreDwordx4 (c : WaveConfig) (i : MubufFields) : Body := mubufStoreDwords c 4 i

/-- `BufferLoadUbyteD16Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:916-947 @ e74d2436 -/
def bufferLoadUbyteD16 (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 1 1 1 false true false 4 4 i

/-- `BufferLoadUbyteD16HiMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:949-980 @ e74d2436 -/
def bufferLoadUbyteD16Hi (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 1 1 1 false false true 4 4 i

/-- `BufferLoadSbyteD16Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:982-1014 @ e74d2436 -/
def bufferLoadSbyteD16 (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 1 1 1 true true false 4 4 i

/-- `BufferLoadSbyteD16HiMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1016-1048 @ e74d2436 -/
def bufferLoadSbyteD16Hi (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 1 1 1 true false true 4 4 i

/-- `BufferLoadShortD16Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1050-1081 @ e74d2436 -/
def bufferLoadShortD16 (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 2 1 1 false true false 4 4 i

/-- `BufferLoadShortD16HiMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1083-1114 @ e74d2436 -/
def bufferLoadShortD16Hi (c : WaveConfig) (i : MubufFields) : Body := mubufLoadRaw c 2 1 1 false false true 4 4 i

/-- `BufferLoadFormatD16HiXMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1116-1141 @ e74d2436 -/
def bufferLoadFormatD16HiX (c : WaveConfig) (i : MubufFields) : Body := mubufFormatLoad c 1 1 true true 4 4 i

/-- `BufferStoreFormatD16HiXMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1143-1164 @ e74d2436 -/
def bufferStoreFormatD16HiX (c : WaveConfig) (i : MubufFields) : Body := mubufFormatStore c 1 true true i

/-- `BufferAtomicSwapMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1180-1204 @ e74d2436 -/
def bufferAtomicSwap (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .swap atomicIntFlags i

/-- `BufferAtomicCmpswapMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1206-1232 @ e74d2436 -/
def bufferAtomicCmpswap (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 2 1 .cmpswap atomicIntFlags i

/-- `BufferAtomicAddMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1234-1258 @ e74d2436 -/
def bufferAtomicAdd (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .add atomicIntFlags i

/-- `BufferAtomicSubMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1260-1284 @ e74d2436 -/
def bufferAtomicSub (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .sub atomicIntFlags i

/-- `BufferAtomicSminMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1286-1310 @ e74d2436 -/
def bufferAtomicSmin (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .smin atomicIntFlags i

/-- `BufferAtomicUminMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1312-1336 @ e74d2436 -/
def bufferAtomicUmin (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .umin atomicIntFlags i

/-- `BufferAtomicSmaxMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1338-1362 @ e74d2436 -/
def bufferAtomicSmax (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .smax atomicIntFlags i

/-- `BufferAtomicUmaxMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1364-1388 @ e74d2436 -/
def bufferAtomicUmax (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .umax atomicIntFlags i

/-- `BufferAtomicAndMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1390-1414 @ e74d2436 -/
def bufferAtomicAnd (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .and atomicIntFlags i

/-- `BufferAtomicOrMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1416-1440 @ e74d2436 -/
def bufferAtomicOr (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .or atomicIntFlags i

/-- `BufferAtomicXorMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1442-1466 @ e74d2436 -/
def bufferAtomicXor (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .xor atomicIntFlags i

/-- `BufferAtomicIncMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1468-1492 @ e74d2436 -/
def bufferAtomicInc (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .inc atomicIntFlags i

/-- `BufferAtomicDecMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1494-1518 @ e74d2436 -/
def bufferAtomicDec (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .dec atomicIntFlags i

/-- `BufferAtomicAddF32Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1520-1548 @ e74d2436 -/
def bufferAtomicAddF32 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .fadd atomicAddF32Flags i

/-- `BufferAtomicPkAddF16Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1550-1575 @ e74d2436 -/
def bufferAtomicPkAddF16 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .pkAddF16 atomicPkAddFlags i

/-- `BufferAtomicAddF64Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1577-1607 @ e74d2436 -/
def bufferAtomicAddF64 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .fadd atomicAddF64Flags i

/-- `BufferAtomicMinF64Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1609-1639 @ e74d2436 -/
def bufferAtomicMinF64 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .fmin atomicMinMaxF64Flags i

/-- `BufferAtomicMaxF64Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1641-1671 @ e74d2436 -/
def bufferAtomicMaxF64 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .fmax atomicMinMaxF64Flags i

/-- `BufferAtomicPkAddBf16Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1673-1698 @ e74d2436 -/
def bufferAtomicPkAddBf16 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 4 1 1 .pkAddBf16 atomicPkAddFlags i

/-- `BufferAtomicSwapX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1700-1726 @ e74d2436 -/
def bufferAtomicSwapX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .swap atomicIntFlags i

/-- `BufferAtomicCmpswapX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1728-1758 @ e74d2436 -/
def bufferAtomicCmpswapX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 4 2 .cmpswap atomicIntFlags i

/-- `BufferAtomicAddX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1760-1786 @ e74d2436 -/
def bufferAtomicAddX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .add atomicIntFlags i

/-- `BufferAtomicSubX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1788-1814 @ e74d2436 -/
def bufferAtomicSubX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .sub atomicIntFlags i

/-- `BufferAtomicSminX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1816-1842 @ e74d2436 -/
def bufferAtomicSminX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .smin atomicIntFlags i

/-- `BufferAtomicUminX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1844-1870 @ e74d2436 -/
def bufferAtomicUminX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .umin atomicIntFlags i

/-- `BufferAtomicSmaxX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1872-1898 @ e74d2436 -/
def bufferAtomicSmaxX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .smax atomicIntFlags i

/-- `BufferAtomicUmaxX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1900-1926 @ e74d2436 -/
def bufferAtomicUmaxX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .umax atomicIntFlags i

/-- `BufferAtomicAndX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1928-1954 @ e74d2436 -/
def bufferAtomicAndX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .and atomicIntFlags i

/-- `BufferAtomicOrX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1956-1982 @ e74d2436 -/
def bufferAtomicOrX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .or atomicIntFlags i

/-- `BufferAtomicXorX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1984-2010 @ e74d2436 -/
def bufferAtomicXorX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .xor atomicIntFlags i

/-- `BufferAtomicIncX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:2012-2038 @ e74d2436 -/
def bufferAtomicIncX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .inc atomicIntFlags i

/-- `BufferAtomicDecX2Mubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:2040-2066 @ e74d2436 -/
def bufferAtomicDecX2 (c : WaveConfig) (i : MubufFields) : Body := mubufAtomic c 8 2 2 .dec atomicIntFlags i

/-- `TbufferLoadFormatXMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:30-49 @ e74d2436 -/
def tbufferLoadFormatX (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 1 1 false i

/-- `TbufferLoadFormatXyMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:51-70 @ e74d2436 -/
def tbufferLoadFormatXy (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 2 2 false i

/-- `TbufferLoadFormatXyzMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:72-91 @ e74d2436 -/
def tbufferLoadFormatXyz (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 3 3 false i

/-- `TbufferLoadFormatXyzwMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:93-112 @ e74d2436 -/
def tbufferLoadFormatXyzw (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 4 4 false i

/-- `TbufferStoreFormatXMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:114-134 @ e74d2436 -/
def tbufferStoreFormatX (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 1 false i

/-- `TbufferStoreFormatXyMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:136-156 @ e74d2436 -/
def tbufferStoreFormatXy (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 2 false i

/-- `TbufferStoreFormatXyzMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:158-178 @ e74d2436 -/
def tbufferStoreFormatXyz (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 3 false i

/-- `TbufferStoreFormatXyzwMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:180-200 @ e74d2436 -/
def tbufferStoreFormatXyzw (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 4 false i

/-- `TbufferLoadFormatD16XMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:202-223 @ e74d2436 -/
def tbufferLoadFormatD16X (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 1 1 true i

/-- `TbufferLoadFormatD16XyMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:225-246 @ e74d2436 -/
def tbufferLoadFormatD16Xy (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 2 1 true i

/-- `TbufferLoadFormatD16XyzMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:248-269 @ e74d2436 -/
def tbufferLoadFormatD16Xyz (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 3 2 true i

/-- `TbufferLoadFormatD16XyzwMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:271-292 @ e74d2436 -/
def tbufferLoadFormatD16Xyzw (c : WaveConfig) (i : MtbufFields) : Body := mtbufLoad c 4 2 true i

/-- `TbufferStoreFormatD16XMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:294-316 @ e74d2436 -/
def tbufferStoreFormatD16X (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 1 true i

/-- `TbufferStoreFormatD16XyMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:318-340 @ e74d2436 -/
def tbufferStoreFormatD16Xy (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 2 true i

/-- `TbufferStoreFormatD16XyzMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:342-364 @ e74d2436 -/
def tbufferStoreFormatD16Xyz (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 3 true i

/-- `TbufferStoreFormatD16XyzwMtbuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mtbuf_exec.cpp:366-388 @ e74d2436 -/
def tbufferStoreFormatD16Xyzw (c : WaveConfig) (i : MtbufFields) : Body := mtbufStore c 4 true i


end RjIsa.Exec.Hand.Cdna4.Mem
