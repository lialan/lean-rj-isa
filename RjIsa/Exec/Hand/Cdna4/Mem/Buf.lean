-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# MUBUF/MTBUF bodies (cdna4)

| class | form | body |
|---|---|---|
| 1374 | `buffer_load_dword` | `bufferLoadDword` |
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
    pure (vectorResult c .global
      (prepareLdsDestination d (base.setWidth 32) (size.setWidth 32) offset payload stride))
  else emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdata, n)] do
    let d := mubufCache i { VectorReq.init .global with
      dstRegBase := some (unifiedVgpr i.acc i.vdata), elemSize := 4, numElems := n, isLoad := true,
      waitCounterType := .vmcnt }
    let d ← liftRd (mubufCalculateAddressesP c i d)
    pure (vectorResult c .global d)

/-- `BufferLoadDwordMubuf::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:548-578 @ e74d2436 -/
def bufferLoadDword (c : WaveConfig) (i : MubufFields) : Body := mubufLoad c 1 4 4 i

end RjIsa.Exec.Hand.Cdna4.Mem
