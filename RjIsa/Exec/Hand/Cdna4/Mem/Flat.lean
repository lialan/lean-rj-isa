-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# FLAT bodies (cdna4)

| class | form | body |
|---|---|---|
| 1448 | `flat_load_dword` (FLAT/GLOBAL/SCRATCH by SEG) | `flatLoadDword` |
| 1456 | `flat_store_dword` | `flatStoreDword` |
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
    pure (vectorResult c .global d)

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
  pure (vectorResult c .global { d with storeData := data })

/-- `FlatLoadDwordFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:88-100 @ e74d2436 -/
def flatLoadDword (c : WaveConfig) (i : FlatFields) : Body := flatLoad c 1 i

/-- `FlatStoreDwordFlat::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:242-260 @ e74d2436 -/
def flatStoreDword (c : WaveConfig) (i : FlatFields) : Body := flatStore c 1 i

end RjIsa.Exec.Hand.Cdna4.Mem
