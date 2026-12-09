-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# SMEM bodies (cdna4)

| class | form | body |
|---|---|---|
| 180 | `s_load_dword` | `sLoadDword` |
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-- The SMEM load body: resolve the `n`-dword destination range (none: no request), fill the
request (`n` dwords of 4 bytes, no sign extension, LGKMCNT, the GFX9 `glc` Mtype), compute the
address (none: no request), hand the request over.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:30-49 @ e74d2436 -/
def smemLoad (c : WaveConfig) (n : Nat) (i : SmemFields) : Body := do
  match ← liftRd (resolveScalarDestinationRangeP c i.sdata n) with
  | none => done []
  | some dst =>
    let d : ScalarReq := {
      dstRegister := dst, numDwords := n, elemSize := 4, signExtend := false, isLoad := true,
      waitCounterType := .lgkmcnt, mtype := mtypeFromFlagsGfx9 (i.glc != 0) }
    let (a?, d) ← liftRd (smemCalculateAddressP c i d)
    match a? with
    | none => done []
    | some a => pure { writes := [], mem := some (.scalar { d with addr := a }) }

/-- `SLoadDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:30-49 @ e74d2436 -/
def sLoadDword (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 1 i

end RjIsa.Exec.Hand.Cdna4.Mem
