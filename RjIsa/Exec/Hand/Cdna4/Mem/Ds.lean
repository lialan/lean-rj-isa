-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# DS bodies (cdna4)

| class | form | body |
|---|---|---|
| 1241 | `ds_write_b32` | `dsWriteB32` |
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-- The DS store body for `n` dwords of `data0`: a GDS form reports `UnimplementedInstruction`
and hands over nothing; otherwise a local request (4-byte elements, LGKMCNT) with the addresses
and the EXEC lanes' `data0` payload in `wf_size * n * 4` zero bytes, always handed over. When the
wave does not own the `data0` region the body falls back to per-lane reads through the CU, which
read 0: no other wave of the modelled CU owns the range (`storeDataP` of a dead region).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:399-434 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943 @ e74d2436 -/
def dsStore (c : WaveConfig) (n : Nat) (i : DsFields) : Body := do
  if i.gds != 0 then return { writes := [.error .unimplementedInstruction] }
  let d : VectorReq := { VectorReq.init .local with
    elemSize := 4, numElems := n, isLoad := false, waitCounterType := .lgkmcnt }
  let d ← liftRd (dsCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let bytes ← liftRd (storeDataP c (unifiedVgpr i.acc i.data0) n exec)
  pure (vectorResult c .local { d with storeData := bytes })

/-- `DsWriteB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:399-434 @ e74d2436 -/
def dsWriteB32 (c : WaveConfig) (i : DsFields) : Body := dsStore c 1 i

end RjIsa.Exec.Hand.Cdna4.Mem
