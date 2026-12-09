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
and hands over nothing; otherwise a local request (4-byte elements, LGKMCNT) with the addresses;
with a non-empty EXEC and a `data0` region the wave owns, the EXEC lanes' payload and the
request, else no request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:399-426 @ e74d2436 -/
def dsStore (c : WaveConfig) (n : Nat) (i : DsFields) : Body := do
  if i.gds != 0 then return { writes := [.error .unimplementedInstruction] }
  let d : VectorReq := { VectorReq.init .local with
    elemSize := 4, numElems := n, isLoad := false, waitCounterType := .lgkmcnt }
  let d ← liftRd (dsCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let data := unifiedVgpr i.acc i.data0
  if regionLive c data n exec then
    let bytes ← liftRd (storeDataP c data n exec)
    pure (vectorResult c .local { d with storeData := bytes })
  else done []

/-- `DsWriteB32Ds::execute_impl`. -/
def dsWriteB32 (c : WaveConfig) (i : DsFields) : Body := dsStore c 1 i

end RjIsa.Exec.Hand.Cdna4.Mem
