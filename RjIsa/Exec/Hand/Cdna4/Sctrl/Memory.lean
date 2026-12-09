-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Sctrl

/-!
# SCTRL bodies: cache maintenance and clocks (cdna4)

The SMEM cache operations (`s_dcache_inv(_vol)`, `s_dcache_wb(_vol)`, `s_dcache_discard(_x2)`),
the clock reads `s_memtime`/`s_memrealtime`, and `buffer_wbl2`/`buffer_inv`. The model keeps no
cache contents: a cache operation is an event (`CacheOp`), a clock read writes the CU clock
(`WaveState.cu`) to SDATA and reports the read.
-/

namespace RjIsa.Exec.Hand.Cdna4.Sctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Glue.Sctrl

/-- `SDcacheInvSmem::execute_impl` and `SDcacheInvVolSmem::execute_impl`:
`l1_scalar().invalidate_all()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:501 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:507-509 @ e74d2436 -/
def sDcacheInv : Body := pure { writes := [], events := [.cache .scalarInvalidateAll] }

/-- `SDcacheWbSmem::execute_impl` and `SDcacheWbVolSmem::execute_impl`:
`l1_scalar().writeback_all(process_id)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:503-505 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:511-513 @ e74d2436 -/
def sDcacheWb : Body := do
  let pid ← liftRd (get64 .processId)
  return { writes := [], events := [.cache (.scalarWritebackAll (pid.setWidth 32))] }

/-- `SDcacheDiscardSmem::execute_impl` (`lines` 1) and `SDcacheDiscardX2Smem::execute_impl`
(`lines` 2): discard at the SMEM address when it resolves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:531-541 @ e74d2436 -/
def sDcacheDiscard (c : WaveConfig) (i : Decode.DecodedInst) (lines : Nat) : Body := do
  let (addr?, ub) ← liftRd (smemAddressP c i)
  let pid ← liftRd (get64 .processId)
  return { writes := [], events := ub ++ match addr? with
    | some a => [.cache (.scalarDiscard a lines (pid.setWidth 32))]
    | none => [] }

/-- `execute_s_memtime_smem` (`shaderCycles`) and `execute_s_memrealtime_smem` (`realtimeClock`):
the 64-bit clock to `SDATA` and `SDATA + 1` through `write_scalar_selector`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:347-361 @ e74d2436 -/
def sClockRead (c : WaveConfig) (realtime : Bool) (sdata : Nat) : Body := do
  let t ← liftRd (get64 (.cu (if realtime then .realtime else .shaderCycles)))
  let w0 ← liftRd (writeScalarSelectorP c sdata (lo32 t))
  let w1 ← liftRd (writeScalarSelectorP c (sdata + 1) (hi32 t))
  return { writes := w0 ++ w1, events := [if realtime then .realtimeClock else .shaderCycles] }

/-- `execute_buffer_wbl2_mubuf`: `l2()->flush_all(process_id)` (a CU without an L2 drops the
request).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:46-50 @ e74d2436 -/
def bufferWbl2Mubuf : Body := do
  let pid ← liftRd (get64 .processId)
  return { writes := [], events := [.cache (.l2FlushAll (pid.setWidth 32))] }

/-- `BufferInvMubuf::execute_impl`: with SC1, invalidate the vector L1 and the L2 buffer scope
SC0 (a CU without an L2 drops that request); without SC1 nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/mubuf_exec.cpp:1170-1178 @ e74d2436 -/
def bufferInvMubuf (sc0 sc1 : Nat) : Body :=
  pure { writes := [], events :=
    if sc1 == 0 then [] else [.cache .vectorInvalidateAll, .cache (.l2InvalidateBufferScope (sc0 != 0))] }

end RjIsa.Exec.Hand.Cdna4.Sctrl
