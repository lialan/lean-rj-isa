-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Types
import RjIsa.Operand.Access

/-!
# Undefined-behaviour diagnostics

rocjitsu reports conditions the architecture leaves undefined through
`Wavefront::report_undefined_behavior`, which only counts and logs them
(`ComputeUnitCore::report_undefined_behavior`, the CU's `isa_diagnostic_count`): the instruction's
effects are unchanged. A Lean body reports each call as `Event.undefinedBehavior reason` (native's
reason text) at the same point, so the count of these events is the native count. The cdna4
sites (no other `report_undefined_behavior` call is reachable on cdna4):

* `resolve_src_scalar64` and `resolve_dst_write64`: a 64-bit scalar selector whose high word
  leaves its register region (`scalar_pair_crosses_register_region`), once per resolve. This file
  has the reachability of one resolve under each operand accessor (`src64P`, `lane64`, `dst64P`,
  `maskSrcP`, `maskDstP`, `vector64`); the family glue calls them where it calls the accessor;
* the SMEM address calculation: a negative combined offset of a non-buffer access
  (`RjIsa.Glue.Mem.smemNegativeOffsetUbP`, `RjIsa.Glue.Sctrl.smemAddressP`);
* the branch stack (`RjIsa.Glue.Sctrl`);
* the cdna4 LDS transpose loads (`RjIsa.Glue.Mem.dsTransposeUbP`);
* the static MFMA broadcast check of `execute_instruction_locked` (`staticUb`): it runs before
  the class callback, so `RjIsa.Step` reports it, not the callback (the FFI handler, which is the
  callback, does not).

`withEvents` adds the events of a body's reads and commits around a body without changing
anything else it does.
-/

namespace RjIsa.Glue.Diag

open RjIsa.Operand RjIsa.Exec

/-- One `report_undefined_behavior(reason)` call: the CU counts it and logs the reason.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2046-2048 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2085-2095 @ e74d2436 -/
def ub (reason : String) : List Event := [.undefinedBehavior reason]

/-- The reason of `resolve_src_scalar64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def srcCross : String := "64-bit scalar source crosses a register region"

/-- The reason of `resolve_dst_write64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def dstCross : String := "64-bit scalar destination crosses a register region"

/-- `read_scalar64_exec` and `read_lane64_exec` resolve the selector (`resolve_src_scalar64`)
unless the operand reads nothing, has a literal widening or is an immediate (`readScalar64ExecP`,
`readLane64ExecP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:244-271 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:292-310 @ e74d2436 -/
def exec64Resolves (o : Opnd) : Bool := o.readsValue && o.widening.isNone && !o.type.isImmediate

/-- The diagnostics of one `RegisterAccess::read_lane64` (`readLane64P`): a delegated or VGPR
operand reads storage, every other operand that resolves its selector reports a crossing pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1329-1341 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def lane64 (c : WaveConfig) (o : Opnd) : List Event :=
  if scalarPairCrossesRegion c o.ev && o.delegate.isNone &&
      (resolvedVgprOffset o.type o.ev).isNone && exec64Resolves o then ub srcCross
  else []

/-- The diagnostics of one `RegisterAccess::read_scalar64` (`readScalar64P`): the backend read
(`read_scalar64_exec`) of a crossing selector, unless a VGPR base is remapped or outside the
storage.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1255-1266 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def src64P (c : WaveConfig) (o : Opnd) : Rd (List Event) :=
  if !(scalarPairCrossesRegion c o.ev && exec64Resolves o) then pure []
  else do
    let base ← simdVgprBaseP c o false
    pure (match base with
      | some b =>
        if (remappedValuSource c o b 2).isNone && validOperandVgprRange c b 2 then ub srcCross
        else []
      | none => ub srcCross)

/-- The diagnostics of one `RegisterAccess::write_scalar64` (`writeScalar64P`): the backend
write (`write_scalar64_exec`) of a writable operand with a crossing selector, unless a VGPR base
is outside the storage.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1400-1407 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def dst64P (c : WaveConfig) (o : Opnd) : Rd (List Event) :=
  if !(scalarPairCrossesRegion c o.ev && o.writable) then pure []
  else do
    let base ← simdVgprBaseP c o true
    pure (match base with
      | some b => if validOperandVgprRange c b 2 then ub dstCross else []
      | none => ub dstCross)

/-- The diagnostics of `read_wave_mask_scalar` (`readWaveMaskScalarP`): wave64 reads a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:117-122 @ e74d2436 -/
def maskSrcP (c : WaveConfig) (o : Opnd) : Rd (List Event) :=
  match c.waveSize with
  | .w32 => pure []
  | .w64 => src64P c o

/-- The diagnostics of `write_explicit_lane_mask` (`writeWaveMaskScalarP`): wave64 writes a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:90-97,112-115 @ e74d2436 -/
def maskDstP (c : WaveConfig) (o : Opnd) : Rd (List Event) :=
  match c.waveSize with
  | .w32 => pure []
  | .w64 => dst64P c o

/-- The diagnostics of a numeric `VectorInput64` on the lanes of `mask`: an empty mask reads
nothing; a register region (VGPR) and a constant read no selector; a SIMD-capable scalar
operand reads one value (`read_operand64`, the view's scalar fallback `read_lane64(wf, 0)`). A
crossing selector resolves, so it is SIMD-capable, and the per-lane loop of other operands never
reports.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-319 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:536-586 @ e74d2436 -/
def vector64 (c : WaveConfig) (o : Opnd) (mask : BitVec 64) : List Event :=
  if mask == 0 then [] else lane64 c o

/-- The number of lanes of a mask a wave of `c` loops over (`for lane < wf_size()`, the lanes of
the mask).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:254-280 @ e74d2436 -/
def maskLanes (c : WaveConfig) (mask : BitVec 64) : Nat :=
  (List.range c.lanes).countP (mask.getLsbD ·)

/-! ## Static diagnostics -/

/-- The reason of the static MFMA broadcast check.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2054 @ e74d2436 -/
def mfmaBroadcast : String := "invalid MFMA CBSZ/ABID broadcast controls"

/-- The cdna4 classes whose decoder sets `INVALID_MFMA_BROADCAST` and the block count their
check allows: `(1 << cbsz) > max || (cbsz != 0 && abid >= (1 << cbsz))`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:1337-1339 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:1821-1823 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:1877-1879 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:1933-1935 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:4331-4333 @ e74d2436 -/
def mfmaBroadcastMax : Nat → Option Nat
  | 652 | 653 | 654 | 655 | 665 | 666 | 673 | 674 | 681 | 682 | 683 | 684 | 690 | 691 => some 1
  | 700 | 701 | 702 | 703 | 704 | 705 | 706 | 707 => some 1
  | 661 | 669 | 677 | 687 => some 2
  | 662 | 670 | 678 | 688 => some 4
  | 663 | 671 | 679 | 689 => some 16
  | _ => none

/-- `check_static_isa_diagnostics` on cdna4 (only `INVALID_MFMA_BROADCAST` is set by a cdna4
decoder): one report for an MFMA whose CBSZ/ABID controls are invalid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:197-205 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2054 @ e74d2436 -/
def staticUb (i : Decode.DecodedInst) : List Event :=
  match mfmaBroadcastMax i.cls with
  | none => []
  | some max =>
    let cbsz := (i.fields.lookup "cbsz").getD 0
    let abid := (i.fields.lookup "abid").getD 0
    if 2 ^ cbsz > max || (cbsz != 0 && abid ≥ 2 ^ cbsz) then ub mfmaBroadcast else []

/-! ## Around a body -/

/-- `b` with the diagnostics `pre` (of reads that run before `b` can stop) in front of its
events and, when `b` reports no execution error, `post r` (of a commit that runs only on its
successful path) after them. Both read the state the body runs on; nothing else changes, as a
`report_undefined_behavior` call only counts and logs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2085-2095 @ e74d2436 -/
def withEvents (pre : Rd (List Event)) (post : Result → Rd (List Event)) (b : Body) : Body := do
  let e ← liftRd pre
  let r ← b
  let e' ← liftRd (if failed r.writes then pure [] else post r)
  return { r with events := e ++ r.events ++ e' }

/-- `withEvents pre post b` when an operand of `ops` has a crossing 64-bit scalar selector, else
`b` itself: every accessor above reports only for such an operand, so with `ops` the operands
`pre` and `post` read and write, the events are the same and an instruction without one runs `b`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def withEventsIf (c : WaveConfig) (ops : List Opnd) (pre : Rd (List Event))
    (post : Result → Rd (List Event)) (b : Body) : Body :=
  bif ops.any (fun o => scalarPairCrossesRegion c o.ev) then withEvents pre post b else b

/-- `b` with the diagnostics `es`, already computed, in front of its events (the calls change
nothing else).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2085-2095 @ e74d2436 -/
def addEvents (es : List Event) (b : Body) : Body := do
  let r ← b
  return { r with events := es ++ r.events }

end RjIsa.Glue.Diag
