-- SPDX-License-Identifier: MIT
import RjIsa.State.Types

/-!
# Issue metadata of a memory instruction

What the compute unit reads from a memory instruction besides its request when it routes and
issues it (`docs/memory.md`, "Completion"): the architectural operation and addressing family
(`set_amdgpu_operation`, `set_amdgpu_memory`, reported in the routed-access observation) and the
counter obligations (`set_memory_issue_info`, the wait-counter increments of the issue). The
generated constructors set them, some selecting by the encoding's `seg` (FLAT) or `gds` (DS)
field; `RjIsa.Mem.Gen.Cdna4Meta` holds them per cdna4 class (`tools/mem/gen_mem_meta.py`).
-/

namespace RjIsa.Mem

/-- `MemoryAddressing`, in declaration order (`value` is the C++ enumerator).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_metadata.h:17-31 @ e74d2436 -/
inductive Addressing where
  | none | scalar | flat | global | scratch | buffer | typedBuffer | image | lds | gds | directLds
  | tensor | cluster
  deriving DecidableEq, Repr, Inhabited

def Addressing.value (a : Addressing) : Nat := a.ctorIdx

/-- `MemoryCompletionClass`, in declaration order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/memory_issue.h:28-41 @ e74d2436 -/
inductive CompletionClass where
  | unclassified | vmem | lds | gds | asyncLoad | asyncStore | tensor | unordered
  deriving DecidableEq, Repr, Inhabited

/-- `MemoryCounterObligation`: one counter, its completion class and its increment (1 or 2).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/memory_issue.h:43-80 @ e74d2436 -/
structure Obligation where
  counter : WaitCounterType
  cls : CompletionClass
  inc : Nat := 1
  deriving DecidableEq, Repr

/-- `MemoryIssueInfo`: the counter obligations and the EXEC policy.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/memory_issue.h:103-200 @ e74d2436 -/
structure IssueInfo where
  obligations : List Obligation := []
  execMasked : Bool := true
  countsWithEmptyExec : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Whether a counter belongs to the VMEM domain (`for_flat_memory_domains`). -/
def vmemCounter : WaitCounterType → Bool
  | .vmcnt | .vscnt | .loadcnt | .storecnt => true
  | _ => false

/-- Whether a counter belongs to the DS domain (`for_flat_memory_domains`). -/
def dsCounter : WaitCounterType → Bool
  | .lgkmcnt | .dscnt => true
  | _ => false

/-- `MemoryIssueInfo::for_flat_memory_domains`: keep the VMEM obligations when `vmem`, the DS ones
when `lds`, and every other one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/memory_issue.h:170-196 @ e74d2436 -/
def IssueInfo.forFlatMemoryDomains (i : IssueInfo) (vmem lds : Bool) : IssueInfo :=
  { i with obligations := i.obligations.filter fun o =>
      if vmemCounter o.counter then vmem else if dsCounter o.counter then lds else true }

/-- `MemoryPipeline::issue_counters` from issue info: every obligation's counter, `inc` times.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:99-118 @ e74d2436 -/
def IssueInfo.tokens (i : IssueInfo) : List WaitCounterType :=
  i.obligations.flatMap fun o => List.replicate o.inc o.counter

/-- `flat_issues_both_counter_domains` on CDNA1-4: a FLAT issue keeps both counter positions
unless EXEC is zero.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/memory_issue.h:19-23 @ e74d2436 -/
def flatIssuesBothCounterDomains (exec : BitVec 64) : Bool := exec != 0

/-- One encoding variant of a class: operation, addressing family and issue info. -/
structure Variant where
  operation : Nat
  addressing : Addressing
  obligations : List Obligation
  execMasked : Bool
  deriving DecidableEq, Repr, Inhabited

def Variant.info (v : Variant) : IssueInfo :=
  { obligations := v.obligations, execMasked := v.execMasked }

/-- The encoding field a class's metadata selects by. -/
inductive Selector where
  | none | seg | gds
  deriving DecidableEq, Repr

/-- A memory class's metadata: the variant at each value of its selector field. -/
structure ClassMeta where
  sel : Selector
  variants : Array Variant
  deriving Repr

/-- The variant of an instruction whose selector field is `v` (FLAT `seg` 3 is the FLAT row of
the constructor's conditionals, like 0). -/
def ClassMeta.variant (m : ClassMeta) (v : Nat) : Variant :=
  match m.sel with
  | .none => m.variants[0]!
  | .seg => m.variants[if v < 3 then v else 0]!
  | .gds => m.variants[if v == 0 then 0 else 1]!

end RjIsa.Mem
