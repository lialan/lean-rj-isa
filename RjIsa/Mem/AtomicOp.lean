-- SPDX-License-Identifier: MIT

/-!
# Memory atomic operations

The atomic operation a memory request carries, shared by the request model (Phase 3 U-ADDR) and
the atomic semantics (U-ATOM). The constructors follow `AtomicOp`'s declaration order, so
`AtomicOp.ctorIdx` is the C++ enum value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:21-52 @ e74d2436
-/

namespace RjIsa.Mem

/-- `AtomicOp` (`atomic_op.h`), in declaration order. -/
inductive AtomicOp where
  | none | swap | condxchg32 | cmpswap | mskor | add | sub | subClamp | condSub | wrap | rsub
  | smin | umin | smax | umax | and | or | xor | inc | dec | fcmpswap | fadd | pkAddF16
  | pkAddBf16 | fmin | fmax | append | consume | barrierArrive | orderedAdd
  deriving DecidableEq, Repr, Inhabited

namespace AtomicOp

/-- Every operation, in declaration order. -/
def all : List AtomicOp :=
  [.none, .swap, .condxchg32, .cmpswap, .mskor, .add, .sub, .subClamp, .condSub, .wrap, .rsub,
   .smin, .umin, .smax, .umax, .and, .or, .xor, .inc, .dec, .fcmpswap, .fadd, .pkAddF16,
   .pkAddBf16, .fmin, .fmax, .append, .consume, .barrierArrive, .orderedAdd]

/-- The C++ enumerator name. -/
def name : AtomicOp → String
  | .none => "NONE" | .swap => "SWAP" | .condxchg32 => "CONDXCHG32" | .cmpswap => "CMPSWAP"
  | .mskor => "MSKOR" | .add => "ADD" | .sub => "SUB" | .subClamp => "SUB_CLAMP"
  | .condSub => "COND_SUB" | .wrap => "WRAP" | .rsub => "RSUB" | .smin => "SMIN" | .umin => "UMIN"
  | .smax => "SMAX" | .umax => "UMAX" | .and => "AND" | .or => "OR" | .xor => "XOR" | .inc => "INC"
  | .dec => "DEC" | .fcmpswap => "FCMPSWAP" | .fadd => "FADD" | .pkAddF16 => "PK_ADD_F16"
  | .pkAddBf16 => "PK_ADD_BF16" | .fmin => "FMIN" | .fmax => "FMAX" | .append => "APPEND"
  | .consume => "CONSUME" | .barrierArrive => "BARRIER_ARRIVE" | .orderedAdd => "ORDERED_ADD"

/-- The C++ enum value. -/
def value (op : AtomicOp) : Nat := op.ctorIdx

/-- The operation with a C++ enumerator name. -/
def ofName? (s : String) : Option AtomicOp := all.find? (·.name == s)

/-- The operation with a C++ enum value. -/
def ofValue? (n : Nat) : Option AtomicOp := all[n]?

theorem ofName?_name (op : AtomicOp) : ofName? op.name = some op := by
  cases op <;> rfl

theorem ofValue?_value (op : AtomicOp) : ofValue? op.value = some op := by
  cases op <;> rfl

end AtomicOp

end RjIsa.Mem
