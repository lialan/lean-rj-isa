-- SPDX-License-Identifier: MIT
import RjIsa.Mem.AtomicOp
import RjArith.Float.Host

/-!
# Atomic read-modify-write semantics

The value an atomic memory operation stores, exactly as the pinned rocjitsu memory pipeline
computes it when the access completes (`docs/atomic.md`):

* `intAtomic` is `apply_int_atomic` (`atomic_op.h`), generic over the word width; its
  `FailureOr` failure is `Fail.unsupported`.
* `fpAtomic` is `fp_mode::atomic_scalar` (FADD, FMIN, FMAX, FCMPSWAP on FP32/FP64 words) and
  `addPacked16` is `fp_mode::atomic_add_packed_16` (PK_ADD_F16, PK_ADD_BF16). The host `float` and
  `double` additions are lean-rj-arith's `Host.addF32`/`Host.addF64` (round to nearest even,
  denormals kept: the default x86 MXCSR the oracle host runs with); `_Float16` conversions are
  `Host.convert`. Every NaN is selected before the host adds, so no host NaN rule is involved.
* `barrierArrive` is `lds_barrier_cell_update_arrive` (`lds_barrier_cell.h`).
* `Route` names the completion path of a lane; `apply` admits the operation as the pipeline does
  (`rejects`, `Fail.rejected`) and then evaluates it with the request flags (`Cfg`) the path
  passes. `rmw` adds what the pipeline does around the evaluator: the lane's response is the value
  memory held before the operation, and the translated scalar and vector paths skip the
  compare-exchange of a failed integer CMPSWAP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:54-135 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:22-193 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1303-1332 @ e74d2436
-/

namespace RjIsa.Mem.Atomic

open RjArith.Float

/-! ## Widths, failures and request flags -/

/-- The element width of an atomic (`elem_size`): the pipeline admits 4- and 8-byte atomics only
(`supported_width`, the scalar `elem_size` check).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2165,979-983 @ e74d2436 -/
inductive Width where
  | b32 | b64
  deriving DecidableEq, Repr, Inhabited

namespace Width

/-- The word size in bits. -/
def bits : Width → Nat
  | .b32 => 32
  | .b64 => 64

/-- The element size in bytes (`elem_size`). -/
def bytes : Width → Nat
  | .b32 => 4
  | .b64 => 8

/-- The width of an `elem_size`, if the pipeline admits it. -/
def ofBytes? : Nat → Option Width
  | 4 => some .b32
  | 8 => some .b64
  | _ => none

end Width

/-- Why no value is stored. -/
inductive Fail where
  /-- `AtomicOp::NONE`: the request is a plain load or store; there is no read-modify-write. -/
  | notAtomic
  /-- The pipeline's admission refuses the operation for this width and path before any memory
  side effect, reporting `UnsupportedOperandValue` (`rejects`). -/
  | rejected
  /-- `apply_int_atomic` returns failure (an operation outside its integer set). -/
  | unsupported
  deriving DecidableEq, Repr, Inhabited

/-- The atomic policy fields of a vector request (`VectorMemState`), with their member
initializers as defaults. The class bodies set them at issue (`docs/atomic.md` lists which);
scalar requests have none of them.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:407-424 @ e74d2436 -/
structure Cfg where
  /-- `packed_denorm_mode`: FP16/BF16 denormal controls of LDS packed additions (bit 0 keeps input
  denormals, bit 1 keeps output denormals). -/
  packedDenormMode : BitVec 32 := 3
  /-- `atomic_denorm_mode`: FP denormal controls of the cache (L2) path. -/
  denormMode : BitVec 32 := 3
  /-- `atomic_lds_denorm_mode`: FP denormal controls of the LDS path. -/
  ldsDenormMode : BitVec 32 := 3
  /-- `atomic_legacy_minmax`: return the original selected bits and propagate signaling NaNs. -/
  legacyMinmax : Bool := true
  /-- `atomic_minmax_snan_wins`: a signaling NaN, the data operand's first, wins MIN/MAX. -/
  minmaxSnanWins : Bool := false
  /-- `atomic_source_nan_first`: cache-path additions select the incoming NaN first. -/
  sourceNanFirst : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The completion path of one lane, which fixes the admission rule and the flags the evaluator
receives.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:897-901,1590-1679,1688-1810,1816-1955 @ e74d2436 -/
inductive Route where
  /-- SMEM atomics (`ScalarMemPipeline`): the integer evaluator only. -/
  | scalar
  /-- Vector atomics completed through the cache or the translated VM (FLAT to global or private
  memory, GLOBAL, SCRATCH, MUBUF): `execute_atomic_rmw` / `execute_translated_atomic_rmw`. -/
  | global
  /-- FLAT atomic lanes the shared aperture routes to LDS: admitted by the global pipeline,
  completed by `execute_lds_atomic_rmw`. -/
  | flatLds
  /-- DS atomics: admitted by the LDS pipeline, completed by `execute_lds_atomic_rmw`. -/
  | lds
  deriving DecidableEq, Repr, Inhabited

/-! ## Operation classes (`atomic_op.h`, `memory_pipeline.cpp`) -/

/-- `atomic_uses_two_sources`: each lane supplies a second operand after its source.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:54-58 @ e74d2436 -/
def usesTwoSources (op : AtomicOp) : Bool :=
  op == .cmpswap || op == .fcmpswap || op == .mskor || op == .wrap

/-- `atomic_is_floating_point`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:60-63 @ e74d2436 -/
def isFloatingPoint (op : AtomicOp) : Bool :=
  op == .fadd || op == .fmin || op == .fmax || op == .fcmpswap || op == .pkAddF16 ||
    op == .pkAddBf16

/-- `fp_mode::ScalarAtomicOp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:22 @ e74d2436 -/
inductive FpOp where
  | fadd | fmin | fmax | fcmpswap
  deriving DecidableEq, Repr, Inhabited

/-- `scalar_fp_atomic_operation`: the operations of the scalar floating evaluator.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1303-1319 @ e74d2436 -/
def fpOp? : AtomicOp → Option FpOp
  | .fadd => some .fadd
  | .fmin => some .fmin
  | .fmax => some .fmax
  | .fcmpswap => some .fcmpswap
  | _ => none

/-- `is_packed_add`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1330-1332 @ e74d2436 -/
def isPacked (op : AtomicOp) : Bool := op == .pkAddF16 || op == .pkAddBf16

/-! ## Integer evaluator (`apply_int_atomic`) -/

/-- One 32-bit half of CONDXCHG32: when bit 31 of the source half is set, the half becomes the
source half with bit 31 cleared.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:76-82 @ e74d2436 -/
def condxchgHalf {n : Nat} (shift : Nat) (src result : BitVec n) : BitVec n :=
  let halfMask : BitVec n := 0xffffffff <<< shift
  let storeMask : BitVec n := 0x7fffffff <<< shift
  if (src >>> shift).getLsbD 31 then (result &&& ~~~halfMask) ||| (src &&& storeMask) else result

/-- CONDXCHG32: the halves `shift = 0, 32, …` below the width, in order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:73-84 @ e74d2436 -/
def condxchg32 {n : Nat} (old src : BitVec n) : BitVec n :=
  (List.range ((n + 31) / 32)).foldl (fun r k => condxchgHalf (32 * k) src r) old

/-- ORDERED_ADD on a 64-bit word: when the low dwords (ordered wave IDs) match, add the high
dwords and advance the 12-bit ID; otherwise keep the word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:89-101 @ e74d2436 -/
def orderedAdd {n : Nat} (old src : BitVec n) : BitVec n :=
  let id : BitVec 32 := old.setWidth 32
  if id != src.setWidth 32 then old
  else
    let value : BitVec 32 := (old >>> 32).setWidth 32 + (src >>> 32).setWidth 32
    (value.setWidth n <<< 32) ||| ((id + 1) &&& 0xfff).setWidth n

/-- `apply_int_atomic<T>(op, old, src, cmp)` for a `T` of `n` bits (`n` = 32 or 64). `std::min`
and `std::max` keep their first argument on ties.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h:65-135 @ e74d2436 -/
def intAtomic {n : Nat} (op : AtomicOp) (old src cmp : BitVec n) : Except Fail (BitVec n) :=
  match op with
  | .swap => .ok src
  | .condxchg32 => .ok (condxchg32 old src)
  | .cmpswap => .ok (if old == cmp then src else old)
  | .mskor => .ok ((old &&& ~~~src) ||| cmp)
  | .orderedAdd => if n == 64 then .ok (orderedAdd old src) else .error .unsupported
  | .add => .ok (old + src)
  | .sub => .ok (old - src)
  | .subClamp => .ok (if src.ule old then old - src else 0)
  | .condSub => .ok (if src.ule old then old - src else old)
  | .wrap => .ok (if src.ule old then old - src else old + cmp)
  | .rsub => .ok (src - old)
  | .smin => .ok (if src.slt old then src else old)
  | .umin => .ok (if src.ult old then src else old)
  | .smax => .ok (if old.slt src then src else old)
  | .umax => .ok (if old.ult src then src else old)
  | .and => .ok (old &&& src)
  | .or => .ok (old ||| src)
  | .xor => .ok (old ^^^ src)
  | .inc => .ok (if src.ule old then 0 else old + 1)
  | .dec => .ok (if old == 0 || src.ult old then src else old - 1)
  | _ => .error .unsupported

/-- `apply_int_atomic<T>(op, 0, 0).succeeded()`: the admission probe of the integer evaluator.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:955,2169-2170 @ e74d2436 -/
def intSupported (n : Nat) (op : AtomicOp) : Bool :=
  match intAtomic (n := n) op 0 0 0 with
  | .ok _ => true
  | .error _ => false

/-! ## Floating evaluator (`fp_mode::atomic_scalar`) -/

/-- The encoding constants of a floating atomic word (`kSign`, `kExponent`, `kQuiet`) and the host
addition of its C++ type (`static_cast<Float>(a + b)`, SSE in the default environment).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:39-45,78-80 @ e74d2436 -/
structure FpWord (n : Nat) where
  sign : BitVec n
  exponent : BitVec n
  quiet : BitVec n
  add : BitVec n → BitVec n → BitVec n

/-- `float` words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:39-44 @ e74d2436 -/
def fp32 : FpWord 32 := ⟨0x80000000, 0x7f800000, 0x00400000, Host.addF32⟩

/-- `double` words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:39-44 @ e74d2436 -/
def fp64 : FpWord 64 := ⟨0x8000000000000000, 0x7ff0000000000000, 0x0008000000000000, Host.addF64⟩

/-- The floating word of a width.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:38-39 @ e74d2436 -/
def Width.fp : (w : Width) → FpWord w.bits
  | .b32 => fp32
  | .b64 => fp64

namespace FpWord

variable {n : Nat} (F : FpWord n)

/-- `kMantissa`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:45 @ e74d2436 -/
def mantissa : BitVec n := ~~~(F.sign ||| F.exponent)

/-- `flush`: a zero exponent field (zero or denormal) becomes the zero of its sign.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:46 @ e74d2436 -/
def flush (b : BitVec n) : BitVec n := if b &&& F.exponent == 0 then b &&& F.sign else b

/-- `is_nan`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:47-49 @ e74d2436 -/
def isNaN (b : BitVec n) : Bool := b &&& F.exponent == F.exponent && b &&& F.mantissa != 0

/-- `is_snan` (the MIN/MAX lambda).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:92 @ e74d2436 -/
def isSNaN (b : BitVec n) : Bool := F.isNaN b && b &&& F.quiet == 0

/-- The magnitude bits (`bits & ~kSign`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:59,74 @ e74d2436 -/
def mag (b : BitVec n) : BitVec n := b &&& ~~~F.sign

/-- The total order key of MIN/MAX: `(b & kSign) ? ~b : b ^ kSign`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:118-119 @ e74d2436 -/
def order (b : BitVec n) : BitVec n := if b &&& F.sign != 0 then ~~~b else b ^^^ F.sign

/-- The FCMPSWAP comparison on the (possibly flushed) inputs: neither is a NaN and the bits are
equal or both are zeros.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:58-60 @ e74d2436 -/
def cmpHolds (oldIn cmpIn : BitVec n) : Bool :=
  !F.isNaN oldIn && !F.isNaN cmpIn &&
    (oldIn == cmpIn || (F.mag oldIn == 0 && F.mag cmpIn == 0))

end FpWord

/-- `fp_mode::atomic_scalar(operation, old, source, compare, denorm_mode, legacy_minmax,
source_nan_first, minmax_snan_wins)`. Bit 0 of `denorm` keeps input denormals (else every input is
flushed), bit 1 keeps output denormals of FADD.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:24-123 @ e74d2436 -/
def fpAtomic {n : Nat} (F : FpWord n) (op : FpOp) (old src cmp : BitVec n) (denorm : BitVec 32)
    (legacy sourceNanFirst snanWins : Bool) : BitVec n :=
  let keepIn := denorm.getLsbD 0
  let oldIn := if keepIn then old else F.flush old
  let srcIn := if keepIn then src else F.flush src
  let cmpIn := if keepIn then cmp else F.flush cmp
  match op with
  | .fcmpswap => if F.cmpHolds oldIn cmpIn then src else old
  | .fadd =>
    if sourceNanFirst && F.isNaN srcIn then srcIn ||| F.quiet
    else if F.isNaN oldIn then oldIn ||| F.quiet
    else if F.isNaN srcIn then srcIn ||| F.quiet
    else if F.mag oldIn == F.exponent && F.mag srcIn == F.exponent &&
        (oldIn ^^^ srcIn) &&& F.sign != 0 then F.sign ||| F.exponent ||| F.quiet
    else
      let r := F.add oldIn srcIn
      if denorm.getLsbD 1 then r else F.flush r
  | .fmin | .fmax =>
    let oldRes := if legacy then old else oldIn
    let srcRes := if legacy then src else srcIn
    let snan? : Option (BitVec n) :=
      if legacy then
        if F.isSNaN oldIn then some (oldIn ||| F.quiet)
        else if F.isSNaN srcIn then some (srcIn ||| F.quiet) else none
      else if snanWins then
        if F.isSNaN srcIn then some (srcIn ||| F.quiet)
        else if F.isSNaN oldIn then some (oldIn ||| F.quiet) else none
      else none
    match snan? with
    | some r => r
    | none =>
      if F.isNaN oldIn then
        if F.isNaN srcIn then (if legacy then oldIn else srcIn) ||| F.quiet else srcRes
      else if F.isNaN srcIn then oldRes
      else
        let selectSrc :=
          if op == .fmin then (F.order srcIn).ult (F.order oldIn)
          else (F.order oldIn).ult (F.order srcIn)
        if selectSrc then srcRes else oldRes

/-! ## Packed 16-bit additions (`fp_mode::atomic_add_packed_16`) -/

/-- `util::bf16_to_f32`: the BF16 encoding in the high half.

Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:126-130 @ e74d2436 -/
def bf16ToF32 (h : BitVec 16) : BitVec 32 := h ++ (0 : BitVec 16)

/-- `util::f32_to_bf16_rne`: round a non-NaN, non-infinite float to nearest even by adding
`0x7fff` plus the kept low bit (a carry into the exponent overflows to infinity); a NaN keeps its
high half with bit 16 set.

Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:138-147 @ e74d2436 -/
def f32ToBf16Rne (f : BitVec 32) : BitVec 16 :=
  let f :=
    if f &&& 0x7f800000 != 0x7f800000 then f + 0x7fff + ((f >>> 16) &&& 1)
    else if f &&& 0xffff != 0 then f ||| 0x10000 else f
  (f >>> 16).setWidth 16

/-- `_Float16` to `float` (`vcvtph2ps`): exact.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:166-167 @ e74d2436 -/
def f16ToF32 (h : BitVec 16) : BitVec 32 := Host.convert .f16 .f32 h

/-- `float` to `_Float16` (`vcvtps2ph` under the default MXCSR): round to nearest even, overflow
to infinity.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:168 @ e74d2436 -/
def f32ToF16 (f : BitVec 32) : BitVec 16 := Host.convert .f32 .f16 f

/-- One component of `detail::add_packed_16<Bf16>`: flush inputs unless bit 0 of `denorm`, the
first NaN (the source's first when `sourceNanFirst`) quieted, the negative quiet NaN for opposite
infinities, otherwise the FP32 sum rounded to the format, flushed unless bit 1 of `denorm`. The
`_Float16` branch is the one g++-13 compiles (`__FLT16_MANT_DIG__` is defined at x86-64-v3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:127-180 @ e74d2436 -/
def addPacked16Half (bf16 : Bool) (a b : BitVec 16) (denorm : BitVec 32) (sourceNanFirst : Bool) :
    BitVec 16 :=
  let expMask : BitVec 16 := if bf16 then 0x7f80 else 0x7c00
  let quietBit : BitVec 16 := if bf16 then 0x0040 else 0x0200
  let flushDenorm (x : BitVec 16) : BitVec 16 := if x &&& expMask == 0 then x &&& 0x8000 else x
  let isNaN (x : BitVec 16) : Bool := expMask.ult (x &&& 0x7fff)
  let a := if denorm.getLsbD 0 then a else flushDenorm a
  let b := if denorm.getLsbD 0 then b else flushDenorm b
  let sum :=
    if sourceNanFirst && isNaN b then b ||| quietBit
    else if isNaN a then a ||| quietBit
    else if isNaN b then b ||| quietBit
    else if a &&& 0x7fff == expMask && b &&& 0x7fff == expMask && a ^^^ b == 0x8000 then
      0x8000 ||| expMask ||| quietBit
    else if bf16 then f32ToBf16Rne (Host.addF32 (bf16ToF32 a) (bf16ToF32 b))
    else f32ToF16 (Host.addF32 (f16ToF32 a) (f16ToF32 b))
  if denorm.getLsbD 1 then sum else flushDenorm sum

/-- `fp_mode::atomic_add_packed_16`: the two 16-bit components, low first.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h:135-139,177-193 @ e74d2436 -/
def addPacked16 (old src : BitVec 32) (bf16 : Bool) (denorm : BitVec 32) (sourceNanFirst : Bool) :
    BitVec 32 :=
  let lo := addPacked16Half bf16 (old.setWidth 16) (src.setWidth 16) denorm sourceNanFirst
  let hi := addPacked16Half bf16 ((old >>> 16).setWidth 16) ((src >>> 16).setWidth 16) denorm
    sourceNanFirst
  hi ++ lo

/-! ## LDS-only operations -/

/-- `lds_barrier_cell_update_arrive(state, update)`: subtract the update from the packed phase
and pending count (the low dword); when bit 28 of the difference is set (roll-under) reload the
pending count from the initial count (bits 47:32).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_barrier_cell.h:17-59 @ e74d2436 -/
def barrierArrive {n : Nat} (state : BitVec n) (update : BitVec 32) : BitVec n :=
  let next : BitVec 32 := state.setWidth 32 - update
  let result := (state &&& ~~~(0xffffffff : BitVec n)) ||| next.setWidth n
  if next.getLsbD 28 then
    (result &&& ~~~(0x1fffffff : BitVec n)) ||| ((state >>> 32) &&& 0xffff)
  else result

/-! ## Admission and the completion paths -/

/-- Whether the pipeline refuses the operation before any side effect: the scalar pipeline
admits the operations of the 32-bit integer evaluator (`ScalarMemPipeline::initiate_access`);
the vector pipelines (`rejects_atomic_operation`, `local` for DS requests) admit the floating
evaluator's operations and the integer evaluator's at the width, packed additions on 4 bytes, and
on LDS APPEND/CONSUME on 4 bytes and BARRIER_ARRIVE on 8. `NONE` is never refused (it is not an
atomic).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:953-958 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2161-2180,2239,2808 @ e74d2436 -/
def rejects (r : Route) (op : AtomicOp) (w : Width) : Bool :=
  if op == .none then false
  else match r with
  | .scalar => !intSupported 32 op
  | _ =>
    let isLocal := r == .lds
    !((fpOp? op).isSome || intSupported w.bits op ||
      (w == .b32 && isPacked op) ||
      (isLocal && ((w == .b32 && (op == .append || op == .consume)) ||
        (w == .b64 && op == .barrierArrive))))

/-- One lane of the cache and translated vector paths (the `mutation` lambda of
`execute_atomic_rmw` and the loop body of `execute_translated_atomic_rmw`): packed additions with
denormal mode 3 and the request's `atomic_source_nan_first`, the floating evaluator with
`atomic_denorm_mode`, otherwise the integer evaluator.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1620-1654 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1767-1798 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1321-1328 @ e74d2436 -/
def globalLane (cfg : Cfg) (op : AtomicOp) :
    (w : Width) → BitVec w.bits → BitVec w.bits → BitVec w.bits → Except Fail (BitVec w.bits)
  | .b32, old, src, cmp =>
    if isPacked op then .ok (addPacked16 old src (op == .pkAddBf16) 3 cfg.sourceNanFirst)
    else match fpOp? op with
      | some f => .ok (fpAtomic fp32 f old src cmp cfg.denormMode cfg.legacyMinmax
          cfg.sourceNanFirst cfg.minmaxSnanWins)
      | none => intAtomic op old src cmp
  | .b64, old, src, cmp =>
    match fpOp? op with
    | some f => .ok (fpAtomic fp64 f old src cmp cfg.denormMode cfg.legacyMinmax
        cfg.sourceNanFirst cfg.minmaxSnanWins)
    | none => intAtomic op old src cmp

/-- One lane of `execute_lds_atomic_rmw`: APPEND/CONSUME add/subtract `src` (the pipeline passes
the active lane count), packed additions with `packed_denorm_mode` and the source's NaN first,
BARRIER_ARRIVE with the low dword of `src` as the update, the floating evaluator with
`atomic_lds_denorm_mode` and the source's NaN first (`local`), otherwise the integer evaluator.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1828-1856 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1881-1938 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1321-1328 @ e74d2436 -/
def ldsLane (cfg : Cfg) (op : AtomicOp) :
    (w : Width) → BitVec w.bits → BitVec w.bits → BitVec w.bits → Except Fail (BitVec w.bits)
  | w, old, src, cmp =>
    if op == .append then .ok (old + src)
    else if op == .consume then .ok (old - src)
    else match w, old, src, cmp with
    | .b32, old, src, cmp =>
      if isPacked op then .ok (addPacked16 old src (op == .pkAddBf16) cfg.packedDenormMode true)
      else match fpOp? op with
        | some f => .ok (fpAtomic fp32 f old src cmp cfg.ldsDenormMode cfg.legacyMinmax true
            cfg.minmaxSnanWins)
        | none => intAtomic op old src cmp
    | .b64, old, src, cmp =>
      if op == .barrierArrive then .ok (barrierArrive old (src.setWidth 32))
      else match fpOp? op with
        | some f => .ok (fpAtomic fp64 f old src cmp cfg.ldsDenormMode cfg.legacyMinmax true
            cfg.minmaxSnanWins)
        | none => intAtomic op old src cmp

/-- The value a lane's atomic stores: `Fail.notAtomic` for `NONE`, `Fail.rejected` when the
pipeline refuses the operation (`rejects`), otherwise the path's evaluator on the old memory
value, the lane's source (`data[0]`) and its compare or second operand (`data[1]`, 0 for
operations that do not use two sources). The pipeline reads `old` from memory and returns it to
the lane (`rmw`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:897-901,953-958 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:2161-2180 @ e74d2436 -/
def apply (r : Route) (cfg : Cfg) (op : AtomicOp) (w : Width) (old src cmp : BitVec w.bits) :
    Except Fail (BitVec w.bits) :=
  if op == .none then .error .notAtomic
  else if rejects r op w then .error .rejected
  else match r with
  | .scalar => intAtomic op old src cmp
  | .global => globalLane cfg op w old src cmp
  | .flatLds | .lds => ldsLane cfg op w old src cmp

/-- The completion of one lane: the response and the stored value. -/
structure Lane (n : Nat) where
  /-- The lane's response (`response_data`): the value memory held before the operation. -/
  returned : BitVec n
  /-- The value memory holds after the operation. -/
  stored : BitVec n
  /-- Whether the translated paths issue the compare-exchange: not for a failed integer CMPSWAP
  on the scalar and global paths, which return the loaded value without writing. -/
  exchanges : Bool
  deriving DecidableEq, Repr

/-- What the pipeline does with one lane: read `old`, store `apply`'s value, respond with `old`
(APPEND/CONSUME broadcast the old counter to every active lane). On the translated scalar and
global paths a failed integer CMPSWAP skips the compare-exchange.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:914-937 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1656-1675 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1774-1798,1844-1853,1907-1908,1939-1940 @ e74d2436 -/
def rmw (r : Route) (cfg : Cfg) (op : AtomicOp) (w : Width) (old src cmp : BitVec w.bits) :
    Except Fail (Lane w.bits) := do
  let stored ← apply r cfg op w old src cmp
  let skips := (r == .scalar || r == .global) && op == .cmpswap && old != cmp
  pure { returned := old, stored, exchanges := !skips }

/-- `popcount(lane_mask)` as the 32-bit APPEND/CONSUME operand.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:1843 @ e74d2436 -/
def activeCount (laneMask : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 64).countP (laneMask.getLsbD ·))

end RjIsa.Mem.Atomic
