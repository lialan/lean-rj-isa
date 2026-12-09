-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Atomic

/-!
# Lemmas about the atomic semantics

Properties of `RjIsa.Mem.Atomic` (`docs/atomic.md`):

* admission: the operations each path admits at each width (`admitted_*`), and every
  (path, operation, width) the cdna4 atomic forms reach is admitted (`cdna4Reachable_admitted`);
* the integer operations are the `BitVec` operations on every path (`apply_intOp`, `apply_add`,
  …), with their arithmetic meaning (`apply_umin_toNat`, `apply_smin_toInt`, `apply_inc_toNat`,
  …);
* CMPSWAP stores the source exactly when the old value equals the compare value, on every path
  (`apply_cmpswap`); FCMPSWAP exactly when the inputs, flushed under the path's denormal mode,
  compare equal as floats (`apply_fcmpswap_global`, `apply_fcmpswap_lds`);
* the lane's response is the value memory held before the operation (`rmw_returned`), its
  stored value is `apply`'s (`rmw_stored`), and the translated paths skip the compare-exchange
  exactly for a failed integer CMPSWAP, whose stored value is the old one (`rmw_exchanges`,
  `rmw_skip_stored`);
* operations with one source ignore the compare operand (`apply_cmp_irrelevant`), and an
  admitted operation never fails in the evaluator (`apply_ne_unsupported`).
-/

namespace RjIsa.Mem.Atomic

/-! ## Admission -/

/-- The integer operations every path evaluates with `intAtomic` at both widths. -/
def isIntOp : AtomicOp → Bool
  | .swap | .condxchg32 | .cmpswap | .mskor | .add | .sub | .subClamp | .condSub | .wrap | .rsub
  | .smin | .umin | .smax | .umax | .and | .or | .xor | .inc | .dec => true
  | _ => false

/-- The operations a path admits at a width, in declaration order. -/
def admitted (r : Route) (w : Width) : List AtomicOp :=
  AtomicOp.all.filter fun op => op != .none && !rejects r op w

theorem admitted_scalar (w : Width) : admitted .scalar w = AtomicOp.all.filter isIntOp := by
  cases w <;> decide

theorem admitted_global_b32 :
    admitted .global .b32 =
      AtomicOp.all.filter isIntOp ++ [.fcmpswap, .fadd, .pkAddF16, .pkAddBf16, .fmin, .fmax] := by
  decide

theorem admitted_global_b64 :
    admitted .global .b64 =
      AtomicOp.all.filter isIntOp ++ [.fcmpswap, .fadd, .fmin, .fmax, .orderedAdd] := by
  decide

theorem admitted_flatLds (w : Width) : admitted .flatLds w = admitted .global w := by
  cases w <;> decide

theorem admitted_lds_b32 :
    admitted .lds .b32 =
      AtomicOp.all.filter isIntOp ++
        [.fcmpswap, .fadd, .pkAddF16, .pkAddBf16, .fmin, .fmax, .append, .consume] := by
  decide

theorem admitted_lds_b64 :
    admitted .lds .b64 =
      AtomicOp.all.filter isIntOp ++ [.fcmpswap, .fadd, .fmin, .fmax, .barrierArrive, .orderedAdd] := by
  decide

/-- The (path, operation, width) triples the 202 cdna4 atomic forms reach: the SMEM forms on the
scalar path, MUBUF on the global path, FLAT on the global path and (shared aperture) on the
FLAT-to-LDS path, DS on the LDS path (`docs/atomic.md`; every form in the O1 memory corpus). -/
def cdna4Reachable : List (Route × AtomicOp × Width) :=
  let both (r : Route) (ops : List AtomicOp) : List (Route × AtomicOp × Width) :=
    ops.flatMap fun op => [(r, op, .b32), (r, op, .b64)]
  let smem : List AtomicOp :=
    [.swap, .cmpswap, .add, .sub, .smin, .umin, .smax, .umax, .and, .or, .xor, .inc, .dec]
  let vmem := smem ++ [.fadd]
  both .scalar smem ++
    ([Route.global, .flatLds].flatMap fun r =>
      both r vmem ++ [(r, .fmin, .b64), (r, .fmax, .b64), (r, .pkAddF16, .b32), (r, .pkAddBf16, .b32)]) ++
    both .lds (vmem ++ [.fcmpswap, .fmin, .fmax, .mskor, .rsub]) ++
    [(.lds, .wrap, .b32), (.lds, .pkAddF16, .b32), (.lds, .pkAddBf16, .b32), (.lds, .append, .b32),
     (.lds, .consume, .b32), (.lds, .condxchg32, .b64)]

set_option maxRecDepth 8192 in
theorem cdna4Reachable_length : cdna4Reachable.length = 134 := by decide

set_option maxRecDepth 8192 in
theorem cdna4Reachable_admitted :
    ∀ t ∈ cdna4Reachable, t.2.1 ≠ .none ∧ rejects t.1 t.2.1 t.2.2 = false := by
  decide

theorem apply_none (r : Route) (cfg : Cfg) (w : Width) (old src cmp : BitVec w.bits) :
    apply r cfg .none w old src cmp = .error .notAtomic := rfl

theorem apply_rejected (r : Route) (cfg : Cfg) (op : AtomicOp) (w : Width)
    (old src cmp : BitVec w.bits) (hop : op ≠ .none) (h : rejects r op w = true) :
    apply r cfg op w old src cmp = .error .rejected := by
  simp [apply, hop, h]

/-! ## Integer operations -/

variable (r : Route) (cfg : Cfg) (w : Width) (old src cmp : BitVec w.bits)

/-- Admission guarantees the evaluator: `apply` never fails with `Fail.unsupported`, so the
pipeline's `.value()` on the evaluator's `FailureOr` never fails on an admitted operation. -/
theorem apply_ne_unsupported (op : AtomicOp) :
    apply r cfg op w old src cmp ≠ .error .unsupported := by
  cases op <;> cases r <;> cases w <;> (intro h; cases h)

/-- Every path evaluates the integer operations with `intAtomic`. -/
theorem apply_intOp (op : AtomicOp) (h : isIntOp op = true) :
    apply r cfg op w old src cmp = intAtomic op old src cmp := by
  cases op <;> first | exact absurd h (by decide) | (cases r <;> cases w <;> rfl)

theorem apply_swap : apply r cfg .swap w old src cmp = .ok src :=
  apply_intOp r cfg w old src cmp .swap rfl

theorem apply_add : apply r cfg .add w old src cmp = .ok (old + src) :=
  apply_intOp r cfg w old src cmp .add rfl

theorem apply_sub : apply r cfg .sub w old src cmp = .ok (old - src) :=
  apply_intOp r cfg w old src cmp .sub rfl

theorem apply_rsub : apply r cfg .rsub w old src cmp = .ok (src - old) :=
  apply_intOp r cfg w old src cmp .rsub rfl

theorem apply_and : apply r cfg .and w old src cmp = .ok (old &&& src) :=
  apply_intOp r cfg w old src cmp .and rfl

theorem apply_or : apply r cfg .or w old src cmp = .ok (old ||| src) :=
  apply_intOp r cfg w old src cmp .or rfl

theorem apply_xor : apply r cfg .xor w old src cmp = .ok (old ^^^ src) :=
  apply_intOp r cfg w old src cmp .xor rfl

theorem apply_mskor : apply r cfg .mskor w old src cmp = .ok ((old &&& ~~~src) ||| cmp) :=
  apply_intOp r cfg w old src cmp .mskor rfl

theorem apply_wrap :
    apply r cfg .wrap w old src cmp = .ok (if src.ule old then old - src else old + cmp) :=
  apply_intOp r cfg w old src cmp .wrap rfl

/-- The stored value of an integer operation, when it is `.ok`. -/
private theorem ok_value {op : AtomicOp} (hop : isIntOp op = true) {v e : BitVec w.bits}
    (he : intAtomic op old src cmp = .ok e) (h : apply r cfg op w old src cmp = .ok v) : v = e := by
  rw [apply_intOp r cfg w old src cmp op hop, he] at h
  exact (Except.ok.inj h).symm

theorem apply_umin_toNat {v : BitVec w.bits} (h : apply r cfg .umin w old src cmp = .ok v) :
    v.toNat = min old.toNat src.toNat := by
  rw [ok_value r cfg w old src cmp (op := .umin) rfl rfl h]
  by_cases hlt : src.toNat < old.toNat
  · simp [BitVec.ult, hlt]; omega
  · simp [BitVec.ult, hlt]; omega

theorem apply_umax_toNat {v : BitVec w.bits} (h : apply r cfg .umax w old src cmp = .ok v) :
    v.toNat = max old.toNat src.toNat := by
  rw [ok_value r cfg w old src cmp (op := .umax) rfl rfl h]
  by_cases hlt : old.toNat < src.toNat
  · simp [BitVec.ult, hlt]; omega
  · simp [BitVec.ult, hlt]; omega

theorem apply_smin_toInt {v : BitVec w.bits} (h : apply r cfg .smin w old src cmp = .ok v) :
    v.toInt = min old.toInt src.toInt := by
  rw [ok_value r cfg w old src cmp (op := .smin) rfl rfl h]
  by_cases hlt : src.toInt < old.toInt
  · simp [BitVec.slt, hlt]; omega
  · simp [BitVec.slt, hlt]; omega

theorem apply_smax_toInt {v : BitVec w.bits} (h : apply r cfg .smax w old src cmp = .ok v) :
    v.toInt = max old.toInt src.toInt := by
  rw [ok_value r cfg w old src cmp (op := .smax) rfl rfl h]
  by_cases hlt : old.toInt < src.toInt
  · simp [BitVec.slt, hlt]; omega
  · simp [BitVec.slt, hlt]; omega

theorem one_toNat : (1 : BitVec w.bits).toNat = 1 := by cases w <;> rfl

/-- INC counts up to `src` and wraps to 0 (no `BitVec` overflow: `old < src`). -/
theorem apply_inc_toNat {v : BitVec w.bits} (h : apply r cfg .inc w old src cmp = .ok v) :
    v.toNat = if src.toNat ≤ old.toNat then 0 else old.toNat + 1 := by
  rw [ok_value r cfg w old src cmp (op := .inc) rfl rfl h]
  have hs := src.isLt
  by_cases hle : src.toNat ≤ old.toNat
  · have hb : src.ule old = true := by simp [BitVec.ule, hle]
    rw [ite_eq_left hb, ite_eq_left hle]; rfl
  · have hb : src.ule old = false := by simp [BitVec.ule, hle]
    rw [ite_eq_right (by simp [hb]), ite_eq_right hle, BitVec.toNat_add, one_toNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- DEC counts down to 0 and wraps to `src` (also when `old` is above `src`). -/
theorem apply_dec_toNat {v : BitVec w.bits} (h : apply r cfg .dec w old src cmp = .ok v) :
    v.toNat = if old.toNat = 0 ∨ src.toNat < old.toNat then src.toNat else old.toNat - 1 := by
  rw [ok_value r cfg w old src cmp (op := .dec) rfl rfl h]
  have ho := old.isLt
  have hz : (old == 0) = decide (old.toNat = 0) := by
    by_cases e : old.toNat = 0
    · have : old = 0 := BitVec.eq_of_toNat_eq (by rw [e]; cases w <;> rfl)
      simp [this]
    · have : old ≠ 0 := fun h => e (by rw [h]; cases w <;> rfl)
      rw [(beq_eq_false_iff_ne).2 this, decide_eq_false e]
  have hu : src.ult old = decide (src.toNat < old.toNat) := rfl
  rw [hz, hu]
  by_cases hc : old.toNat = 0 ∨ src.toNat < old.toNat
  · have hb : (decide (old.toNat = 0) || decide (src.toNat < old.toNat)) = true := by
      simpa using hc
    rw [ite_eq_left hb, ite_eq_left hc]
  · have hb : (decide (old.toNat = 0) || decide (src.toNat < old.toNat)) = false := by
      simpa using hc
    rw [ite_eq_right (by simp [hb]), ite_eq_right hc, BitVec.toNat_sub, one_toNat,
      show 2 ^ w.bits - 1 + old.toNat = (old.toNat - 1) + 2 ^ w.bits by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem apply_subClamp_toNat {v : BitVec w.bits}
    (h : apply r cfg .subClamp w old src cmp = .ok v) :
    v.toNat = old.toNat - src.toNat := by
  rw [ok_value r cfg w old src cmp (op := .subClamp) rfl rfl h]
  by_cases hle : src.toNat ≤ old.toNat
  · simp [BitVec.ule, hle, BitVec.toNat_sub_of_le (show src ≤ old from hle)]
  · simp [BitVec.ule, hle]; omega

theorem apply_condSub_toNat {v : BitVec w.bits}
    (h : apply r cfg .condSub w old src cmp = .ok v) :
    v.toNat = if src.toNat ≤ old.toNat then old.toNat - src.toNat else old.toNat := by
  rw [ok_value r cfg w old src cmp (op := .condSub) rfl rfl h]
  by_cases hle : src.toNat ≤ old.toNat
  · simp [BitVec.ule, hle, BitVec.toNat_sub_of_le (show src ≤ old from hle)]
  · simp [BitVec.ule, hle]

/-! ## Compare-and-swap -/

/-- CMPSWAP stores the source exactly when the old value equals the compare value. -/
theorem apply_cmpswap :
    apply r cfg .cmpswap w old src cmp = .ok (if old = cmp then src else old) := by
  rw [apply_intOp r cfg w old src cmp .cmpswap rfl]; simp [intAtomic]

/-- An FCMPSWAP input after the evaluator's input flush (bit 0 of the denormal mode keeps it). -/
def FpWord.input {n : Nat} (F : FpWord n) (denorm : BitVec 32) (b : BitVec n) : BitVec n :=
  if denorm.getLsbD 0 then b else F.flush b

/-- FCMPSWAP on the cache and translated paths compares the inputs flushed under
`atomic_denorm_mode` and stores the source exactly when they compare equal. -/
theorem apply_fcmpswap_global :
    apply .global cfg .fcmpswap w old src cmp =
      .ok (if w.fp.cmpHolds (w.fp.input cfg.denormMode old) (w.fp.input cfg.denormMode cmp)
        then src else old) := by
  cases w <;> rfl

/-- FCMPSWAP on the LDS paths uses `atomic_lds_denorm_mode`. -/
theorem apply_fcmpswap_lds (hr : r = .lds ∨ r = .flatLds) :
    apply r cfg .fcmpswap w old src cmp =
      .ok (if w.fp.cmpHolds (w.fp.input cfg.ldsDenormMode old) (w.fp.input cfg.ldsDenormMode cmp)
        then src else old) := by
  rcases hr with rfl | rfl <;> cases w <;> rfl

theorem apply_fcmpswap_scalar : apply .scalar cfg .fcmpswap w old src cmp = .error .rejected := by
  cases w <;> rfl

/-- A NaN never compares equal. -/
theorem cmpHolds_nan_left {n : Nat} (F : FpWord n) {a b : BitVec n} (h : F.isNaN a = true) :
    F.cmpHolds a b = false := by
  simp [FpWord.cmpHolds, h]

theorem cmpHolds_nan_right {n : Nat} (F : FpWord n) {a b : BitVec n} (h : F.isNaN b = true) :
    F.cmpHolds a b = false := by
  simp [FpWord.cmpHolds, h]

/-- The two zeros compare equal. -/
theorem cmpHolds_zeros_fp32 : fp32.cmpHolds 0 0x80000000 = true := by decide

theorem cmpHolds_zeros_fp64 : fp64.cmpHolds 0 0x8000000000000000 = true := by decide

/-! ## One source -/

/-- Operations without a second source ignore the compare operand. -/
theorem apply_cmp_irrelevant (op : AtomicOp) (h : usesTwoSources op = false)
    (cmp' : BitVec w.bits) : apply r cfg op w old src cmp = apply r cfg op w old src cmp' := by
  cases op <;> first | exact absurd h (by decide) | (cases r <;> cases w <;> rfl)

/-! ## The lane -/

variable (op : AtomicOp)

theorem rmw_eq :
    rmw r cfg op w old src cmp =
      (apply r cfg op w old src cmp).map fun v =>
        { returned := old, stored := v,
          exchanges := !((r == .scalar || r == .global) && op == .cmpswap && old != cmp) } := by
  simp only [rmw]
  cases apply r cfg op w old src cmp <;> rfl

theorem rmw_error_iff (e : Fail) :
    rmw r cfg op w old src cmp = .error e ↔ apply r cfg op w old src cmp = .error e := by
  rw [rmw_eq]
  cases apply r cfg op w old src cmp <;> simp [Except.map]

/-- The lane's response is the value memory held before the operation. -/
theorem rmw_returned {l : Lane w.bits} (h : rmw r cfg op w old src cmp = .ok l) :
    l.returned = old := by
  rw [rmw_eq] at h
  cases ha : apply r cfg op w old src cmp <;> simp [ha, Except.map] at h
  rw [← h]

/-- Memory holds `apply`'s value after the lane. -/
theorem rmw_stored {l : Lane w.bits} (h : rmw r cfg op w old src cmp = .ok l) :
    apply r cfg op w old src cmp = .ok l.stored := by
  rw [rmw_eq] at h
  cases ha : apply r cfg op w old src cmp <;> simp [ha, Except.map] at h
  rw [← h]

/-- The translated scalar and global paths skip the compare-exchange exactly for a failed
integer CMPSWAP. -/
theorem rmw_exchanges {l : Lane w.bits} (h : rmw r cfg op w old src cmp = .ok l) :
    l.exchanges = false ↔ (r = .scalar ∨ r = .global) ∧ op = .cmpswap ∧ old ≠ cmp := by
  rw [rmw_eq] at h
  cases ha : apply r cfg op w old src cmp <;> simp [ha, Except.map] at h
  rw [← h]
  cases r <;> simp

/-- A skipped compare-exchange leaves the old value in memory. -/
theorem rmw_skip_stored {l : Lane w.bits} (h : rmw r cfg op w old src cmp = .ok l)
    (hx : l.exchanges = false) : l.stored = old := by
  obtain ⟨-, rfl, hne⟩ := (rmw_exchanges r cfg w old src cmp op h).1 hx
  have := rmw_stored r cfg w old src cmp .cmpswap h
  rw [apply_cmpswap, ite_eq_right hne] at this
  exact (Except.ok.inj this).symm

end RjIsa.Mem.Atomic
