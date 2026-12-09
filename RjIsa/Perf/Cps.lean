-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Types
import RjIsa.Perf.Rd

/-!
# Continuation-passing read programs (plan Phase 6, P81)

A read program is a tree of location reads (`RjIsa.Operand.Rd`). `Rd.bind` is lazy: binding
`p` to `f` wraps every read node of `p` in a new node whose continuation re-binds. A body built
from nested `do` blocks therefore pays, for each read, one wrapper per enclosing bind: a VALU
lane read passes through about seven (the lane loop, the operand accessor, GPR indexing, the
`liftRd` map, the body's `ExceptT` bind, ...), each a closure, a node and an application when
the FFI walks the tree. Measured on `v_mov_b32`, the tree itself (with every read answered from a
tape) costs about 200 ns per read.

`RdC` is the codensity monad of `Rd`: a program that, given what to do with its result,
produces the read tree that runs it first. Its binds compose continuations instead of trees, so
a read node is built once, by the primitive that reads, with the final continuation already in
place. `RdC.lift p` (`fun K => p.bind K`) embeds a read program and `RdC.lower m`
(`m.run Rd.pure`) gives the tree back; `lower_lift` says the round trip is the identity, and
`lift_bind` / `lift_map` say `lift` turns `Rd` binds into `RdC` binds.

A fast path for a definition `f : … → Rd α` is a continuation-passing definition `fC` with the
same structure and a theorem `lift (f …) = fC …`; `f = fun … => (fC …).lower` follows, and a
`@[csimp]` theorem switches the compiled code. The tree `lower (fC …)` is the tree of `f …`
(same reads in the same order, same results): only the cost of building it changes. Bodies
(`BodyM = ExceptT Gap Rd`) get the same treatment through `BodyC = ExceptT Gap RdC`, `liftB` and
`lowerB`.

Reads cannot be dropped this way: the tree is the definition's value, and its trace
(`Rd.trace`, `project`) is part of the model. What moves out of the lane loops is the work on the
values read (see `RjIsa.Perf.Lane`).
-/

namespace RjIsa.Perf

open RjIsa.Operand RjIsa.Exec

/-- A read program in continuation-passing form: for every continuation `K`, the read tree that
runs the program and passes its result to `K`. -/
structure RdC (α : Type) : Type 1 where
  run : (β : Type) → (α → Rd β) → Rd β

namespace RdC

variable {α β γ : Type}

@[inline] protected def pure (a : α) : RdC α := ⟨fun _ K => K a⟩

@[inline] protected def bind (m : RdC α) (f : α → RdC β) : RdC β :=
  ⟨fun γ K => m.run γ fun a => (f a).run γ K⟩

instance : Monad RdC where
  pure := RdC.pure
  bind := RdC.bind

/-- A read program as a continuation-passing one. -/
@[inline] def lift (p : Rd α) : RdC α := ⟨fun _ K => p.bind K⟩

/-- The read tree of a continuation-passing program. -/
@[inline] def lower (m : RdC α) : Rd α := m.run α Rd.pure

/-- Read a location. -/
@[inline] def get (x : Loc) : RdC (BitVec 64) := ⟨fun _ K => .get x K⟩

theorem ext {m n : RdC α} (h : ∀ β K, m.run β K = n.run β K) : m = n := by
  cases m; cases n; congr; funext β K; exact h β K

@[simp] theorem lower_lift (p : Rd α) : (lift p).lower = p := Rd.bind_pure p

theorem lift_bind (p : Rd α) (f : α → Rd β) :
    lift (p >>= f) = lift p >>= fun a => lift (f a) :=
  ext fun _ K => Rd.bind_assoc p f K

theorem lift_bind' (p : Rd α) (f : α → Rd β) :
    lift (p.bind f) = lift p >>= fun a => lift (f a) :=
  lift_bind p f

theorem lift_pure (a : α) : lift (pure a : Rd α) = pure a := rfl

theorem lift_pure' (a : α) : lift (Rd.pure a) = pure a := rfl

theorem lift_map (f : α → β) (p : Rd α) : lift (f <$> p) = f <$> lift p :=
  ext fun _ K => Rd.bind_assoc p _ K

theorem lift_get (x : Loc) (k : BitVec 64 → Rd α) :
    lift (Rd.get x k) = get x >>= fun v => lift (k v) := rfl

theorem lift_ite {p : Prop} [Decidable p] (a b : Rd α) :
    lift (if p then a else b) = if p then lift a else lift b := by
  split <;> rfl

theorem lift_dite {p : Prop} [Decidable p] (a : p → Rd α) (b : ¬ p → Rd α) :
    lift (dite p a b) = dite p (fun h => lift (a h)) (fun h => lift (b h)) := by
  split <;> rfl

theorem lift_option_match (o : Option γ) (a : Rd α) (f : γ → Rd α) :
    lift (match o with | none => a | some x => f x) =
      match o with | none => lift a | some x => lift (f x) := by
  cases o <;> rfl

theorem bind_congr {m : RdC α} {f g : α → RdC β} (h : ∀ a, f a = g a) : m >>= f = m >>= g := by
  rw [funext h]

theorem lower_bind_lift (m : RdC α) (f : α → RdC β) :
    (m >>= f).lower = m.run β fun a => (f a).lower := rfl

end RdC

/-! ## Bodies -/

/-- A body in continuation-passing form. -/
abbrev BodyC := ExceptT Gap RdC

variable {α β : Type}

/-- A body as a continuation-passing one. -/
@[inline] def liftB (b : BodyM α) : BodyC α := ExceptT.mk (RdC.lift (ExceptT.run b))

/-- The body of a continuation-passing one. -/
@[inline] def lowerB (b : BodyC α) : BodyM α := ExceptT.mk (RdC.lower (ExceptT.run b))

/-- A read program in a continuation-passing body. -/
@[inline] def liftC (m : RdC α) : BodyC α := ExceptT.lift m

@[simp] theorem lowerB_liftB (b : BodyM α) : lowerB (liftB b) = b := RdC.lower_lift _

theorem liftB_bind (m : BodyM α) (f : α → BodyM β) :
    liftB (m >>= f) = liftB m >>= fun a => liftB (f a) := by
  show ExceptT.mk (RdC.lift (ExceptT.run m >>= ExceptT.bindCont f)) = _
  rw [RdC.lift_bind]
  show ExceptT.mk (_ >>= _) = ExceptT.mk (_ >>= _)
  congr 1
  apply RdC.bind_congr
  intro e
  cases e <;> rfl

theorem liftB_pure (a : α) : liftB (pure a : BodyM α) = pure a := rfl

theorem liftB_liftRd (p : Rd α) : liftB (liftRd p) = liftC (RdC.lift p) := by
  show ExceptT.mk (RdC.lift (Except.ok <$> p)) = ExceptT.mk (Except.ok <$> RdC.lift p)
  rw [RdC.lift_map]

theorem liftB_gap (r : String) : liftB (gap r : BodyM α) = throw { reason := r } := rfl

theorem liftB_ite {p : Prop} [Decidable p] (a b : BodyM α) :
    liftB (if p then a else b) = if p then liftB a else liftB b := by
  split <;> rfl

theorem liftB_option_match {γ : Type} (o : Option γ) (a : BodyM α) (f : γ → BodyM α) :
    liftB (match o with | none => a | some x => f x) =
      match o with | none => liftB a | some x => liftB (f x) := by
  cases o <;> rfl

theorem liftB_prod_match {γ δ : Type} (x : γ × δ) (f : γ → δ → BodyM α) :
    liftB (match x with | (a, b) => f a b) = match x with | (a, b) => liftB (f a b) := by
  cases x; rfl

theorem bindB_congr {m : BodyC α} {f g : α → BodyC β} (h : ∀ a, f a = g a) :
    m >>= f = m >>= g := by
  rw [funext h]

end RjIsa.Perf
