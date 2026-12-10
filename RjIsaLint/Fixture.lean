-- SPDX-License-Identifier: MIT

/-!
Fixture for the `isalint` provenance test (`RjIsaLint.SelfTest`): types with `deriving` clauses
declared inside the provenance scopes, next to hand definitions that must still carry an
`Upstream:` line. Not part of `RjIsa`; `isalint` checks it against `SelfTest.expectedFlagged`
and `SelfTest.expectedGenerated`.
-/

namespace RjIsa.Glue.LintFixture

/-- A record type with derived instances and a default value. -/
structure Rec where
  a : Nat
  b : Bool := true
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- An extension: `toRec` is a parent projection. -/
structure Ext extends Rec where
  c : Nat
  deriving Repr

/-- An enumeration (`ofNat` from `DecidableEq`, `ctorElimType`, `ctorIdx`). -/
inductive Enum where
  | x
  | y
  | z
  deriving DecidableEq, Repr, Inhabited, Ord

/-- A recursive type (`brecOn.go`). -/
inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)
  deriving Repr, BEq

/-- A class: its method is a projection. -/
class Op (α : Type) where
  op : α → α

/-- A Prop-valued family: Lean generates no `ctorIdx` for it. -/
inductive Even : Nat → Prop where
  | zero : Even 0

/-- A hand definition with provenance.

Upstream: fixture.cpp:1 -/
def withProvenance (r : Rec) : Nat := r.a

def noProvenance (r : Rec) : Nat := r.a + 1

/-- A docstring without the provenance line. -/
def docNoProvenance : Nat := 0

/-- A hand definition in a record's namespace. -/
def Rec.helper (r : Rec) : Nat := r.a

/-- Named like a generated auxiliary, but hand-written (Lean made none for `Even`). -/
def Even.ctorIdx : Nat := 0

/-- Named under a derived instance. -/
def instReprRec.extra : Nat := 0

/-- A hand instance. -/
instance : ToString Rec where
  toString r := toString r.a

/-- A hand instance with provenance.

Upstream: fixture.cpp:2 -/
instance : ToString Enum where
  toString _ := "enum"

deriving instance Ord for Rec

end RjIsa.Glue.LintFixture

namespace RjIsa.Exec.Hand.LintFixture

/-- A record type of a hand-port body. -/
structure Fields where
  op : Nat
  deriving Repr

def noProvenance : Nat := 0

end RjIsa.Exec.Hand.LintFixture

namespace RjIsaLint.Fixture

/-- Outside the provenance scopes. -/
def outside : Nat := 0

end RjIsaLint.Fixture
