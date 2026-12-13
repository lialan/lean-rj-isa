-- SPDX-License-Identifier: MIT
import Lean
import RjIsa
import RjIsaLint.Provenance
import RjIsaLint.SelfTest
import RjIsaLint.Fixture

/-!
`isalint`: mechanical rules for every constant declared in an `RjIsa` module (`docs/plan.md` §2.1).

* no `sorry`, no declared axioms, no `opaque`/`partial`/`unsafe`, no `@[extern]` and no
  non-internal `@[implemented_by]` (unchecked execution shortcuts);
* no host floating point (`Float`, `Float32`); a tactic implementation (a constant of type
  `Lean.Elab.Tactic.Tactic`, such as `cfg_decide`'s elaborator) is exempt from this rule only: it
  runs at elaboration time, no statement or proof term mentions it, and the kernel checks every
  proof it builds;
* the transitive axioms of every constant are checked against `allowlist`, the Lean-core axioms
  accepted for this toolchain (versioned below); anything else is an error, including the
  native certificates of `bv_decide` and `native_decide` (`Lean.ofReduceBool`);
* explicit theorem premises listed in `premises` are reported for every theorem that states them;
* the FFI library (`RjIsaFfi`) is outside the import closure of `RjIsa`;
* hand-written semantics carry an `Upstream:` provenance line (`provenanceScopes`); the
  auxiliaries Lean generates for inductive types are exempt (`RjIsaLint.Provenance`), and the
  rule is tested on `RjIsaLint.Fixture` before the library check (`RjIsaLint.SelfTest`).
-/

open Lean

namespace RjIsaLint

/-- The toolchain the allowlist was reviewed for; a toolchain bump must review it again. -/
def allowlistToolchain : String := "leanprover/lean4:v4.36.0"

/-- Lean-core axioms accepted in the proof library. -/
def allowlist : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Constants that must never be reachable from an `RjIsa` constant. -/
def forbidden : List Name := [``Float, ``Float32, ``sorryAx]

/-- Explicit premises from lean-rj-arith that a theorem may take as hypotheses; reported. -/
def premises : List Name := [`RjArith.Amdgpu.Fp.MixedBf16Compat.MixedBf16CompatRoundOdd]

partial def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  repeat
    match todo.back? with
    | none => break
    | some c =>
      todo := todo.pop
      unless seen.contains c do
        seen := seen.insert c
        if let some ci := env.find? c then
          for d in ci.getUsedConstantsAsSet do
            unless seen.contains d do todo := todo.push d
  return seen

def isCoreModule (m : Name) : Bool := m == `RjIsa || (`RjIsa).isPrefixOf m

end RjIsaLint

open RjIsaLint in
def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `RjIsa }, { module := SelfTest.fixtureModule }] {}
    (trustLevel := 0)
  let (selfErrors, nFixture) ← SelfTest.run env
  IO.println s!"isalint self-test: {nFixture} fixture definitions, \
    {SelfTest.expectedFlagged.length} expected reports, {selfErrors.size} failure(s)"
  let mut errors : Array String := selfErrors
  let inds := inductiveRanges env
  let mut trust : Array String := #[]
  let mut nDefs := 0
  let mut nThms := 0
  for m in env.header.moduleNames do
    if m == `RjIsaFfi || (`RjIsaFfi).isPrefixOf m then
      errors := errors.push s!"FFI module {m} is in the import closure of RjIsa"
  for (n, ci) in env.constants.toList do
    let some m := moduleOf? env n | continue
    unless isCoreModule m do continue
    let internal := n.isInternal
    match ci with
    | .axiomInfo _ => errors := errors.push s!"axiom declared: {n}"
    | .opaqueInfo _ => errors := errors.push s!"opaque or partial definition: {n}"
    | .thmInfo _ => nThms := nThms + 1
    | .defnInfo _ => unless internal do nDefs := nDefs + 1
    | _ => pure ()
    -- Lean generates an unsafe `T.ctorIdx._impl` (the `implemented_by` target of `T.ctorIdx`) for
    -- every inductive with two or more constructors; only that generated helper is exempt.
    let ctorIdxImpl := match n with
      | .str p "_impl" => (isCtorIdxCore? env p).isSome
      | _ => false
    if ci.isUnsafe && !ctorIdxImpl then errors := errors.push s!"unsafe: {n}"
    if isExtern env n then errors := errors.push s!"@[extern]: {n}"
    if let some impl := Compiler.implementedByAttr.getParam? env n then
      unless impl.isInternal do errors := errors.push s!"@[implemented_by {impl}]: {n}"
    let cl := closure env n
    let tacticImpl := ci.type == mkConst ``Lean.Elab.Tactic.Tactic
    for f in forbidden do
      if cl.contains f && !(tacticImpl && (f == ``Float || f == ``Float32)) then
        errors := errors.push s!"{n} reaches forbidden {f}"
    for a in cl.toList do
      if let some (.axiomInfo _) := env.find? a then
        unless allowlist.contains a do
          errors := errors.push s!"{n} depends on axiom {a} (allowlist for {allowlistToolchain})"
    if ci matches .thmInfo _ then
      for p in premises do
        if ci.type.getUsedConstants.contains p then trust := trust.push s!"{n} assumes {p}"
    if let some e ← provenanceError? env inds n ci then errors := errors.push e
  IO.println s!"isalint: {nDefs} definitions, {nThms} theorems checked ({allowlistToolchain})"
  for t in trust do IO.println s!"premise: {t}"
  for e in errors do IO.eprintln s!"error: {e}"
  return if errors.isEmpty then 0 else 1
