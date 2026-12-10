-- SPDX-License-Identifier: MIT
import RjIsaLint.Provenance

/-!
Lint test for the provenance rule: on `RjIsaLint.Fixture`, `provenanceError?` reports exactly
`expectedFlagged` (hand definitions without an `Upstream:` line, including ones named like
generated auxiliaries) and exempts every name in `expectedGenerated` (Lean's auxiliaries for the
fixture's types). `isalint` runs it before the library check.
-/

open Lean

namespace RjIsaLint.SelfTest

def fixtureModule : Name := `RjIsaLint.Fixture

/-- Hand definitions in the fixture that must be reported. -/
def expectedFlagged : List Name := [
  `RjIsa.Glue.LintFixture.noProvenance,
  `RjIsa.Glue.LintFixture.docNoProvenance,
  `RjIsa.Glue.LintFixture.Rec.helper,
  `RjIsa.Glue.LintFixture.Even.ctorIdx,
  `RjIsa.Glue.LintFixture.instReprRec.extra,
  `RjIsa.Glue.LintFixture.instToStringRec,
  -- standalone `deriving instance Ord for Rec`
  `RjIsa.Glue.LintFixture.instOrdRec,
  `RjIsa.Glue.LintFixture.instOrdRec.ord,
  `RjIsa.Exec.Hand.LintFixture.noProvenance]

/-- Generated definitions in the fixture that must exist and be exempt. -/
def expectedGenerated : List Name := [
  -- structure projections and Lean's constructions
  `RjIsa.Glue.LintFixture.Rec.a,
  `RjIsa.Glue.LintFixture.Rec.b,
  `RjIsa.Glue.LintFixture.Rec.noConfusionType,
  `RjIsa.Glue.LintFixture.Rec.ctorIdx,
  `RjIsa.Glue.LintFixture.Rec.casesOn,
  `RjIsa.Glue.LintFixture.Rec.noConfusion,
  `RjIsa.Glue.LintFixture.Ext.toRec,
  `RjIsa.Glue.LintFixture.Ext.c,
  `RjIsa.Glue.LintFixture.Enum.noConfusionType,
  `RjIsa.Glue.LintFixture.Enum.ctorIdx,
  `RjIsa.Glue.LintFixture.Enum.ctorElimType,
  `RjIsa.Glue.LintFixture.Enum.ctorElim,
  `RjIsa.Glue.LintFixture.Enum.x.elim,
  `RjIsa.Glue.LintFixture.Enum.ofNat,
  `RjIsa.Glue.LintFixture.Tree.noConfusionType,
  `RjIsa.Glue.LintFixture.Tree.ctorIdx,
  `RjIsa.Glue.LintFixture.Tree.ctorElimType,
  `RjIsa.Glue.LintFixture.Tree.below,
  `RjIsa.Glue.LintFixture.Tree.brecOn,
  `RjIsa.Glue.LintFixture.Tree.brecOn.go,
  `RjIsa.Glue.LintFixture.Op.op,
  `RjIsa.Glue.LintFixture.Op.noConfusionType,
  -- `deriving` clauses
  `RjIsa.Glue.LintFixture.instDecidableEqRec,
  `RjIsa.Glue.LintFixture.instDecidableEqRec.decEq,
  `RjIsa.Glue.LintFixture.instReprRec,
  `RjIsa.Glue.LintFixture.instReprRec.repr,
  `RjIsa.Glue.LintFixture.instInhabitedRec,
  `RjIsa.Glue.LintFixture.instInhabitedRec.default,
  `RjIsa.Glue.LintFixture.instBEqRec,
  `RjIsa.Glue.LintFixture.instBEqRec.beq,
  `RjIsa.Glue.LintFixture.instHashableRec,
  `RjIsa.Glue.LintFixture.instHashableRec.hash,
  `RjIsa.Glue.LintFixture.instReprExt,
  `RjIsa.Glue.LintFixture.instDecidableEqEnum,
  `RjIsa.Glue.LintFixture.instReprEnum,
  `RjIsa.Glue.LintFixture.instInhabitedEnum,
  `RjIsa.Glue.LintFixture.instOrdEnum,
  `RjIsa.Glue.LintFixture.instOrdEnum.ord,
  `RjIsa.Glue.LintFixture.instReprTree,
  `RjIsa.Glue.LintFixture.instReprTree.repr,
  `RjIsa.Glue.LintFixture.instBEqTree.beq,
  `RjIsa.Exec.Hand.LintFixture.Fields.op,
  `RjIsa.Exec.Hand.LintFixture.Fields.noConfusionType,
  `RjIsa.Exec.Hand.LintFixture.instReprFields,
  `RjIsa.Exec.Hand.LintFixture.instReprFields.repr]

/-- Hand definitions with provenance or outside the scopes: present, not reported. -/
def expectedClean : List Name := [
  `RjIsa.Glue.LintFixture.withProvenance,
  `RjIsa.Glue.LintFixture.instToStringEnum,
  `RjIsaLint.Fixture.outside]

/-- Runs the test on an environment that imports `RjIsaLint.Fixture`; returns the failures and
the number of fixture definitions checked. -/
def run (env : Environment) : IO (Array String × Nat) := do
  let inds := inductiveRanges env
  let mut errors : Array String := #[]
  let mut flagged : NameSet := {}
  let mut defs : NameSet := {}
  for (n, ci) in env.constants.toList do
    unless moduleOf? env n == some fixtureModule do continue
    if ci matches .defnInfo _ then defs := defs.insert n
    if (← provenanceError? env inds n ci).isSome then flagged := flagged.insert n
  for n in expectedFlagged do
    unless defs.contains n do errors := errors.push s!"self-test: {n} is not a fixture definition"
    unless flagged.contains n do errors := errors.push s!"self-test: hand definition {n} not reported"
  for n in expectedGenerated ++ expectedClean do
    unless defs.contains n do errors := errors.push s!"self-test: {n} is not a fixture definition"
    if flagged.contains n then errors := errors.push s!"self-test: {n} reported"
  for n in flagged.toList do
    unless expectedFlagged.contains n do errors := errors.push s!"self-test: unexpected report {n}"
  return (errors, defs.size)

end RjIsaLint.SelfTest
