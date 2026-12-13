-- SPDX-License-Identifier: MIT
import Lean

/-!
# `cfg_decide`

Decide a goal whose only free value is a `Gfx1250Regs` instance (the register counts of
`WaveConfig.gfx1250R`) that the goal does not read. The elaborator cannot evaluate `decide` with free
variables, and unfolding everything in `Meta.whnf` is slow; the kernel evaluates such terms
lazily and never reaches the free values. `cfg_decide` abstracts the goal's free variables,
states `decide p = true` for the closed goal `∀ xs, p` as an auxiliary lemma proved by
`Eq.refl true`, and lets the kernel check it (as `decide +kernel` does for closed goals).
-/

namespace RjIsa.Logic

open Lean Elab Tactic Meta

elab "cfg_decide" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let p ← instantiateMVars (← g.getType)
    if p.hasExprMVar then throwError "cfg_decide: the goal has metavariables"
    let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
    let dec := mkApp2 (mkConst ``Decidable.decide) p inst
    let t ← mkEq dec (mkConst ``Bool.true)
    let fvars := (collectFVars {} t).fvarIds
    let lctx ← getLCtx
    let used ← fvars.foldlM (init := ({} : FVarIdSet)) fun acc f => do
      let ty ← instantiateMVars (← f.getType)
      return (collectFVars {} ty).fvarIds.foldl (·.insert ·) (acc.insert f)
    let xs := lctx.foldl (init := #[]) fun acc d =>
      if used.contains d.fvarId then acc.push (mkFVar d.fvarId) else acc
    let type ← mkForallFVars xs t
    let pf ← mkLambdaFVars xs (← mkEqRefl (mkConst ``Bool.true))
    let levels := (collectLevelParams {} type).params.toList
    let name ← withOptions (Elab.async.set · false) <| mkAuxLemma levels type pf
    let h := mkAppN (mkConst name (levels.map Level.param)) xs
    g.assign (mkApp3 (mkConst ``of_decide_eq_true) p inst h)
    replaceMainGoal []

end RjIsa.Logic
