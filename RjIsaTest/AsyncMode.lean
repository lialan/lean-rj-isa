-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.AsyncOps

open RjIsa RjIsa.Machine.AsyncMode RjIsa.Logic.Cdna5.AsyncOps

namespace RjIsaTest.AsyncMode

variable [Gfx1250Regs]
local notation "cfg" => WaveConfig.gfx1250R

private def request (cls : Nat) (ord : Option Nat) : Req cfg :=
  reqOf cls ord (fun _ _ => []) (fun _ m => m)

-- Two outstanding global loads cannot satisfy s_wait_xcnt 1 by capturing the
-- younger one first. A store has a different completion class but shares X.
example (s : WaveState cfg) :
    let older : Pend cfg := ⟨0, request 1539 (some 0), s, none⟩
    ¬ XReady [older] (request 1539 (some 0)) ∧ ¬ XReady [older] (request 1545 (some 1)) := by
  exact ⟨older_x_first _ _ rfl rfl rfl (by intro h; cases h),
    older_x_first _ _ rfl rfl rfl (by intro h; cases h)⟩

-- A scalar load can issue after vector X drains, even with LOAD still outstanding.
example (s : WaveState cfg) :
    let p : Pend cfg := ⟨0, request 1539 (some 0), s, none⟩
    let q := { p with cap := some s }
    ¬ SameXGroup [p] (request 263 none) ∧ SameXGroup [q] (request 263 none) ∧ count [q] .load = 1 := by
  refine ⟨fun h => ?_, ?_, rfl⟩
  · have hkm := (h _ List.mem_cons_self rfl rfl rfl).mpr rfl
    cases hkm
  · intro p hp _ _ h
    cases List.mem_singleton.mp hp
    cases h

end RjIsaTest.AsyncMode
