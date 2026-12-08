-- SPDX-License-Identifier: MIT
import RjArith

/-!
# Pins

`RjIsa` is a Lean model of rocjitsu's AMDGPU instruction execution (`docs/plan.md`). The
specification is rocjitsu at the pinned rocm-systems commit; arithmetic comes from
lean-rj-arith at the pinned commit (`lakefile.toml`, `inventory/upstream.lock.json`).
-/

namespace RjIsa

/-- The rocm-systems commit whose rocjitsu is the specification. -/
def upstreamCommit : String := "e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3"

/-- The lean-rj-arith commit providing the arithmetic entries. -/
def arithCommit : String := "afb4a5be4ae515041daaa4c82c920bd57910aabb"

end RjIsa
