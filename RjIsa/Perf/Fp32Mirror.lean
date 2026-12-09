-- SPDX-License-Identifier: MIT
import RjIsa.Perf.Fp32Wave
import RjArith.Api.FpBinary

/-!
# Binary32 mirrors on the word kernels (plan Phase 6, P108)

A `@[csimp]` theorem only switches code compiled after it. The lean-rj-arith mirrors were
compiled against the specification kernels, so each mirror the executor calls has a verbatim copy
here, compiled after the kernel `@[csimp]` theorems of `RjIsa.Perf.Fp32Wave`, and a `@[csimp]`
theorem (`rfl`) that switches the executor's references to the copy. `RjIsa.Glue.Vector` imports
this module, so every VALU glue module and the benchmarks see both switches.
-/

namespace RjIsa.Perf.Fp32

open RjArith RjArith.Amdgpu RjArith.Api

/-- `RjArith.Api.rj_arith_v_add_f32_w64`, compiled against `binaryEntryWave64_fast`. -/
def rj_arith_v_add_f32_w64Fast : Mirror := fun f => do
  let status ← f.word "trapsts" 32
  let r ← Fp.binaryEntryWave64 .add .gfx11 true f.flags (← f.instructionFlags) (← f.exec 64)
    (← f.vgpr "d" 64) (← f.vgpr "a" 64) (← f.vgpr "b" 64)
  return fpBinaryOut f.flags "trapsts" status r

@[csimp] theorem rj_arith_v_add_f32_w64_fast :
    @rj_arith_v_add_f32_w64 = @rj_arith_v_add_f32_w64Fast := rfl

end RjIsa.Perf.Fp32
