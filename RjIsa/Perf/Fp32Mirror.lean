-- SPDX-License-Identifier: MIT
import RjIsa.Perf.Fp32Wave
import RjArith.Api.FpBinary
import RjArith.Api.FpFmaDiv

/-!
# Binary32 mirrors on the word kernels (plan Phase 6, P108)

A `@[csimp]` theorem only switches code compiled after it. The lean-rj-arith mirrors were
compiled against the specification kernels, so each mirror the executor calls has a verbatim copy
here, compiled after the kernel `@[csimp]` theorems of `RjIsa.Perf.Fp32Wave`, and a `@[csimp]`
theorem (`rfl`) that switches the executor's references to the copy. `RjIsa.Glue.Vector` imports
this module, so every VALU glue module and the benchmarks see both switches.
-/

namespace RjIsa.Perf.Fp32

open RjArith RjArith.Amdgpu RjArith.Api RjArith.Api.FpFmaDiv

/-- `RjArith.Api.rj_arith_v_add_f32_w64`, compiled against `binaryEntryWave64_fast`. -/
def rj_arith_v_add_f32_w64Fast : Mirror := fun f => do
  let status ← f.word "trapsts" 32
  let r ← Fp.binaryEntryWave64 .add .gfx11 true f.flags (← f.instructionFlags) (← f.exec 64)
    (← f.vgpr "d" 64) (← f.vgpr "a" 64) (← f.vgpr "b" 64)
  return fpBinaryOut f.flags "trapsts" status r

@[csimp] theorem rj_arith_v_add_f32_w64_fast :
    @rj_arith_v_add_f32_w64 = @rj_arith_v_add_f32_w64Fast := rfl

/-- `RjArith.Api.rj_arith_v_mul_f32_w64`, compiled against `binaryPolicyWave64_fast`. -/
def rj_arith_v_mul_f32_w64Fast : Mirror := fun f => do
  let status ← f.word "trapsts" 32
  let r ← Fp.binaryPolicyWave64 .mul .gfx11 f.flags (← f.exec 64) (← f.instructionFlags)
    (← f.vgpr "d" 64) (← f.vgpr "a" 64) (← f.vgpr "b" 64)
  return fpBinaryOut f.flags "trapsts" status r

@[csimp] theorem rj_arith_v_mul_f32_w64_fast :
    @rj_arith_v_mul_f32_w64 = @rj_arith_v_mul_f32_w64Fast := rfl

/-- `RjArith.Api.FpFmaDiv.fmaMirror64`, compiled against `dppWrittenWave64_fast`. -/
def fmaMirror64Fast (status : List String) (loose perCall : List Nat)
    (run : BitVec 64 → BitVec 64 → BitVec 64 → Vgpr 64 → Vgpr 64 → Vgpr 64 → Vgpr 64 →
      Except RjError (Vgpr 64)) : Mirror := fun f => do
  let old ← readStatus f status
  let exec ← f.exec 64
  let inst ← f.instructionFlags
  let d ← f.vgpr "d" 64
  let a ← f.vgpr "a" 64
  let b ← f.vgpr "b" 64
  let c ← f.vgpr "c" 64
  let r ← run f.flags exec inst d a b c
  let free := nanFree loose perCall f.flags fun _ =>
    run (strictFlags f.flags) exec inst d a b c matches .error _
  return withStatus
    (dOut .f32 (writtenFree free (Fp.FmaFamily.dppWrittenWave64 exec inst a)) #v[r]) old

@[csimp] theorem fmaMirror64_fast : @fmaMirror64 = @fmaMirror64Fast := rfl

/-- `RjArith.Api.rj_arith_v_fma_f32_w64`, compiled against `fmaEntryWave64_fast`. -/
def rj_arith_v_fma_f32_w64Fast : Mirror :=
  fmaMirror64 ["trapsts"] [0] [] (Fp.FmaFamily.fmaEntryWave64 .gfx11 false)

@[csimp] theorem rj_arith_v_fma_f32_w64_fast :
    @rj_arith_v_fma_f32_w64 = @rj_arith_v_fma_f32_w64Fast := rfl

end RjIsa.Perf.Fp32
