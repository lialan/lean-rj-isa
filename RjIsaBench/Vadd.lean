-- SPDX-License-Identifier: MIT
import RjIsaBench.Capture
import RjIsa.Glue.Vector
import RjArith.Api.FpBinary

/-!
# The `v_add_f32_w64` microbenchmark (plan §5)

One Wave64 `V_ADD_F32` arithmetic call, all 64 lanes active, on normal binary32 inputs, in strict
(2), Compatibility (7) and loose (0) semantics, with the guest FP controls of MODE `0x2f0`
(`float32Flags`, as the VOP2 body passes them):

* `mirror`: `RjArith.Api.rj_arith_v_add_f32_w64` on a complete frame, as the glue calls it
  (`RjIsa.Exec.callMirror`, frame built in the timed loop);
* `typed`: the typed kernel `RjArith.Amdgpu.Fp.binaryEntryWave64 .add .gfx11 true` its `_eq`
  theorem names.
-/

namespace RjIsaBench

open RjArith

/-- Normal binary32 inputs from a linear congruential sequence (exponents 120..135). -/
def lane (seed i : Nat) : BitVec 32 :=
  let x := (seed * 1103515245 + i * 12345 + 7) % 2147483648
  BitVec.ofNat 32 (((120 + x % 16) <<< 23) ||| (x / 16 % 8388608))

def vgpr (seed : Nat) : Vgpr 64 := Vector.ofFn fun i => (lane seed i.val : BitVec 32)

@[noinline] def mirrorCall (flags : BitVec 64) (d a b : Vgpr 64) :
    Except RjError MirrorOut :=
  RjArith.Api.rj_arith_v_add_f32_w64 (.complete flags (some 0) (some (2 ^ 64 - 1))
    [("d", .ofVgpr d), ("a", .ofVgpr a), ("b", .ofVgpr b), ("trapsts", .ofWord (0 : BitVec 32))])

@[noinline] def typedCall (flags : BitVec 64) (d a b : Vgpr 64) :
    Except RjError (Amdgpu.Fp.BinaryResult 64) :=
  Amdgpu.Fp.binaryEntryWave64 .add .gfx11 true flags 0 (BitVec.allOnes 64) d a b

def outBits (r : Except RjError MirrorOut) : Nat :=
  match r with
  | .ok o => (RjIsa.Exec.outLane o "d" 5).toNat
  | .error _ => 0

def vaddMain (out : String) (reps : Nat) : IO Unit := do
  let d := vgpr 0
  let a := vgpr 1
  let b := vgpr 2
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn "{\"schema\":\"lean-rj-isa/bench-vadd/v1\",\"entry\":\"rj_arith_v_add_f32_w64\",\"lanes\":64,\"mode_reg\":\"0x2f0\",\"rows\":["
  let mut first := true
  for (name, sem) in [("strict", (0x20000 : BitVec 64)), ("compatibility", 0x70000),
                      ("loose", 0)] do
    let flags := RjIsa.Glue.float32Flags 0x2f0 sem true
    -- warm up
    let warm := outBits (mirrorCall flags d a b) + (match typedCall flags d a b with
      | .ok r => r.d.toArray.size | .error _ => 0)
    let m ← timeIt reps (fun i => mirrorCall flags (pick i d d) a b) outBits
    let t ← timeIt reps (fun i => typedCall flags (pick i d d) a b) fun
      | .ok r => (r.d.lane 5).toNat
      | .error _ => 0
    h.putStrLn s!"{if first then "" else ","}\{\"semantics\":\"{name}\",\"flags\":{flags.toNat},\"reps\":{reps},\"mirror_ns\":{m},\"typed_ns\":{t},\"warm\":{warm}}"
    first := false
  h.putStrLn "]}"

end RjIsaBench
