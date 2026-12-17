-- SPDX-License-Identifier: MIT
import RjArith.Int.BitCount
import RjArith.Lane.DsSwizzle
import RjArith.Lane.Permlane

/-!
# Source lanes under full EXEC

Use the rocjitsu lane functions for MBCNT and DS_SWIZZLE. For PERMLANE64,
run the Wave64 mirror on distinct lane tags. The projection omits inactive
lanes and does not model the Wave32 validation-only form.
-/

namespace RjIsa.Machine.Routing

open RjArith

def mbcntLo (i : Nat) : Nat :=
  (Int.bitCountLane .maskedLow (BitVec.allOnes 32) 0 i).toNat

def mbcntHi (i lo : Nat) : Nat :=
  (Int.bitCountLane .maskedHigh (BitVec.allOnes 32) (BitVec.ofNat 32 lo) i).toNat

def permlane64Source (i : Fin 64) : Nat :=
  let tags : Vgpr 64 := Vector.ofFn fun j => BitVec.ofNat 32 j.val
  match Lane.permlane64 0 0 (BitVec.allOnes 64) (Vector.replicate 64 0) tags with
  | .ok out => out[i].toNat
  | .error _ => 64

theorem counts : ∀ i : Fin 64,
    mbcntLo i.val = min i.val 32 ∧ mbcntHi i.val (mbcntLo i.val) = i.val := by
  decide +kernel

theorem swapRows : ∀ i : Fin 64, permlane64Source i = i.val ^^^ 32 := by
  decide +kernel

example : Lane.swizzleSource 49248 31 = 2 := by decide
example : Lane.swizzleSource 49248 63 = 34 := by decide

end RjIsa.Machine.Routing
