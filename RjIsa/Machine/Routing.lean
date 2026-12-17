-- SPDX-License-Identifier: MIT
import RjIsa.Glue.DppSdwa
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

/-- Full EXEC, FI and BOUND_CTRL clear. As in DppSdwa.dppBody, a masked or
out-of-range destination keeps its previous value. The plan supplies the
physical source, including for GFX9 broadcasts crossing 32-lane halves. -/
def dppSource (width ctrl rows banks lane : Nat) : Option Nat :=
  let exec := Glue.DppSdwa.waveMask width
  let p := Glue.DppSdwa.makeDppPlan width ctrl rows banks 0 0 exec false
  if (exec &&& p.rowBank &&& p.sw).getLsbD lane then some (p.srcOf lane) else none

/-- Non-VAR PERMLANEX16 with full EXEC. Use the selector and source of
Lane.permlane in the containing Wave32 half, including on Wave64. -/
def permlaneX16Source (lo hi : BitVec 32) (lane : Nat) : Nat :=
  let i := BitVec.ofNat 5 lane
  let sel := Lane.permlaneSelector lo hi i
  lane / 32 * 32 + (Lane.permlaneLane true sel i).toNat

example : dppSource 64 0x142 0xa 15 48 = some 47 := by decide +kernel
example : dppSource 64 0x142 0xa 15 32 = none := by decide +kernel
example : dppSource 64 0x143 0xc 15 32 = some 31 := by decide +kernel
example : dppSource 64 0x138 15 15 0 = none := by decide +kernel
example : dppSource 64 0x138 15 15 32 = some 31 := by decide +kernel
example : dppSource 64 0x111 15 15 32 = none := by decide +kernel
example : dppSource 32 0xe4 0xa 7 31 = none := by decide +kernel

theorem crossSource : ∀ i : Fin 64,
    let tags : Vgpr 64 := Vector.ofFn fun j => BitVec.ofNat 32 j.val
    let zero := Vector.replicate 64 (0#32)
    let result := Lane.permlaneWave64 true false 0 0 (BitVec.allOnes 64) zero tags zero
      (BitVec.allOnes 32) (BitVec.allOnes 32)
    (result.toOption.map fun out => out[i].toNat) =
      some (permlaneX16Source (BitVec.allOnes 32) (BitVec.allOnes 32) i) := by
  decide +kernel

theorem counts : ∀ i : Fin 64,
    mbcntLo i.val = min i.val 32 ∧ mbcntHi i.val (mbcntLo i.val) = i.val := by
  decide +kernel

theorem swapRows : ∀ i : Fin 64, permlane64Source i = i.val ^^^ 32 := by
  decide +kernel

example : Lane.swizzleSource 49248 31 = 2 := by decide
example : Lane.swizzleSource 49248 63 = 34 := by decide

end RjIsa.Machine.Routing
