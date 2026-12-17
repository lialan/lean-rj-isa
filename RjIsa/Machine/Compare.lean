-- SPDX-License-Identifier: MIT
import RjArith.Core.Wave
import RjArith.Scalar.Boolean
import RjArith.Scalar.Exec

/-!
# Compare masks on active lanes

The Wave32 and Wave64 compare proofs use this projection of the arithmetic
lane mask. CMP and CMPX share a lane predicate and commit the result to
a scalar mask or EXEC respectively (Glue.Cdna5.VintCompare and Glue.VintCompare).
Only the lane bits are observed, excluding Wave32 high words, SCC and traps.
-/

namespace RjIsa.Machine.Compare

open RjArith.Scalar

variable {w : Nat}

def lanes (exec : BitVec w) (p : Nat → Bool) : BitVec w :=
  RjArith.laneMask fun i : Fin w => exec.getLsbD i.val && p i.val

/-- A packed predicate supplies the result on each active lane. -/
def activeMask (exec pred : BitVec w) : BitVec w :=
  lanes exec pred.getLsbD

theorem activeMask_eq (exec pred : BitVec w) : activeMask exec pred = exec &&& pred := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [activeMask, lanes, RjArith.getLsbD_laneMask, dite_eq_left hi, BitVec.getLsbD_and]

theorem and_activeMask (exec pred : BitVec w) :
    (andB exec (activeMask exec pred)).1 = activeMask exec pred := by
  simp [activeMask_eq, andB, withScc, ← BitVec.and_assoc]

theorem save_activeMask (exec pred : BitVec w) :
    (andSaveexec (activeMask exec pred) exec).exec = activeMask exec pred :=
  and_activeMask exec pred

example : activeMask 5#32 6 = 4 := by simp only [activeMask_eq]; decide
example : activeMask 0x8000000000000000#64 0xffffffffffffffff ≠ 0 := by simp only [activeMask_eq]; decide
example : (andSaveexec (activeMask 5#32 6) 5).d ≠ activeMask 5#32 6 := by simp only [activeMask_eq]; decide

end RjIsa.Machine.Compare
