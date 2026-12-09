-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Types
import RjArith.Core.Frame

/-!
# Calling lean-rj-arith mirrors from a body

A body calls an rj-arith entry point through its mirror (`RjArith.Mirror`, a function of a call
frame) with a complete frame, the shape the mirror's `_eq` theorem states:

* success: the mirror's outputs (`RjArith.MirrorOut`), read back by name (`outWord`,
  `outStatus`, `outLane`);
* an upstream error code (`RjError.code?`: unsupported semantics, invalid flags, unsupported FP
  status): the C entry returned non-zero, and the glue reports `UnsupportedOperandValue`;
* `notTranslated` or `badFrame`: the Lean library has no result, a model gap.

`laneOk` is the NaN freedom of one written lane: an observed word is allowed when the output with
that lane replaced is in the mirror's allowed set (`OutOperand.laneAllowed`); `nanSetOf` is the
same set as data (`NanSet`), which the FFI reply carries.
-/

namespace RjIsa.Exec

open RjIsa.Operand RjArith

/-- Call a mirror: `some` outputs, `none` for an upstream error code, a gap otherwise. -/
def callMirror (name : String) (m : Mirror) (f : Frame) : BodyM (Option MirrorOut) :=
  match m f with
  | .ok o => pure (some o)
  | .error e =>
    match e.code? with
    | some _ => pure none
    | none => gap s!"{name}: {repr e}"

/-- A complete one-VGPR Wave64 operand from its lane values. -/
def vgprOf (f : Nat → BitVec 32) : Vgpr 64 := Vector.ofFn fun i => f i.val

/-- The value of scalar output `name` (0 if absent). -/
def outWord (m : MirrorOut) (name : String) : BitVec 32 :=
  match m.outs.findSome? fun o => match o with
    | .word w => if w.name == name then some w.rep.toNat else none
    | _ => none with
  | some v => BitVec.ofNat 32 v
  | none => 0

/-- The value of status output `name` (0 if absent). -/
def outStatus (m : MirrorOut) (name : String) : BitVec 32 :=
  (m.outs.findSome? fun o => match o with
    | .status n rep => if n == name then some rep else none
    | _ => none).getD 0

/-- The first VGPR output called `name`. -/
def outVgpr? (m : MirrorOut) (name : String) : Option (OutOperand m.lanes) :=
  m.outs.findSome? fun o => match o with
    | .vgprs v => if v.name == name then some v else none
    | _ => none

/-- Lane `l` of the first register of VGPR output `name` (0 if absent). -/
def outLane (m : MirrorOut) (name : String) (l : Nat) : BitVec 32 :=
  match outVgpr? m name with
  | some v => if h : 0 < v.layout.regs then (v.rep[0]'h).lane l else 0
  | none => 0

/-- Whether `w` in lane `l` of the first register of VGPR output `name` is allowed: the output
with that lane replaced by `w` passes `OutOperand.laneAllowed` at lane `l`. -/
def laneOk (m : MirrorOut) (name : String) (l : Nat) (w : BitVec 32) : Bool :=
  match outVgpr? m name with
  | some v =>
    if h : 0 < v.layout.regs ∧ l < m.lanes then
      let r0 := v.rep[0]'h.1
      v.laneAllowed (v.rep.set 0 (r0.set l w h.2) h.1) ⟨l, h.2⟩
    else false
  | none => false

/-- `laneOk m name l` as data (`NanSet`): lane `l` of every register of VGPR output `name`
(register 0 lowest, the written word at position 0) and the output's freedom in lane `l`. -/
def nanSetOf (m : MirrorOut) (name : String) (l : Nat) : Option NanSet :=
  match outVgpr? m name with
  | some v =>
    if h : 0 < v.layout.regs ∧ l < m.lanes then
      some { fmt := v.layout.fmt, reps := v.rep.toArray.map (·.lane l), pos := 0,
             free := v.free ⟨l, h.2⟩ }
    else none
  | none => none

/-- The allowances of lane writes of VGPR output `name`: one per VGPR word written, with its
data form. -/
def allowOf (m : MirrorOut) (name : String) (ws : List Write) : List Allow :=
  ws.filterMap fun w => match w with
    | .bits (.vgpr r l) _ _ =>
      some { cell := .vgpr r l, ok := laneOk m name l, wire := nanSetOf m name l }
    | _ => none

end RjIsa.Exec
