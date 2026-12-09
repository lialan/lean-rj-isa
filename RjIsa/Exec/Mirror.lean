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

`laneOk` is the NaN freedom of one written word (a lane of one register of the output): an
observed word is allowed when the output with that word replaced is in the mirror's allowed set
(`OutOperand.laneAllowed`); `nanSetOf` is the same set as data (`NanSet`), which the FFI reply
carries.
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

/-- Whether `w` as lane `l` of register `r` of VGPR output `name` is allowed: the output with
that word replaced passes `OutOperand.laneAllowed` at lane `l`. `r` is the written word's
register position in the output (0 for a one-register output; 0 and 1 for the low and high words
of an f64 pair). -/
def laneOk (m : MirrorOut) (name : String) (r l : Nat) (w : BitVec 32) : Bool :=
  match outVgpr? m name with
  | some v =>
    if h : r < v.layout.regs ∧ l < m.lanes then
      let rr := v.rep[r]'h.1
      v.laneAllowed (v.rep.set r (rr.set l w h.2) h.1) ⟨l, h.2⟩
    else false
  | none => false

/-- `laneOk m name r l` as data (`NanSet`): lane `l` of every register of VGPR output `name`
(register 0 lowest), the written word at position `r`, and the output's freedom in lane `l`. -/
def nanSetOf (m : MirrorOut) (name : String) (r l : Nat) : Option NanSet :=
  match outVgpr? m name with
  | some v =>
    if h : r < v.layout.regs ∧ l < m.lanes then
      some { fmt := v.layout.fmt, reps := v.rep.toArray.map (·.lane l), pos := r,
             free := v.free ⟨l, h.2⟩ }
    else none
  | none => none

/-- The lowest VGPR that `ws` writes (0 if none). -/
def lowVgpr (ws : List Write) : Nat :=
  (ws.filterMap fun w => match w with
    | .bits (.vgpr r _) _ _ => some r
    | _ => none).min?.getD 0

/-- The allowances of lane writes of VGPR output `name` stored from VGPR `base` (by default the
lowest VGPR written, right for whole-lane writes): one per VGPR word written, at its register
position `r - base`, with its data form. -/
def allowOf (m : MirrorOut) (name : String) (ws : List Write) (base : Nat := lowVgpr ws) :
    List Allow :=
  ws.filterMap fun w => match w with
    | .bits (.vgpr r l) _ _ =>
      some { cell := .vgpr r l, ok := laneOk m name (r - base) l,
             wire := nanSetOf m name (r - base) l }
    | _ => none

/-! ## Fast path

`allowOf` looks the output up by name twice per written word (`laneOk`, `nanSetOf`); `allowOfF`
looks it up once. The compiled code runs it (`allowOf_csimp`). -/

/-- `laneOk` on the looked-up output. -/
def laneOkV (m : MirrorOut) (v : OutOperand m.lanes) (r l : Nat) (w : BitVec 32) : Bool :=
  if h : r < v.layout.regs ∧ l < m.lanes then
    let rr := v.rep[r]'h.1
    v.laneAllowed (v.rep.set r (rr.set l w h.2) h.1) ⟨l, h.2⟩
  else false

/-- `nanSetOf` on the looked-up output. -/
def nanSetOfV (m : MirrorOut) (v : OutOperand m.lanes) (r l : Nat) : Option NanSet :=
  if h : r < v.layout.regs ∧ l < m.lanes then
    some { fmt := v.layout.fmt, reps := v.rep.toArray.map (·.lane l), pos := r,
           free := v.free ⟨l, h.2⟩ }
  else none

/-- `allowOf` with output `name` looked up once. -/
def allowOfF (m : MirrorOut) (name : String) (ws : List Write) (base : Nat := lowVgpr ws) :
    List Allow :=
  match outVgpr? m name with
  | some v => ws.filterMap fun w => match w with
    | .bits (.vgpr r l) _ _ =>
      some { cell := .vgpr r l, ok := laneOkV m v (r - base) l,
             wire := nanSetOfV m v (r - base) l }
    | _ => none
  | none => ws.filterMap fun w => match w with
    | .bits (.vgpr r l) _ _ => some { cell := .vgpr r l, ok := fun _ => false, wire := none }
    | _ => none

theorem laneOk_some {m : MirrorOut} {name : String} {v : OutOperand m.lanes}
    (h : outVgpr? m name = some v) (r l : Nat) : laneOk m name r l = laneOkV m v r l := by
  funext w
  unfold laneOk laneOkV
  rw [h]

theorem nanSetOf_some {m : MirrorOut} {name : String} {v : OutOperand m.lanes}
    (h : outVgpr? m name = some v) (r l : Nat) : nanSetOf m name r l = nanSetOfV m v r l := by
  unfold nanSetOf nanSetOfV
  rw [h]

theorem laneOk_none {m : MirrorOut} {name : String} (h : outVgpr? m name = none) (r l : Nat) :
    laneOk m name r l = fun _ => false := by
  funext w
  unfold laneOk
  rw [h]

theorem nanSetOf_none {m : MirrorOut} {name : String} (h : outVgpr? m name = none) (r l : Nat) :
    nanSetOf m name r l = none := by
  unfold nanSetOf
  rw [h]

@[csimp] theorem allowOf_csimp : @allowOf = @allowOfF := by
  funext m name ws base
  unfold allowOf allowOfF
  cases h : outVgpr? m name with
  | none =>
    congr 1
    funext w
    cases w with
    | bits x mask v =>
      cases x <;> simp only [laneOk_none h, nanSetOf_none h]
    | _ => rfl
  | some v =>
    congr 1
    funext w
    cases w with
    | bits x mask v' =>
      cases x <;> simp only [laneOk_some h, nanSetOf_some h]
    | _ => rfl

end RjIsa.Exec
