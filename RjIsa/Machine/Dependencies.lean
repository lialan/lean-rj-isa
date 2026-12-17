-- SPDX-License-Identifier: MIT
import RjIsa.Machine.AsyncMode

/-!
# Register dependencies for gfx1250

XCNT uses the capture boundary in AsyncMode. The VA_VDST model is conditional
on the completion order in LLVM SIInsertWaitcnts.cpp (llvm-project be862b650214,
waitcnt-vavdst-pipes.mir and waitcnt-vavdst-ordered-xdl.mir). It is separate
from the synchronous rocjitsu semantics. No hardware ordering axiom is added.
-/

namespace RjIsa.Machine.Dependencies

open AsyncMode

/-- A zero wait leaves no pending uncaptured X source, even when the data
has not completed. This uses neither a scalar retirement order nor FIFO completion. -/
theorem captured_of_wait_zero {c : WaveConfig} {out : List (Pend c)}
    (wait : Guard.Holds out (.xcnt 0)) {p : Pend c} (hp : p ∈ out)
    (hx : p.r.xc = true) : p.cap ≠ none := by
  intro h
  have hempty : out.filter (fun r => r.r.xc && r.cap.isNone) = [] :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero wait)
  have hm : p ∈ out.filter (fun r => r.r.xc && r.cap.isNone) :=
    List.mem_filter.mpr ⟨hp, by simp [hx, h]⟩
  rw [hempty] at hm
  contradiction

def overlaps (a b : List Nat) : Bool := a.any (b.contains ·)

def hazard (reads writes uses defs : List Nat) : Bool :=
  overlaps writes uses || overlaps reads defs || overlaps writes defs

/-- One X group, no intermediate completion waits. Conservatively retain
all sources until a zero wait. Exact placement also excludes redundant waits. -/
structure XStep where
  sources : List Nat
  writes : List Nat
  waitZero : Bool

def XStep.exactAt (op : XStep) (pending : List Nat) : Bool :=
  op.waitZero == overlaps op.writes pending

/-- For each accepted step, a conflicting source of any still-pending
request in the conservative set has already been captured. -/
theorem XStep.captured {c : WaveConfig} {out : List (Pend c)} {p : Pend c}
    {op : XStep} {pending : List Nat} {r : Nat}
    (exactWait : op.exactAt pending = true)
    (wait : op.waitZero = true → Guard.Holds out (.xcnt 0))
    (hp : p ∈ out) (hx : p.r.xc = true)
    (covered : p.cap = none → r ∈ pending) (write : r ∈ op.writes) : p.cap ≠ none := by
  intro h
  have conflict : overlaps op.writes pending = true :=
    List.any_eq_true.mpr ⟨r, write, by simp [covered h]⟩
  simp [exactAt, conflict] at exactWait
  exact captured_of_wait_zero (wait exactWait) hp hx h

def exactXWait (ops : List XStep) : Bool :=
  let step := fun (state : List Nat × Bool) (op : XStep) =>
    let (pending, ok) := state
    (op.sources ++ (if op.waitZero then [] else pending),
     ok && op.exactAt pending)
  (ops.foldl step ([], true)).2

/-- Zero waits observed around a single immediate move in expert mode. -/
inductive ZeroWait where
  | xcnt | vmVsrc | vaVdst
  deriving DecidableEq

/-- Exact placement for a VMEM source, an immediate move and a VMEM consumer
(llvm-project be862b650214, SIInsertWaitcnts.cpp). Either VMEM may be absent.
The source hazard needs both capture and VM_VSRC release. Neither wait
orders a pending load result. This checks placement, not VMEM timing. -/
def exactVmemWait (reads defs : List Nat) (dst : Nat) (uses : List Nat)
    (prior post : List ZeroWait) : Bool :=
  let war := overlaps reads [dst]
  let raw := overlaps [dst] uses
  !defs.contains dst && (war || raw) &&
    prior == (if war then [.xcnt, .vmVsrc] else []) &&
    post == (if raw then [.vaVdst] else [])

/-- In expert mode an opaque VALU producer needs a zero VA_VDST wait
at a conflicting non-VALU access. The operand lists are declared effects. -/
def exactAsmWait (expert : Bool) (reads writes uses defs : List Nat) (wait : Bool) : Bool :=
  wait == (expert && hazard reads writes uses defs)

inductive Pipe where
  | core | dp | trans | xdl
  deriving DecidableEq

inductive Valu where
  | mov32 | add32 | dot4 | add64 | exp32 | sqrt32 | dot2c
  | wmmaF32 | wmmaFp8 | wmmaScale | wmmaF16 | wmmaBf16F32 | wmmaBf16
  | swmmacI32 | swmmacBf16F32 | wmmaF4
  deriving DecidableEq

def Valu.pipe : Valu → Pipe
  | .mov32 | .add32 | .dot4 | .wmmaF32 => .core
  | .add64 => .dp
  | .exp32 | .sqrt32 => .trans
  | _ => .xdl

def Valu.width : Valu → Nat
  | .mov32 | .add32 | .dot4 | .exp32 | .sqrt32 | .dot2c => 1
  | .add64 => 2
  | .wmmaF16 | .wmmaBf16F32 => 4
  | .wmmaF4 => 16
  | _ => 8

/-- The tied F32 accumulator occupies eight words but the BF16 result
writes four. A wide XDL result orders earlier events across pipes. -/
def Valu.orders (first later : Valu) : Bool :=
  first.pipe == later.pipe ||
    (later.pipe == .xdl && later != .swmmacBf16F32 && later.width >= 8)

def Valu.tokens (v : Valu) : Nat := if v == .wmmaScale then 2 else 1

structure Event where
  op : Valu
  reads : List Nat
  writes : List Nat

def Event.valid (e : Event) : Bool :=
  e.writes == List.range' (e.writes.headD 0) e.op.width

/-- Each ordered successor contributes at least one outstanding token
while the dependency is pending. The extra scale token is hypothetical
(llvm-project 0c8dcad8385e, matrix_scale_increments_vavdst_twice). -/
def successors (second : Bool) (first : Valu) (later : List Event) : Nat :=
  (later.map fun e =>
    if first.orders e.op then (if second then e.op.tokens else 1) else 0).sum

/-- A threshold is sufficient given the stated lower bound on outstanding
tokens. Unrelated pending tokens can only strengthen the bound. -/
theorem drained {n k count : Nat} {pending : Prop} (bound : n ≤ k)
    (order : pending → 1 + k ≤ count) (wait : count ≤ n) : ¬ pending := by
  intro h
  have := order h
  omega

theorem still_pending {n k : Nat} (h : k < n) :
    ∃ count : Nat, 1 + k ≤ count ∧ count ≤ n := ⟨1 + k, by omega⟩

/-- Snapshot at an access. Only successors issued before the last wait
can contribute. A producer after the wait is never discharged by it. -/
structure Access where
  events : List Event
  waited : Nat
  threshold : Nat
  uses : List Nat
  defs : List Nat

def Access.safe (a : Access) (second : Bool) : Bool :=
  a.threshold < 15 && a.waited ≤ a.events.length &&
  a.events.zipIdx.all fun (e, i) =>
    e.valid && (!hazard e.reads e.writes a.uses a.defs ||
      (i < a.waited && !(e.op == .wmmaScale && overlaps e.reads a.defs) &&
       a.threshold ≤ successors second e.op ((a.events.take a.waited).drop (i+1))))

/-- The dependency cannot remain outstanding at any accepted access if
each ordered successor contributes its specified minimum while it is pending. -/
theorem Access.complete {a : Access} {second : Bool} (ok : a.safe second = true)
    {e : Event} {i count : Nat} (issued : (e, i) ∈ a.events.zipIdx)
    (conflict : hazard e.reads e.writes a.uses a.defs = true)
    {pending : Prop}
    (order : pending → 1 + successors second e.op ((a.events.take a.waited).drop (i+1)) ≤ count)
    (wait : count ≤ a.threshold) : ¬ pending := by
  have all := (Bool.and_eq_true_iff.mp ok).2
  have h := List.all_eq_true.mp all (e, i) issued
  simp [conflict] at h
  exact drained h.2.2 order wait

def explicitWait (events : List Event) (threshold : Nat) (uses : List Nat) : Bool :=
  threshold < 15 && threshold < (events.map (·.op.tokens)).sum &&
  events.all fun e => e.valid && !overlaps e.writes uses

end RjIsa.Machine.Dependencies
