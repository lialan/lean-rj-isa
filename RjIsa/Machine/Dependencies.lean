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

/-- Ordered, single-token DS results in the gfx1250 TR8, swizzle and paired
read traces. Accesses include reads and overwrites between issues and waits.
The order assumption is local to this check, outside AsyncMode. -/
inductive DsEvent where
  | issue (dest : List Nat)
  | access (regs : List Nat)
  | wait (threshold : Nat)

/-- Newest first. Assuming in-order DS completion, a wait for n tokens
leaves at most the newest n results outstanding. Other DS operations
are omitted, which can only reduce the number of ordered successors. -/
def safeDsWait (events : List DsEvent) : Bool :=
  let step := fun (state : List (List Nat) × Bool) (event : DsEvent) =>
    let (pending, ok) := state
    let safe := fun regs => ok && !pending.any (overlaps · regs)
    match event with
    | .issue regs => (regs :: pending, safe regs)
    | .access regs => (pending, safe regs)
    | .wait n => (pending.take n, ok)
  (events.foldl step ([], true)).2

example : safeDsWait [.issue [4, 5], .issue [6], .wait 1, .access [5]] = true := by decide
example : safeDsWait [.issue [4, 5], .issue [6], .wait 1, .access [6]] = false := by decide
example : safeDsWait [.issue [4, 5], .issue [5]] = false := by decide

/-- Result classes in the GFX12/13 assembly traces. Assuming one token per
tuple and ordered completion within a class, only later issues of that
class justify a partial wait. See LLVM dad0d102e174 SIInsertWaitcnts.cpp
(generateWaitcntInstBefore, updateEventWaitcntAfter). We conservatively
separate raw and formatted buffers (LLVM e666ce339b06 VMEM_FORMAT_ACCESS)
and require zero waits for image, atomic and potentially LDS-backed flat results. -/
inductive LoadKind where
  | globalLoad | buffer | formatted | typed | image | gather | atomic | cmpswap | flat
  deriving DecidableEq

inductive LoadEvent where
  | issue (kind : LoadKind) (dest : List Nat)
  | access (regs : List Nat)
  | loadWait (threshold : Nat)
  | dsWait (threshold : Nat)
  | sampleWait (threshold : Nat)

/-- Project one completion obligation onto the same newest-first queue
as DS. A FLAT result participates in both the load and DS projections.
CMPSWAP reads two words but only the low word receives the old value. -/
private def loadProjection (kind : LoadKind) : LoadEvent → Option DsEvent
  | .issue k regs =>
    if k != kind then none
    else some (.issue (if k == .cmpswap then regs.take 1 else regs))
  | .access regs => some (.access regs)
  | .loadWait n =>
    match kind with
    | .gather => none
    | .image | .atomic | .cmpswap | .flat => if n == 0 then some (.wait 0) else none
    | _ => some (.wait n)
  | .sampleWait n => if kind == .gather && n == 0 then some (.wait 0) else none
  | .dsWait _ => none

/-- Check every issue against older results, including those of other
classes. The caller supplies source accesses before the issue event. -/
def safeLoadWait (events : List LoadEvent) : Bool :=
  let kinds := events.filterMap fun
    | .issue k _ => some k
    | _ => none
  let trace := events.flatMap fun
    | .issue k regs => [LoadEvent.access regs, .issue k regs]
    | e => [e]
  kinds.eraseDups.all (fun k => safeDsWait (trace.filterMap (loadProjection k))) &&
    (!kinds.contains .flat || safeDsWait (trace.filterMap fun
      | .issue .flat regs => some (.issue regs)
      | .access regs => some (.access regs)
      | .dsWait 0 => some (.wait 0)
      | _ => none))

/-- Scalar effects of an instruction and any immediately preceding XCNT(0). -/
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

/-- A group change releases all older X sources by the issue guard. -/
theorem captured_on_switch {c : WaveConfig} {out : List (Pend c)} {p : Pend c} {r : Req c}
    (issue : SameXGroup out r) (hp : p ∈ out) (hx : p.r.xc = true) (hr : r.xc = true)
    (switch : ¬ (ScalarX p.r.ctr ↔ ScalarX r.ctr)) : p.cap ≠ none :=
  fun h => switch (issue p hp hr hx h)

/-- Completion classes for the address checker. Async LDS DMA uses
ASYNCCNT instead of LOADCNT or STORECNT (FLATInstructions.td), but
shares the vector capture group. AsyncMode itself has no DMA requests.
Global prefetch contributes only to XCNT (SIInsertWaitcnts.cpp,
LastXcntOnlyVmem), so no completion counter releases its sources. -/
inductive XCounter where
  | km | load | store | asyncDma | xcntOnly
  deriving DecidableEq

/-- The address trace records only X-counted requests and scalar overwrites.
A completion event denotes a zero wait for one positive-increment counter. -/
inductive XEvent where
  | access (ctr : Option XCounter) (op : XStep)
  | wait (threshold : Nat)
  | complete (ctr : XCounter)

def XEvent.issue (ctr : XCounter) (sources : List Nat) : XEvent :=
  .access (some ctr) ⟨sources, [], false⟩

def XEvent.write (regs : List Nat) : XEvent :=
  .access none ⟨[], regs, false⟩

private abbrev XQueue := List (XCounter × List Nat)

/-- Newest first. SameXGroup drains a different group at issue. XReady
forces vector capture in issue order, so only the newest n can remain.
A positive scalar threshold gives no such bound on individual sources. -/
private def checkX (placement : Bool) (events : List XEvent) : Bool :=
  let step := fun (state : XQueue × Bool) (event : XEvent) =>
    let (pending, ok) := state
    match event with
    | .access ctr op =>
      -- Check overwrites before installing the current request. A scalar load
      -- may overwrite its own source. Assembly also permits early zero waits.
      let safe := (!placement && op.waitZero) || op.exactAt (pending.flatMap Prod.snd)
      let older := if op.waitZero then [] else pending
      let next := match ctr with
        | none => older
        | some c => (c, op.sources) :: older.filter fun (old, _) =>
            (old == .km) == (c == .km)
      (next, ok && safe && (ctr.isSome || op.sources.isEmpty))
    | .wait 0 => ([], ok)
    | .wait n =>
      let scalar := pending.any fun p => p.1 == .km
      (if scalar then pending else pending.take n, ok)
    | .complete .xcntOnly => (pending, false)
    | .complete ctr => (pending.filter fun (old, _) => old != ctr, ok)
  (events.foldl step ([], true)).2

/-- Assembly permits early waits, including a wait before unrelated writes. -/
def safeXWait (events : List XEvent) : Bool := checkX false events

/-- One group and zero waits only. Its counter is immaterial because
there are no completion events, group changes or positive thresholds. -/
def exactXWait (ops : List XStep) : Bool :=
  checkX true (ops.map fun op => .access (if op.sources.isEmpty then none else some .km) op)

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
  | core | dp | trans | xdl | unordered
  deriving DecidableEq

/-- SIInstrInfo::getVALUCompletionGroup resolves DP-or-core operations
using the default target features. Generic has neither guarantee. -/
inductive Gfx125 where
  | gfx1250 | gfx1251 | generic
  deriving DecidableEq

def Gfx125.variablePipe : Gfx125 → Pipe
  | .gfx1250 => .core
  | .gfx1251 => .dp
  | .generic => .unordered

inductive Valu where
  | sqrt64 | cvt64 | fmac64 | minU64 | mulU64 | wmmaF64
  | dual32 | dual64_32 | ldScale
  | mul32 (target : Gfx125)
  | int64 (target : Gfx125)
  | cmp64 (target : Gfx125)
  | mov32 | add32 | dot4 | add64 | exp32 | sqrt32 | dot2c
  | wmmaF32 | wmmaFp8 | wmmaScale | wmmaF16 | wmmaBf16F32 | wmmaBf16
  | swmmacI32 | swmmacBf16F32 | wmmaF4
  deriving DecidableEq

def Valu.pipe : Valu → Pipe
  | .mov32 | .add32 | .dot4 | .wmmaF32 => .core
  | .dual32 | .dual64_32 => .core
  | .add64 | .sqrt64 | .cvt64 | .fmac64 | .minU64 | .mulU64 | .wmmaF64 => .dp
  | .mul32 t | .int64 t | .cmp64 t => t.variablePipe
  | .ldScale => .unordered
  | .exp32 | .sqrt32 => .trans
  | _ => .xdl

def Valu.width : Valu → Nat
  | .mov32 | .add32 | .dot4 | .exp32 | .sqrt32 | .dot2c => 1
  | .ldScale | .cmp64 _ => 0
  | .mul32 _ => 1
  | .add64 | .sqrt64 | .cvt64 | .fmac64 | .minU64 | .mulU64 | .int64 _ | .dual32 => 2
  | .dual64_32 => 3
  | .wmmaF16 | .wmmaBf16F32 => 4
  | .wmmaF4 | .wmmaF64 => 16
  | _ => 8

/-- The tied F32 accumulator occupies eight words but the BF16 result
writes four. A wide XDL result orders earlier events across pipes. -/
def Valu.orders (first later : Valu) : Bool :=
  (first.pipe != .unordered && first.pipe == later.pipe) ||
    (later.pipe == .xdl && later != .swmmacBf16F32 && later.width >= 8)

def Valu.tokens (v : Valu) : Nat := if v == .wmmaScale then 2 else 1

structure Event where
  op : Valu
  reads : List Nat
  writes : List Nat

def Event.valid (e : Event) : Bool :=
  match e.op, e.writes with
  | .dual32, [x, y] => x != y
  | .dual64_32, [x, hi, y] => hi == x + 1 && x != y && hi != y
  | .dual32, _ | .dual64_32, _ => false
  | _, _ => e.writes == List.range' (e.writes.headD 0) e.op.width

example : Valu.orders .mov32 (.cmp64 .gfx1250) = true := by decide
example : Valu.orders .add64 (.cmp64 .gfx1251) = true := by decide
example : Valu.orders (.int64 .generic) (.cmp64 .generic) = false := by decide
example : Valu.orders .add64 .wmmaF64 = true := by decide
example : Valu.orders .mov32 .wmmaF64 = false := by decide
example : Event.valid ⟨.dual64_32, [], [36, 37, 37]⟩ = false := by decide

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
