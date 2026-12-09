-- SPDX-License-Identifier: MIT
import RjIsa.Env
import Std.Data.HashMap

/-!
# The wave's address space: identity VM, backing and access log

The memory a memory instruction reaches through `GpuVmAccess` (`docs/memory.md`, "Completion"):

* `Layout`: the mapped page runs and their permissions. Translation is the identity with
  `pageBytes` pages: an address in a run whose permissions allow the access translates, and the
  contiguous span ends at its page end, so a page-crossing transfer reaches the backing once per
  page. Anything else is a translation fault.
* `Backing`: the bytes, a pre-image `init` with the written bytes `over` it.
* `Vm`: the layout, the backing, the injected outcome of each data access (`script n` for the
  `n`-th data access that reaches mapped memory; `complete` when none is injected), and what the
  accesses leave behind: the access log in completion order (`Access`, with the wave's counters
  at the access), the fault-reporter calls, the translation-fault count, the data pages the
  completed accesses materialized, and the instruction fetches.

The backing primitives (`read`, `write`, `atomicLoad`, `compareExchange`) are the physical-memory
interface of the address space; `transfer`, `atomicLoadAt` and `compareExchangeAt` are
`GpuVmAccess`'s translated `read`/`write`, `atomic_load` and `compare_exchange` on top of them:
a translation failure (or a malformed atomic) is reported to the fault reporter with the address
and access kind; a backing outcome is returned without a report.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:235-300 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:1208-1215 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:1288-1525 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:1613-1716 @ e74d2436
-/

namespace RjIsa.Mem

/-- `VmAccessKind`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm_access.h:278-290 @ e74d2436 -/
inductive AccessKind where
  | read | write | execute | atomic
  deriving DecidableEq, Repr, Inhabited

def AccessKind.name : AccessKind → String
  | .read => "read" | .write => "write" | .execute => "execute" | .atomic => "atomic"

/-- Page permissions (`VmPermissions`): an atomic needs read and write.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm_access.h:278-290 @ e74d2436 -/
structure Perm where
  readable : Bool := true
  writable : Bool := true
  executable : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Perm.allows (p : Perm) : AccessKind → Bool
  | .read => p.readable
  | .write => p.writable
  | .execute => p.executable
  | .atomic => p.readable && p.writable

/-- `pages` mapped pages from `base` with permissions `perm`. -/
structure PageRun where
  base : Nat
  pages : Nat
  perm : Perm
  deriving DecidableEq, Repr, Inhabited

/-- The mapped page runs; `codePages` are the page bases whose reads are instruction fetches. -/
structure Layout where
  runs : List PageRun := []
  pageBytes : Nat := 4096
  codePages : List Nat := []
  deriving Repr, Inhabited

namespace Layout

variable (l : Layout)

def runOf? (a : Nat) : Option PageRun :=
  l.runs.find? fun r => r.base ≤ a && a < r.base + r.pages * l.pageBytes

def mapped (a : Nat) : Bool := (l.runOf? a).isSome

/-- Every byte of `[a, a + n)` is mapped and `n ≠ 0` (`MemModel::in_bounds`). -/
def inBounds (a n : Nat) : Bool := n != 0 && (List.range n).all fun i => l.mapped (a + i)

/-- `inBounds` without the per-byte run search when the run of the first byte holds the whole
range (every access the machine makes); otherwise the per-byte check. The compiled code runs it
(`inBounds_csimp`). -/
def inBoundsF (a n : Nat) : Bool :=
  n != 0 && match l.runOf? a with
    | none => false
    | some r => decide (a + n ≤ r.base + r.pages * l.pageBytes) ||
      (List.range n).all fun i => l.mapped (a + i)

theorem inBoundsF_eq (a n : Nat) : l.inBoundsF a n = l.inBounds a n := by
  unfold inBoundsF inBounds
  cases hn : (n != 0) with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    have hn' : 0 < n := by simp at hn; omega
    cases hr : l.runOf? a with
    | none =>
      symm
      rw [List.all_eq_false]
      exact ⟨0, List.mem_range.2 hn', by simp [mapped, hr]⟩
    | some r =>
      simp only
      by_cases hend : a + n ≤ r.base + r.pages * l.pageBytes
      · simp only [hend, decide_true, Bool.true_or]
        symm
        rw [List.all_eq_true]
        intro i hi
        have hi' := List.mem_range.1 hi
        unfold runOf? at hr
        have hp := List.find?_some hr
        have hm := List.mem_of_find?_eq_some hr
        unfold mapped runOf?
        rw [List.find?_isSome]
        refine ⟨r, hm, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
        omega
      · simp [hend]

@[csimp] theorem inBounds_csimp : @inBounds = @inBoundsF := by
  funext l a n
  exact (inBoundsF_eq l a n).symm

def pageOf (a : Nat) : Nat := a - a % l.pageBytes

def isCode (a : Nat) : Bool := l.codePages.contains (l.pageOf a)

/-- Identity translation: the bytes from `a` to its page end, when `a` is mapped with
permissions that allow `k`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm_access.h:278-290 @ e74d2436 -/
def translate (a : Nat) (k : AccessKind) : Option Nat :=
  match l.runOf? a with
  | some r => if r.perm.allows k then some (l.pageBytes - a % l.pageBytes) else none
  | none => none

end Layout

/-- Backing bytes: the pre-image `init` and the written bytes `over` it. -/
structure Backing where
  init : Nat → BitVec 8
  over : Std.HashMap Nat (BitVec 8) := {}

instance : Inhabited Backing := ⟨{ init := fun _ => 0 }⟩

namespace Backing

def get (b : Backing) (a : Nat) : BitVec 8 := b.over.getD a (b.init a)

/-- `get` that reads the pre-image only for a byte never written (`getD` evaluates its default
first). The compiled code runs it (`get_csimp`). -/
def getF (b : Backing) (a : Nat) : BitVec 8 :=
  match b.over[a]? with
  | some v => v
  | none => b.init a

@[csimp] theorem get_csimp : @get = @getF := by
  funext b a
  unfold get getF
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases b.over[a]? <;> rfl

def set (b : Backing) (a : Nat) (v : BitVec 8) : Backing := { b with over := b.over.insert a v }

/-- `n` bytes from `a`. -/
def getN (b : Backing) (a n : Nat) : Array (BitVec 8) := (Array.range n).map fun i => b.get (a + i)

/-- Write `bs` at `a`, byte 0 first. -/
def setN (b : Backing) (a : Nat) (bs : List (BitVec 8)) : Backing :=
  match bs with
  | [] => b
  | v :: rest => (b.set a v).setN (a + 1) rest

end Backing

/-- Little-endian value of bytes. -/
def leValue (bs : Array (BitVec 8)) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0

/-- The `w` little-endian bytes of `v`. -/
def leBytes (v w : Nat) : Array (BitVec 8) := (Array.range w).map fun i => BitVec.ofNat 8 (v >>> (8 * i))

/-- A backing operation of the log (`BackingAccess::op`). -/
inductive AccessOp where
  | read | write | atomicLoad | atomicStore | cmpxchg | atomicModify
  deriving DecidableEq, Repr, Inhabited

def AccessOp.name : AccessOp → String
  | .read => "read" | .write => "write" | .atomicLoad => "atomic_load"
  | .atomicStore => "atomic_store" | .cmpxchg => "cmpxchg" | .atomicModify => "atomic_modify"

/-- One data access of the backing: the operation, a read's access kind, the range, the outcome,
whether the outcome was injected, the bytes (read: returned; write: written; atomics: the old
value), an atomic's new or desired value (`data2`), a compare-exchange's expected value and
result, and the wave's `vmcnt`/`lgkmcnt` at the access. -/
structure Access where
  op : AccessOp
  kind : Option AccessKind := none
  addr : Nat
  size : Nat
  outcome : VmOutcome
  injected : Bool := false
  data : Array (BitVec 8) := #[]
  data2 : Array (BitVec 8) := #[]
  expected : Nat := 0
  exchanged : Bool := false
  vmcnt : Nat := 0
  lgkmcnt : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The address space of a wave and what its accesses leave behind (module docstring). -/
structure Vm where
  layout : Layout
  mem : Backing
  /-- The outcome of the `n`-th data access that reaches mapped memory. -/
  script : Nat → VmOutcome := fun _ => .complete
  /-- Data accesses that reached mapped memory so far. -/
  index : Nat := 0
  log : Array Access := #[]
  /-- Fault-reporter calls: address and access kind. -/
  faults : Array (Nat × AccessKind) := #[]
  translationFaults : Nat := 0
  /-- Data pages materialized by completed accesses, in first-touch order. -/
  pages : Array Nat := #[]
  /-- Instruction fetches (backing reads of code pages). -/
  fetches : Nat := 0
  /-- The 64-byte code lines fetched so far (the instruction cache). -/
  lines : List Nat := []
  /-- The wave's `vmcnt` and `lgkmcnt`, stamped on each access. -/
  counters : Nat × Nat := (0, 0)

instance : Inhabited Vm := ⟨{ layout := {}, mem := default }⟩

namespace Vm

variable (v : Vm)

/-- The injected outcome of the next data access (`MemModel::next_scripted`): the access index
advances; `none` when nothing is injected. -/
def next : Option VmOutcome × Vm :=
  let o := v.script v.index
  (if o == .complete then none else some o, { v with index := v.index + 1 })

def push (a : Access) : Vm :=
  { v with log := v.log.push { a with vmcnt := v.counters.1, lgkmcnt := v.counters.2 } }

/-- Materialize the pages of `[a, a + n)`. -/
def touch (a n : Nat) : Vm :=
  (List.range n).foldl (fun v i =>
    let p := v.layout.pageOf (a + i)
    if v.pages.contains p then v else { v with pages := v.pages.push p }) v

/-- The outcome of a data access on `[a, a + n)` before it is applied: faulted out of bounds
(no index), else the injected outcome or complete. -/
def admit (a n : Nat) : VmOutcome × Bool × Vm :=
  if !v.layout.inBounds a n then (.faulted, false, v)
  else match v.next with
    | (some o, v) => (o, true, v)
    | (none, v) => (.complete, false, v)

/-- The backing read of the recording harness's memory (`MemModel::read_for_access` in
`oracle/isarec/mem/mem_model.cpp`): a code-page read is a fetch; any other read is logged. -/
def read (a n : Nat) (k : AccessKind) : VmOutcome × Array (BitVec 8) × Vm :=
  if n != 0 && v.layout.isCode a && v.layout.isCode (a + n - 1) then
    (.complete, v.mem.getN a n, { v with fetches := v.fetches + 1 })
  else
    let (o, inj, v) := v.admit a n
    let data := if o == .complete then v.mem.getN a n else #[]
    let v := if o == .complete then v.touch a n else v
    (o, data, v.push { op := .read, kind := some k, addr := a, size := n, outcome := o,
                       injected := inj, data })

/-- `MemModel::write`: the written bytes are logged whatever the outcome. -/
def write (a : Nat) (bs : Array (BitVec 8)) : VmOutcome × Vm :=
  let (o, inj, v) := v.admit a bs.size
  let v := if o == .complete then { v.touch a bs.size with mem := v.mem.setN a bs.toList } else v
  (o, v.push { op := .write, addr := a, size := bs.size, outcome := o, injected := inj, data := bs })

/-- Atomic admission: width 1..8, aligned, in bounds. -/
def admitAtomic (a w : Nat) : VmOutcome × Bool × Vm :=
  if w == 0 || w > 8 || a % w != 0 then (.faulted, false, v) else v.admit a w

/-- `MemModel::atomic_load`. -/
def atomicLoad (a w : Nat) : VmOutcome × Nat × Vm :=
  let (o, inj, v) := v.admitAtomic a w
  let data := if o == .complete then v.mem.getN a w else #[]
  let v := if o == .complete then v.touch a w else v
  (o, leValue data, v.push { op := .atomicLoad, addr := a, size := w, outcome := o,
                              injected := inj, data })

/-- `MemModel::compare_exchange`: on completion the old value, and the desired value is stored
when the old value's low `w` bytes equal the expected value's. -/
def compareExchange (a w expected desired : Nat) : VmOutcome × Nat × Bool × Vm :=
  let (o, inj, v) := v.admitAtomic a w
  let old := if o == .complete then v.mem.getN a w else #[]
  let observed := leValue old
  let exchanged := o == .complete && observed % 2 ^ (8 * w) == expected % 2 ^ (8 * w)
  let new := leBytes desired w
  let v := if o == .complete then v.touch a w else v
  let v := if exchanged then { v with mem := v.mem.setN a new.toList } else v
  (o, observed, exchanged, v.push
    { op := .cmpxchg, addr := a, size := w, outcome := o,
      injected := inj, data := old, data2 := new, expected, exchanged })

/-- `GpuVmAccess::report_terminal_fault`: the fault reporter sees every outcome but complete,
unavailable and revoked. -/
def report (a : Nat) (k : AccessKind) (o : VmOutcome) : Vm :=
  if o == .complete || o == .unavailable || o == .revoked then v
  else { v with faults := v.faults.push (a, k) }

/-- A translation fault: counted (`MemModel::translate`) and reported. -/
def translationFault (a : Nat) (k : AccessKind) : Vm :=
  { v with translationFaults := v.translationFaults + 1 }.report a k .faulted

/-- Write `bs` into `buf` at `off` (in range). -/
def _root_.RjIsa.Mem.writeAt (buf : Array (BitVec 8)) (off : Nat) (bs : Array (BitVec 8)) :
    Array (BitVec 8) :=
  bs.size.fold (fun i _ b => b.setIfInBounds (off + i) bs[i]) buf

/-- The loop of `transfer`: `fuel` bounds the chunks. -/
def transferLoop (fuel : Nat) (v : Vm) (k : AccessKind) (addr total off done : Nat)
    (buf : Array (BitVec 8)) : VmOutcome × Nat × Array (BitVec 8) × Vm :=
  match fuel with
  | 0 => (.complete, done, buf, v)
  | fuel + 1 =>
    if total ≤ done then (.complete, done, buf, v)
    else
      let a := addr + done
      match v.layout.translate a k with
      | none => (.faulted, done, buf, v.translationFault a k)
      | some contig =>
        let chunk := min (total - done) contig
        if k == .write then
          let (o, v) := v.write a (buf.extract (off + done) (off + done + chunk))
          if o != .complete then (o, done, buf, v)
          else transferLoop fuel v k addr total off (done + chunk) buf
        else
          let (o, bs, v) := v.read a chunk k
          if o != .complete then (o, done, buf, v)
          else transferLoop fuel v k addr total off (done + chunk) (writeAt buf (off + done) bs)

/-- `GpuVmAccess` translated `read`/`write` of `total` bytes at `addr`, resumable: `done` bytes
completed before; a write takes its bytes from `buf` at `off`, a read puts them there. Returns
the outcome, the completed bytes and the buffer. A transfer that wraps the 64-bit address space
is malformed and reported.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:1288-1525 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:235-256 @ e74d2436 -/
def transfer (k : AccessKind) (addr total off done : Nat) (buf : Array (BitVec 8)) :
    VmOutcome × Nat × Array (BitVec 8) × Vm :=
  if total != 0 && addr + total > 2 ^ 64 then (.malformed, done, buf, v.report addr k .malformed)
  else transferLoop (total + 1) v k addr total off done buf

/-- `GpuVmAccess::atomic_load`: 2, 4 or 8 aligned bytes, translated for an atomic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:1613-1646 @ e74d2436 -/
def atomicLoadAt (a w : Nat) : VmOutcome × Nat × Vm :=
  if !(w == 2 || w == 4 || w == 8) || a % w != 0 then (.malformed, 0, v.report a .atomic .malformed)
  else match v.layout.translate a .atomic with
    | none => (.faulted, 0, v.translationFault a .atomic)
    | some contig =>
      if contig < w then (.malformed, 0, v.report a .atomic .malformed) else v.atomicLoad a w

/-- `GpuVmAccess::compare_exchange`: 4 or 8 aligned bytes, translated for an atomic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gpu_vm.cpp:1682-1716 @ e74d2436 -/
def compareExchangeAt (a w expected desired : Nat) : VmOutcome × Nat × Bool × Vm :=
  if !(w == 4 || w == 8) || a % w != 0 then
    (.malformed, 0, false, v.report a .atomic .malformed)
  else match v.layout.translate a .atomic with
    | none => (.faulted, 0, false, v.translationFault a .atomic)
    | some contig =>
      if contig < w then (.malformed, 0, false, v.report a .atomic .malformed)
      else v.compareExchange a w expected desired

/-- The instruction cache's fetch of the 16-byte window at `pc`: each 64-byte line it covers
that is not yet cached is one backing read of the code page.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/instruction_cache.h:55-66 @ e74d2436 -/
def fetch (pc : Nat) : Array (BitVec 32) × Vm :=
  let lines := [pc - pc % 64, (pc + 15) - (pc + 15) % 64].eraseDups
  let v := lines.foldl (fun v l =>
    if v.lines.contains l then v else { v with lines := l :: v.lines, fetches := v.fetches + 1 }) v
  ((Array.range 4).map fun i => BitVec.ofNat 32 (leValue (v.mem.getN (pc + 4 * i) 4)), v)

end Vm

end RjIsa.Mem
