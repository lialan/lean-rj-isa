-- SPDX-License-Identifier: MIT
import RjIsaTest.O2.Cdna5Record
import RjIsaTest.O1.Compare
import RjIsa.Decode.Cdna5.Core

/-!
# cdna5 O2 replay: comparison policy and decided gaps

What the cdna5 region replay does with each part of a record, independent of the machine:

* every top-level record key has exactly one role (`keyRoles`, checked against
  `Cdna5.recordKeys` below): `identity` (binds the record to its manifest and case), `input`
  (fixes the machine's initial state or inputs: the pre-state on the seed's background, the
  memory setup, the code and handler words, the budget, the counter releases, the cluster and its
  delivery steps), `compared` (the native outcome the machine must reproduce, `comparedParts`), or
  `unused` with a named reason (`unusedKeys`);
* the comparison is exact on every semantics mode (`comparator`: no NaN allowance). The recorder
  runs rj-arith at the baseline tier (`oracle/region/rec/cdna5/harness.cpp`), the one the Lean
  arithmetic models;
* a machine `gap` is a failure unless it is listed in `decidedGaps` with its region, the named
  reason the machine reports and the native evidence for the decision, or it is pending
  (`pendingOf`): it waits on a part of the machine another unit owns and has not landed (the
  FLAT/GLOBAL/SCRATCH memory bodies, p8-mem2; the tensor DMA and cluster multicast, p8-cluster),
  and the record is `pending` (`classify`).

Native outcomes (the records), coverage (`tools/region/gen_cdna5.py check`: every region and
family), this policy and proof status stay separate (plan §3): a decided gap or a pending record
is never a pass.
-/

namespace RjIsaTest.O2.Cdna5

open Lean RjIsaTest.O1

/-- The role of a record key in the replay. -/
inductive Role where
  | identity
  | input
  | compared
  | unused
  deriving BEq, Repr

def Role.name : Role → String
  | .identity => "identity" | .input => "input" | .compared => "compared" | .unused => "unused"

/-- The compared parts in comparison order, with what each one holds. -/
def comparedParts : List (String × String) :=
  [("outcome", "how the run ended: halted, cancelled, idle (step() returned false), budget"),
   ("steps", "every step: step()'s return value, the run state, the PC, the ten wait counters, " ++
     "the sleep cycles, the setreg latch and MODE (the VGPR-MSB banks)"),
   ("executed", "the instructions that reached execution: step, PC, mnemonic"),
   ("post", "the final frame and misc fields, the execution error, every SGPR, TTMP and " ++
     "VGPR v0..v1023 (32 lanes) word, exact (`RjIsaTest.O1.Cdna5.compareStates`)"),
   ("diff", "the full-state diff of pre and post (round trip; implied by `post`)"),
   ("effects", "every effects key but `detail` (`unusedKeys`)"),
   ("accesses", "the backing access log, field by field"),
   ("faults", "the fault reports: address, kind"),
   ("memviol", "the memory-violation offers: address, write, issue PC"),
   ("fetches", "the code fetch count"),
   ("translation_faults", "the translation fault count"),
   ("execution_failures", "the execution failure offers"),
   ("aperture_violations", "the aperture violation offers"),
   ("pages_touched", "the data pages the run touched"),
   ("pages", "their final bytes"),
   ("lds", "the final LDS bytes"),
   ("multicast", "the lds_targets calls, the transactions the engine was handed (the O1 " ++
     "memory record's submission fields), every delivery (step, transactions, LDS bytes " ++
     "written) and the transactions still held at the end; the machine has no engine, so a " ++
     "record must show none (`Cdna5.multicastJson`)")]

/-- Keys the replay reads for nothing but the shape check, and why. -/
def unusedKeys : List (String × String) :=
  [("v", "the record format version (the key set is checked)"),
   ("decode", "region records do not decode a single instruction (id -1, size 0)"),
   ("effects.detail", "the recorder's free-text detail of a harness failure; `result` is compared")]

/-- Every record key's role. -/
def keyRoles : List (String × Role) :=
  [("v", .unused), ("arch", .identity), ("corpus", .identity), ("class", .identity),
   ("mnemonic", .identity), ("region", .identity), ("index", .identity), ("seed", .input),
   ("control", .identity), ("boundary", .identity), ("mode", .input), ("trap_handler", .input),
   ("cfg", .input), ("flags", .input), ("words", .input), ("handler", .input),
   ("budget", .input), ("releases", .input), ("decode", .unused), ("decl", .input),
   ("pre", .input), ("post", .compared), ("diff", .compared), ("effects", .compared),
   ("mem", .input), ("outcome", .compared), ("steps", .compared), ("executed", .compared),
   ("env", .input), ("accesses", .compared), ("faults", .compared), ("memviol", .compared),
   ("fetches", .compared), ("translation_faults", .compared),
   ("execution_failures", .compared), ("aperture_violations", .compared),
   ("pages_touched", .compared), ("pages", .compared), ("lds", .compared),
   ("cluster", .input), ("multicast", .compared)]

/-- The state comparison: exact on every semantics mode, no NaN allowance. -/
def comparator : Comparator := { exactModes := #[0, 1, 2, 3, 7], nanModes := #[] }

/-- A decided gap: the machine stops at a model gap on a region's records, for a named reason,
with the native evidence that the region's records exercise only that gap. -/
structure DecidedGap where
  region : String
  /-- The machine's gap reason, verbatim. -/
  reason : String
  /-- The native evidence for the decision (record fields, witnesses, rocjitsu source). -/
  evidence : String
  deriving Repr

/-- The decided gaps (none yet). -/
def decidedGaps : List DecidedGap := []

/-- Machine gap reasons (verbatim) that wait on a part of the machine another unit owns, with that
part (`docs/machine.md`: tensor DMA and multicast are p8-cluster's): the memory issue of
`Isa.cdna5` (`RjIsa.Machine.Cdna5.issueRequest1`) stops at a tensor DMA request and at a
multicast load in a cluster of several workgroups. -/
def pendingGaps : List (String × String) :=
  [("the tensor DMA issue is not modeled here", "the tensor DMA on the machine (p8-cluster)"),
   ("cdna5 cluster multicast is not modeled at issue",
    "multicast in a cluster of several workgroups (p8-cluster)")]

/-- The decoder families whose memory bodies p8-mem2 adds (`docs/machine.md`, "Gaps": "forms
without a memory body, until p8-mem2's FLAT/GLOBAL/SCRATCH bodies"), by name. -/
def mem2Fam : RjIsa.Decode.Cdna5.Fam → Option String
  | .vflat => some "FLAT" | .vglobal => some "GLOBAL" | .vscratch => some "SCRATCH"
  | _ => none

/-- The class a gap reason names when the machine has no form for it or a form without a memory
body (`RjIsa.Machine.Cdna5.memIssue`: "cdna5 class N is not covered", "cdna5 memory class N has a
form without a memory body"). -/
def uncoveredClass (g : String) : Option Nat :=
  let num (pre post : String) : Option Nat :=
    if g.startsWith pre && g.endsWith post && g.length ≥ pre.length + post.length then
      (String.ofList ((g.toList.drop pre.length).take (g.length - pre.length - post.length))).toNat?
    else none
  (num "cdna5 class " " is not covered").orElse fun _ =>
    num "cdna5 memory class " " has a form without a memory body"

/-- The part of the machine a gap waits on (`none`: the gap is not pending): a `pendingGaps`
reason, or a class the machine does not cover yet that is a tensor DMA class (IR name
`TENSOR_*`: its execution is p8-mem2's, `RjIsa/Mem/Cdna5/Request.lean`, its issue on the machine
p8-cluster's) or of a p8-mem2 family. -/
def pendingOf (g : String) : Option String :=
  match pendingGaps.find? (·.1 == g) with
  | some (_, owner) => some owner
  | none =>
    match uncoveredClass g with
    | some n =>
      let k := RjIsa.Decode.Cdna5.clsOf n
      if k.ir.startsWith "TENSOR_" then some "the tensor DMA (p8-mem2, p8-cluster)"
      else (mem2Fam k.fam).map fun f => s!"the {f} memory bodies (p8-mem2)"
    | none => none

/-- How a verdict counts. -/
inductive Kind where
  | pass
  /-- A `decidedGaps` gap: not a failure, not a pass. -/
  | decided
  /-- A pending gap (`pendingOf`): not a failure, not a pass. -/
  | pending
  | failure (msg : String)

/-- The tally tag and the kind of a verdict on a record of `region`. -/
def classify (region : String) : Verdict → String × Kind
  | .pass => ("pass", .pass)
  | .fail d => ("fail", .failure s!"fail: {d}")
  | .gap g =>
    if decidedGaps.any fun d => d.region == region && d.reason == g then ("gap-decided", .decided)
    else if let some o := pendingOf g then (s!"pending: {o}", .pending)
    else ("gap", .failure s!"gap: {g}")
  | .error e => ("error", .failure s!"error: {e}")
  | v => (v.name, .failure v.name)

#guard uncoveredClass "cdna5 class 1539 is not covered" == some 1539 &&
  uncoveredClass "cdna5 memory class 7 has a form without a memory body" == some 7 &&
  uncoveredClass "cdna5 class x is not covered" == none
#guard keyRoles.map (·.1) == recordKeys true
#guard (comparedParts.map (·.1)).all fun k => keyRoles.contains (k, .compared)
#guard (keyRoles.filter (·.2 == .compared)).all fun (k, _) => comparedParts.any (·.1 == k)
#guard (keyRoles.filter (·.2 == .unused)).all fun (k, _) => unusedKeys.any (·.1 == k)

end RjIsaTest.O2.Cdna5
