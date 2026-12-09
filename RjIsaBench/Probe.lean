-- SPDX-License-Identifier: MIT
import RjIsaBench.Capture

/-!
# Splitting the body stage

`probeMain` runs each captured request's body three ways and reports, per class, the number of
reads (`get` nodes) and writes (`put` nodes) on the path the request takes and the median time
of

* `execute`: `RjIsaFfi.Exec.execute` (the body stage of `rjisa_bench replay`);
* `walk`: the same walk with the request's values resolved by `RjIsaFfi.Exec.loc?` and the writes
  dropped (the tree's continuations plus the request lookups);
* `tape`: the same walk with every read answered from a list of the values the first walk read
  (the tree's continuations alone).
-/

namespace RjIsaBench

open RjIsa RjIsa.Operand RjIsaFfi RjIsaFfi.Exec RjIsaFfi.Slice

/-- Walk a body with the request's values; drop writes. Returns the values read, most recent
first, and the number of writes. -/
def walkLoc (r : Request) (c : WaveConfig) : Body → List (BitVec 64) → Nat →
    Option (List (BitVec 64) × Nat)
  | .done _, vs, n => some (vs, n)
  | .get x k, vs, n => match loc? r c x with
    | some v => walkLoc r c (k v) (v :: vs) n
    | none => none
  | .put _ k, vs, n => walkLoc r c k vs (n + 1)

/-- Walk a body answering reads from a tape. -/
def walkTape : Body → List (BitVec 64) → Nat → Nat
  | .done _, _, n => n
  | .get _ k, v :: vs, n => walkTape (k v) vs (n + 1)
  | .get _ k, [], n => walkTape (k 0) [] (n + 1)
  | .put _ k, vs, n => walkTape k vs (n + 1)

@[noinline] def bodyOf (q : Request) (d : RjIsa.Decode.DecodedInst) (c : WaveConfig) : Body :=
  match (Cdna4.handlerTable[q.classId.toNat]?).join with
  | some h => h c d
  | none => Body.gap "none"

@[noinline] def walkLocN (q : Request) (d : RjIsa.Decode.DecodedInst) (c : WaveConfig) : Nat :=
  match walkLoc q c (bodyOf q d c) [] 0 with
  | some (vs, n) => vs.length + n
  | none => 0

@[noinline] def walkTapeN (q : Request) (d : RjIsa.Decode.DecodedInst) (c : WaveConfig)
    (tape : List (BitVec 64)) : Nat :=
  walkTape (bodyOf q d c) tape 0

def probeMain (cap out : String) (reps maxRecords : Nat) : IO Unit := do
  let bytes ← IO.FS.readBinFile cap
  let recs ← match parseCapture bytes with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{cap}: {e}")
  let mut byClass : Array (Array Rec) := Array.replicate 1510 #[]
  for r in recs do
    if r.cls.toNat < 1510 && byClass[r.cls.toNat]!.size < maxRecords then
      byClass := byClass.modify r.cls.toNat (·.push r)
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn "{\"schema\":\"lean-rj-isa/bench-probe/v1\",\"per_class\":["
  let mut first := true
  for cls in [0:1510] do
    let rs := byClass[cls]!
    if rs.isEmpty then continue
    let mut ex : Array Nat := #[]
    let mut wl : Array Nat := #[]
    let mut tp : Array Nat := #[]
    let mut reads : Array Nat := #[]
    let mut writes : Array Nat := #[]
    for r in rs do
      let .ok q := parseRec r | continue
      let .ok d := Cdna4.checkDecode q | continue
      let .ok c := config q | continue
      let some (tape, nw) := walkLoc q c (bodyOf q d c) [] 0 | continue
      let tape := tape.reverse
      reads := reads.push tape.length
      writes := writes.push nw
      ex := ex.push (← timeIt reps (fun i => executeRec (pick i q q) d) fun x => x.writes.size)
      wl := wl.push (← timeIt reps (fun i => walkLocN (pick i q q) d c) id)
      tp := tp.push (← timeIt reps (fun i => walkTapeN (pick i q q) d c tape) id)
    let line := s!"{if first then "" else ","}\n \{\"class_id\":{cls},\"class\":{jsonStr (Gen.Cdna4Classes.names[cls]!)},\"records\":{rs.size},\"reads\":{median reads},\"writes\":{median writes},\"execute_ns\":{median ex},\"walk_ns\":{median wl},\"tape_ns\":{median tp}}"
    h.putStr line
    h.flush
    first := false
  h.putStrLn "\n]}"

end RjIsaBench
