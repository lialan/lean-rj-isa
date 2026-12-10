-- SPDX-License-Identifier: MIT
import RjIsaFfi

/-!
# Replaying captured requests

A capture file (`RJISA_FFI_CAPTURE`, tools/perf/README.md "Capture format") holds requests the
adapter gathered inside rocjitsu. `replayMain` runs each through `RjIsaFfi.Cdna4.exec` (the
function behind `rjisa_ffi_exec_cdna4`) and through its four stages, `reps` times each, and
writes per-class medians, extremes and the FNV-1a 64 digest of the replies.
-/

namespace RjIsaBench

open RjIsaFfi

/-- One captured request. -/
structure Rec where
  cls : UInt32
  words : ByteArray
  literal : UInt64
  req : ByteArray

def rdU32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| (b[i+1]!.toUInt32 <<< 8) ||| (b[i+2]!.toUInt32 <<< 16) |||
    (b[i+3]!.toUInt32 <<< 24)

def rdU64 (b : ByteArray) (i : Nat) : UInt64 :=
  (rdU32 b i).toUInt64 ||| ((rdU32 b (i + 4)).toUInt64 <<< 32)

/-- Parse a capture file: records of "RJPC", version 1, class, word count, literal, request
size, words, request bytes. -/
def parseCapture (b : ByteArray) : Except String (Array Rec) := Id.run do
  let mut out := #[]
  let mut i := 0
  let mut fuel := b.size
  while i < b.size && fuel > 0 do
    fuel := fuel - 1
    if i + 28 > b.size then return .error s!"truncated record header at {i}"
    if rdU32 b i != 0x43504a52 || rdU32 b (i + 4) != 1 then
      return .error s!"bad record magic or version at {i}"
    let cls := rdU32 b (i + 8)
    let nw := (rdU32 b (i + 12)).toNat
    let lit := rdU64 b (i + 16)
    let sz := (rdU32 b (i + 24)).toNat
    let w0 := i + 28
    let r0 := w0 + 4 * nw
    if r0 + sz > b.size then return .error s!"truncated record at {i}"
    out := out.push { cls, words := b.extract w0 r0, literal := lit, req := b.extract r0 (r0 + sz) }
    i := r0 + sz
  return .ok out

def fnv (h : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let mut h := h
  for x in b do
    h := (h ^^^ x.toUInt64) * 0x100000001b3
  return h

/-- `x`, through a call the compiler cannot see into: a timed expression built with
`pick i x x` depends on the repetition `i`, so it is neither shared with an equal expression
outside the loop nor computed once for all repetitions. -/
@[noinline] def pick {α : Type} (i : Nat) (x y : α) : α :=
  if i == 1 <<< 62 then y else x

/-- Time `reps` evaluations of `f i` one by one; `sink` keeps each result live. Returns the
median nanoseconds per evaluation. -/
@[noinline] def timeIt {α : Type} (reps : Nat) (f : Nat → α) (sink : α → Nat) : IO Nat := do
  let ref ← IO.mkRef 0
  let mut ts : Array Nat := Array.mkEmpty reps
  for i in [0:max reps 1] do
    let t0 ← IO.monoNanosNow
    let r := f i
    ref.modify (· + sink r)
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
  let s ← ref.get
  -- `s` is always below 2^64; the comparison keeps it live.
  return if s == 0xFFFFFFFFFFFFFFFF then 0 else (ts.qsort (· < ·))[ts.size / 2]!

def okSink {ε α : Type} : Except ε α → Nat
  | .ok _ => 1
  | .error _ => 0

/-- The request of a record. -/
@[noinline] def parseRec (r : Rec) : Except String Slice.Request := do
  let ws ← Slice.wordsOf r.words
  Reader.run (Slice.decodeRequest r.cls ws r.literal) r.req

/-- The reply of a checked request (the body stage). -/
@[noinline] def executeRec (q : Slice.Request) (d : RjIsa.Decode.DecodedInst) : Slice.Reply :=
  match (Cdna4.handlerTable[q.classId.toNat]?).join with
  | some h => Cdna4.run q fun c => Exec.execute q c (h c d) ""
  | none => { status := .notCovered }

def statusName : Slice.Status → String
  | .served => "served" | .notCovered => "not_covered" | .modelGap => "model_gap"
  | .rejected => "rejected"

/-- Per-record timings, nanoseconds per call. -/
structure Row where
  full : Nat
  parse : Nat
  decode : Nat
  execute : Nat
  encode : Nat
  status : String
  lanes : Nat
  replyBytes : Nat

def median (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else (xs.qsort (· < ·))[xs.size / 2]!

def measure (r : Rec) (reps : Nat) : IO (Row × ByteArray) := do
  let reply := Cdna4.exec r.cls r.words r.literal r.req
  let full ← timeIt reps (fun i => Cdna4.exec r.cls r.words r.literal (pick i r.req r.req))
    (·.size)
  let parse ← timeIt reps (fun i => parseRec (pick i r r)) okSink
  match parseRec r with
  | .error e => return ({ full, parse, decode := 0, execute := 0, encode := 0,
                          status := s!"parse error: {e}", lanes := 0, replyBytes := reply.size },
                        reply)
  | .ok q =>
    let decode ← timeIt reps (fun i => Cdna4.checkDecode (pick i q q)) okSink
    let lanes := (List.range q.waveSize).countP fun l => (q.exec >>> l.toUInt64) &&& 1 == 1
    match Cdna4.checkDecode q with
    | .error e => return ({ full, parse, decode, execute := 0, encode := 0,
                            status := s!"decode error: {e}", lanes, replyBytes := reply.size },
                          reply)
    | .ok d =>
      let rep := executeRec q d
      let execute ← timeIt reps (fun i => executeRec (pick i q q) d) fun x => x.writes.size
      let encode ← timeIt reps (fun i => Slice.encodeReply q.classId (pick i rep rep))
        (·.size)
      return ({ full, parse, decode, execute, encode, status := statusName rep.status, lanes,
                replyBytes := reply.size }, reply)

def jsonStr (s : String) : String :=
  "\"" ++ (s.toList.map fun ch =>
    if ch == '"' then "\\\"" else if ch == '\\' then "\\\\"
    else if ch.toNat < 32 then " " else ch.toString).foldl (· ++ ·) "" ++ "\""

def replayMain (cap out : String) (reps maxRecords : Nat) (only : Option Nat := none) :
    IO Unit := do
  let bytes ← IO.FS.readBinFile cap
  let recs ← match parseCapture bytes with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{cap}: {e}")
  -- Group by class, keeping capture order.
  let mut byClass : Array (Array Rec) := Array.replicate 1510 #[]
  let mut capped : Array Nat := Array.replicate 1510 0
  for r in recs do
    if r.cls.toNat < 1510 && only.all (· == r.cls.toNat) then
      if byClass[r.cls.toNat]!.size < maxRecords then
        byClass := byClass.modify r.cls.toNat (·.push r)
      else
        capped := capped.modify r.cls.toNat (· + 1)
  let skipped := capped.foldl (· + ·) 0
  if skipped > 0 then
    IO.eprintln s!"rjisa_bench: warning: --max-records {maxRecords} kept the first {maxRecords} records of {(capped.toList.filter (· > 0)).length} classes; {skipped} records not replayed"
  -- Warm up: every record once.
  let warm ← IO.mkRef 0
  for rs in byClass do
    for r in rs do
      warm.modify (· + (Cdna4.exec r.cls r.words r.literal r.req).size)
  IO.eprintln s!"rjisa_bench: {recs.size} records, warm-up reply bytes {← warm.get}"
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn s!"\{\"schema\":\"lean-rj-isa/bench-replay/v1\",\"capture\":{jsonStr cap},\"reps\":{reps},\"records\":{recs.size},\"per_class\":["
  let mut first := true
  for cls in [0:1510] do
    let rs := byClass[cls]!
    if rs.isEmpty then continue
    let mut rows : Array Row := #[]
    let mut dig : UInt64 := 0xcbf29ce484222325
    for r in rs do
      let (row, reply) ← measure r reps
      rows := rows.push row
      dig := fnv dig reply
    let col (f : Row → Nat) := rows.map f
    let full := col (·.full)
    let statuses := (rows.map (·.status)).toList.eraseDups
    let line := s!"{if first then "" else ","}\n \{\"class_id\":{cls},\"class\":{jsonStr (Gen.Cdna4Classes.names[cls]!)},\"records\":{rs.size},\"full_ns\":{median full},\"full_ns_min\":{full.foldl min full[0]!},\"full_ns_max\":{full.foldl max 0},\"parse_ns\":{median (col (·.parse))},\"decode_ns\":{median (col (·.decode))},\"execute_ns\":{median (col (·.execute))},\"encode_ns\":{median (col (·.encode))},\"lanes\":{median (col (·.lanes))},\"reply_bytes\":{median (col (·.replyBytes))},\"status\":[{", ".intercalate (statuses.map jsonStr)}],\"reply_digest\":\"{String.ofList (Nat.toDigits 16 dig.toNat)}\"}"
    h.putStr line
    h.flush
    first := false
  h.putStrLn "\n]}"

end RjIsaBench
