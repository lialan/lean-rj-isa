-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjIsa.Mem.Atomic

/-!
# `isatest_atomic`: replay of the atomic oracle

Replays atomic cases against `RjIsa.Mem.Atomic` bit for bit (`docs/atomic.md`). Each input line is
one record: a route, an operation, a width, the request flags (`cfg`), whether rocjitsu admitted
the operation, and `cases`, the concatenated fixed-width hex of `old`, `src`, `cmp` and the stored
value of every case. An admitted record expects `apply` to return the stored value; a refused one
expects `Fail.rejected` (`Fail.notAtomic` for `NONE`). A record with `exchange` (the memory
corpus cross-check) checks `rmw` instead: the stored value and whether the compare-exchange is
issued. A `region` record (the lanes of overlapping LDS cells, in execution order) carries the
region's bytes before (`init`) and after (`final`) the instruction; each case's `old` field is the
cell's offset in the region, its old value is read from the region, `apply`'s value is written
back, and the final region must equal `final`.

The manifest (`--manifest`) pins the corpus identity every record must carry and the record and
case count of every shard (`<shard>.jsonl` for the manifest's `<shard>.jsonl.gz`); every shard of
the manifest must be given. Counts per operation, width and route (and per configuration in
`--results`) are printed; any mismatch fails.

Usage: isatest_atomic --manifest FILE [--results FILE] [--show N] SHARD.jsonl...
-/

open Lean
open RjIsa.Mem RjIsa.Mem.Atomic

namespace RjIsaTest.Atomic

/-- The value of one lower-case or upper-case hex digit. -/
def hexDigit (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c - 48).toNat
  else if 97 ≤ c && c ≤ 102 then some (c - 87).toNat
  else if 65 ≤ c && c ≤ 70 then some (c - 55).toNat
  else none

/-- The `len` hex digits of `b` from `start`. -/
def parseHex (b : ByteArray) (start len : Nat) : Option Nat := Id.run do
  let mut v := 0
  for i in [start:start + len] do
    match hexDigit b[i]! with
    | some d => v := v * 16 + d
    | none => return none
  return some v

/-- Bytes from unprefixed hex (byte 0 first). -/
def hexBytes (s : String) : Option ByteArray := Id.run do
  let b := s.toUTF8
  if b.size % 2 != 0 then return none
  let mut out := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do
    match parseHex b (2 * i) 2 with
    | some v => out := out.push v.toUInt8
    | none => return none
  return some out

/-- The little-endian value of `n` bytes from `off`. -/
def readLE (b : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b[off + i]!).toNat) 0

/-- Write the low `n` bytes of `v` little-endian from `off`. -/
def writeLE (b : ByteArray) (off n v : Nat) : ByteArray :=
  (List.range n).foldl (fun b i => b.set! (off + i) ((v >>> (8 * i)) % 256).toUInt8) b

def routeOf? : String → Option Route
  | "scalar" => some .scalar
  | "global" => some .global
  | "flat_lds" => some .flatLds
  | "lds" => some .lds
  | _ => none

def routeName : Route → String
  | .scalar => "scalar"
  | .global => "global"
  | .flatLds => "flat_lds"
  | .lds => "lds"

/-- One record of a shard. -/
structure Rec where
  corpus : String
  route : Route
  op : AtomicOp
  width : Width
  cfg : Cfg
  cfgKey : String
  admitted : Bool
  exchange? : Option Bool
  region? : Option (ByteArray × ByteArray)
  n : Nat
  cases : ByteArray
  label : String

def field {α} [FromJson α] (j : Json) (k : String) : Except String α :=
  match j.getObjValAs? α k with
  | .ok v => .ok v
  | .error e => .error s!"field {k}: {e}"

def parseRec (j : Json) : Except String Rec := do
  let corpus ← field (α := String) j "corpus"
  let routeS ← field (α := String) j "route"
  let opS ← field (α := String) j "op"
  let bytes ← field (α := Nat) j "width"
  let some route := routeOf? routeS | throw s!"unknown route {routeS}"
  let some op := AtomicOp.ofName? opS | throw s!"unknown operation {opS}"
  let some width := Width.ofBytes? bytes | throw s!"bad width {bytes}"
  let c ← field (α := Json) j "cfg"
  let denorm ← field (α := Nat) c "denorm"
  let ldsDenorm ← field (α := Nat) c "lds_denorm"
  let packedDenorm ← field (α := Nat) c "packed_denorm"
  let legacy ← field (α := Bool) c "legacy_minmax"
  let snanWins ← field (α := Bool) c "snan_wins"
  let snf ← field (α := Bool) c "source_nan_first"
  let cfg : Cfg := { denormMode := BitVec.ofNat 32 denorm, ldsDenormMode := BitVec.ofNat 32 ldsDenorm,
                     packedDenormMode := BitVec.ofNat 32 packedDenorm, legacyMinmax := legacy,
                     minmaxSnanWins := snanWins, sourceNanFirst := snf }
  let admitted ← field (α := Bool) j "admitted"
  let exchange? := (j.getObjValAs? Bool "exchange").toOption
  let region? ← match j.getObjValAs? String "init", j.getObjValAs? String "final" with
    | .ok i, .ok f =>
      match hexBytes i, hexBytes f with
      | some i, some f => if i.size == f.size then pure (some (i, f)) else throw "region sizes"
      | _, _ => throw "bad region bytes"
    | _, _ => pure none
  let n ← field (α := Nat) j "n"
  let cases ← field (α := String) j "cases"
  let label := match j.getObjValAs? String "label" with
    | .ok l => l
    | .error _ => s!"job {(j.getObjValAs? Nat "job").toOption.getD 0}"
  let cases := cases.toUTF8
  if cases.size != n * 8 * width.bytes then
    throw s!"{label}: {cases.size} case digits for {n} cases of {width.bytes} bytes"
  pure { corpus, route, op, width, cfg,
         cfgKey := s!"d{denorm}l{ldsDenorm}p{packedDenorm}{if legacy then "L" else "-"}{if snanWins then "S" else "-"}{if snf then "F" else "-"}",
         admitted, exchange?, region?, n, cases, label }

def hexOf (w : Width) (v : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (2 * w.bytes - s.length) '0') ++ s

/-- The verdict of one case: `none` when Lean agrees. -/
def checkCase (r : Rec) (old src cmp res : Nat) : Option String :=
  let o := BitVec.ofNat r.width.bits old
  let s := BitVec.ofNat r.width.bits src
  let c := BitVec.ofNat r.width.bits cmp
  let want := if r.op == .none then Fail.notAtomic else Fail.rejected
  match r.exchange? with
  | none =>
    match apply r.route r.cfg r.op r.width o s c with
    | .ok v =>
      if !r.admitted then some s!"Lean stores {hexOf r.width v.toNat}, rocjitsu refuses"
      else if v.toNat == res then none
      else some s!"Lean {hexOf r.width v.toNat}, rocjitsu {hexOf r.width res}"
    | .error e =>
      if r.admitted then some s!"Lean fails ({repr e}), rocjitsu stores {hexOf r.width res}"
      else if e == want then none
      else some s!"Lean fails ({repr e}), expected {repr want}"
  | some ex =>
    match rmw r.route r.cfg r.op r.width o s c with
    | .ok l =>
      if l.returned.toNat != old then some "returned value is not the old value"
      else if l.exchanges != ex then
        some s!"Lean exchanges={l.exchanges}, rocjitsu exchanges={ex}"
      else if l.stored.toNat != res then
        some s!"Lean stores {hexOf r.width l.stored.toNat}, rocjitsu {hexOf r.width res}"
      else none
    | .error e => some s!"Lean fails ({repr e}) on an access rocjitsu performed"

structure Count where
  pass : Nat := 0
  fail : Nat := 0
  deriving Inhabited

structure State where
  groups : Std.HashMap String Count := {}
  configs : Std.HashMap String Count := {}
  failures : Array String := #[]
  records : Nat := 0
  cases : Nat := 0

def bump (m : Std.HashMap String Count) (k : String) (ok : Bool) (n : Nat := 1) :
    Std.HashMap String Count :=
  let c := m.getD k {}
  m.insert k (if ok then { c with pass := c.pass + n } else { c with fail := c.fail + n })

def replayRec (st : State) (r : Rec) (nShow : Nat) : State := Id.run do
  let digits := 2 * r.width.bytes
  let g := s!"{r.op.name}/{r.width.bytes}/{routeName r.route}"
  let k := s!"{g}/{r.cfgKey}"
  let mut st := { st with records := st.records + 1, cases := st.cases + r.n }
  let mut pass := 0
  let mut fail := 0
  let field := fun (i f : Nat) => (parseHex r.cases (i * 4 * digits + f * digits) digits).getD 0
  if let some (init, final) := r.region? then
    -- Overlapping LDS cells: the lanes in execution order over the region's bytes.
    let mut mem := init
    let mut err : Option String := none
    for i in [0:r.n] do
      let off := field i 0
      if off + r.width.bytes > mem.size then
        err := some s!"cell offset {off} outside the region"
        break
      let o := BitVec.ofNat r.width.bits (readLE mem off r.width.bytes)
      match apply r.route r.cfg r.op r.width o (BitVec.ofNat _ (field i 1))
          (BitVec.ofNat _ (field i 2)) with
      | .ok v => mem := writeLE mem off r.width.bytes v.toNat
      | .error e =>
        err := some s!"Lean fails ({repr e})"
        break
    let ok := err.isNone && mem.toList == final.toList
    if !ok && st.failures.size < nShow then
      let got := err.getD s!"Lean region {mem.toList}"
      let line := s!"{r.label} {g} cfg {r.cfgKey}: region of {r.n} lanes: {got}, \
        rocjitsu {final.toList}"
      st := { st with failures := st.failures.push line }
    st := { st with groups := bump st.groups g ok r.n, configs := bump st.configs k ok r.n }
    return st
  for i in [0:r.n] do
    let v := field i
    match checkCase r (v 0) (v 1) (v 2) (v 3) with
    | none => pass := pass + 1
    | some msg =>
      fail := fail + 1
      if st.failures.size < nShow then
        let line := s!"{r.label} {g} cfg {r.cfgKey}: old {hexOf r.width (v 0)} \
          src {hexOf r.width (v 1)} cmp {hexOf r.width (v 2)}: {msg}"
        st := { st with failures := st.failures.push line }
  st := { st with groups := bump (bump st.groups g true pass) g false fail }
  st := { st with configs := bump (bump st.configs k true pass) k false fail }
  return st

def baseName (p : String) : String := (p.splitOn "/").getLast!

def main (args : List String) : IO UInt32 := do
  let rec parse (as : List String) (m r : Option String) (nShow : Nat) (files : List String) :
      Option (String × Option String × Nat × List String) :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) r nShow files
    | "--results" :: v :: rest => parse rest m (some v) nShow files
    | "--show" :: v :: rest => parse rest m r (v.toNat?.getD nShow) files
    | f :: rest => parse rest m r nShow (files ++ [f])
    | [] => m.map (·, r, nShow, files)
  let some (manifestPath, results?, nShow, files) := parse args none none 20 []
    | IO.eprintln "usage: isatest_atomic --manifest FILE [--results FILE] [--show N] SHARD.jsonl..."
      return 2
  let manifest ← match Json.parse (← IO.FS.readFile manifestPath) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"{manifestPath}: {e}"; return 2
  let corpus := (manifest.getObjValAs? String "corpus").toOption.getD ""
  let shards := (manifest.getObjValAs? (Array Json) "shards").toOption.getD #[]
  let mut want : Std.HashMap String (Nat × Nat) := {}
  for s in shards do
    let p := (s.getObjValAs? String "path").toOption.getD ""
    let recs := (s.getObjValAs? Nat "records").toOption.getD 0
    let cs := (s.getObjValAs? Nat "cases").toOption.getD 0
    want := want.insert (p.dropEnd 3).toString (recs, cs)
  let mut st : State := {}
  let mut errors : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for f in files do
    let name := baseName f
    let some (wantRecs, wantCases) := want.get? name
      | errors := errors.push s!"{name}: not a shard of {manifestPath}"; continue
    seen := seen.insert name
    let text ← IO.FS.readFile f
    let r0 := st.records
    let c0 := st.cases
    for line in text.splitOn "\n" do
      if line.isEmpty then continue
      match Json.parse line >>= parseRec with
      | .error e => errors := errors.push s!"{name}: {e}"
      | .ok r =>
        if r.corpus != corpus then
          errors := errors.push s!"{name}: {r.label}: corpus identity {r.corpus} is not the manifest's {corpus}"
        else
          st := replayRec st r nShow
    if st.records - r0 != wantRecs || st.cases - c0 != wantCases then
      errors := errors.push
        s!"{name}: {st.records - r0} records / {st.cases - c0} cases, manifest {wantRecs} / {wantCases}"
  for s in shards do
    let p := ((s.getObjValAs? String "path").toOption.getD "").dropEnd 3 |>.toString
    unless seen.contains p do errors := errors.push s!"{p}: shard of the manifest not given"
  let keys := st.groups.toList.map (·.1) |>.toArray |>.qsort (· < ·)
  IO.println "operation/width/route         cases pass fail configs"
  let mut failed := 0
  for k in keys do
    let c := st.groups.getD k {}
    let ncfg := st.configs.toList.filter (fun (ck, _) => ck.startsWith (k ++ "/")) |>.length
    IO.println s!"{k.pushn ' ' (30 - k.length)} {c.pass + c.fail} {c.pass} {c.fail} {ncfg}"
    failed := failed + c.fail
  IO.println s!"records {st.records}, cases {st.cases}, mismatches {failed}"
  for m in st.failures do IO.println s!"mismatch: {m}"
  for e in errors do IO.eprintln s!"error: {e}"
  if let some path := results? then
    let rows := st.configs.toList.toArray.qsort (fun a b => a.1 < b.1) |>.map fun (k, c) =>
      Json.mkObj [("key", k), ("pass", c.pass), ("fail", c.fail)]
    IO.FS.writeFile path <| (Json.mkObj [("corpus", corpus), ("records", st.records),
      ("cases", st.cases), ("mismatches", failed), ("configs", Json.arr rows)]).pretty ++ "\n"
  return if failed == 0 && errors.isEmpty then 0 else 1

end RjIsaTest.Atomic

def main (args : List String) : IO UInt32 := RjIsaTest.Atomic.main args
