-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjIsa.Mem.BufFmt
import RjIsaTest.O1.Record

/-!
Shared pieces of the buffer-format replays (`isatest_buffmt`): the tally, JSON field readers and
hex conversions.
-/

namespace RjIsaTest.BufFmt

open Lean RjIsa.Mem.BufFmt RjIsaTest.O1

/-- Compared items and mismatches per key (`<kind> <numbering>:<format>` and similar), the first
failure messages, and per-format direction counts. -/
structure Tally where
  records : Nat := 0
  items : Std.HashMap String Nat := {}
  bad : Std.HashMap String Nat := {}
  mismatches : Nat := 0
  failures : Array String := #[]
  errors : Nat := 0
  /-- Informational counts (records per outcome), not compared items. -/
  info : Std.HashMap String Nat := {}

def bumpBy (m : Std.HashMap String Nat) (k : String) (n : Nat) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + n)

/-- Count one compared item under `key`; a mismatch records `msg`. -/
def Tally.note (t : Tally) (key : String) (ok : Bool) (msg : Unit → String) : Tally :=
  let t := { t with items := bumpBy t.items key 1 }
  if ok then t
  else { t with bad := bumpBy t.bad key 1, mismatches := t.mismatches + 1,
                failures := if t.failures.size < 40 then t.failures.push (msg ()) else t.failures }

/-- Count an informational event. -/
def Tally.count (t : Tally) (key : String) : Tally := { t with info := bumpBy t.info key 1 }

/-- A malformed record. -/
def Tally.error (t : Tally) (msg : String) : Tally :=
  { t with errors := t.errors + 1,
           failures := if t.failures.size < 40 then t.failures.push msg else t.failures }

def encName : Encoding → String
  | .gfx9 => "gfx9" | .rdna1 => "rdna1" | .rdna2 => "rdna2" | .gfx11 => "gfx11"

/-- The format key of a numbering and id: `gfx9:0x34`. -/
def fmtKey (e : Encoding) (id : Nat) : String := s!"{encName e}:0x{hexDigits 2 id}"

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def natF (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def intF (j : Json) (k : String) : Except String Int := j.getObjValAs? Int k
def boolF (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k
def strF (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def natsF (j : Json) (k : String) : Except String (Array Nat) := j.getObjValAs? (Array Nat) k

def hex64F (j : Json) (k : String) : Except String (BitVec 64) := do hexBV 64 (← strF j k)
def hex32F (j : Json) (k : String) : Except String (BitVec 32) := do hexBV 32 (← strF j k)

def encF (j : Json) (k : String) : Except String Encoding := do
  match Encoding.ofValue? (← natF j k) with
  | some e => pure e
  | none => throw s!"bad numbering in {k}"

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 0

/-- Bytes of an unprefixed hex string, byte 0 first. -/
def bytesOfHex (s : String) : Array UInt8 := Id.run do
  let cs := s.toList.toArray
  let mut out : Array UInt8 := Array.mkEmpty (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (hexVal cs[2 * i]! * 16 + hexVal cs[2 * i + 1]!).toUInt8
  out

/-- Unprefixed hex of bytes. -/
def hexOfBytes (a : Array UInt8) : String :=
  a.foldl (fun s b => s ++ hexDigits 2 b.toNat) ""

/-- A decoded format as the oracle prints it: `[w0, w1, w2, w3, number]`. -/
def formatJson (f : RjIsa.Mem.BufFmt.Format) : Json :=
  toJson ((List.range 4).map f.widthAt ++ [f.number.value])

/-- The 64-lane registers of a record field (VGPR strings). -/
def regsF (j : Json) (k : String) : Except String (Array (Array (BitVec 32))) := do
  (← j.getObjValAs? (Array String) k).mapM parseLanes

/-- The manifest fields the replay checks. -/
structure Manifest where
  corpusIdentity : String
  resultsIdentity : String
  shards : Array (String × Nat)

def Manifest.parse (j : Json) : Except String Manifest := do
  let shards ← (← j.getObjValAs? (Array Json) "shards").mapM fun s => do
    pure (← s.getObjValAs? String "path", ← s.getObjValAs? Nat "records")
  pure { corpusIdentity := ← j.getObjValAs? String "corpus_identity"
         resultsIdentity := ← j.getObjValAs? String "results_identity"
         shards }

end RjIsaTest.BufFmt
