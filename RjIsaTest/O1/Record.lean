-- SPDX-License-Identifier: MIT
import Lean.Data.Json

/-!
# O1 records

Parsing of the O1 record fields (`oracle/isarec/README.md`), the corpus manifest and the
comparator options. Hex words are `0x`-prefixed lower case; a VGPR is 64 lanes of 8 hex digits,
lane 0 first.
-/

namespace RjIsaTest.O1

open Lean

/-- Value of a hex string, with or without `0x`. -/
def hexNat? (s : String) : Option Nat :=
  let ds := match s.toList with
    | '0' :: 'x' :: ds => ds
    | ds => ds
  if ds.isEmpty then none else
  ds.foldl (fun acc c => acc.bind fun a =>
    if '0' ≤ c && c ≤ '9' then some (16 * a + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hexBV (n : Nat) (s : String) : Except String (BitVec n) :=
  match hexNat? s with
  | some v => if v < 2 ^ n then .ok (BitVec.ofNat n v) else .error s!"{s} exceeds {n} bits"
  | none => .error s!"bad hex {s}"

/-- `n` lower-case hex digits of `v`. -/
def hexDigits (n v : Nat) : String :=
  let d := Nat.toDigits 16 v
  String.ofList (List.replicate (n - d.length) '0' ++ d)

def hex32 (v : BitVec 32) : String := "0x" ++ hexDigits 8 v.toNat
def hex64 (v : BitVec 64) : String := "0x" ++ hexDigits 16 v.toNat

/-- The 64 lanes of a VGPR string (512 hex digits). -/
def parseLanes (s : String) : Except String (Array (BitVec 32)) := do
  let cs := s.toList.toArray
  unless cs.size = 512 do throw s!"VGPR string of {cs.size} digits"
  let mut out := #[]
  for l in [0:64] do
    let w := String.ofList (cs.extract (8 * l) (8 * l + 8)).toList
    out := out.push (← hexBV 32 w)
  pure out

def renderLanes (lanes : Array (BitVec 32)) : String :=
  lanes.foldl (fun acc w => acc ++ hexDigits 8 w.toNat) ""

/-- A slice location: `s12`, `t3`, `v250` (AccVGPR n = `v(256+n)`), `f:vcc`. -/
structure Loc where
  cls : Char
  idx : Nat
  frame : String := ""
  deriving BEq, Repr

def Loc.parse (s : String) : Except String Loc :=
  match s.toList with
  | 'f' :: ':' :: rest => .ok { cls := 'f', idx := 0, frame := String.ofList rest }
  | c :: ds =>
    match (String.ofList ds).toNat? with
    | some i => if c == 's' || c == 't' || c == 'v' then .ok { cls := c, idx := i }
                else .error s!"bad location {s}"
    | none => .error s!"bad location {s}"
  | [] => .error "empty location"

/-- The record fields the replay needs; `json` keeps the whole record for the round trip. -/
structure Rec where
  json : Json
  corpus : String
  cls : Nat
  mnemonic : String
  index : Nat
  seed : UInt64
  control : String
  boundary : String
  mode : Nat
  sgprs : Nat
  vgprs : Nat
  accum : Nat
  flags : BitVec 64
  words : Array (BitVec 32)
  decodeId : Int
  decodeSize : Nat
  /-- The declared register locations (pre/post slice keys), SGPR/TTMP/VGPR only. -/
  locs : Array Loc

def Rec.parse (j : Json) : Except String Rec := do
  let cfg ← j.getObjVal? "cfg"
  let words ← (← j.getObjValAs? (Array String) "words").mapM (hexBV 32)
  let dec ← j.getObjVal? "decode"
  let decl ← j.getObjValAs? (Array Json) "decl"
  let mut locs : Array Loc := #[]
  for d in decl do
    for s in ← d.getObjValAs? (Array String) "locs" do
      let l ← Loc.parse s
      if l.cls != 'f' && !locs.contains l then locs := locs.push l
  let seed ← hexBV 64 (← j.getObjValAs? String "seed")
  pure {
    json := j
    corpus := ← j.getObjValAs? String "corpus"
    cls := ← j.getObjValAs? Nat "class"
    mnemonic := ← j.getObjValAs? String "mnemonic"
    index := ← j.getObjValAs? Nat "index"
    seed := seed.toNat.toUInt64
    control := ← j.getObjValAs? String "control"
    boundary := ← j.getObjValAs? String "boundary"
    mode := ← j.getObjValAs? Nat "mode"
    sgprs := ← cfg.getObjValAs? Nat "sgprs"
    vgprs := ← cfg.getObjValAs? Nat "vgprs"
    accum := ← cfg.getObjValAs? Nat "accum"
    flags := ← hexBV 64 (← j.getObjValAs? String "flags")
    words := words
    decodeId := ← dec.getObjValAs? Int "id"
    decodeSize := ← dec.getObjValAs? Nat "size"
    locs := locs }

/-- One shard of the manifest. -/
structure Shard where
  path : String
  records : Nat

/-- The identity part of a corpus manifest (`inventory/isa/cdna4/o1_manifest.json`,
`oracle/isarec/fixtures/manifest.json`). -/
structure Manifest where
  corpusIdentity : String
  resultsIdentity : String
  comparatorSha : String
  shards : Array Shard

def Manifest.parse (j : Json) : Except String Manifest := do
  let shards ← (← j.getObjValAs? (Array Json) "shards").mapM fun s => do
    pure { path := ← s.getObjValAs? String "path", records := ← s.getObjValAs? Nat "records" }
  pure {
    corpusIdentity := ← j.getObjValAs? String "corpus_identity"
    resultsIdentity := ← j.getObjValAs? String "results_identity"
    comparatorSha := ← (← j.getObjVal? "comparator").getObjValAs? String "sha256"
    shards := shards }

/-- Comparator options (`oracle/isarec/comparator.json`). -/
structure Comparator where
  exactModes : Array Nat
  nanModes : Array Nat

def Comparator.parse (j : Json) : Except String Comparator := do
  pure { exactModes := ← j.getObjValAs? (Array Nat) "exact_modes"
         nanModes := ← j.getObjValAs? (Array Nat) "nan_allowance_modes" }

/-- JSON equality, both sides through the same printer (objects in key order). -/
def jeq (a b : Json) : Bool := a.compress == b.compress

end RjIsaTest.O1
