-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjIsaTest.O1.Record
import RjIsa.Mem.AtomicOp

/-!
# O1 memory records: typed field values

The memory part of an O1 memory record (`docs/memory_oracle.md`) is made of flat JSON objects
whose members have a fixed kind: `0x`-prefixed 32/64-bit hex, numbers, booleans, names, optional
hex, fixed-width unprefixed hex element strings (per-lane arrays), hex byte strings and short
lists. `Kind` names those encodings, `Val` holds a parsed value, and `parseVal`/`renderVal` go
between them. A schema (`List Member`) describes an object; `parseObj` requires the object's key
set to be exactly the schema's and returns the values in schema order, `renderObj` turns them back
into JSON. Request fields can also be one-level objects (`FieldKind.obj`).
-/

namespace RjIsaTest.O1.Mem

open Lean RjIsaTest.O1

/-- The atomic operations in `rocjitsu::amdgpu::AtomicOp` order (`atomic_op.h`), from
`RjIsa.Mem.AtomicOp`. -/
def atomicOpNames : Array String := (RjIsa.Mem.AtomicOp.all.map (·.name)).toArray

#guard atomicOpNames ==
  #["NONE", "SWAP", "CONDXCHG32", "CMPSWAP", "MSKOR", "ADD", "SUB", "SUB_CLAMP", "COND_SUB",
    "WRAP", "RSUB", "SMIN", "UMIN", "SMAX", "UMAX", "AND", "OR", "XOR", "INC", "DEC", "FCMPSWAP",
    "FADD", "PK_ADD_F16", "PK_ADD_BF16", "FMIN", "FMAX", "APPEND", "CONSUME", "BARRIER_ARRIVE",
    "ORDERED_ADD"]

/-- Encodings of a scalar member. -/
inductive Kind where
  /-- `"0x"` + 16 hex digits. -/
  | hex64
  /-- `"0x"` + 8 hex digits. -/
  | hex32
  | nat
  | int
  | bool
  | str
  /-- A name of `atomicOpNames`. -/
  | atomicOp
  /-- `null` or `hex64`. -/
  | optHex64
  /-- `null` or `hex32`. -/
  | optHex32
  /-- Unprefixed hex string of `digits`-wide elements, element 0 first; `count` elements when
  given (64 lanes, 16 scalar data words), any number otherwise. -/
  | elems (count : Option Nat) (digits : Nat)
  /-- Unprefixed hex byte string, byte 0 first, any length. -/
  | bytes
  /-- JSON list of `hex64`. -/
  | hex64List
  /-- JSON list of `hex32`. -/
  | hex32List
  /-- JSON list of `[hex32, hex32]`. -/
  | hex32Pairs
  | natList
  | strList
  /-- JSON list of `[nat, nat, nat]`. -/
  | natTriples
  deriving BEq, Repr, Inhabited

/-- A parsed member value. -/
inductive Val where
  | num (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | str (s : String)
  /-- An absent optional. -/
  | none
  /-- Element strings, byte strings and number lists. -/
  | nats (a : Array Nat)
  | strs (a : Array String)
  | tuples (a : Array (Array Nat))
  deriving BEq, Repr, Inhabited

/-- A member of a flat object schema. -/
structure Member where
  key : String
  kind : Kind
  deriving BEq, Repr, Inhabited

/-- A parsed flat object, in schema order. -/
abbrev Obj := Array (String × Val)

def Obj.get? (o : Obj) (k : String) : Option Val := (o.find? (·.1 == k)).map (·.2)

def Val.num? : Val → Option Nat
  | .num n => some n
  | _ => Option.none

def Val.bool? : Val → Option Bool
  | .bool b => some b
  | _ => Option.none

def Val.str? : Val → Option String
  | .str s => some s
  | _ => Option.none

def Val.nats? : Val → Option (Array Nat)
  | .nats a => some a
  | _ => Option.none

/-- Hex digits of a string (no prefix), each `< 16`. -/
def hexDigitsOf (s : String) : Except String (Array Nat) :=
  s.toList.toArray.mapM fun c =>
    if '0' ≤ c && c ≤ '9' then .ok (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
    else .error s!"bad hex digit {c}"

/-- `digits`-wide hex elements of an unprefixed string. -/
def parseElems (digits : Nat) (s : String) : Except String (Array Nat) := do
  let ds ← hexDigitsOf s
  unless digits > 0 && ds.size % digits == 0 do
    throw s!"element string of {ds.size} digits, width {digits}"
  let mut out := Array.mkEmpty (ds.size / digits)
  for e in [0:ds.size / digits] do
    let mut v := 0
    for k in [0:digits] do v := 16 * v + ds[digits * e + k]!
    out := out.push v
  pure out

def renderElems (digits : Nat) (a : Array Nat) : String :=
  a.foldl (fun acc v => acc ++ hexDigits digits v) ""

def hexPrefixed (digits : Nat) (s : String) : Except String Nat := do
  match s.toList with
  | '0' :: 'x' :: ds =>
    let a ← parseElems digits (String.ofList ds)
    unless a.size == 1 do throw s!"{s} is not {digits} hex digits"
    pure a[0]!
  | _ => throw s!"{s} lacks 0x"

def parseVal (k : Kind) (j : Json) : Except String Val := do
  match k with
  | .hex64 => return .num (← hexPrefixed 16 (← j.getStr?))
  | .hex32 => return .num (← hexPrefixed 8 (← j.getStr?))
  | .nat => return .num (← j.getNat?)
  | .int => return .int (← j.getInt?)
  | .bool => return .bool (← j.getBool?)
  | .str => return .str (← j.getStr?)
  | .atomicOp =>
    let s ← j.getStr?
    unless atomicOpNames.contains s do throw s!"atomic op {s}"
    return .str s
  | .optHex64 => if j matches .null then return .none else return .num (← hexPrefixed 16 (← j.getStr?))
  | .optHex32 => if j matches .null then return .none else return .num (← hexPrefixed 8 (← j.getStr?))
  | .elems count digits =>
    let a ← parseElems digits (← j.getStr?)
    if let some n := count then
      unless a.size == n do throw s!"{a.size} elements, want {n}"
    return .nats a
  | .bytes => return .nats (← parseElems 2 (← j.getStr?))
  | .hex64List => return .nats (← (← j.getArr?).mapM fun x => do hexPrefixed 16 (← x.getStr?))
  | .hex32List => return .nats (← (← j.getArr?).mapM fun x => do hexPrefixed 8 (← x.getStr?))
  | .hex32Pairs =>
    return .tuples (← (← j.getArr?).mapM fun x => do
      let p ← x.getArr?
      unless p.size == 2 do throw "pair of size ≠ 2"
      p.mapM fun y => do hexPrefixed 8 (← y.getStr?))
  | .natList => return .nats (← (← j.getArr?).mapM (·.getNat?))
  | .strList => return .strs (← (← j.getArr?).mapM (·.getStr?))
  | .natTriples =>
    return .tuples (← (← j.getArr?).mapM fun x => do
      let p ← x.getArr?
      unless p.size == 3 do throw "triple of size ≠ 3"
      p.mapM (·.getNat?))

def hexStr (digits v : Nat) : Json := .str ("0x" ++ hexDigits digits v)

def renderVal (k : Kind) (v : Val) : Json :=
  match k, v with
  | .hex64, .num n => hexStr 16 n
  | .hex32, .num n => hexStr 8 n
  | .nat, .num n => toJson n
  | .int, .int i => toJson i
  | .bool, .bool b => .bool b
  | .str, .str s => .str s
  | .atomicOp, .str s => .str s
  | .optHex64, .none => .null
  | .optHex64, .num n => hexStr 16 n
  | .optHex32, .none => .null
  | .optHex32, .num n => hexStr 8 n
  | .elems _ digits, .nats a => .str (renderElems digits a)
  | .bytes, .nats a => .str (renderElems 2 a)
  | .hex64List, .nats a => .arr (a.map (hexStr 16))
  | .hex32List, .nats a => .arr (a.map (hexStr 8))
  | .hex32Pairs, .tuples a => .arr (a.map fun p => .arr (p.map (hexStr 8)))
  | .natList, .nats a => .arr (a.map toJson)
  | .strList, .strs a => .arr (a.map .str)
  | .natTriples, .tuples a => .arr (a.map fun p => .arr (p.map toJson))
  | _, _ => .str "<kind mismatch>"

/-- The keys of a JSON object. -/
def objKeys (j : Json) : Except String (List String) := do
  pure ((← j.getObj?).toList.map (·.1))

/-- Parse a flat object: its key set must be the schema's. -/
def parseObj (schema : List Member) (j : Json) : Except String Obj := do
  let keys ← objKeys j
  for k in keys do
    unless schema.any (·.key == k) do throw s!"unknown field {k}"
  let mut out : Obj := #[]
  for m in schema do
    let v ← (j.getObjVal? m.key).mapError fun _ => s!"missing field {m.key}"
    out := out.push (m.key, ← (parseVal m.kind v).mapError fun e => s!"{m.key}: {e}")
  pure out

/-- Parse some members of a schema (a delta): every key must be in the schema. -/
def parsePartial (schema : List Member) (j : Json) : Except String Obj := do
  let keys ← objKeys j
  let mut out : Obj := #[]
  for m in schema do
    if keys.contains m.key then
      out := out.push (m.key, ← (parseVal m.kind (← j.getObjVal? m.key)).mapError
        fun e => s!"{m.key}: {e}")
  for k in keys do
    unless schema.any (·.key == k) do throw s!"unknown field {k}"
  pure out

def renderObj (schema : List Member) (o : Obj) : Json :=
  Json.mkObj (o.toList.map fun (k, v) =>
    (k, renderVal ((schema.find? (·.key == k)).map (·.kind) |>.getD .str) v))

/-- A request field: a scalar member or a one-level object (`nullable`: or `null`). -/
inductive FieldKind where
  | scalar (k : Kind)
  | obj (members : List Member) (nullable : Bool)
  deriving BEq, Repr, Inhabited

inductive FieldVal where
  | scalar (v : Val)
  | obj (o : Obj)
  | null
  deriving BEq, Repr, Inhabited

def parseField (k : FieldKind) (j : Json) : Except String FieldVal :=
  match k with
  | .scalar s => return .scalar (← parseVal s j)
  | .obj ms nullable =>
    if nullable && j matches .null then return .null else return .obj (← parseObj ms j)

def renderField (k : FieldKind) (v : FieldVal) : Json :=
  match k, v with
  | .scalar s, .scalar x => renderVal s x
  | .obj ms _, .obj o => renderObj ms o
  | .obj _ _, .null => .null
  | _, _ => .str "<kind mismatch>"

#guard (parseElems 4 "00ffa001").toOption == some #[0xff, 0xa001]
#guard renderElems 4 #[0xff, 0xa001] == "00ffa001"
#guard (parseVal .hex32 (.str "0x0000002a")).toOption == some (.num 42)
#guard (parseVal .hex32 (.str "0x2a")).toOption == Option.none
#guard (renderVal .hex64 (.num 42)).compress == "\"0x000000000000002a\""

end RjIsaTest.O1.Mem
