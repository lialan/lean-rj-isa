-- SPDX-License-Identifier: MIT
import RjIsaTest.BufFmt.Common

/-!
The direct oracle records (`oracle/buffmt`, docs/buffmt.md) against `RjIsa.Mem.BufFmt`, bit for
bit. Keys: `decode <numbering>`, `f16`, `f32to16 rne|rtz`, `unorm w<W>`, `ucomp w<W> n<N>`,
`load <format>` and `store <format>` (one item per texel), `prep`, `cload <format>` and
`cstore <format>` (one item per register word or store byte string of a lane).
-/

namespace RjIsaTest.BufFmt

open Lean RjIsa.Mem.BufFmt RjIsaTest.O1

def optJson {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

def checkDecode (t : Tally) (j : Json) : Except String Tally := do
  let enc ← encF j "enc"
  let ids ← natsF j "ids"
  let rs ← j.getObjValAs? (Array Json) "r"
  let bs ← j.getObjValAs? (Array Json) "bytes"
  let mut t := t
  for i in [0:ids.size] do
    let id := ids[i]!
    let got := optJson formatJson (decode id enc)
    let gotB := optJson toJson (formatBytes id enc)
    let want := rs[i]!
    let wantB := bs[i]!
    t := t.note s!"decode {encName enc}" (jeq got want && jeq gotB wantB) fun _ =>
      s!"decode {encName enc} {id}: lean {got.compress}/{gotB.compress}, rocjitsu {want.compress}/{wantB.compress}"
  pure t

def checkWords (t : Tally) (key : String) (xs ys : Array Nat) (f : Nat → Nat) : Tally := Id.run do
  let mut t := t
  for i in [0:xs.size] do
    let got := f xs[i]!
    t := t.note key (got == ys[i]!) fun _ =>
      s!"{key} x=0x{hexDigits 8 xs[i]!}: lean 0x{hexDigits 8 got}, rocjitsu 0x{hexDigits 8 ys[i]!}"
  t

def checkF16 (t : Tally) (j : Json) : Except String Tally := do
  pure (checkWords t "f16" (← natsF j "x") (← natsF j "y")
    fun x => (f16ToF32 (BitVec.ofNat 16 x)).toNat)

def checkF32to16 (t : Tally) (j : Json) : Except String Tally := do
  let xs ← natsF j "x"
  let t := checkWords t "f32to16 rne" xs (← natsF j "rne") fun x => (f32ToF16 (BitVec.ofNat 32 x)).toNat
  pure (checkWords t "f32to16 rtz" xs (← natsF j "rtz") fun x => (f32ToF16Rtz (BitVec.ofNat 32 x)).toNat)

def checkUnorm (t : Tally) (j : Json) : Except String Tally := do
  let w ← natF j "w"
  pure (checkWords t s!"unorm w{w}" (← natsF j "x") (← natsF j "y")
    fun x => unormFromF32 (BitVec.ofNat 32 x) w)

def checkUcomp (t : Tally) (j : Json) : Except String Tally := do
  let w ← natF j "w"
  let nv ← natF j "n"
  let some n := Number.ofValue? nv | throw s!"bad number {nv}"
  pure (checkWords t s!"ucomp w{w} n{nv}" (← natsF j "x") (← natsF j "y")
    fun x => (unpackComponent x w n).toNat)

def checkLoad (t : Tally) (j : Json) : Except String Tally := do
  let enc ← encF j "enc"
  let id ← natF j "id"
  let sel ← natF j "sel"
  let ts ← j.getObjValAs? (Array String) "t"
  let ys ← j.getObjValAs? (Array Json) "y"
  let mut t := t
  for i in [0:ts.size] do
    let got := optJson (fun (vs : List (BitVec 32)) => toJson (vs.map (·.toNat)))
      (unpackBufferFormat id sel (bytesOfHex ts[i]!) enc)
    t := t.note s!"load {fmtKey enc id}" (jeq got ys[i]!) fun _ =>
      s!"load {fmtKey enc id} sel {sel} texel {ts[i]!}: lean {got.compress}, rocjitsu {ys[i]!.compress}"
  pure t

def checkStore (t : Tally) (j : Json) : Except String Tally := do
  let enc ← encF j "enc"
  let id ← natF j "id"
  let sel ← natF j "sel"
  let miss : Missing := if (← natF j "miss") = 0 then .zero else .replicateFirst
  let size ← natF j "size"
  let cs ← j.getObjValAs? (Array (Array Nat)) "c"
  let ys ← j.getObjValAs? (Array Json) "y"
  let mut t := t
  for i in [0:cs.size] do
    let comps := cs[i]!.toList.map (BitVec.ofNat 32)
    let got := optJson (fun b => Json.str (hexOfBytes b)) (packBufferFormat id sel comps size enc miss)
    t := t.note s!"store {fmtKey enc id}" (jeq got ys[i]!) fun _ =>
      s!"store {fmtKey enc id} sel {sel} miss {repr miss} comps {cs[i]!}: lean {got.compress}, rocjitsu {ys[i]!.compress}"
  pure t

def preparedName : Prepared → String
  | .failure => "failure" | .skipped => "skipped" | .ready => "ready"

/-- The `prepare` call of a record (`w3`, `fmt`, `comps`, `load`, `backed`, `exec`). -/
def prepOf (j : Json) : Except String Prep := do
  let fmt ← intF j "fmt"
  pure <| prepare {
    backed := ← boolF j "backed"
    word3 := ← hex32F j "w3"
    format := if fmt < 0 then none else some fmt.toNat
    components := ← natF j "comps"
    isLoad := ← boolF j "load"
    exec := ← hex64F j "exec" }

/-- `prep` fields as the oracle prints them. -/
def prepJson (p : Prep) : List (String × Json) :=
  [("res", .str (preparedName p.result)), ("bf", toJson p.bufferFormat),
   ("benc", toJson p.encoding.value), ("bsel", toJson p.selectors), ("bcomp", toJson p.components),
   ("dec", formatJson p.decoded), ("es", toJson p.elemSize), ("ne", toJson p.numElems),
   ("wfs", toJson p.wfSize), ("execm", .str (hex64 p.execMask))]

def checkPrep (t : Tally) (j : Json) : Except String Tally := do
  let p ← prepOf j
  let mut ok := true
  let mut diffs : Array String := #[]
  for (k, v) in prepJson p do
    let want ← field j k
    unless jeq v want do
      ok := false
      diffs := diffs.push s!"{k} lean {v.compress} rocjitsu {want.compress}"
  let w3 := (strF j "w3").toOption.getD ""
  let fmt := (intF j "fmt").toOption.getD (-1)
  pure (t.note "prep" ok fun _ => s!"prep w3 {w3} fmt {fmt}: {diffs}")

/-- The request of a completion record: `prepare`, then (`ovr`) the format re-decoded in another
numbering, as the oracle does. -/
def reqOf (j : Json) : Except String Req := do
  let p ← prepOf j
  let p ← match j.getObjValAs? Nat "ovr" with
    | .ok v =>
      match Encoding.ofValue? v with
      | some e => pure (prepareState { p with encoding := e })
      | none => throw "bad ovr"
    | .error _ => pure p
  pure { prep := p, d16 := ← boolF j "d16", d16Hi := ← boolF j "hi" }

def checkCload (t : Tally) (j : Json) : Except String Tally := do
  let r ← reqOf j
  let ecc ← boolF j "ecc"
  let owned ← boolF j "owned"
  let lm ← hex64F j "lm"
  let resp := bytesOfHex (← strF j "resp")
  let old ← regsF j "old"
  let want ← regsF j "out"
  let written := completeLoad r ecc owned r.prep.execMask lm resp (fun lane g => old[g]![lane]!)
  let mut got := old
  for (lane, words) in written do
    for g in [0:words.length] do
      got := got.modify g (·.set! lane words[g]!)
  let key := s!"cload {fmtKey r.prep.encoding r.prep.bufferFormat}"
  let mut t := t
  for g in [0:want.size] do
    for lane in [0:64] do
      let a := (got[g]!)[lane]!
      let b := (want[g]!)[lane]!
      t := t.note key (a == b) fun _ =>
        s!"{key} d16 {r.d16} hi {r.d16Hi} ecc {ecc} comps {r.prep.components} reg {g} lane {lane}: lean {hex32 a}, rocjitsu {hex32 b} (old {hex32 (old[g]!)[lane]!})"
  pure t

def checkCstore (t : Tally) (j : Json) : Except String Tally := do
  let r : Req := { prep := ← prepOf j, d16 := ← boolF j "d16", d16Hi := ← boolF j "hi" }
  let lm ← hex64F j "lm"
  let data ← regsF j "data"
  let want := bytesOfHex (← strF j "out")
  let got := captureStore r cdna4Missing lm (fun lane g => (data.getD g #[]).getD lane 0)
  let key := s!"cstore {fmtKey r.prep.encoding r.prep.bufferFormat}"
  let es := r.prep.elemSize
  let mut t := t
  if got.size != want.size then
    return t.note key false fun _ => s!"{key}: store_data size lean {got.size}, rocjitsu {want.size}"
  for lane in [0:r.prep.wfSize] do
    let a := got.extract (lane * es) (lane * es + es)
    let b := want.extract (lane * es) (lane * es + es)
    t := t.note key (a == b) fun _ =>
      s!"{key} d16 {r.d16} hi {r.d16Hi} comps {r.prep.components} sel {r.prep.selectors} lane {lane}: lean {hexOfBytes a}, rocjitsu {hexOfBytes b}"
  pure t

/-- Check one record of the direct corpus (the identity is checked by the caller). -/
def checkDirect (t : Tally) (j : Json) : Except String Tally := do
  match ← strF j "k" with
  | "decode" => checkDecode t j
  | "f16" => checkF16 t j
  | "f32to16" => checkF32to16 t j
  | "unorm" => checkUnorm t j
  | "ucomp" => checkUcomp t j
  | "load" => checkLoad t j
  | "store" => checkStore t j
  | "prep" => checkPrep t j
  | "cload" => checkCload t j
  | "cstore" => checkCstore t j
  | k => throw s!"unknown kind {k}"

end RjIsaTest.BufFmt
