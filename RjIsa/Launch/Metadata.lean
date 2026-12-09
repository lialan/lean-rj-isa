-- SPDX-License-Identifier: MIT
import RjIsa.Launch.Elf

/-!
# AMDHSA metadata (code object V3+ msgpack note)

`MetadataDocument::parse`: the single `NT_AMDGPU_METADATA` note named `AMDGPU` of the image's
SHT_NOTE sections, decoded with rocjitsu's restricted msgpack reader (`Cursor`): positive integers
(fixint, uint8..uint64), strings (fixstr, str8..str32), maps and arrays (fix, 16, 32; at most
65536 entries), booleans and nil; map keys are strings and unique; nesting depth at most 32 and
at most 65536 nodes; the root is a map and the payload is consumed exactly. Negative integers,
floats, binaries and extension types are rejected.

The launch path itself never reads the metadata (admission uses the kernel descriptor only); the
harness reads it for the kernarg layout (`RjIsa.Launch.Kernarg`).
-/

namespace RjIsa.Launch

/-- `amdhsa::MetadataValue`: an integer with its encoded width (`integer_bytes`, 0 for fixint),
a string, an array, a map in encoding order (keys unique), a boolean or nil.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.h:24-31 @ e74d2436 -/
inductive MdValue where
  | int (v : Nat) (bytes : Nat)
  | str (s : String)
  | arr (xs : Array MdValue)
  | map (kvs : Array (String × MdValue))
  | bool (b : Bool)
  | nil
  deriving Inhabited

namespace MdValue

/-- `MetadataValue::field`. -/
def field? : MdValue → String → Option MdValue
  | .map kvs, k => (kvs.find? (·.1 == k)).map (·.2)
  | _, _ => none

/-- `MetadataValue::integer_field`: an integer field that fits in 32 bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.cpp:179-186 @ e74d2436 -/
def intField? (v : MdValue) (k : String) : Option Nat :=
  match v.field? k with
  | some (.int n _) => if n < 2 ^ 32 then some n else none
  | _ => none

/-- `MetadataValue::text_field_is`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.cpp:188-191 @ e74d2436 -/
def textFieldIs (v : MdValue) (k s : String) : Bool :=
  match v.field? k with
  | some (.str t) => t == s
  | _ => false

def strField? (v : MdValue) (k : String) : Option String :=
  match v.field? k with
  | some (.str t) => some t
  | _ => none

end MdValue

/-- The reader's position and node count. -/
structure Cursor where
  off : Nat := 0
  nodes : Nat := 0

/-- `Cursor::big_endian`: `count ≤ 8` bytes, all present. -/
def Cursor.bigEndian (b : ByteArray) (c : Cursor) (count : Nat) : Option (Nat × Cursor) :=
  if count > 8 || count > b.size - c.off then none
  else some (readBE b c.off count, { c with off := c.off + count })

/-- `Cursor::read`: one value at the cursor (the module docstring lists the accepted forms).
`fuel` bounds the nesting; it never runs out before the depth limit does.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.cpp:19-108 @ e74d2436 -/
def readValue (b : ByteArray) : (fuel depth : Nat) → Cursor → Option (MdValue × Cursor)
  | 0, _, _ => none
  | fuel + 1, depth, c =>
    if depth > 32 || c.nodes + 1 > 65536 || c.off ≥ b.size then none
    else
      let c : Cursor := { off := c.off + 1, nodes := c.nodes + 1 }
      let tag := byteAt b (c.off - 1)
      if tag < 128 then some (.int tag 0, c)
      else if 0xcc ≤ tag && tag ≤ 0xcf then
        let w := 2 ^ (tag - 0xcc)
        (c.bigEndian b w).map fun (v, c) => (.int v w, c)
      else if tag &&& 0xe0 == 0xa0 || tag == 0xd9 || tag == 0xda || tag == 0xdb then
        let len? := if tag &&& 0xe0 == 0xa0 then some (tag &&& 31, c)
          else c.bigEndian b (2 ^ (tag - 0xd9))
        match len? with
        | none => none
        | some (n, c) =>
          if n > b.size - c.off then none
          else some (.str (latin1 (slice b c.off n)), { c with off := c.off + n })
      else
        let isMap := tag &&& 0xf0 == 0x80 || tag == 0xde || tag == 0xdf
        let isArr := tag &&& 0xf0 == 0x90 || tag == 0xdc || tag == 0xdd
        if isMap || isArr then
          let count? := if tag &&& 0xe0 == 0x80 then some (tag &&& 15, c)
            else c.bigEndian b (if tag == 0xdc || tag == 0xde then 2 else 4)
          match count? with
          | none => none
          | some (n, c) =>
            if n > 65536 || n > b.size - c.off then none
            else
              let step (acc : Option (Array (String × MdValue) × Cursor)) (_ : Nat) :=
                match acc with
                | none => none
                | some (items, c) =>
                  let key? : Option (String × Cursor) :=
                    if isMap then
                      match readValue b fuel (depth + 1) c with
                      | some (.str k, c) => some (k, c)
                      | _ => none
                    else some ("", c)
                  match key? with
                  | none => none
                  | some (k, c) =>
                    match readValue b fuel (depth + 1) c with
                    | none => none
                    | some (v, c) =>
                      if isMap && items.any (·.1 == k) then none
                      else some (items.push (k, v), c)
              match (List.range n).foldl step (some (#[], c)) with
              | none => none
              | some (items, c) =>
                some (if isMap then .map items else .arr (items.map (·.2)), c)
        else if tag == 0xc2 || tag == 0xc3 then some (.bool (tag == 0xc3), c)
        else if tag == 0xc0 then some (.nil, c)
        else none

/-- The 4-byte alignment of note name and descriptor sizes. -/
def align4 (n : Nat) : Nat := (n + 3) / 4 * 4

/-- The notes of one SHT_NOTE section body from `off` (`find_metadata_note`'s inner loop): a
truncated header or a name/descriptor running past the section fails the whole search; a second
metadata note, or one not named `AMDGPU` (7 bytes with the NUL), fails too.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.cpp:134-158 @ e74d2436 -/
def scanNotes (s : ByteArray) (found : Option ByteArray) : (fuel off : Nat) → Option (Option ByteArray)
  | 0, _ => some found
  | fuel + 1, off =>
    if off ≥ s.size then some found
    else if s.size - off < 12 then none
    else
      let namesz := u32 s off
      let descsz := u32 s (off + 4)
      let type := u32 s (off + 8)
      let nameBytes := align4 namesz
      let dataBytes := align4 descsz
      if nameBytes + dataBytes > s.size - off - 12 then none
      else
        let found? : Option (Option ByteArray) :=
          if type == NT_AMDGPU_METADATA then
            if found.isSome || namesz != 7 || latin1 (slice s (off + 12) 7) != "AMDGPU\x00" then none
            else some (some (slice s (off + 12 + nameBytes) descsz))
          else some found
        match found? with
        | none => none
        | some f => scanNotes s f fuel (off + 12 + nameBytes + dataBytes)

/-- `find_metadata_note`: the payload of the single AMDGPU metadata note of the image's SHT_NOTE
sections (64-byte section headers in the image; every note section in the image).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.cpp:112-163 @ e74d2436 -/
def findMetadataNote (b : ByteArray) : Option ByteArray := do
  if b.size < Ehdr.size then none
  let e := Ehdr.read b
  if e.shentsize != Shdr.size' then none
  let hdrs ← readTable b e.shoff e.shnum e.shentsize Shdr.size' Shdr.read
  let mut found : Option ByteArray := none
  for s in hdrs do
    if s.type != SHT_NOTE then continue
    if !fitsInBounds s.offset s.size b.size then none
    let body := slice b s.offset s.size
    found ← scanNotes body found (body.size / 12 + 1) 0
  found

/-- Why `MetadataDocument::parse` fails (its two messages). -/
inductive MetadataError where
  | note
  | encoding
  deriving Repr, DecidableEq

def MetadataError.describe : MetadataError → String
  | .note => "missing or invalid AMDHSA metadata note"
  | .encoding => "unsupported AMDHSA metadata encoding"

/-- `MetadataDocument::parse`: the note payload decodes to one map and nothing follows it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdhsa_metadata.cpp:193-207 @ e74d2436 -/
def parseMetadata (b : ByteArray) : Except MetadataError MdValue :=
  match findMetadataNote b with
  | none => .error .note
  | some p =>
    match readValue p 40 0 {} with
    | some (v@(.map _), c) => if c.off == p.size then .ok v else .error .encoding
    | _ => .error .encoding

/-- The `amdhsa.kernels` entry whose `.name` is `kernel` (the first one), as the harness selects
it. -/
def kernelMetadata? (root : MdValue) (kernel : String) : Option MdValue :=
  match root.field? "amdhsa.kernels" with
  | some (.arr ks) => ks.find? fun k => match k with
    | .map _ => k.textFieldIs ".name" kernel
    | _ => false
  | _ => none

end RjIsa.Launch
