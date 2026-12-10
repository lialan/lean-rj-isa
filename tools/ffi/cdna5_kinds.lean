-- SPDX-License-Identifier: MIT
-- The kind of every cdna5 class as the FFI sees it, one line per class: id, class name, kind.
-- `body` (a body kernel, served), `cuinput` (a body reading CU inputs the request does not carry,
-- `RjIsaFfi.Cdna5.cuInputClasses`), `setreg` (the full-state HWREG write served for MODE,
-- `RjIsaFfi.Cdna5.setregClasses`), `full` (another full-state kernel), `mem` (a memory form),
-- `noform` (no cdna5 form). tools/ffi/campaign5.py summary classifies the unserved classes with it:
--   lake env lean tools/ffi/cdna5_kinds.lean > OUT/kinds.txt
import RjIsaFfi.Cdna5

open RjIsa RjIsaFfi

def kindOf (i : Nat) : String :=
  match Exec.Table.forms5 i with
  | none => "noform"
  | some f =>
    if f.mem.isSome || f.memAt.isSome then "mem" else
    match f.kernel with
    | .body _ => if Cdna5.cuInputClasses.contains i then "cuinput" else "body"
    | .full _ => if Cdna5.setregClasses.contains i then "setreg" else "full"

#eval IO.println <| String.intercalate "\n" <|
  (List.range Cdna5.classCount5).map fun i =>
    s!"{i} {Gen.Cdna5Classes.names[i]!} {kindOf i}"
