-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Hand.Cdna4.Mem.Flat

/-!
# Memory family MEM_FLAT (plan §4 Phase 3 U-ADDR): FLAT/GLOBAL/SCRATCH (SEG) including the *_LOAD_LDS forms

`table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`); `classes` lists exactly the
ids `table` covers, all assigned to MEM_FLAT in `inventory/isa/cdna4/families.json`
(`tools/inventory/families.py`). A memory form's body returns the request it hands to the memory
pipeline in `Result.mem` (`RjIsa.Mem.MemRequest`) and, at the callback boundary, no register
writes. `RjIsa.Exec.Table` joins the memory families after the ALU families and checks that the
lists are disjoint and match the tables. Bodies live in `RjIsa.Exec.Hand.Cdna4.Mem.*`, address
glue in `RjIsa.Glue.Mem*`; `docs/memory.md` is the template for adding a class.

The `vskip` flag is the encoding's `VSKIP_AFFECTED` (DS, MUBUF, MTBUF, FLAT; not SMEM); memory
classes are neither VALU nor SALU.
-/

namespace RjIsa.Exec.Families.MemFlat

open RjIsa.Exec RjIsa.Exec.Hand.Cdna4.Mem

/-- The forms of this family. -/
def table : Nat → Option Cdna4.Form
  | 1448 => some {
      name := "flat_load_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadDword c (flatFields i) }
  | 1456 => some {
      name := "flat_store_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreDword c (flatFields i) }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [1448, 1456]

end RjIsa.Exec.Families.MemFlat
