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
  | 1444 => some {
      name := "flat_load_ubyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadUbyte c (flatFields i) }
  | 1445 => some {
      name := "flat_load_sbyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadSbyte c (flatFields i) }
  | 1446 => some {
      name := "flat_load_ushort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadUshort c (flatFields i) }
  | 1447 => some {
      name := "flat_load_sshort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadSshort c (flatFields i) }
  | 1448 => some {
      name := "flat_load_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadDword c (flatFields i) }
  | 1449 => some {
      name := "flat_load_dwordx2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadDwordx2 c (flatFields i) }
  | 1450 => some {
      name := "flat_load_dwordx3", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadDwordx3 c (flatFields i) }
  | 1451 => some {
      name := "flat_load_dwordx4", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadDwordx4 c (flatFields i) }
  | 1452 => some {
      name := "flat_store_byte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreByte c (flatFields i) }
  | 1453 => some {
      name := "flat_store_byte_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreByteD16Hi c (flatFields i) }
  | 1454 => some {
      name := "flat_store_short", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreShort c (flatFields i) }
  | 1455 => some {
      name := "flat_store_short_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreShortD16Hi c (flatFields i) }
  | 1456 => some {
      name := "flat_store_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreDword c (flatFields i) }
  | 1457 => some {
      name := "flat_store_dwordx2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreDwordx2 c (flatFields i) }
  | 1458 => some {
      name := "flat_store_dwordx3", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreDwordx3 c (flatFields i) }
  | 1459 => some {
      name := "flat_store_dwordx4", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatStoreDwordx4 c (flatFields i) }
  | 1460 => some {
      name := "flat_load_ubyte_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadUbyteD16 c (flatFields i) }
  | 1461 => some {
      name := "flat_load_ubyte_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadUbyteD16Hi c (flatFields i) }
  | 1462 => some {
      name := "flat_load_sbyte_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadSbyteD16 c (flatFields i) }
  | 1463 => some {
      name := "flat_load_sbyte_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadSbyteD16Hi c (flatFields i) }
  | 1464 => some {
      name := "flat_load_short_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadShortD16 c (flatFields i) }
  | 1465 => some {
      name := "flat_load_short_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatLoadShortD16Hi c (flatFields i) }
  | 1466 => some {
      name := "flat_atomic_swap", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSwap c (flatFields i) }
  | 1467 => some {
      name := "flat_atomic_cmpswap", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicCmpswap c (flatFields i) }
  | 1468 => some {
      name := "flat_atomic_add", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicAdd c (flatFields i) }
  | 1469 => some {
      name := "flat_atomic_sub", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSub c (flatFields i) }
  | 1470 => some {
      name := "flat_atomic_smin", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSmin c (flatFields i) }
  | 1471 => some {
      name := "flat_atomic_umin", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicUmin c (flatFields i) }
  | 1472 => some {
      name := "flat_atomic_smax", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSmax c (flatFields i) }
  | 1473 => some {
      name := "flat_atomic_umax", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicUmax c (flatFields i) }
  | 1474 => some {
      name := "flat_atomic_and", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicAnd c (flatFields i) }
  | 1475 => some {
      name := "flat_atomic_or", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicOr c (flatFields i) }
  | 1476 => some {
      name := "flat_atomic_xor", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicXor c (flatFields i) }
  | 1477 => some {
      name := "flat_atomic_inc", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicInc c (flatFields i) }
  | 1478 => some {
      name := "flat_atomic_dec", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicDec c (flatFields i) }
  | 1479 => some {
      name := "flat_atomic_add_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicAddF32 c (flatFields i) }
  | 1480 => some {
      name := "flat_atomic_pk_add_f16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicPkAddF16 c (flatFields i) }
  | 1481 => some {
      name := "flat_atomic_add_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicAddF64 c (flatFields i) }
  | 1482 => some {
      name := "flat_atomic_min_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicMinF64 c (flatFields i) }
  | 1483 => some {
      name := "flat_atomic_max_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicMaxF64 c (flatFields i) }
  | 1484 => some {
      name := "flat_atomic_pk_add_bf16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicPkAddBf16 c (flatFields i) }
  | 1485 => some {
      name := "flat_atomic_swap_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSwapX2 c (flatFields i) }
  | 1486 => some {
      name := "flat_atomic_cmpswap_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicCmpswapX2 c (flatFields i) }
  | 1487 => some {
      name := "flat_atomic_add_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicAddX2 c (flatFields i) }
  | 1488 => some {
      name := "flat_atomic_sub_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSubX2 c (flatFields i) }
  | 1489 => some {
      name := "flat_atomic_smin_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSminX2 c (flatFields i) }
  | 1490 => some {
      name := "flat_atomic_umin_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicUminX2 c (flatFields i) }
  | 1491 => some {
      name := "flat_atomic_smax_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicSmaxX2 c (flatFields i) }
  | 1492 => some {
      name := "flat_atomic_umax_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicUmaxX2 c (flatFields i) }
  | 1493 => some {
      name := "flat_atomic_and_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicAndX2 c (flatFields i) }
  | 1494 => some {
      name := "flat_atomic_or_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicOrX2 c (flatFields i) }
  | 1495 => some {
      name := "flat_atomic_xor_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicXorX2 c (flatFields i) }
  | 1496 => some {
      name := "flat_atomic_inc_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicIncX2 c (flatFields i) }
  | 1497 => some {
      name := "flat_atomic_dec_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => flatAtomicDecX2 c (flatFields i) }
  | 1498 => some {
      name := "global_load_lds_ubyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsUbyte c (flatFields i) }
  | 1499 => some {
      name := "global_load_lds_sbyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsSbyte c (flatFields i) }
  | 1500 => some {
      name := "global_load_lds_ushort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsUshort c (flatFields i) }
  | 1501 => some {
      name := "global_load_lds_sshort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsSshort c (flatFields i) }
  | 1502 => some {
      name := "global_load_lds_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsDword c (flatFields i) }
  | 1503 => some {
      name := "global_load_lds_dwordx4", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsDwordx4 c (flatFields i) }
  | 1504 => some {
      name := "global_load_lds_dwordx3", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => globalLoadLdsDwordx3 c (flatFields i) }
  | 1505 => some {
      name := "scratch_load_lds_ubyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => scratchLoadLdsUbyte c (flatFields i) }
  | 1506 => some {
      name := "scratch_load_lds_sbyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => scratchLoadLdsSbyte c (flatFields i) }
  | 1507 => some {
      name := "scratch_load_lds_ushort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => scratchLoadLdsUshort c (flatFields i) }
  | 1508 => some {
      name := "scratch_load_lds_sshort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => scratchLoadLdsSshort c (flatFields i) }
  | 1509 => some {
      name := "scratch_load_lds_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => scratchLoadLdsDword c (flatFields i) }
  | _ => none

/-- The class ids `table` covers: 1444-1509, every MEM_FLAT class. -/
def classes : List Nat := List.range' 1444 66

end RjIsa.Exec.Families.MemFlat
