-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Hand.Cdna4.Mem.Buf

/-!
# Memory family MEM_BUF (plan §4 Phase 3 U-ADDR): MUBUF and MTBUF buffer loads, stores, atomics and format conversions

`table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`); `classes` lists exactly the
ids `table` covers, all assigned to MEM_BUF in `inventory/isa/cdna4/families.json`
(`tools/inventory/families.py`). A memory form's body returns the request it hands to the memory
pipeline in `Result.mem` (`RjIsa.Mem.MemRequest`) and, at the callback boundary, no register
writes. `RjIsa.Exec.Table` joins the memory families after the ALU families and checks that the
lists are disjoint and match the tables. Bodies live in `RjIsa.Exec.Hand.Cdna4.Mem.*`, address
glue in `RjIsa.Glue.Mem*`; `docs/memory.md` is the template for adding a class.

The `vskip` flag is the encoding's `VSKIP_AFFECTED` (DS, MUBUF, MTBUF, FLAT; not SMEM); memory
classes are neither VALU nor SALU.
-/

namespace RjIsa.Exec.Families.MemBuf

open RjIsa.Exec RjIsa.Exec.Hand.Cdna4.Mem

/-- The forms of this family. -/
def table : Nat → Option Cdna4.Form
  | 1374 => some {
      name := "buffer_load_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadDword c (mubufFields i) }
  | 1354 => some {
      name := "buffer_load_format_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatX c (mubufFields i) }
  | 1355 => some {
      name := "buffer_load_format_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatXy c (mubufFields i) }
  | 1356 => some {
      name := "buffer_load_format_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatXyz c (mubufFields i) }
  | 1357 => some {
      name := "buffer_load_format_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatXyzw c (mubufFields i) }
  | 1358 => some {
      name := "buffer_store_format_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatX c (mubufFields i) }
  | 1359 => some {
      name := "buffer_store_format_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatXy c (mubufFields i) }
  | 1360 => some {
      name := "buffer_store_format_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatXyz c (mubufFields i) }
  | 1361 => some {
      name := "buffer_store_format_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatXyzw c (mubufFields i) }
  | 1362 => some {
      name := "buffer_load_format_d16_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatD16X c (mubufFields i) }
  | 1363 => some {
      name := "buffer_load_format_d16_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatD16Xy c (mubufFields i) }
  | 1364 => some {
      name := "buffer_load_format_d16_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatD16Xyz c (mubufFields i) }
  | 1365 => some {
      name := "buffer_load_format_d16_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatD16Xyzw c (mubufFields i) }
  | 1366 => some {
      name := "buffer_store_format_d16_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatD16X c (mubufFields i) }
  | 1367 => some {
      name := "buffer_store_format_d16_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatD16Xy c (mubufFields i) }
  | 1368 => some {
      name := "buffer_store_format_d16_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatD16Xyz c (mubufFields i) }
  | 1369 => some {
      name := "buffer_store_format_d16_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatD16Xyzw c (mubufFields i) }
  | 1370 => some {
      name := "buffer_load_ubyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadUbyte c (mubufFields i) }
  | 1371 => some {
      name := "buffer_load_sbyte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadSbyte c (mubufFields i) }
  | 1372 => some {
      name := "buffer_load_ushort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadUshort c (mubufFields i) }
  | 1373 => some {
      name := "buffer_load_sshort", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadSshort c (mubufFields i) }
  | 1375 => some {
      name := "buffer_load_dwordx2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadDwordx2 c (mubufFields i) }
  | 1376 => some {
      name := "buffer_load_dwordx3", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadDwordx3 c (mubufFields i) }
  | 1377 => some {
      name := "buffer_load_dwordx4", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadDwordx4 c (mubufFields i) }
  | 1378 => some {
      name := "buffer_store_byte", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreByte c (mubufFields i) }
  | 1379 => some {
      name := "buffer_store_byte_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreByteD16Hi c (mubufFields i) }
  | 1380 => some {
      name := "buffer_store_short", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreShort c (mubufFields i) }
  | 1381 => some {
      name := "buffer_store_short_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreShortD16Hi c (mubufFields i) }
  | 1382 => some {
      name := "buffer_store_dword", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreDword c (mubufFields i) }
  | 1383 => some {
      name := "buffer_store_dwordx2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreDwordx2 c (mubufFields i) }
  | 1384 => some {
      name := "buffer_store_dwordx3", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreDwordx3 c (mubufFields i) }
  | 1385 => some {
      name := "buffer_store_dwordx4", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreDwordx4 c (mubufFields i) }
  | 1386 => some {
      name := "buffer_load_ubyte_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadUbyteD16 c (mubufFields i) }
  | 1387 => some {
      name := "buffer_load_ubyte_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadUbyteD16Hi c (mubufFields i) }
  | 1388 => some {
      name := "buffer_load_sbyte_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadSbyteD16 c (mubufFields i) }
  | 1389 => some {
      name := "buffer_load_sbyte_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadSbyteD16Hi c (mubufFields i) }
  | 1390 => some {
      name := "buffer_load_short_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadShortD16 c (mubufFields i) }
  | 1391 => some {
      name := "buffer_load_short_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadShortD16Hi c (mubufFields i) }
  | 1392 => some {
      name := "buffer_load_format_d16_hi_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferLoadFormatD16HiX c (mubufFields i) }
  | 1393 => some {
      name := "buffer_store_format_d16_hi_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferStoreFormatD16HiX c (mubufFields i) }
  | 1396 => some {
      name := "buffer_atomic_swap", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSwap c (mubufFields i) }
  | 1397 => some {
      name := "buffer_atomic_cmpswap", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicCmpswap c (mubufFields i) }
  | 1398 => some {
      name := "buffer_atomic_add", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicAdd c (mubufFields i) }
  | 1399 => some {
      name := "buffer_atomic_sub", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSub c (mubufFields i) }
  | 1400 => some {
      name := "buffer_atomic_smin", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSmin c (mubufFields i) }
  | 1401 => some {
      name := "buffer_atomic_umin", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicUmin c (mubufFields i) }
  | 1402 => some {
      name := "buffer_atomic_smax", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSmax c (mubufFields i) }
  | 1403 => some {
      name := "buffer_atomic_umax", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicUmax c (mubufFields i) }
  | 1404 => some {
      name := "buffer_atomic_and", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicAnd c (mubufFields i) }
  | 1405 => some {
      name := "buffer_atomic_or", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicOr c (mubufFields i) }
  | 1406 => some {
      name := "buffer_atomic_xor", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicXor c (mubufFields i) }
  | 1407 => some {
      name := "buffer_atomic_inc", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicInc c (mubufFields i) }
  | 1408 => some {
      name := "buffer_atomic_dec", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicDec c (mubufFields i) }
  | 1409 => some {
      name := "buffer_atomic_add_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicAddF32 c (mubufFields i) }
  | 1410 => some {
      name := "buffer_atomic_pk_add_f16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicPkAddF16 c (mubufFields i) }
  | 1411 => some {
      name := "buffer_atomic_add_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicAddF64 c (mubufFields i) }
  | 1412 => some {
      name := "buffer_atomic_min_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicMinF64 c (mubufFields i) }
  | 1413 => some {
      name := "buffer_atomic_max_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicMaxF64 c (mubufFields i) }
  | 1414 => some {
      name := "buffer_atomic_pk_add_bf16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicPkAddBf16 c (mubufFields i) }
  | 1415 => some {
      name := "buffer_atomic_swap_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSwapX2 c (mubufFields i) }
  | 1416 => some {
      name := "buffer_atomic_cmpswap_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicCmpswapX2 c (mubufFields i) }
  | 1417 => some {
      name := "buffer_atomic_add_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicAddX2 c (mubufFields i) }
  | 1418 => some {
      name := "buffer_atomic_sub_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSubX2 c (mubufFields i) }
  | 1419 => some {
      name := "buffer_atomic_smin_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSminX2 c (mubufFields i) }
  | 1420 => some {
      name := "buffer_atomic_umin_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicUminX2 c (mubufFields i) }
  | 1421 => some {
      name := "buffer_atomic_smax_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicSmaxX2 c (mubufFields i) }
  | 1422 => some {
      name := "buffer_atomic_umax_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicUmaxX2 c (mubufFields i) }
  | 1423 => some {
      name := "buffer_atomic_and_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicAndX2 c (mubufFields i) }
  | 1424 => some {
      name := "buffer_atomic_or_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicOrX2 c (mubufFields i) }
  | 1425 => some {
      name := "buffer_atomic_xor_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicXorX2 c (mubufFields i) }
  | 1426 => some {
      name := "buffer_atomic_inc_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicIncX2 c (mubufFields i) }
  | 1427 => some {
      name := "buffer_atomic_dec_x2", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => bufferAtomicDecX2 c (mubufFields i) }
  | 1428 => some {
      name := "tbuffer_load_format_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatX c (mtbufFields i) }
  | 1429 => some {
      name := "tbuffer_load_format_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatXy c (mtbufFields i) }
  | 1430 => some {
      name := "tbuffer_load_format_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatXyz c (mtbufFields i) }
  | 1431 => some {
      name := "tbuffer_load_format_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatXyzw c (mtbufFields i) }
  | 1432 => some {
      name := "tbuffer_store_format_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatX c (mtbufFields i) }
  | 1433 => some {
      name := "tbuffer_store_format_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatXy c (mtbufFields i) }
  | 1434 => some {
      name := "tbuffer_store_format_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatXyz c (mtbufFields i) }
  | 1435 => some {
      name := "tbuffer_store_format_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatXyzw c (mtbufFields i) }
  | 1436 => some {
      name := "tbuffer_load_format_d16_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatD16X c (mtbufFields i) }
  | 1437 => some {
      name := "tbuffer_load_format_d16_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatD16Xy c (mtbufFields i) }
  | 1438 => some {
      name := "tbuffer_load_format_d16_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatD16Xyz c (mtbufFields i) }
  | 1439 => some {
      name := "tbuffer_load_format_d16_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferLoadFormatD16Xyzw c (mtbufFields i) }
  | 1440 => some {
      name := "tbuffer_store_format_d16_x", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatD16X c (mtbufFields i) }
  | 1441 => some {
      name := "tbuffer_store_format_d16_xy", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatD16Xy c (mtbufFields i) }
  | 1442 => some {
      name := "tbuffer_store_format_d16_xyz", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatD16Xyz c (mtbufFields i) }
  | 1443 => some {
      name := "tbuffer_store_format_d16_xyzw", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => tbufferStoreFormatD16Xyzw c (mtbufFields i) }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat :=
  [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1369,
   1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385,
   1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403,
   1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 1418, 1419,
   1420, 1421, 1422, 1423, 1424, 1425, 1426, 1427, 1428, 1429, 1430, 1431, 1432, 1433, 1434, 1435,
   1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443]

end RjIsa.Exec.Families.MemBuf
