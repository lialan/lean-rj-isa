-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Hand.Cdna4.Mem.Ds

/-!
# Memory family MEM_DS (plan §4 Phase 3 U-ADDR): DS: LDS loads, stores, atomics, dual and transpose forms (GDS forms are unimplemented on cdna4)

`table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`); `classes` lists exactly the
ids `table` covers, all assigned to MEM_DS in `inventory/isa/cdna4/families.json`
(`tools/inventory/families.py`). A memory form's body returns the request it hands to the memory
pipeline in `Result.mem` (`RjIsa.Mem.MemRequest`) and, at the callback boundary, no register
writes. `RjIsa.Exec.Table` joins the memory families after the ALU families and checks that the
lists are disjoint and match the tables. Bodies live in `RjIsa.Exec.Hand.Cdna4.Mem.*`, address
glue in `RjIsa.Glue.Mem*`; `docs/memory.md` is the template for adding a class.

The `vskip` flag is the encoding's `VSKIP_AFFECTED` (DS, MUBUF, MTBUF, FLAT; not SMEM); memory
classes are neither VALU nor SALU.

`ds_write_addtid_b32` (1252) has a body (`dsWriteAddtidB32`) but no entry yet. Its corpus `alias`
record stores from the address register v10, which the recorder fills but does not record for a
form without an ADDR operand (`oracle/isarec/mem/gen.cpp:531,549-560`), so no replay can
reproduce that record. Add the entry once the corpus records the register.
-/

namespace RjIsa.Exec.Families.MemDs

open RjIsa.Exec RjIsa.Exec.Hand.Cdna4.Mem

/-- The forms of this family. -/
def table : Nat → Option Cdna4.Form
  | 1228 => some {
      name := "ds_add_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddU32 c (dsFields i) }
  | 1229 => some {
      name := "ds_sub_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsSubU32 c (dsFields i) }
  | 1230 => some {
      name := "ds_rsub_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRsubU32 c (dsFields i) }
  | 1231 => some {
      name := "ds_inc_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsIncU32 c (dsFields i) }
  | 1232 => some {
      name := "ds_dec_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsDecU32 c (dsFields i) }
  | 1233 => some {
      name := "ds_min_i32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinI32 c (dsFields i) }
  | 1234 => some {
      name := "ds_max_i32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxI32 c (dsFields i) }
  | 1235 => some {
      name := "ds_min_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinU32 c (dsFields i) }
  | 1236 => some {
      name := "ds_max_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxU32 c (dsFields i) }
  | 1237 => some {
      name := "ds_and_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAndB32 c (dsFields i) }
  | 1238 => some {
      name := "ds_or_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsOrB32 c (dsFields i) }
  | 1239 => some {
      name := "ds_xor_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsXorB32 c (dsFields i) }
  | 1240 => some {
      name := "ds_mskor_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMskorB32 c (dsFields i) }
  | 1241 => some {
      name := "ds_write_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB32 c (dsFields i) }
  | 1242 => some {
      name := "ds_write2_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrite2B32 c (dsFields i) }
  | 1243 => some {
      name := "ds_write2st64_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrite2st64B32 c (dsFields i) }
  | 1244 => some {
      name := "ds_cmpst_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstB32 c (dsFields i) }
  | 1245 => some {
      name := "ds_cmpst_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstF32 c (dsFields i) }
  | 1246 => some {
      name := "ds_min_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinF32 c (dsFields i) }
  | 1247 => some {
      name := "ds_max_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxF32 c (dsFields i) }
  | 1249 => some {
      name := "ds_add_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddF32 c (dsFields i) }
  | 1250 => some {
      name := "ds_pk_add_f16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsPkAddF16 c (dsFields i) }
  | 1251 => some {
      name := "ds_pk_add_bf16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsPkAddBf16 c (dsFields i) }
  | 1253 => some {
      name := "ds_write_b8", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB8 c (dsFields i) }
  | 1254 => some {
      name := "ds_write_b16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB16 c (dsFields i) }
  | 1255 => some {
      name := "ds_add_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddRtnU32 c (dsFields i) }
  | 1256 => some {
      name := "ds_sub_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsSubRtnU32 c (dsFields i) }
  | 1257 => some {
      name := "ds_rsub_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRsubRtnU32 c (dsFields i) }
  | 1258 => some {
      name := "ds_inc_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsIncRtnU32 c (dsFields i) }
  | 1259 => some {
      name := "ds_dec_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsDecRtnU32 c (dsFields i) }
  | 1260 => some {
      name := "ds_min_rtn_i32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinRtnI32 c (dsFields i) }
  | 1261 => some {
      name := "ds_max_rtn_i32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxRtnI32 c (dsFields i) }
  | 1262 => some {
      name := "ds_min_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinRtnU32 c (dsFields i) }
  | 1263 => some {
      name := "ds_max_rtn_u32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxRtnU32 c (dsFields i) }
  | 1264 => some {
      name := "ds_and_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAndRtnB32 c (dsFields i) }
  | 1265 => some {
      name := "ds_or_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsOrRtnB32 c (dsFields i) }
  | 1266 => some {
      name := "ds_xor_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsXorRtnB32 c (dsFields i) }
  | 1267 => some {
      name := "ds_mskor_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMskorRtnB32 c (dsFields i) }
  | 1268 => some {
      name := "ds_wrxchg_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrxchgRtnB32 c (dsFields i) }
  | 1269 => some {
      name := "ds_wrxchg2_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrxchg2RtnB32 c (dsFields i) }
  | 1270 => some {
      name := "ds_wrxchg2st64_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrxchg2st64RtnB32 c (dsFields i) }
  | 1271 => some {
      name := "ds_cmpst_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstRtnB32 c (dsFields i) }
  | 1272 => some {
      name := "ds_cmpst_rtn_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstRtnF32 c (dsFields i) }
  | 1273 => some {
      name := "ds_min_rtn_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinRtnF32 c (dsFields i) }
  | 1274 => some {
      name := "ds_max_rtn_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxRtnF32 c (dsFields i) }
  | 1275 => some {
      name := "ds_wrap_rtn_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrapRtnB32 c (dsFields i) }
  | 1276 => some {
      name := "ds_add_rtn_f32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddRtnF32 c (dsFields i) }
  | 1277 => some {
      name := "ds_read_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB32 c (dsFields i) }
  | 1278 => some {
      name := "ds_read2_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRead2B32 c (dsFields i) }
  | 1279 => some {
      name := "ds_read2st64_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRead2st64B32 c (dsFields i) }
  | 1280 => some {
      name := "ds_read_i8", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadI8 c (dsFields i) }
  | 1281 => some {
      name := "ds_read_u8", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadU8 c (dsFields i) }
  | 1282 => some {
      name := "ds_read_i16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadI16 c (dsFields i) }
  | 1283 => some {
      name := "ds_read_u16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadU16 c (dsFields i) }
  | 1287 => some {
      name := "ds_add_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddU64 c (dsFields i) }
  | 1288 => some {
      name := "ds_sub_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsSubU64 c (dsFields i) }
  | 1289 => some {
      name := "ds_rsub_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRsubU64 c (dsFields i) }
  | 1290 => some {
      name := "ds_inc_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsIncU64 c (dsFields i) }
  | 1291 => some {
      name := "ds_dec_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsDecU64 c (dsFields i) }
  | 1292 => some {
      name := "ds_min_i64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinI64 c (dsFields i) }
  | 1293 => some {
      name := "ds_max_i64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxI64 c (dsFields i) }
  | 1294 => some {
      name := "ds_min_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinU64 c (dsFields i) }
  | 1295 => some {
      name := "ds_max_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxU64 c (dsFields i) }
  | 1296 => some {
      name := "ds_and_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAndB64 c (dsFields i) }
  | 1297 => some {
      name := "ds_or_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsOrB64 c (dsFields i) }
  | 1298 => some {
      name := "ds_xor_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsXorB64 c (dsFields i) }
  | 1299 => some {
      name := "ds_mskor_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMskorB64 c (dsFields i) }
  | 1300 => some {
      name := "ds_write_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB64 c (dsFields i) }
  | 1301 => some {
      name := "ds_write2_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrite2B64 c (dsFields i) }
  | 1302 => some {
      name := "ds_write2st64_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrite2st64B64 c (dsFields i) }
  | 1303 => some {
      name := "ds_cmpst_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstB64 c (dsFields i) }
  | 1304 => some {
      name := "ds_cmpst_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstF64 c (dsFields i) }
  | 1305 => some {
      name := "ds_min_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinF64 c (dsFields i) }
  | 1306 => some {
      name := "ds_max_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxF64 c (dsFields i) }
  | 1307 => some {
      name := "ds_write_b8_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB8D16Hi c (dsFields i) }
  | 1308 => some {
      name := "ds_write_b16_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB16D16Hi c (dsFields i) }
  | 1309 => some {
      name := "ds_read_u8_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadU8D16 c (dsFields i) }
  | 1310 => some {
      name := "ds_read_u8_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadU8D16Hi c (dsFields i) }
  | 1311 => some {
      name := "ds_read_i8_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadI8D16 c (dsFields i) }
  | 1312 => some {
      name := "ds_read_i8_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadI8D16Hi c (dsFields i) }
  | 1313 => some {
      name := "ds_read_u16_d16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadU16D16 c (dsFields i) }
  | 1314 => some {
      name := "ds_read_u16_d16_hi", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadU16D16Hi c (dsFields i) }
  | 1315 => some {
      name := "ds_add_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddF64 c (dsFields i) }
  | 1316 => some {
      name := "ds_add_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddRtnU64 c (dsFields i) }
  | 1317 => some {
      name := "ds_sub_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsSubRtnU64 c (dsFields i) }
  | 1318 => some {
      name := "ds_rsub_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRsubRtnU64 c (dsFields i) }
  | 1319 => some {
      name := "ds_inc_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsIncRtnU64 c (dsFields i) }
  | 1320 => some {
      name := "ds_dec_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsDecRtnU64 c (dsFields i) }
  | 1321 => some {
      name := "ds_min_rtn_i64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinRtnI64 c (dsFields i) }
  | 1322 => some {
      name := "ds_max_rtn_i64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxRtnI64 c (dsFields i) }
  | 1323 => some {
      name := "ds_min_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinRtnU64 c (dsFields i) }
  | 1324 => some {
      name := "ds_max_rtn_u64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxRtnU64 c (dsFields i) }
  | 1325 => some {
      name := "ds_and_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAndRtnB64 c (dsFields i) }
  | 1326 => some {
      name := "ds_or_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsOrRtnB64 c (dsFields i) }
  | 1327 => some {
      name := "ds_xor_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsXorRtnB64 c (dsFields i) }
  | 1328 => some {
      name := "ds_mskor_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMskorRtnB64 c (dsFields i) }
  | 1329 => some {
      name := "ds_wrxchg_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrxchgRtnB64 c (dsFields i) }
  | 1330 => some {
      name := "ds_wrxchg2_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrxchg2RtnB64 c (dsFields i) }
  | 1331 => some {
      name := "ds_wrxchg2st64_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWrxchg2st64RtnB64 c (dsFields i) }
  | 1332 => some {
      name := "ds_cmpst_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstRtnB64 c (dsFields i) }
  | 1333 => some {
      name := "ds_cmpst_rtn_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCmpstRtnF64 c (dsFields i) }
  | 1334 => some {
      name := "ds_min_rtn_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMinRtnF64 c (dsFields i) }
  | 1335 => some {
      name := "ds_max_rtn_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsMaxRtnF64 c (dsFields i) }
  | 1336 => some {
      name := "ds_read_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB64 c (dsFields i) }
  | 1337 => some {
      name := "ds_read2_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRead2B64 c (dsFields i) }
  | 1338 => some {
      name := "ds_read2st64_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsRead2st64B64 c (dsFields i) }
  | 1339 => some {
      name := "ds_add_rtn_f64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAddRtnF64 c (dsFields i) }
  | 1340 => some {
      name := "ds_condxchg32_rtn_b64", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsCondxchg32RtnB64 c (dsFields i) }
  | 1341 => some {
      name := "ds_read_addtid_b32", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadAddtidB32 c (dsFields i) }
  | 1342 => some {
      name := "ds_pk_add_rtn_f16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsPkAddRtnF16 c (dsFields i) }
  | 1343 => some {
      name := "ds_pk_add_rtn_bf16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsPkAddRtnBf16 c (dsFields i) }
  | 1344 => some {
      name := "ds_consume", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsConsume c (dsFields i) }
  | 1345 => some {
      name := "ds_append", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsAppend c (dsFields i) }
  | 1346 => some {
      name := "ds_write_b96", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB96 c (dsFields i) }
  | 1347 => some {
      name := "ds_write_b128", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsWriteB128 c (dsFields i) }
  | 1348 => some {
      name := "ds_read_b64_tr_b4", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB64TrB4 c (dsFields i) }
  | 1349 => some {
      name := "ds_read_b96_tr_b6", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB96TrB6 c (dsFields i) }
  | 1350 => some {
      name := "ds_read_b64_tr_b8", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB64TrB8 c (dsFields i) }
  | 1351 => some {
      name := "ds_read_b64_tr_b16", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB64TrB16 c (dsFields i) }
  | 1352 => some {
      name := "ds_read_b96", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB96 c (dsFields i) }
  | 1353 => some {
      name := "ds_read_b128", isValu := false, isSalu := false, vskip := true
      body := fun c i _ _ => dsReadB128 c (dsFields i) }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat :=
  [1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239,
   1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1249, 1250, 1251, 1253, 1254, 1255, 1256, 1257,
   1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273,
   1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1287, 1288, 1289, 1290, 1291, 1292,
   1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308,
   1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324,
   1325, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340,
   1341, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353]

end RjIsa.Exec.Families.MemDs
