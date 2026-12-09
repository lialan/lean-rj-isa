-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# DS bodies (cdna4)

Every body starts with the GDS guard: a form with `gds` set reports `UnimplementedInstruction`
and hands over no request. The others hand a local request (LGKMCNT) to the memory pipeline.

Shapes (all but `dsStore`, the pilot's, are `dsBody`: the GDS guard, the destination range
check, then a read program that builds the request):
* `dsStore n`: `n` dwords of `data0` (`write_b32`, `write_b96`, `write_b128`);
* `dsStoreBytes esz shift`: a byte or short of `data0` (`write_b8`, `write_b16`, the `d16_hi`
  forms);
* `dsDataReq ret esz op fp regs`: one element with a data payload, the atomics (with or without a
  returned value) and `write_b64`;
* `dsLoad esz n flags`: loads into `vdst` (sign extension, d16 halves, cdna4 LDS transposes);
* `dsWrite2`, `dsWrxchg2`, `dsRead2` (`esz scale`): the two-address forms;
* `dsAppendConsume op`, and the single-class bodies `dsWriteAddtidB32`, `dsReadAddtidB32`,
  `dsCondxchg32RtnB64`.

A body with a `vdst` operand runs under `emptyMaskIfOutOfRange` (the operand's width: `esz / 4`
for an atomic, two elements for the two-address forms). The data payloads are read through the
compute unit; a data register outside the wave's block reads 0, which holds for a single wave
(`RjIsa.Glue.MemDs`). Misaligned DS atomics are not refused: cdna4 runs them.
`ds_write_addtid_b32` is not registered yet (`RjIsa.Exec.Families.MemDs`).

| class | form | body |
|---|---|---|
| 1228 | `ds_add_u32` | `dsDataReq c false 4 .add dsFpNone (dsD0 i 1) i` |
| 1229 | `ds_sub_u32` | `dsDataReq c false 4 .sub dsFpNone (dsD0 i 1) i` |
| 1230 | `ds_rsub_u32` | `dsDataReq c false 4 .rsub dsFpNone (dsD0 i 1) i` |
| 1231 | `ds_inc_u32` | `dsDataReq c false 4 .inc dsFpNone (dsD0 i 1) i` |
| 1232 | `ds_dec_u32` | `dsDataReq c false 4 .dec dsFpNone (dsD0 i 1) i` |
| 1233 | `ds_min_i32` | `dsDataReq c false 4 .smin dsFpNone (dsD0 i 1) i` |
| 1234 | `ds_max_i32` | `dsDataReq c false 4 .smax dsFpNone (dsD0 i 1) i` |
| 1235 | `ds_min_u32` | `dsDataReq c false 4 .umin dsFpNone (dsD0 i 1) i` |
| 1236 | `ds_max_u32` | `dsDataReq c false 4 .umax dsFpNone (dsD0 i 1) i` |
| 1237 | `ds_and_b32` | `dsDataReq c false 4 .and dsFpNone (dsD0 i 1) i` |
| 1238 | `ds_or_b32` | `dsDataReq c false 4 .or dsFpNone (dsD0 i 1) i` |
| 1239 | `ds_xor_b32` | `dsDataReq c false 4 .xor dsFpNone (dsD0 i 1) i` |
| 1240 | `ds_mskor_b32` | `dsDataReq c false 4 .mskor dsFpNone (dsD0 i 1 ++ dsD1 i 1) i` |
| 1241 | `ds_write_b32` | `dsStore c 1 i` |
| 1242 | `ds_write2_b32` | `dsWrite2 c 4 4 i` |
| 1243 | `ds_write2st64_b32` | `dsWrite2 c 4 256 i` |
| 1244 | `ds_cmpst_b32` | `dsDataReq c false 4 .cmpswap dsFpNone (dsD1 i 1 ++ dsD0 i 1) i` |
| 1245 | `ds_cmpst_f32` | `dsDataReq c false 4 .fcmpswap dsFpCmpF32 (dsD1 i 1 ++ dsD0 i 1) i` |
| 1246 | `ds_min_f32` | `dsDataReq c false 4 .fmin dsFpMinMaxF32 (dsD0 i 1) i` |
| 1247 | `ds_max_f32` | `dsDataReq c false 4 .fmax dsFpMinMaxF32 (dsD0 i 1) i` |
| 1249 | `ds_add_f32` | `dsDataReq c false 4 .fadd dsFpAddF32 (dsD0 i 1) i` |
| 1250 | `ds_pk_add_f16` | `dsDataReq c false 4 .pkAddF16 dsFpPk (dsD0 i 1) i` |
| 1251 | `ds_pk_add_bf16` | `dsDataReq c false 4 .pkAddBf16 dsFpPk (dsD0 i 1) i` |
| 1252 | `ds_write_addtid_b32` | `dsWriteAddtidB32` |
| 1253 | `ds_write_b8` | `dsStoreBytes c 1 0 i` |
| 1254 | `ds_write_b16` | `dsStoreBytes c 2 0 i` |
| 1255 | `ds_add_rtn_u32` | `dsDataReq c true 4 .add dsFpNone (dsD0 i 1) i` |
| 1256 | `ds_sub_rtn_u32` | `dsDataReq c true 4 .sub dsFpNone (dsD0 i 1) i` |
| 1257 | `ds_rsub_rtn_u32` | `dsDataReq c true 4 .rsub dsFpNone (dsD0 i 1) i` |
| 1258 | `ds_inc_rtn_u32` | `dsDataReq c true 4 .inc dsFpNone (dsD0 i 1) i` |
| 1259 | `ds_dec_rtn_u32` | `dsDataReq c true 4 .dec dsFpNone (dsD0 i 1) i` |
| 1260 | `ds_min_rtn_i32` | `dsDataReq c true 4 .smin dsFpNone (dsD0 i 1) i` |
| 1261 | `ds_max_rtn_i32` | `dsDataReq c true 4 .smax dsFpNone (dsD0 i 1) i` |
| 1262 | `ds_min_rtn_u32` | `dsDataReq c true 4 .umin dsFpNone (dsD0 i 1) i` |
| 1263 | `ds_max_rtn_u32` | `dsDataReq c true 4 .umax dsFpNone (dsD0 i 1) i` |
| 1264 | `ds_and_rtn_b32` | `dsDataReq c true 4 .and dsFpNone (dsD0 i 1) i` |
| 1265 | `ds_or_rtn_b32` | `dsDataReq c true 4 .or dsFpNone (dsD0 i 1) i` |
| 1266 | `ds_xor_rtn_b32` | `dsDataReq c true 4 .xor dsFpNone (dsD0 i 1) i` |
| 1267 | `ds_mskor_rtn_b32` | `dsDataReq c true 4 .mskor dsFpNone (dsD0 i 1 ++ dsD1 i 1) i` |
| 1268 | `ds_wrxchg_rtn_b32` | `dsDataReq c true 4 .swap dsFpNone (dsD0 i 1) i` |
| 1269 | `ds_wrxchg2_rtn_b32` | `dsWrxchg2 c 4 4 i` |
| 1270 | `ds_wrxchg2st64_rtn_b32` | `dsWrxchg2 c 4 256 i` |
| 1271 | `ds_cmpst_rtn_b32` | `dsDataReq c true 4 .cmpswap dsFpNone (dsD1 i 1 ++ dsD0 i 1) i` |
| 1272 | `ds_cmpst_rtn_f32` | `dsDataReq c true 4 .fcmpswap dsFpCmpF32 (dsD1 i 1 ++ dsD0 i 1) i` |
| 1273 | `ds_min_rtn_f32` | `dsDataReq c true 4 .fmin dsFpMinMaxF32 (dsD0 i 1) i` |
| 1274 | `ds_max_rtn_f32` | `dsDataReq c true 4 .fmax dsFpMinMaxF32 (dsD0 i 1) i` |
| 1275 | `ds_wrap_rtn_b32` | `dsDataReq c true 4 .wrap dsFpNone (dsD0 i 1 ++ dsD1 i 1) i` |
| 1276 | `ds_add_rtn_f32` | `dsDataReq c true 4 .fadd dsFpAddF32 (dsD0 i 1) i` |
| 1277 | `ds_read_b32` | `dsLoad c 4 1 id i` |
| 1278 | `ds_read2_b32` | `dsRead2 c 4 4 i` |
| 1279 | `ds_read2st64_b32` | `dsRead2 c 4 256 i` |
| 1280 | `ds_read_i8` | `dsLoad c 1 1 (fun d => { d with signExtend := true }) i` |
| 1281 | `ds_read_u8` | `dsLoad c 1 1 id i` |
| 1282 | `ds_read_i16` | `dsLoad c 2 1 (fun d => { d with signExtend := true }) i` |
| 1283 | `ds_read_u16` | `dsLoad c 2 1 id i` |
| 1287 | `ds_add_u64` | `dsDataReq c false 8 .add dsFpNone (dsD0 i 2) i` |
| 1288 | `ds_sub_u64` | `dsDataReq c false 8 .sub dsFpNone (dsD0 i 2) i` |
| 1289 | `ds_rsub_u64` | `dsDataReq c false 8 .rsub dsFpNone (dsD0 i 2) i` |
| 1290 | `ds_inc_u64` | `dsDataReq c false 8 .inc dsFpNone (dsD0 i 2) i` |
| 1291 | `ds_dec_u64` | `dsDataReq c false 8 .dec dsFpNone (dsD0 i 2) i` |
| 1292 | `ds_min_i64` | `dsDataReq c false 8 .smin dsFpNone (dsD0 i 2) i` |
| 1293 | `ds_max_i64` | `dsDataReq c false 8 .smax dsFpNone (dsD0 i 2) i` |
| 1294 | `ds_min_u64` | `dsDataReq c false 8 .umin dsFpNone (dsD0 i 2) i` |
| 1295 | `ds_max_u64` | `dsDataReq c false 8 .umax dsFpNone (dsD0 i 2) i` |
| 1296 | `ds_and_b64` | `dsDataReq c false 8 .and dsFpNone (dsD0 i 2) i` |
| 1297 | `ds_or_b64` | `dsDataReq c false 8 .or dsFpNone (dsD0 i 2) i` |
| 1298 | `ds_xor_b64` | `dsDataReq c false 8 .xor dsFpNone (dsD0 i 2) i` |
| 1299 | `ds_mskor_b64` | `dsDataReq c false 8 .mskor dsFpNone (dsD0 i 2 ++ dsD1 i 2) i` |
| 1300 | `ds_write_b64` | `dsDataReq c false 8 .none dsFpNone (dsD0 i 2) i` |
| 1301 | `ds_write2_b64` | `dsWrite2 c 8 8 i` |
| 1302 | `ds_write2st64_b64` | `dsWrite2 c 8 512 i` |
| 1303 | `ds_cmpst_b64` | `dsDataReq c false 8 .cmpswap dsFpNone (dsD1 i 2 ++ dsD0 i 2) i` |
| 1304 | `ds_cmpst_f64` | `dsDataReq c false 8 .fcmpswap dsFpCmpF64 (dsD1 i 2 ++ dsD0 i 2) i` |
| 1305 | `ds_min_f64` | `dsDataReq c false 8 .fmin dsFpMinMaxF64 (dsD0 i 2) i` |
| 1306 | `ds_max_f64` | `dsDataReq c false 8 .fmax dsFpMinMaxF64 (dsD0 i 2) i` |
| 1307 | `ds_write_b8_d16_hi` | `dsStoreBytes c 1 2 i` |
| 1308 | `ds_write_b16_d16_hi` | `dsStoreBytes c 2 2 i` |
| 1309 | `ds_read_u8_d16` | `dsLoad c 1 1 (fun d => { d with d16Lo := true }) i` |
| 1310 | `ds_read_u8_d16_hi` | `dsLoad c 1 1 (fun d => { d with d16Hi := true }) i` |
| 1311 | `ds_read_i8_d16` | `dsLoad c 1 1 (fun d => { d with signExtend := true, d16Lo := true }) i` |
| 1312 | `ds_read_i8_d16_hi` | `dsLoad c 1 1 (fun d => { d with signExtend := true, d16Hi := true }) i` |
| 1313 | `ds_read_u16_d16` | `dsLoad c 2 1 (fun d => { d with d16Lo := true }) i` |
| 1314 | `ds_read_u16_d16_hi` | `dsLoad c 2 1 (fun d => { d with d16Hi := true }) i` |
| 1315 | `ds_add_f64` | `dsDataReq c false 8 .fadd dsFpAddF64 (dsD0 i 2) i` |
| 1316 | `ds_add_rtn_u64` | `dsDataReq c true 8 .add dsFpNone (dsD0 i 2) i` |
| 1317 | `ds_sub_rtn_u64` | `dsDataReq c true 8 .sub dsFpNone (dsD0 i 2) i` |
| 1318 | `ds_rsub_rtn_u64` | `dsDataReq c true 8 .rsub dsFpNone (dsD0 i 2) i` |
| 1319 | `ds_inc_rtn_u64` | `dsDataReq c true 8 .inc dsFpNone (dsD0 i 2) i` |
| 1320 | `ds_dec_rtn_u64` | `dsDataReq c true 8 .dec dsFpNone (dsD0 i 2) i` |
| 1321 | `ds_min_rtn_i64` | `dsDataReq c true 8 .smin dsFpNone (dsD0 i 2) i` |
| 1322 | `ds_max_rtn_i64` | `dsDataReq c true 8 .smax dsFpNone (dsD0 i 2) i` |
| 1323 | `ds_min_rtn_u64` | `dsDataReq c true 8 .umin dsFpNone (dsD0 i 2) i` |
| 1324 | `ds_max_rtn_u64` | `dsDataReq c true 8 .umax dsFpNone (dsD0 i 2) i` |
| 1325 | `ds_and_rtn_b64` | `dsDataReq c true 8 .and dsFpNone (dsD0 i 2) i` |
| 1326 | `ds_or_rtn_b64` | `dsDataReq c true 8 .or dsFpNone (dsD0 i 2) i` |
| 1327 | `ds_xor_rtn_b64` | `dsDataReq c true 8 .xor dsFpNone (dsD0 i 2) i` |
| 1328 | `ds_mskor_rtn_b64` | `dsDataReq c true 8 .mskor dsFpNone (dsD0 i 2 ++ dsD1 i 2) i` |
| 1329 | `ds_wrxchg_rtn_b64` | `dsDataReq c true 8 .swap dsFpNone (dsD0 i 2) i` |
| 1330 | `ds_wrxchg2_rtn_b64` | `dsWrxchg2 c 8 8 i` |
| 1331 | `ds_wrxchg2st64_rtn_b64` | `dsWrxchg2 c 8 512 i` |
| 1332 | `ds_cmpst_rtn_b64` | `dsDataReq c true 8 .cmpswap dsFpNone (dsD1 i 2 ++ dsD0 i 2) i` |
| 1333 | `ds_cmpst_rtn_f64` | `dsDataReq c true 8 .fcmpswap dsFpCmpF64 (dsD1 i 2 ++ dsD0 i 2) i` |
| 1334 | `ds_min_rtn_f64` | `dsDataReq c true 8 .fmin dsFpMinMaxF64 (dsD0 i 2) i` |
| 1335 | `ds_max_rtn_f64` | `dsDataReq c true 8 .fmax dsFpMinMaxF64 (dsD0 i 2) i` |
| 1336 | `ds_read_b64` | `dsLoad c 8 1 id i` |
| 1337 | `ds_read2_b64` | `dsRead2 c 8 8 i` |
| 1338 | `ds_read2st64_b64` | `dsRead2 c 8 512 i` |
| 1339 | `ds_add_rtn_f64` | `dsDataReq c true 8 .fadd dsFpAddF64 (dsD0 i 2) i` |
| 1340 | `ds_condxchg32_rtn_b64` | `dsCondxchg32RtnB64` |
| 1341 | `ds_read_addtid_b32` | `dsReadAddtidB32` |
| 1342 | `ds_pk_add_rtn_f16` | `dsDataReq c true 4 .pkAddF16 dsFpPk (dsD0 i 1) i` |
| 1343 | `ds_pk_add_rtn_bf16` | `dsDataReq c true 4 .pkAddBf16 dsFpPk (dsD0 i 1) i` |
| 1344 | `ds_consume` | `dsAppendConsume c .consume i` |
| 1345 | `ds_append` | `dsAppendConsume c .append i` |
| 1346 | `ds_write_b96` | `dsStore c 3 i` |
| 1347 | `ds_write_b128` | `dsStore c 4 i` |
| 1348 | `ds_read_b64_tr_b4` | `dsLoad c 4 2 (fun d => { d with transpose := 8 }) i` |
| 1349 | `ds_read_b96_tr_b6` | `dsLoad c 4 3 (fun d => { d with transpose := 9 }) i` |
| 1350 | `ds_read_b64_tr_b8` | `dsLoad c 4 2 (fun d => { d with transpose := 3 }) i` |
| 1351 | `ds_read_b64_tr_b16` | `dsLoad c 4 2 (fun d => { d with transpose := 5 }) i` |
| 1352 | `ds_read_b96` | `dsLoad c 4 3 id i` |
| 1353 | `ds_read_b128` | `dsLoad c 4 4 id i` |
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-! ## Shapes -/

/-- The data registers `data0 .. data0 + n - 1` (unified index, AccVGPRs with `acc`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:48 @ e74d2436 -/
def dsD0 (i : DsFields) (n : Nat) : List Nat := (List.range n).map (unifiedVgpr i.acc i.data0 + ·)

/-- The data registers `data1 .. data1 + n - 1`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:385 @ e74d2436 -/
def dsD1 (i : DsFields) (n : Nat) : List Nat := (List.range n).map (unifiedVgpr i.acc i.data1 + ·)

/-- The DS dword store body for `n` dwords of `data0`: a GDS form reports
`UnimplementedInstruction` and hands over nothing; otherwise a local request (4-byte elements,
LGKMCNT) with the addresses and the EXEC lanes' `data0` payload in `wf_size * n * 4` zero bytes,
always handed over. The payload is `dsPayloadP`: the wave's region when it owns it whole, else
the per-lane reads through the compute unit, which read 0 for a register outside the wave's
block (single-wave assumption, `RjIsa.Glue.MemDs`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:399-434 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3721-3803 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943 @ e74d2436 -/
def dsStore (c : WaveConfig) (n : Nat) (i : DsFields) : Body := do
  if i.gds != 0 then return { writes := [.error .unimplementedInstruction] }
  let d : VectorReq := { VectorReq.init .local with
    elemSize := 4, numElems := n, isLoad := false, waitCounterType := .lgkmcnt }
  let d ← liftRd (dsCalculateAddressesP c i d)
  let exec ← liftRd (execMaskP c)
  let bytes ← liftRd (dsPayloadP c (dsD0 i n) exec)
  pure (vectorResult .local { d with storeData := bytes })

/-- The DS body skeleton: a GDS form reports `UnimplementedInstruction` and hands over nothing;
otherwise the request that `req` reads is handed to the local pipeline, with the diagnostics of
the cdna4 address calculation (`dsTransposeUbP`; only the transpose loads have any). `dsts` are
the destination VGPR operands (unified index, registers): one outside the allocated bank runs the
body with EXEC 0 (`emptyMaskIfOutOfRange`); `[]` for the forms without `vdst`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:884-911 @ e74d2436 -/
def dsBody (c : WaveConfig) (dsts : List (Nat × Nat)) (i : DsFields) (req : Rd VectorReq) : Body :=
  emptyMaskIfOutOfRange c dsts do
    if i.gds != 0 then return { writes := [.error .unimplementedInstruction] }
    let d ← liftRd req
    let ub ← liftRd (dsTransposeUbP c d)
    pure { vectorResult .local d with events := ub }

/-- The sub-dword store body: `esz` bytes (1 or 2) of `data0` from byte `shift` (0, or 2 for
the `d16_hi` forms), one element, `wf_size * esz` payload bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:830-882 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2508-2562 @ e74d2436 -/
def dsStoreBytes (c : WaveConfig) (esz shift : Nat) (i : DsFields) : Body :=
  dsBody c [] i do
    let d ← dsCalculateAddressesP c i { VectorReq.init .local with
      elemSize := esz, numElems := 1, isLoad := false, waitCounterType := .lgkmcnt }
    let exec ← execMaskP c
    let bytes ← dsBytePayloadP c (unifiedVgpr i.acc i.data0) shift esz exec
    pure { d with storeData := bytes }

/-- The one-address body with a data payload: the atomics, with (`ret`) or without a returned
value, and `ds_write_b64`. One `esz`-byte element (4 or 8), atomic op `op`, the floating-point
fields `fp` of MODE, the payload of the registers `regs` (in payload order: `cmpst` puts `data1`
first, `mskor` and `wrap` put `data0` first). With `ret` the request returns into `vdst`
(`dst_reg_base`, `is_load`; the operand is `esz / 4` registers). Misaligned addresses are not
refused: cdna4 runs misaligned DS atomics.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:32-58 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:556-586 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:884-911 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2174-2211 @ e74d2436 -/
def dsDataReq (c : WaveConfig) (ret : Bool) (esz : Nat) (op : AtomicOp)
    (fp : BitVec 32 → VectorReq → VectorReq) (regs : List Nat) (i : DsFields) : Body :=
  dsBody c (if ret then [(unifiedVgpr i.acc i.vdst, esz / 4)] else []) i do
    let mode ← getCell .mode
    let d ← dsCalculateAddressesP c i (fp mode { VectorReq.init .local with
      dstRegBase := if ret then some (unifiedVgpr i.acc i.vdst) else none
      elemSize := esz, numElems := 1, isLoad := ret, atomicOp := op, waitCounterType := .lgkmcnt })
    let exec ← execMaskP c
    let bytes ← dsPayloadP c regs exec
    pure { d with storeData := bytes }

/-- The one-address load body: `n` elements of `esz` bytes into `vdst` (`flags`: sign extension,
d16 half, cdna4 LDS transpose; the operand is `max 1 (esz * n / 4)` registers).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1582-1597 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1690-1706 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3805-3821 @ e74d2436 -/
def dsLoad (c : WaveConfig) (esz n : Nat) (flags : VectorReq → VectorReq) (i : DsFields) : Body :=
  dsBody c [(unifiedVgpr i.acc i.vdst, max 1 (esz * n / 4))] i <|
    dsCalculateAddressesP c i (flags { VectorReq.init .local with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := esz, numElems := n,
      isLoad := true, waitCounterType := .lgkmcnt })

/-- The `write2` body: one `esz`-byte element at `offset0 * scale` from `data0` and, when the
offsets differ (`uses_data1`, `ds2_active`), one at `offset1 * scale` from `data1`
(`ds2_per_lane_addr`, `ds2_store_data`). The masks are EXEC; `wf_size` and the ids are not set.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:436-494 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2213-2287 @ e74d2436 -/
def dsWrite2 (c : WaveConfig) (esz scale : Nat) (i : DsFields) : Body :=
  dsBody c [] i do
    let second := dsUsesData1 i
    let inp ← ds2InputsP c i
    let bytes0 ← dsPayloadP c (dsD0 i (esz / 4)) inp.exec
    let bytes1 ← (if second then dsPayloadP c (dsD1 i (esz / 4)) inp.exec else pure #[])
    pure (ds2Addresses i scale second inp { VectorReq.init .local with
      elemSize := esz, numElems := 1, isLoad := false, waitCounterType := .lgkmcnt,
      ds2Active := second, storeData := bytes0, ds2StoreData := bytes1 })

/-- The `wrxchg2` body: a swap returning into `vdst` (first element) and `vdst + esz / 4`
(`ds2_dst_reg_base`), both addresses always (`ds2_active`), `wf_size` set, the second datum only
when the offsets differ. The `vdst` operand is two elements.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1293-1336 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3146-3195 @ e74d2436 -/
def dsWrxchg2 (c : WaveConfig) (esz scale : Nat) (i : DsFields) : Body :=
  let v := unifiedVgpr i.acc i.vdst
  dsBody c [(v, 2 * (esz / 4))] i do
    let second := dsUsesData1 i
    let inp ← ds2InputsP c i
    let bytes0 ← dsPayloadP c (dsD0 i (esz / 4)) inp.exec
    let bytes1 ← (if second then dsPayloadP c (dsD1 i (esz / 4)) inp.exec else pure #[])
    pure (ds2Addresses i scale true inp { VectorReq.init .local with
      dstRegBase := some v, elemSize := esz, numElems := 1, isLoad := true, atomicOp := .swap,
      waitCounterType := .lgkmcnt, wfSize := c.lanes, ds2Active := true,
      ds2DstRegBase := some (v + esz / 4), storeData := bytes0, ds2StoreData := bytes1 })

/-- The `read2` body: two `esz`-byte elements into `vdst` and `vdst + esz / 4`, both addresses
(`ds2_active`); `wf_size` and the ids are not set. The `vdst` operand is two elements.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1599-1642 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3412-3455 @ e74d2436 -/
def dsRead2 (c : WaveConfig) (esz scale : Nat) (i : DsFields) : Body :=
  let v := unifiedVgpr i.acc i.vdst
  dsBody c [(v, 2 * (esz / 4))] i do
    let inp ← ds2InputsP c i
    pure (ds2Addresses i scale true inp { VectorReq.init .local with
      dstRegBase := some v, elemSize := esz, numElems := 1, isLoad := true,
      waitCounterType := .lgkmcnt, ds2Active := true, ds2DstRegBase := some (v + esz / 4) })

/-- The `ds_append` / `ds_consume` body: one dword returned into `vdst`, the M0 address
(`dsAppendAddresses`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3663-3690 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3692-3719 @ e74d2436 -/
def dsAppendConsume (c : WaveConfig) (op : AtomicOp) (i : DsFields) : Body :=
  dsBody c [(unifiedVgpr i.acc i.vdst, 1)] i do
    let inp ← dsM0InputsP c
    let m0 ← getCell .m0
    pure (dsAppendAddresses i m0 inp { VectorReq.init .local with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := 4, numElems := 1, isLoad := true,
      atomicOp := op, waitCounterType := .lgkmcnt })

/-! ## Single-class bodies -/

/-- `DsWriteAddtidB32Ds::execute_impl`: one dword of `data0` per EXEC lane at the M0 window
(`dsAddtidAddresses`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:778-828 @ e74d2436 -/
def dsWriteAddtidB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsBody c [] i do
    let inp ← dsM0InputsP c
    let m0 ← getCell .m0
    let bytes ← dsPayloadP c (dsD0 i 1) inp.exec
    pure (dsAddtidAddresses i m0 inp { VectorReq.init .local with
      elemSize := 4, numElems := 1, isLoad := false, waitCounterType := .lgkmcnt,
      storeData := bytes })

/-- `DsReadAddtidB32Ds::execute_impl`: one dword per EXEC lane from the M0 window into `vdst`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3571-3601 @ e74d2436 -/
def dsReadAddtidB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsBody c [(unifiedVgpr i.acc i.vdst, 1)] i do
    let inp ← dsM0InputsP c
    let m0 ← getCell .m0
    pure (dsAddtidAddresses i m0 inp { VectorReq.init .local with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := 4, numElems := 1, isLoad := true,
      waitCounterType := .lgkmcnt })

/-- `DsCondxchg32RtnB64Ds::execute_impl`: a 64-bit `CONDXCHG32` returning into `vdst` (two
registers); after the address calculation every lane's address moves to an 8-byte slot
(`dsCondxchgAddresses`), the payload is `data0`, `data0 + 1`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3537-3569 @ e74d2436 -/
def dsCondxchg32RtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsBody c [(unifiedVgpr i.acc i.vdst, 2)] i do
    let d ← dsCalculateAddressesP c i { VectorReq.init .local with
      dstRegBase := some (unifiedVgpr i.acc i.vdst), elemSize := 8, numElems := 1, isLoad := true,
      atomicOp := .condxchg32, waitCounterType := .lgkmcnt }
    let base ← get64 .ldsBase
    let exec ← execMaskP c
    let bytes ← dsPayloadP c (dsD0 i 2) exec
    pure { dsCondxchgAddresses c.lanes (base.setWidth 32) d with storeData := bytes }

/-! ## Class bodies -/

/-- `DsWriteB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:399-434 @ e74d2436 -/
def dsWriteB32 (c : WaveConfig) (i : DsFields) : Body := dsStore c 1 i

/-- `DsAddU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:32-58 @ e74d2436 -/
def dsAddU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .add dsFpNone (dsD0 i 1) i

/-- `DsSubU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:60-86 @ e74d2436 -/
def dsSubU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .sub dsFpNone (dsD0 i 1) i

/-- `DsRsubU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:88-114 @ e74d2436 -/
def dsRsubU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .rsub dsFpNone (dsD0 i 1) i

/-- `DsIncU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:116-142 @ e74d2436 -/
def dsIncU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .inc dsFpNone (dsD0 i 1) i

/-- `DsDecU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:144-170 @ e74d2436 -/
def dsDecU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .dec dsFpNone (dsD0 i 1) i

/-- `DsMinI32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:172-198 @ e74d2436 -/
def dsMinI32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .smin dsFpNone (dsD0 i 1) i

/-- `DsMaxI32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:200-226 @ e74d2436 -/
def dsMaxI32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .smax dsFpNone (dsD0 i 1) i

/-- `DsMinU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:228-254 @ e74d2436 -/
def dsMinU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .umin dsFpNone (dsD0 i 1) i

/-- `DsMaxU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:256-282 @ e74d2436 -/
def dsMaxU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .umax dsFpNone (dsD0 i 1) i

/-- `DsAndB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:284-310 @ e74d2436 -/
def dsAndB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .and dsFpNone (dsD0 i 1) i

/-- `DsOrB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:312-338 @ e74d2436 -/
def dsOrB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .or dsFpNone (dsD0 i 1) i

/-- `DsXorB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:340-366 @ e74d2436 -/
def dsXorB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .xor dsFpNone (dsD0 i 1) i

/-- `DsMskorB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:368-397 @ e74d2436 -/
def dsMskorB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .mskor dsFpNone (dsD0 i 1 ++ dsD1 i 1) i

/-- `DsWrite2B32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:436-494 @ e74d2436 -/
def dsWrite2B32 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrite2 c 4 4 i

/-- `DsWrite2st64B32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:496-554 @ e74d2436 -/
def dsWrite2st64B32 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrite2 c 4 256 i

/-- `DsCmpstB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:556-586 @ e74d2436 -/
def dsCmpstB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .cmpswap dsFpNone (dsD1 i 1 ++ dsD0 i 1) i

/-- `DsCmpstF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:588-621 @ e74d2436 -/
def dsCmpstF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .fcmpswap dsFpCmpF32 (dsD1 i 1 ++ dsD0 i 1) i

/-- `DsMinF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:623-653 @ e74d2436 -/
def dsMinF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .fmin dsFpMinMaxF32 (dsD0 i 1) i

/-- `DsMaxF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:655-685 @ e74d2436 -/
def dsMaxF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .fmax dsFpMinMaxF32 (dsD0 i 1) i

/-- `DsAddF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:689-718 @ e74d2436 -/
def dsAddF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .fadd dsFpAddF32 (dsD0 i 1) i

/-- `DsPkAddF16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:720-747 @ e74d2436 -/
def dsPkAddF16 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .pkAddF16 dsFpPk (dsD0 i 1) i

/-- `DsPkAddBf16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:749-776 @ e74d2436 -/
def dsPkAddBf16 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 4 .pkAddBf16 dsFpPk (dsD0 i 1) i

/-- `DsWriteB8Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:830-855 @ e74d2436 -/
def dsWriteB8 (c : WaveConfig) (i : DsFields) : Body :=
  dsStoreBytes c 1 0 i

/-- `DsWriteB16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:857-882 @ e74d2436 -/
def dsWriteB16 (c : WaveConfig) (i : DsFields) : Body :=
  dsStoreBytes c 2 0 i

/-- `DsAddRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:884-911 @ e74d2436 -/
def dsAddRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .add dsFpNone (dsD0 i 1) i

/-- `DsSubRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:913-940 @ e74d2436 -/
def dsSubRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .sub dsFpNone (dsD0 i 1) i

/-- `DsRsubRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:942-969 @ e74d2436 -/
def dsRsubRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .rsub dsFpNone (dsD0 i 1) i

/-- `DsIncRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:971-998 @ e74d2436 -/
def dsIncRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .inc dsFpNone (dsD0 i 1) i

/-- `DsDecRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1000-1027 @ e74d2436 -/
def dsDecRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .dec dsFpNone (dsD0 i 1) i

/-- `DsMinRtnI32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1029-1056 @ e74d2436 -/
def dsMinRtnI32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .smin dsFpNone (dsD0 i 1) i

/-- `DsMaxRtnI32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1058-1085 @ e74d2436 -/
def dsMaxRtnI32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .smax dsFpNone (dsD0 i 1) i

/-- `DsMinRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1087-1114 @ e74d2436 -/
def dsMinRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .umin dsFpNone (dsD0 i 1) i

/-- `DsMaxRtnU32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1116-1143 @ e74d2436 -/
def dsMaxRtnU32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .umax dsFpNone (dsD0 i 1) i

/-- `DsAndRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1145-1172 @ e74d2436 -/
def dsAndRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .and dsFpNone (dsD0 i 1) i

/-- `DsOrRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1174-1201 @ e74d2436 -/
def dsOrRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .or dsFpNone (dsD0 i 1) i

/-- `DsXorRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1203-1230 @ e74d2436 -/
def dsXorRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .xor dsFpNone (dsD0 i 1) i

/-- `DsMskorRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1232-1262 @ e74d2436 -/
def dsMskorRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .mskor dsFpNone (dsD0 i 1 ++ dsD1 i 1) i

/-- `DsWrxchgRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1264-1291 @ e74d2436 -/
def dsWrxchgRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .swap dsFpNone (dsD0 i 1) i

/-- `DsWrxchg2RtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1293-1336 @ e74d2436 -/
def dsWrxchg2RtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrxchg2 c 4 4 i

/-- `DsWrxchg2st64RtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1338-1381 @ e74d2436 -/
def dsWrxchg2st64RtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrxchg2 c 4 256 i

/-- `DsCmpstRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1383-1414 @ e74d2436 -/
def dsCmpstRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .cmpswap dsFpNone (dsD1 i 1 ++ dsD0 i 1) i

/-- `DsCmpstRtnF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1416-1450 @ e74d2436 -/
def dsCmpstRtnF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .fcmpswap dsFpCmpF32 (dsD1 i 1 ++ dsD0 i 1) i

/-- `DsMinRtnF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1452-1483 @ e74d2436 -/
def dsMinRtnF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .fmin dsFpMinMaxF32 (dsD0 i 1) i

/-- `DsMaxRtnF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1485-1516 @ e74d2436 -/
def dsMaxRtnF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .fmax dsFpMinMaxF32 (dsD0 i 1) i

/-- `DsWrapRtnB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1518-1548 @ e74d2436 -/
def dsWrapRtnB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .wrap dsFpNone (dsD0 i 1 ++ dsD1 i 1) i

/-- `DsAddRtnF32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1550-1580 @ e74d2436 -/
def dsAddRtnF32 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .fadd dsFpAddF32 (dsD0 i 1) i

/-- `DsReadB32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1582-1597 @ e74d2436 -/
def dsReadB32 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 1 id i

/-- `DsRead2B32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1599-1642 @ e74d2436 -/
def dsRead2B32 (c : WaveConfig) (i : DsFields) : Body :=
  dsRead2 c 4 4 i

/-- `DsRead2st64B32Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1644-1688 @ e74d2436 -/
def dsRead2st64B32 (c : WaveConfig) (i : DsFields) : Body :=
  dsRead2 c 4 256 i

/-- `DsReadI8Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1690-1706 @ e74d2436 -/
def dsReadI8 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 1 1 (fun d => { d with signExtend := true }) i

/-- `DsReadU8Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1708-1723 @ e74d2436 -/
def dsReadU8 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 1 1 id i

/-- `DsReadI16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1725-1741 @ e74d2436 -/
def dsReadI16 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 2 1 (fun d => { d with signExtend := true }) i

/-- `DsReadU16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1743-1758 @ e74d2436 -/
def dsReadU16 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 2 1 id i

/-- `DsAddU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1779-1807 @ e74d2436 -/
def dsAddU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .add dsFpNone (dsD0 i 2) i

/-- `DsSubU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1809-1837 @ e74d2436 -/
def dsSubU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .sub dsFpNone (dsD0 i 2) i

/-- `DsRsubU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1839-1867 @ e74d2436 -/
def dsRsubU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .rsub dsFpNone (dsD0 i 2) i

/-- `DsIncU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1869-1897 @ e74d2436 -/
def dsIncU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .inc dsFpNone (dsD0 i 2) i

/-- `DsDecU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1899-1927 @ e74d2436 -/
def dsDecU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .dec dsFpNone (dsD0 i 2) i

/-- `DsMinI64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1929-1957 @ e74d2436 -/
def dsMinI64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .smin dsFpNone (dsD0 i 2) i

/-- `DsMaxI64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1959-1987 @ e74d2436 -/
def dsMaxI64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .smax dsFpNone (dsD0 i 2) i

/-- `DsMinU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:1989-2017 @ e74d2436 -/
def dsMinU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .umin dsFpNone (dsD0 i 2) i

/-- `DsMaxU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2019-2047 @ e74d2436 -/
def dsMaxU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .umax dsFpNone (dsD0 i 2) i

/-- `DsAndB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2049-2077 @ e74d2436 -/
def dsAndB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .and dsFpNone (dsD0 i 2) i

/-- `DsOrB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2079-2107 @ e74d2436 -/
def dsOrB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .or dsFpNone (dsD0 i 2) i

/-- `DsXorB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2109-2137 @ e74d2436 -/
def dsXorB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .xor dsFpNone (dsD0 i 2) i

/-- `DsMskorB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2139-2172 @ e74d2436 -/
def dsMskorB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .mskor dsFpNone (dsD0 i 2 ++ dsD1 i 2) i

/-- `DsWriteB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2174-2211 @ e74d2436 -/
def dsWriteB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .none dsFpNone (dsD0 i 2) i

/-- `DsWrite2B64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2213-2287 @ e74d2436 -/
def dsWrite2B64 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrite2 c 8 8 i

/-- `DsWrite2st64B64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2289-2363 @ e74d2436 -/
def dsWrite2st64B64 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrite2 c 8 512 i

/-- `DsCmpstB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2365-2399 @ e74d2436 -/
def dsCmpstB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .cmpswap dsFpNone (dsD1 i 2 ++ dsD0 i 2) i

/-- `DsCmpstF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2401-2438 @ e74d2436 -/
def dsCmpstF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .fcmpswap dsFpCmpF64 (dsD1 i 2 ++ dsD0 i 2) i

/-- `DsMinF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2440-2472 @ e74d2436 -/
def dsMinF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .fmin dsFpMinMaxF64 (dsD0 i 2) i

/-- `DsMaxF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2474-2506 @ e74d2436 -/
def dsMaxF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .fmax dsFpMinMaxF64 (dsD0 i 2) i

/-- `DsWriteB8D16HiDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2508-2534 @ e74d2436 -/
def dsWriteB8D16Hi (c : WaveConfig) (i : DsFields) : Body :=
  dsStoreBytes c 1 2 i

/-- `DsWriteB16D16HiDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2536-2562 @ e74d2436 -/
def dsWriteB16D16Hi (c : WaveConfig) (i : DsFields) : Body :=
  dsStoreBytes c 2 2 i

/-- `DsReadU8D16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2564-2580 @ e74d2436 -/
def dsReadU8D16 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 1 1 (fun d => { d with d16Lo := true }) i

/-- `DsReadU8D16HiDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2582-2598 @ e74d2436 -/
def dsReadU8D16Hi (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 1 1 (fun d => { d with d16Hi := true }) i

/-- `DsReadI8D16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2600-2617 @ e74d2436 -/
def dsReadI8D16 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 1 1 (fun d => { d with signExtend := true, d16Lo := true }) i

/-- `DsReadI8D16HiDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2619-2636 @ e74d2436 -/
def dsReadI8D16Hi (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 1 1 (fun d => { d with signExtend := true, d16Hi := true }) i

/-- `DsReadU16D16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2638-2654 @ e74d2436 -/
def dsReadU16D16 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 2 1 (fun d => { d with d16Lo := true }) i

/-- `DsReadU16D16HiDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2656-2672 @ e74d2436 -/
def dsReadU16D16Hi (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 2 1 (fun d => { d with d16Hi := true }) i

/-- `DsAddF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2674-2705 @ e74d2436 -/
def dsAddF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c false 8 .fadd dsFpAddF64 (dsD0 i 2) i

/-- `DsAddRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2707-2736 @ e74d2436 -/
def dsAddRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .add dsFpNone (dsD0 i 2) i

/-- `DsSubRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2738-2767 @ e74d2436 -/
def dsSubRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .sub dsFpNone (dsD0 i 2) i

/-- `DsRsubRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2769-2798 @ e74d2436 -/
def dsRsubRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .rsub dsFpNone (dsD0 i 2) i

/-- `DsIncRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2800-2829 @ e74d2436 -/
def dsIncRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .inc dsFpNone (dsD0 i 2) i

/-- `DsDecRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2831-2860 @ e74d2436 -/
def dsDecRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .dec dsFpNone (dsD0 i 2) i

/-- `DsMinRtnI64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2862-2891 @ e74d2436 -/
def dsMinRtnI64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .smin dsFpNone (dsD0 i 2) i

/-- `DsMaxRtnI64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2893-2922 @ e74d2436 -/
def dsMaxRtnI64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .smax dsFpNone (dsD0 i 2) i

/-- `DsMinRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2924-2953 @ e74d2436 -/
def dsMinRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .umin dsFpNone (dsD0 i 2) i

/-- `DsMaxRtnU64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2955-2984 @ e74d2436 -/
def dsMaxRtnU64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .umax dsFpNone (dsD0 i 2) i

/-- `DsAndRtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:2986-3015 @ e74d2436 -/
def dsAndRtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .and dsFpNone (dsD0 i 2) i

/-- `DsOrRtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3017-3046 @ e74d2436 -/
def dsOrRtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .or dsFpNone (dsD0 i 2) i

/-- `DsXorRtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3048-3077 @ e74d2436 -/
def dsXorRtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .xor dsFpNone (dsD0 i 2) i

/-- `DsMskorRtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3079-3113 @ e74d2436 -/
def dsMskorRtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .mskor dsFpNone (dsD0 i 2 ++ dsD1 i 2) i

/-- `DsWrxchgRtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3115-3144 @ e74d2436 -/
def dsWrxchgRtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .swap dsFpNone (dsD0 i 2) i

/-- `DsWrxchg2RtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3146-3195 @ e74d2436 -/
def dsWrxchg2RtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrxchg2 c 8 8 i

/-- `DsWrxchg2st64RtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3197-3246 @ e74d2436 -/
def dsWrxchg2st64RtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsWrxchg2 c 8 512 i

/-- `DsCmpstRtnB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3248-3283 @ e74d2436 -/
def dsCmpstRtnB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .cmpswap dsFpNone (dsD1 i 2 ++ dsD0 i 2) i

/-- `DsCmpstRtnF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3285-3323 @ e74d2436 -/
def dsCmpstRtnF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .fcmpswap dsFpCmpF64 (dsD1 i 2 ++ dsD0 i 2) i

/-- `DsMinRtnF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3325-3358 @ e74d2436 -/
def dsMinRtnF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .fmin dsFpMinMaxF64 (dsD0 i 2) i

/-- `DsMaxRtnF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3360-3393 @ e74d2436 -/
def dsMaxRtnF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .fmax dsFpMinMaxF64 (dsD0 i 2) i

/-- `DsReadB64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3395-3410 @ e74d2436 -/
def dsReadB64 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 8 1 id i

/-- `DsRead2B64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3412-3455 @ e74d2436 -/
def dsRead2B64 (c : WaveConfig) (i : DsFields) : Body :=
  dsRead2 c 8 8 i

/-- `DsRead2st64B64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3457-3501 @ e74d2436 -/
def dsRead2st64B64 (c : WaveConfig) (i : DsFields) : Body :=
  dsRead2 c 8 512 i

/-- `DsAddRtnF64Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3503-3535 @ e74d2436 -/
def dsAddRtnF64 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 8 .fadd dsFpAddF64 (dsD0 i 2) i

/-- `DsPkAddRtnF16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3603-3631 @ e74d2436 -/
def dsPkAddRtnF16 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .pkAddF16 dsFpPk (dsD0 i 1) i

/-- `DsPkAddRtnBf16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3633-3661 @ e74d2436 -/
def dsPkAddRtnBf16 (c : WaveConfig) (i : DsFields) : Body :=
  dsDataReq c true 4 .pkAddBf16 dsFpPk (dsD0 i 1) i

/-- `DsConsumeDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3663-3690 @ e74d2436 -/
def dsConsume (c : WaveConfig) (i : DsFields) : Body :=
  dsAppendConsume c .consume i

/-- `DsAppendDs::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3692-3719 @ e74d2436 -/
def dsAppend (c : WaveConfig) (i : DsFields) : Body :=
  dsAppendConsume c .append i

/-- `DsWriteB96Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3721-3760 @ e74d2436 -/
def dsWriteB96 (c : WaveConfig) (i : DsFields) : Body :=
  dsStore c 3 i

/-- `DsWriteB128Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3762-3803 @ e74d2436 -/
def dsWriteB128 (c : WaveConfig) (i : DsFields) : Body :=
  dsStore c 4 i

/-- `DsReadB64TrB4Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3805-3821 @ e74d2436 -/
def dsReadB64TrB4 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 2 (fun d => { d with transpose := 8 }) i

/-- `DsReadB96TrB6Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3823-3839 @ e74d2436 -/
def dsReadB96TrB6 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 3 (fun d => { d with transpose := 9 }) i

/-- `DsReadB64TrB8Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3841-3857 @ e74d2436 -/
def dsReadB64TrB8 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 2 (fun d => { d with transpose := 3 }) i

/-- `DsReadB64TrB16Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3859-3875 @ e74d2436 -/
def dsReadB64TrB16 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 2 (fun d => { d with transpose := 5 }) i

/-- `DsReadB96Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3877-3892 @ e74d2436 -/
def dsReadB96 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 3 id i

/-- `DsReadB128Ds::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds_exec.cpp:3894-3909 @ e74d2436 -/
def dsReadB128 (c : WaveConfig) (i : DsFields) : Body :=
  dsLoad c 4 4 id i

end RjIsa.Exec.Hand.Cdna4.Mem
