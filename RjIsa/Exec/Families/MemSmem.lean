-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Hand.Cdna4.Mem.Smem

/-!
# Memory family MEM_SMEM (plan §4 Phase 3 U-ADDR): SMEM: scalar memory loads, stores, atomics and cache controls

`table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`); `classes` lists exactly the
ids `table` covers, all assigned to MEM_SMEM in `inventory/isa/cdna4/families.json`
(`tools/inventory/families.py`). A memory form's body returns the request it hands to the memory
pipeline in `Result.mem` (`RjIsa.Mem.MemRequest`) and, at the callback boundary, no register
writes. `RjIsa.Exec.Table` joins the memory families after the ALU families and checks that the
lists are disjoint and match the tables. Bodies live in `RjIsa.Exec.Hand.Cdna4.Mem.*`, address
glue in `RjIsa.Glue.Mem*`; `docs/memory.md` is the template for adding a class.

The `vskip` flag is the encoding's `VSKIP_AFFECTED` (DS, MUBUF, MTBUF, FLAT; not SMEM); memory
classes are neither VALU nor SALU.

Every MEM_SMEM class has a form: the loads, stores and atomics (`RjIsa.Exec.Hand.Cdna4.Mem.Smem`).
-/

namespace RjIsa.Exec.Families.MemSmem

open RjIsa.Exec RjIsa.Exec.Hand.Cdna4.Mem

/-- The forms of this family. -/
def table : Nat → Option Cdna4.Form
  | 180 => some {
      name := "s_load_dword", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sLoadDword c (smemFields i) }
  | 181 => some {
      name := "s_load_dwordx2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sLoadDwordx2 c (smemFields i) }
  | 182 => some {
      name := "s_load_dwordx4", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sLoadDwordx4 c (smemFields i) }
  | 183 => some {
      name := "s_load_dwordx8", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sLoadDwordx8 c (smemFields i) }
  | 184 => some {
      name := "s_load_dwordx16", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sLoadDwordx16 c (smemFields i) }
  | 185 => some {
      name := "s_scratch_load_dword", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sScratchLoadDword c (smemFields i) }
  | 186 => some {
      name := "s_scratch_load_dwordx2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sScratchLoadDwordx2 c (smemFields i) }
  | 187 => some {
      name := "s_scratch_load_dwordx4", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sScratchLoadDwordx4 c (smemFields i) }
  | 188 => some {
      name := "s_buffer_load_dword", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferLoadDword c (smemFields i) }
  | 189 => some {
      name := "s_buffer_load_dwordx2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferLoadDwordx2 c (smemFields i) }
  | 190 => some {
      name := "s_buffer_load_dwordx4", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferLoadDwordx4 c (smemFields i) }
  | 191 => some {
      name := "s_buffer_load_dwordx8", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferLoadDwordx8 c (smemFields i) }
  | 192 => some {
      name := "s_buffer_load_dwordx16", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferLoadDwordx16 c (smemFields i) }
  | 193 => some {
      name := "s_store_dword", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sStoreDword c (smemFields i) }
  | 194 => some {
      name := "s_store_dwordx2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sStoreDwordx2 c (smemFields i) }
  | 195 => some {
      name := "s_store_dwordx4", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sStoreDwordx4 c (smemFields i) }
  | 196 => some {
      name := "s_scratch_store_dword", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sScratchStoreDword c (smemFields i) }
  | 197 => some {
      name := "s_scratch_store_dwordx2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sScratchStoreDwordx2 c (smemFields i) }
  | 198 => some {
      name := "s_scratch_store_dwordx4", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sScratchStoreDwordx4 c (smemFields i) }
  | 199 => some {
      name := "s_buffer_store_dword", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferStoreDword c (smemFields i) }
  | 200 => some {
      name := "s_buffer_store_dwordx2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferStoreDwordx2 c (smemFields i) }
  | 201 => some {
      name := "s_buffer_store_dwordx4", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferStoreDwordx4 c (smemFields i) }
  | 212 => some {
      name := "s_buffer_atomic_swap", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSwap c (smemFields i) }
  | 213 => some {
      name := "s_buffer_atomic_cmpswap", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicCmpswap c (smemFields i) }
  | 214 => some {
      name := "s_buffer_atomic_add", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicAdd c (smemFields i) }
  | 215 => some {
      name := "s_buffer_atomic_sub", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSub c (smemFields i) }
  | 216 => some {
      name := "s_buffer_atomic_smin", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSmin c (smemFields i) }
  | 217 => some {
      name := "s_buffer_atomic_umin", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicUmin c (smemFields i) }
  | 218 => some {
      name := "s_buffer_atomic_smax", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSmax c (smemFields i) }
  | 219 => some {
      name := "s_buffer_atomic_umax", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicUmax c (smemFields i) }
  | 220 => some {
      name := "s_buffer_atomic_and", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicAnd c (smemFields i) }
  | 221 => some {
      name := "s_buffer_atomic_or", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicOr c (smemFields i) }
  | 222 => some {
      name := "s_buffer_atomic_xor", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicXor c (smemFields i) }
  | 223 => some {
      name := "s_buffer_atomic_inc", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicInc c (smemFields i) }
  | 224 => some {
      name := "s_buffer_atomic_dec", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicDec c (smemFields i) }
  | 225 => some {
      name := "s_buffer_atomic_swap_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSwapX2 c (smemFields i) }
  | 226 => some {
      name := "s_buffer_atomic_cmpswap_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicCmpswapX2 c (smemFields i) }
  | 227 => some {
      name := "s_buffer_atomic_add_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicAddX2 c (smemFields i) }
  | 228 => some {
      name := "s_buffer_atomic_sub_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSubX2 c (smemFields i) }
  | 229 => some {
      name := "s_buffer_atomic_smin_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSminX2 c (smemFields i) }
  | 230 => some {
      name := "s_buffer_atomic_umin_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicUminX2 c (smemFields i) }
  | 231 => some {
      name := "s_buffer_atomic_smax_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicSmaxX2 c (smemFields i) }
  | 232 => some {
      name := "s_buffer_atomic_umax_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicUmaxX2 c (smemFields i) }
  | 233 => some {
      name := "s_buffer_atomic_and_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicAndX2 c (smemFields i) }
  | 234 => some {
      name := "s_buffer_atomic_or_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicOrX2 c (smemFields i) }
  | 235 => some {
      name := "s_buffer_atomic_xor_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicXorX2 c (smemFields i) }
  | 236 => some {
      name := "s_buffer_atomic_inc_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicIncX2 c (smemFields i) }
  | 237 => some {
      name := "s_buffer_atomic_dec_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sBufferAtomicDecX2 c (smemFields i) }
  | 238 => some {
      name := "s_atomic_swap", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSwap c (smemFields i) }
  | 239 => some {
      name := "s_atomic_cmpswap", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicCmpswap c (smemFields i) }
  | 240 => some {
      name := "s_atomic_add", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicAdd c (smemFields i) }
  | 241 => some {
      name := "s_atomic_sub", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSub c (smemFields i) }
  | 242 => some {
      name := "s_atomic_smin", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSmin c (smemFields i) }
  | 243 => some {
      name := "s_atomic_umin", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicUmin c (smemFields i) }
  | 244 => some {
      name := "s_atomic_smax", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSmax c (smemFields i) }
  | 245 => some {
      name := "s_atomic_umax", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicUmax c (smemFields i) }
  | 246 => some {
      name := "s_atomic_and", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicAnd c (smemFields i) }
  | 247 => some {
      name := "s_atomic_or", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicOr c (smemFields i) }
  | 248 => some {
      name := "s_atomic_xor", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicXor c (smemFields i) }
  | 249 => some {
      name := "s_atomic_inc", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicInc c (smemFields i) }
  | 250 => some {
      name := "s_atomic_dec", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicDec c (smemFields i) }
  | 251 => some {
      name := "s_atomic_swap_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSwapX2 c (smemFields i) }
  | 252 => some {
      name := "s_atomic_cmpswap_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicCmpswapX2 c (smemFields i) }
  | 253 => some {
      name := "s_atomic_add_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicAddX2 c (smemFields i) }
  | 254 => some {
      name := "s_atomic_sub_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSubX2 c (smemFields i) }
  | 255 => some {
      name := "s_atomic_smin_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSminX2 c (smemFields i) }
  | 256 => some {
      name := "s_atomic_umin_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicUminX2 c (smemFields i) }
  | 257 => some {
      name := "s_atomic_smax_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicSmaxX2 c (smemFields i) }
  | 258 => some {
      name := "s_atomic_umax_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicUmaxX2 c (smemFields i) }
  | 259 => some {
      name := "s_atomic_and_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicAndX2 c (smemFields i) }
  | 260 => some {
      name := "s_atomic_or_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicOrX2 c (smemFields i) }
  | 261 => some {
      name := "s_atomic_xor_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicXorX2 c (smemFields i) }
  | 262 => some {
      name := "s_atomic_inc_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicIncX2 c (smemFields i) }
  | 263 => some {
      name := "s_atomic_dec_x2", isValu := false, isSalu := false, vskip := false
      body := fun c i _ _ => sAtomicDecX2 c (smemFields i) }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat :=
  [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198,
   199, 200, 201, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227,
   228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246,
   247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263]

end RjIsa.Exec.Families.MemSmem
