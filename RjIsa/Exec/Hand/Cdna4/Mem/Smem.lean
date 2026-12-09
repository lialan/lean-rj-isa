-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Mem.Common

/-!
# SMEM bodies (cdna4)

Every SMEM memory class body is one of three shapes (`smem_exec.cpp`); the class bodies below
pass the dword count, and for atomics the operation and the data width:

* `smemLoad n` (`s_load_*`, `s_scratch_load_*`, `s_buffer_load_*`);
* `smemStore n` (`s_store_*`, `s_scratch_store_*`, `s_buffer_store_*`);
* `smemAtomic op n w` (`s_atomic_*`, `s_buffer_atomic_*`; `w = 2 n` for CMPSWAP).

The opcode selects the addressing inside `smemCalculateAddressP`: `s_scratch_*` scale the register
offset by 64, and `s_buffer_*` go through `scalarBufferAddressP` (record bound, dword mask). A
request carries the negative-offset diagnostic of its address (`smemNegativeOffsetUbP`; only a
non-buffer address, which always resolves when its reads do, can report it).

| class | form | body |
|---|---|---|
| 180 | `s_load_dword` | `sLoadDword` |
| 181 | `s_load_dwordx2` | `sLoadDwordx2` |
| 182 | `s_load_dwordx4` | `sLoadDwordx4` |
| 183 | `s_load_dwordx8` | `sLoadDwordx8` |
| 184 | `s_load_dwordx16` | `sLoadDwordx16` |
| 185 | `s_scratch_load_dword` | `sScratchLoadDword` |
| 186 | `s_scratch_load_dwordx2` | `sScratchLoadDwordx2` |
| 187 | `s_scratch_load_dwordx4` | `sScratchLoadDwordx4` |
| 188 | `s_buffer_load_dword` | `sBufferLoadDword` |
| 189 | `s_buffer_load_dwordx2` | `sBufferLoadDwordx2` |
| 190 | `s_buffer_load_dwordx4` | `sBufferLoadDwordx4` |
| 191 | `s_buffer_load_dwordx8` | `sBufferLoadDwordx8` |
| 192 | `s_buffer_load_dwordx16` | `sBufferLoadDwordx16` |
| 193 | `s_store_dword` | `sStoreDword` |
| 194 | `s_store_dwordx2` | `sStoreDwordx2` |
| 195 | `s_store_dwordx4` | `sStoreDwordx4` |
| 196 | `s_scratch_store_dword` | `sScratchStoreDword` |
| 197 | `s_scratch_store_dwordx2` | `sScratchStoreDwordx2` |
| 198 | `s_scratch_store_dwordx4` | `sScratchStoreDwordx4` |
| 199 | `s_buffer_store_dword` | `sBufferStoreDword` |
| 200 | `s_buffer_store_dwordx2` | `sBufferStoreDwordx2` |
| 201 | `s_buffer_store_dwordx4` | `sBufferStoreDwordx4` |
| 212 | `s_buffer_atomic_swap` | `sBufferAtomicSwap` |
| 213 | `s_buffer_atomic_cmpswap` | `sBufferAtomicCmpswap` |
| 214 | `s_buffer_atomic_add` | `sBufferAtomicAdd` |
| 215 | `s_buffer_atomic_sub` | `sBufferAtomicSub` |
| 216 | `s_buffer_atomic_smin` | `sBufferAtomicSmin` |
| 217 | `s_buffer_atomic_umin` | `sBufferAtomicUmin` |
| 218 | `s_buffer_atomic_smax` | `sBufferAtomicSmax` |
| 219 | `s_buffer_atomic_umax` | `sBufferAtomicUmax` |
| 220 | `s_buffer_atomic_and` | `sBufferAtomicAnd` |
| 221 | `s_buffer_atomic_or` | `sBufferAtomicOr` |
| 222 | `s_buffer_atomic_xor` | `sBufferAtomicXor` |
| 223 | `s_buffer_atomic_inc` | `sBufferAtomicInc` |
| 224 | `s_buffer_atomic_dec` | `sBufferAtomicDec` |
| 225 | `s_buffer_atomic_swap_x2` | `sBufferAtomicSwapX2` |
| 226 | `s_buffer_atomic_cmpswap_x2` | `sBufferAtomicCmpswapX2` |
| 227 | `s_buffer_atomic_add_x2` | `sBufferAtomicAddX2` |
| 228 | `s_buffer_atomic_sub_x2` | `sBufferAtomicSubX2` |
| 229 | `s_buffer_atomic_smin_x2` | `sBufferAtomicSminX2` |
| 230 | `s_buffer_atomic_umin_x2` | `sBufferAtomicUminX2` |
| 231 | `s_buffer_atomic_smax_x2` | `sBufferAtomicSmaxX2` |
| 232 | `s_buffer_atomic_umax_x2` | `sBufferAtomicUmaxX2` |
| 233 | `s_buffer_atomic_and_x2` | `sBufferAtomicAndX2` |
| 234 | `s_buffer_atomic_or_x2` | `sBufferAtomicOrX2` |
| 235 | `s_buffer_atomic_xor_x2` | `sBufferAtomicXorX2` |
| 236 | `s_buffer_atomic_inc_x2` | `sBufferAtomicIncX2` |
| 237 | `s_buffer_atomic_dec_x2` | `sBufferAtomicDecX2` |
| 238 | `s_atomic_swap` | `sAtomicSwap` |
| 239 | `s_atomic_cmpswap` | `sAtomicCmpswap` |
| 240 | `s_atomic_add` | `sAtomicAdd` |
| 241 | `s_atomic_sub` | `sAtomicSub` |
| 242 | `s_atomic_smin` | `sAtomicSmin` |
| 243 | `s_atomic_umin` | `sAtomicUmin` |
| 244 | `s_atomic_smax` | `sAtomicSmax` |
| 245 | `s_atomic_umax` | `sAtomicUmax` |
| 246 | `s_atomic_and` | `sAtomicAnd` |
| 247 | `s_atomic_or` | `sAtomicOr` |
| 248 | `s_atomic_xor` | `sAtomicXor` |
| 249 | `s_atomic_inc` | `sAtomicInc` |
| 250 | `s_atomic_dec` | `sAtomicDec` |
| 251 | `s_atomic_swap_x2` | `sAtomicSwapX2` |
| 252 | `s_atomic_cmpswap_x2` | `sAtomicCmpswapX2` |
| 253 | `s_atomic_add_x2` | `sAtomicAddX2` |
| 254 | `s_atomic_sub_x2` | `sAtomicSubX2` |
| 255 | `s_atomic_smin_x2` | `sAtomicSminX2` |
| 256 | `s_atomic_umin_x2` | `sAtomicUminX2` |
| 257 | `s_atomic_smax_x2` | `sAtomicSmaxX2` |
| 258 | `s_atomic_umax_x2` | `sAtomicUmaxX2` |
| 259 | `s_atomic_and_x2` | `sAtomicAndX2` |
| 260 | `s_atomic_or_x2` | `sAtomicOrX2` |
| 261 | `s_atomic_xor_x2` | `sAtomicXorX2` |
| 262 | `s_atomic_inc_x2` | `sAtomicIncX2` |
| 263 | `s_atomic_dec_x2` | `sAtomicDecX2` |
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-- The SMEM load body: resolve the `n`-dword destination range (none: no request), fill the
request (`n` dwords of 4 bytes, no sign extension, LGKMCNT, the GFX9 `glc` Mtype), compute the
address (none: no request), hand the request over.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:30-49 @ e74d2436 -/
def smemLoad (c : WaveConfig) (n : Nat) (i : SmemFields) : Body := do
  match ← liftRd (resolveScalarDestinationRangeP c i.sdata n) with
  | none => done []
  | some dst =>
    let d : ScalarReq := {
      dstRegister := dst, numDwords := n, elemSize := 4, signExtend := false, isLoad := true,
      waitCounterType := .lgkmcnt, mtype := mtypeFromFlagsGfx9 (i.glc != 0) }
    let (a?, d) ← liftRd (smemCalculateAddressP c i d)
    let ub ← liftRd (smemNegativeOffsetUbP c i)
    match a? with
    | none => done []
    | some a => pure { writes := [], mem := some (.scalar { d with addr := a }), events := ub }

/-- The SMEM store body: `n` dwords, LGKMCNT, the GFX9 `glc` Mtype; the `n`-dword SDATA range
(`resolve_scalar_register_range`; none: no request) supplies the store data; then the address
(none: no request) and the request. `dst_register` and `elem_size` keep their initializers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:303-323 @ e74d2436 -/
def smemStore (c : WaveConfig) (n : Nat) (i : SmemFields) : Body := do
  match ← liftRd (resolveScalarRegisterRangeP c i.sdata n) with
  | none => done []
  | some src =>
    let data ← liftRd (scalarStoreDataP c src n)
    let d : ScalarReq := {
      numDwords := n, isLoad := false, waitCounterType := .lgkmcnt,
      mtype := mtypeFromFlagsGfx9 (i.glc != 0), storeData := data }
    let (a?, d) ← liftRd (smemCalculateAddressP c i d)
    let ub ← liftRd (smemNegativeOffsetUbP c i)
    match a? with
    | none => done []
    | some a => pure { writes := [], mem := some (.scalar { d with addr := a }), events := ub }

/-- The SMEM atomic body: the `w`-dword SDATA range (`resolve_scalar_register_range`; none: no
request) supplies the data (CMPSWAP: `w = 2 n`, the source then the compare value) and, through
`scalar_write_range`, the destination: its first `n` dwords (CMPSWAP sets the width to `n`; for
the other operations the range is `n` dwords already). One element of `4 n` bytes, the operation,
returning when GLC, Mtype UC, LGKMCNT; then the address (none: no request; a buffer atomic gets
the all-or-nothing dword mask) and the request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:543-587 @ e74d2436 -/
def smemAtomic (c : WaveConfig) (op : AtomicOp) (n w : Nat) (i : SmemFields) : Body := do
  match ← liftRd (resolveScalarRegisterRangeP c i.sdata w) with
  | none => done []
  | some src =>
    let dst ← liftRd (scalarWriteRangeP src)
    let data ← liftRd (scalarStoreDataP c src w)
    let d : ScalarReq := {
      dstRegister := { dst with width := n }, numDwords := n, elemSize := 4 * n, atomicOp := op,
      isLoad := i.glc != 0, mtype := .uc, storeData := data, waitCounterType := .lgkmcnt }
    let (a?, d) ← liftRd (smemCalculateAddressP c i d)
    let ub ← liftRd (smemNegativeOffsetUbP c i)
    match a? with
    | none => done []
    | some a => pure { writes := [], mem := some (.scalar { d with addr := a }), events := ub }

/-- `SLoadDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:30-49 @ e74d2436 -/
def sLoadDword (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 1 i

/-- `SLoadDwordx2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:51-70 @ e74d2436 -/
def sLoadDwordx2 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 2 i

/-- `SLoadDwordx4Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:72-91 @ e74d2436 -/
def sLoadDwordx4 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 4 i

/-- `SLoadDwordx8Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:93-112 @ e74d2436 -/
def sLoadDwordx8 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 8 i

/-- `SLoadDwordx16Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:114-133 @ e74d2436 -/
def sLoadDwordx16 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 16 i

/-- `SScratchLoadDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:135-154 @ e74d2436 -/
def sScratchLoadDword (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 1 i

/-- `SScratchLoadDwordx2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:156-175 @ e74d2436 -/
def sScratchLoadDwordx2 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 2 i

/-- `SScratchLoadDwordx4Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:177-196 @ e74d2436 -/
def sScratchLoadDwordx4 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 4 i

/-- `SBufferLoadDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:198-217 @ e74d2436 -/
def sBufferLoadDword (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 1 i

/-- `SBufferLoadDwordx2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:219-238 @ e74d2436 -/
def sBufferLoadDwordx2 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 2 i

/-- `SBufferLoadDwordx4Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:240-259 @ e74d2436 -/
def sBufferLoadDwordx4 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 4 i

/-- `SBufferLoadDwordx8Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:261-280 @ e74d2436 -/
def sBufferLoadDwordx8 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 8 i

/-- `SBufferLoadDwordx16Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:282-301 @ e74d2436 -/
def sBufferLoadDwordx16 (c : WaveConfig) (i : SmemFields) : Body := smemLoad c 16 i

/-- `SStoreDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:303-323 @ e74d2436 -/
def sStoreDword (c : WaveConfig) (i : SmemFields) : Body := smemStore c 1 i

/-- `SStoreDwordx2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:325-345 @ e74d2436 -/
def sStoreDwordx2 (c : WaveConfig) (i : SmemFields) : Body := smemStore c 2 i

/-- `SStoreDwordx4Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:347-367 @ e74d2436 -/
def sStoreDwordx4 (c : WaveConfig) (i : SmemFields) : Body := smemStore c 4 i

/-- `SScratchStoreDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:369-389 @ e74d2436 -/
def sScratchStoreDword (c : WaveConfig) (i : SmemFields) : Body := smemStore c 1 i

/-- `SScratchStoreDwordx2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:391-411 @ e74d2436 -/
def sScratchStoreDwordx2 (c : WaveConfig) (i : SmemFields) : Body := smemStore c 2 i

/-- `SScratchStoreDwordx4Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:413-433 @ e74d2436 -/
def sScratchStoreDwordx4 (c : WaveConfig) (i : SmemFields) : Body := smemStore c 4 i

/-- `SBufferStoreDwordSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:435-455 @ e74d2436 -/
def sBufferStoreDword (c : WaveConfig) (i : SmemFields) : Body := smemStore c 1 i

/-- `SBufferStoreDwordx2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:457-477 @ e74d2436 -/
def sBufferStoreDwordx2 (c : WaveConfig) (i : SmemFields) : Body := smemStore c 2 i

/-- `SBufferStoreDwordx4Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:479-499 @ e74d2436 -/
def sBufferStoreDwordx4 (c : WaveConfig) (i : SmemFields) : Body := smemStore c 4 i

/-- `SBufferAtomicSwapSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:543-563 @ e74d2436 -/
def sBufferAtomicSwap (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .swap 1 1 i

/-- `SBufferAtomicCmpswapSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:565-587 @ e74d2436 -/
def sBufferAtomicCmpswap (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .cmpswap 1 2 i

/-- `SBufferAtomicAddSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:589-609 @ e74d2436 -/
def sBufferAtomicAdd (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .add 1 1 i

/-- `SBufferAtomicSubSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:611-631 @ e74d2436 -/
def sBufferAtomicSub (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .sub 1 1 i

/-- `SBufferAtomicSminSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:633-653 @ e74d2436 -/
def sBufferAtomicSmin (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smin 1 1 i

/-- `SBufferAtomicUminSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:655-675 @ e74d2436 -/
def sBufferAtomicUmin (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umin 1 1 i

/-- `SBufferAtomicSmaxSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:677-697 @ e74d2436 -/
def sBufferAtomicSmax (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smax 1 1 i

/-- `SBufferAtomicUmaxSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:699-719 @ e74d2436 -/
def sBufferAtomicUmax (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umax 1 1 i

/-- `SBufferAtomicAndSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:721-741 @ e74d2436 -/
def sBufferAtomicAnd (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .and 1 1 i

/-- `SBufferAtomicOrSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:743-763 @ e74d2436 -/
def sBufferAtomicOr (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .or 1 1 i

/-- `SBufferAtomicXorSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:765-785 @ e74d2436 -/
def sBufferAtomicXor (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .xor 1 1 i

/-- `SBufferAtomicIncSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:787-807 @ e74d2436 -/
def sBufferAtomicInc (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .inc 1 1 i

/-- `SBufferAtomicDecSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:809-829 @ e74d2436 -/
def sBufferAtomicDec (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .dec 1 1 i

/-- `SBufferAtomicSwapX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:831-852 @ e74d2436 -/
def sBufferAtomicSwapX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .swap 2 2 i

/-- `SBufferAtomicCmpswapX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:854-878 @ e74d2436 -/
def sBufferAtomicCmpswapX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .cmpswap 2 4 i

/-- `SBufferAtomicAddX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:880-901 @ e74d2436 -/
def sBufferAtomicAddX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .add 2 2 i

/-- `SBufferAtomicSubX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:903-924 @ e74d2436 -/
def sBufferAtomicSubX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .sub 2 2 i

/-- `SBufferAtomicSminX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:926-947 @ e74d2436 -/
def sBufferAtomicSminX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smin 2 2 i

/-- `SBufferAtomicUminX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:949-970 @ e74d2436 -/
def sBufferAtomicUminX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umin 2 2 i

/-- `SBufferAtomicSmaxX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:972-993 @ e74d2436 -/
def sBufferAtomicSmaxX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smax 2 2 i

/-- `SBufferAtomicUmaxX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:995-1016 @ e74d2436 -/
def sBufferAtomicUmaxX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umax 2 2 i

/-- `SBufferAtomicAndX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1018-1039 @ e74d2436 -/
def sBufferAtomicAndX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .and 2 2 i

/-- `SBufferAtomicOrX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1041-1062 @ e74d2436 -/
def sBufferAtomicOrX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .or 2 2 i

/-- `SBufferAtomicXorX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1064-1085 @ e74d2436 -/
def sBufferAtomicXorX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .xor 2 2 i

/-- `SBufferAtomicIncX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1087-1108 @ e74d2436 -/
def sBufferAtomicIncX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .inc 2 2 i

/-- `SBufferAtomicDecX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1110-1131 @ e74d2436 -/
def sBufferAtomicDecX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .dec 2 2 i

/-- `SAtomicSwapSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1133-1153 @ e74d2436 -/
def sAtomicSwap (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .swap 1 1 i

/-- `SAtomicCmpswapSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1155-1177 @ e74d2436 -/
def sAtomicCmpswap (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .cmpswap 1 2 i

/-- `SAtomicAddSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1179-1199 @ e74d2436 -/
def sAtomicAdd (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .add 1 1 i

/-- `SAtomicSubSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1201-1221 @ e74d2436 -/
def sAtomicSub (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .sub 1 1 i

/-- `SAtomicSminSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1223-1243 @ e74d2436 -/
def sAtomicSmin (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smin 1 1 i

/-- `SAtomicUminSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1245-1265 @ e74d2436 -/
def sAtomicUmin (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umin 1 1 i

/-- `SAtomicSmaxSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1267-1287 @ e74d2436 -/
def sAtomicSmax (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smax 1 1 i

/-- `SAtomicUmaxSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1289-1309 @ e74d2436 -/
def sAtomicUmax (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umax 1 1 i

/-- `SAtomicAndSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1311-1331 @ e74d2436 -/
def sAtomicAnd (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .and 1 1 i

/-- `SAtomicOrSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1333-1353 @ e74d2436 -/
def sAtomicOr (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .or 1 1 i

/-- `SAtomicXorSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1355-1375 @ e74d2436 -/
def sAtomicXor (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .xor 1 1 i

/-- `SAtomicIncSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1377-1397 @ e74d2436 -/
def sAtomicInc (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .inc 1 1 i

/-- `SAtomicDecSmem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1399-1419 @ e74d2436 -/
def sAtomicDec (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .dec 1 1 i

/-- `SAtomicSwapX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1421-1442 @ e74d2436 -/
def sAtomicSwapX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .swap 2 2 i

/-- `SAtomicCmpswapX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1444-1468 @ e74d2436 -/
def sAtomicCmpswapX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .cmpswap 2 4 i

/-- `SAtomicAddX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1470-1491 @ e74d2436 -/
def sAtomicAddX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .add 2 2 i

/-- `SAtomicSubX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1493-1514 @ e74d2436 -/
def sAtomicSubX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .sub 2 2 i

/-- `SAtomicSminX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1516-1537 @ e74d2436 -/
def sAtomicSminX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smin 2 2 i

/-- `SAtomicUminX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1539-1560 @ e74d2436 -/
def sAtomicUminX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umin 2 2 i

/-- `SAtomicSmaxX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1562-1583 @ e74d2436 -/
def sAtomicSmaxX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .smax 2 2 i

/-- `SAtomicUmaxX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1585-1606 @ e74d2436 -/
def sAtomicUmaxX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .umax 2 2 i

/-- `SAtomicAndX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1608-1629 @ e74d2436 -/
def sAtomicAndX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .and 2 2 i

/-- `SAtomicOrX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1631-1652 @ e74d2436 -/
def sAtomicOrX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .or 2 2 i

/-- `SAtomicXorX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1654-1675 @ e74d2436 -/
def sAtomicXorX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .xor 2 2 i

/-- `SAtomicIncX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1677-1698 @ e74d2436 -/
def sAtomicIncX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .inc 2 2 i

/-- `SAtomicDecX2Smem::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp:1700-1721 @ e74d2436 -/
def sAtomicDecX2 (c : WaveConfig) (i : SmemFields) : Body := smemAtomic c .dec 2 2 i

end RjIsa.Exec.Hand.Cdna4.Mem
