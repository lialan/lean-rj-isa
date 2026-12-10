-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Glue

/-!
# cdna5 VDS bodies

The gfx1250 DS forms of family MEM_VDS (`generated/cdna5/vds_exec.cpp`). Every body hands a
`LOCAL_MEM` request (`DSCNT`) to the memory pipeline and writes no register; none fails or
reports an error. The VGPR fields resolve under their VGPR-MSB roles (`vgprBaseP`): ADDR `Src0`,
DATA0 `Src1`, DATA1 `Src2`, VDST `Dst` (the class constructors in `generated/cdna5/vds.cpp`).

Shapes:
* `data ret esz ne op fp two`: one address (`ds_calculate_addresses`, the EXEC lanes), the
  atomics (with `ret`, returning into VDST) and the dword stores; the payload is the
  `esz * ne / 4` registers from DATA0 and, with `two`, as many from DATA1, lane-major per lane
  (`mskor`, `cmpstore`: DATA0 first). The payload reads go through the compute unit
  (`RjIsa.Glue.Mem.dsPayloadP`; the region path of the stores reads the same values);
* `storeBytes esz shift`: a byte or short of DATA0 from byte `shift` (the `d16_hi` forms: 2);
* `load esz ne flags all`: a load into VDST; the transposes address every lane of the wave
  (`ds_calculate_addresses_all_lanes`);
* `store2`, `wrxchg2`, `load2` (`esz scale`): the two-address forms; their bodies compute the
  addresses themselves at `offset0 * scale` and `offset1 * scale`, always both (`ds2_active`), and
  set neither the workgroup and wave ids nor `wf_size` (64 on a wave32, issue U86) except
  `wrxchg2`, which sets `wf_size`;
* `appendConsume op`: `lds_base + M0 + offset` on every EXEC lane;
* `storeAddtid`, `loadAddtid`: the M0 window `(M0 & 0xfffff) + offset + 4 * lane + lds_base`;
* `condxchg`: `ds_condxchg32_rtn_b64`, every lane's address moved to an 8-byte slot.

The cdna4 differences (`RjIsa.Exec.Hand.Cdna4.Mem` DS bodies): no GDS guard and no `ds_source_vgpr`
rewrite of the ADDR register; `cmpstore` sends DATA0 before DATA1; the two-address forms always
send both elements; the floating-point min/max set no signaling-NaN preference; the addtid
window is 20 bits; no destination EXEC clear, no transpose diagnostics.
-/

namespace RjIsa.Mem.Cdna5.Vds

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand RjIsa.Mem.Cdna5
open RjIsa.Glue.Mem (dsAddress dsPayloadP dsBytePayloadP dsCuLanesP regionLanesP fpDenormModeF32
  fpDenormModeF16F64)

/-- `VdsMachineInst`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:95-105 @ e74d2436 -/
structure Fields where
  offset0 : Nat
  offset1 : Nat
  addr : Nat
  data0 : Nat
  data1 : Nat
  vdst : Nat
  deriving Repr

/-- The fields of a VDS instruction's two words. -/
def Fields.ofInst (i : Inst) : Fields :=
  { offset0 := fieldAt i 0 0 8, offset1 := fieldAt i 0 8 8, addr := fieldAt i 1 0 8,
    data0 := fieldAt i 1 8 8, data1 := fieldAt i 1 16 8, vdst := fieldAt i 1 24 8 }

/-- The 16-bit `offset1:offset0` byte offset. -/
def Fields.offset (f : Fields) : Nat := f.offset1 * 256 + f.offset0

/-- `acquire_data<VectorMemState>(LOCAL_MEM)` with the element shape and `DSCNT`. -/
def req (esz ne : Nat) (load : Bool) : VectorReq :=
  { VectorReq.init .local with
    elemSize := esz, numElems := ne, isLoad := load,
    waitCounterType := .dscnt }

/-- The wave's LDS base (`wf.lds_base()`, 32 bits). -/
def ldsBaseP : Rd (BitVec 32) := (·.setWidth 32) <$> get64 .ldsBase

/-- The lanes of `mask` below the wave size. -/
def active (c : WaveConfig) (mask : BitVec 64) (l : Nat) : Bool := l < c.lanes && mask.getLsbD l

/-- `ds_calculate_addresses_masked`: `init_vector_mem_state` (wave size, workgroup and wave ids),
lane and EXEC masks `mask`, and for every lane of `mask` the address `lds_base + u32(addr +
offset)` of the ADDR register (`Src0`), read as one region under `mask` through the compute unit
(0 on every lane when the wave does not own it or `mask` is empty).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:71-78 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:486-508 @ e74d2436 -/
def addressesP (c : WaveConfig) (f : Fields) (mask : BitVec 64) (d : VectorReq) : Rd VectorReq := do
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let a ← vgprBaseP f.addr .src0
  let v ← regionLanesP c a 1 mask 0
  let base ← ldsBaseP
  let off : BitVec 32 := BitVec.ofNat 32 f.offset
  pure { d with
    laneMask := mask, execMask := mask, wfSize := c.lanes, wgId := wg.toNat, wfId := wf.toNat
    perLaneAddr := Vector.ofFn fun l =>
      if active c mask l then dsAddress base (v l) off else d.perLaneAddr[l] }

/-- `ds_calculate_addresses` (the EXEC lanes) and `ds_calculate_addresses_all_lanes` (`all`: every
lane of the wave).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:510-520 @ e74d2436 -/
def calculateP (c : WaveConfig) (f : Fields) (all : Bool) (d : VectorReq) : Rd VectorReq := do
  let mask ← if all then pure c.laneMask else execMaskP c
  addressesP c f mask d

/-- The floating-point fields a VDS or VBUFFER atomic sets: none; the FP32 or FP16/FP64 MODE denorm
mode for the LDS route with denorm mode 3 and no legacy min/max (`modeF32`, `modeF64`); both
denorm modes 3 and no legacy min/max (`fixed`: `ds_add_f64`, the VBUFFER FP atomics); the packed
denorm mode from FP16/FP64 MODE (`packed`). -/
inductive Fp where
  | none | modeF32 | modeF64 | fixed | packed
  deriving DecidableEq, Repr

/-- The fields of `Fp` from MODE.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:533-545 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2041-2053 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2101-2112 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3061-3069 @ e74d2436 -/
def Fp.apply : Fp → BitVec 32 → VectorReq → VectorReq
  | .none, _, d => d
  | .modeF32, m, d =>
    { d with
      atomicDenormMode := 3, atomicLdsDenormMode := fpDenormModeF32 m, atomicLegacyMinmax := false }
  | .modeF64, m, d =>
    { d with
      atomicDenormMode := 3, atomicLdsDenormMode := fpDenormModeF16F64 m,
      atomicLegacyMinmax := false }
  | .fixed, _, d =>
    { d with atomicDenormMode := 3, atomicLdsDenormMode := 3, atomicLegacyMinmax := false }
  | .packed, m, d => { d with packedDenormMode := fpDenormModeF16F64 m }

/-- `n` consecutive registers from `base`. -/
def regs (base n : Nat) : List Nat := (List.range n).map (base + ·)

/-- A VDS body from its request program. -/
def body (p : WaveConfig → Fields → Rd VectorReq) : MemFn := fun c i => do
  let d ← liftRd (p c (Fields.ofInst i))
  pure (vector .local d)

/-! ## Shapes -/

/-- The one-address request with a data payload: `ne` elements of `esz` bytes, atomic `op` (or
none), the `fp` fields; with `ret` the request returns into VDST (`dst_reg_base`, `is_load`). The
payload is the `esz * ne / 4` registers of DATA0 and, with `two`, of DATA1, on the EXEC lanes,
`wf_size * esz * ne * (1 or 2)` bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:31-54 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:331-393 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:667-693 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1801-1869 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3468-3544 @ e74d2436 -/
def dataP (ret : Bool) (esz ne : Nat) (op : AtomicOp) (fp : Fp) (two : Bool) (c : WaveConfig)
    (f : Fields) : Rd VectorReq := do
  let dst ← vgprBaseP f.vdst .dst
  let mode ← getCell .mode
  let d ← calculateP c f false (fp.apply mode
    { req esz ne ret with dstRegBase := if ret then some dst else none, atomicOp := op })
  let exec ← execMaskP c
  let d0 ← vgprBaseP f.data0 .src1
  let d1 ← vgprBaseP f.data1 .src2
  let n := esz * ne / 4
  let bytes ← dsPayloadP c (regs d0 n ++ (if two then regs d1 n else [])) exec
  pure { d with storeData := bytes }

/-- The `data` body. -/
def data (ret : Bool) (esz ne : Nat) (op : AtomicOp) (fp : Fp) (two : Bool) : MemFn :=
  body (dataP ret esz ne op fp two)

/-- The sub-dword store: `esz` bytes (1 or 2) of DATA0 from byte `shift`, one element.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:619-665 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3113-3161 @ e74d2436 -/
def storeBytes (esz shift : Nat) : MemFn := body fun c f => do
  let d ← calculateP c f false (req esz 1 false)
  let exec ← execMaskP c
  let d0 ← vgprBaseP f.data0 .src1
  let bytes ← dsBytePayloadP c d0 shift esz exec
  pure { d with storeData := bytes }

/-- The load into VDST: `ne` elements of `esz` bytes, `flags` (sign extension, d16 half,
transpose), every lane of the wave with `all`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1258-1270 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3163-3253 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3546-3632 @ e74d2436 -/
def load (esz ne : Nat) (flags : VectorReq → VectorReq) (all : Bool := false) : MemFn :=
  body fun c f => do
    let dst ← vgprBaseP f.vdst .dst
    calculateP c f all (flags { req esz ne true with dstRegBase := some dst })

/-- The two addresses of the EXEC lanes: `per_lane_addr` at `offset0 * scale`,
`ds2_per_lane_addr` at `offset1 * scale`, from the lane address `v`. -/
def twoAddresses (c : WaveConfig) (f : Fields) (scale : Nat) (exec : BitVec 64)
    (base : BitVec 32) (v : Nat → BitVec 32) (d : VectorReq) : VectorReq :=
  { d with
    perLaneAddr := Vector.ofFn fun l =>
      if active c exec l then dsAddress base (v l) (BitVec.ofNat 32 (f.offset0 * scale))
      else d.perLaneAddr[l]
    ds2PerLaneAddr := Vector.ofFn fun l =>
      if active c exec l then dsAddress base (v l) (BitVec.ofNat 32 (f.offset1 * scale))
      else d.ds2PerLaneAddr[l] }

/-- `store_2addr`: one `esz`-byte element of DATA0 at `offset0 * scale` and one of DATA1 at
`offset1 * scale`, masks EXEC. ADDR and each data register are read as one-register regions under
EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:395-501 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1871-2005 @ e74d2436 -/
def store2 (esz scale : Nat) : MemFn := body fun c f => do
  let exec ← execMaskP c
  let a ← vgprBaseP f.addr .src0
  let d0 ← vgprBaseP f.data0 .src1
  let d1 ← vgprBaseP f.data1 .src2
  let v ← regionLanesP c a 1 exec 0
  let b0 ← dsPayloadP c (regs d0 (esz / 4)) exec
  let b1 ← dsPayloadP c (regs d1 (esz / 4)) exec
  let base ← ldsBaseP
  pure (twoAddresses c f scale exec base v { req esz 1 false with
    execMask := exec, laneMask := exec, ds2Active := true, storeData := b0, ds2StoreData := b1 })

/-- `storexchg_2addr_rtn`: a swap of DATA0 at `offset0 * scale` returning into VDST and of DATA1
at `offset1 * scale` returning into `VDST + esz / 4`; masks EXEC, `wf_size` set. ADDR is read
lane by lane through the compute unit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1064-1156 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2570-2670 @ e74d2436 -/
def wrxchg2 (esz scale : Nat) : MemFn := body fun c f => do
  let exec ← execMaskP c
  let dst ← vgprBaseP f.vdst .dst
  let a ← vgprBaseP f.addr .src0
  let d0 ← vgprBaseP f.data0 .src1
  let d1 ← vgprBaseP f.data1 .src2
  let v ← dsCuLanesP c a
  let b0 ← dsPayloadP c (regs d0 (esz / 4)) exec
  let b1 ← dsPayloadP c (regs d1 (esz / 4)) exec
  let base ← ldsBaseP
  pure (twoAddresses c f scale exec base v { req esz 1 true with
    dstRegBase := some dst, atomicOp := .swap, execMask := exec, laneMask := exec,
    wfSize := c.lanes, ds2Active := true, ds2DstRegBase := some (dst + esz / 4),
    storeData := b0, ds2StoreData := b1 })

/-- `load_2addr`: two `esz`-byte elements into VDST and `VDST + esz / 4`; masks EXEC. ADDR is read
lane by lane when the compute unit observes register accesses and as a region otherwise; both
read the same values on the EXEC lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1272-1365 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2852-2945 @ e74d2436 -/
def load2 (esz scale : Nat) : MemFn := body fun c f => do
  let exec ← execMaskP c
  let dst ← vgprBaseP f.vdst .dst
  let a ← vgprBaseP f.addr .src0
  let v ← regionLanesP c a 1 exec 0
  let base ← ldsBaseP
  pure (twoAddresses c f scale exec base v { req esz 1 true with
    dstRegBase := some dst, execMask := exec, laneMask := exec, ds2Active := true,
    ds2DstRegBase := some (dst + esz / 4) })

/-- `ds_append` / `ds_consume`: one dword returned into VDST, the 64-bit address
`lds_base + M0 + offset` on every EXEC lane; masks EXEC, workgroup and wave ids set.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:1425-1475 @ e74d2436 -/
def appendConsume (op : AtomicOp) : MemFn := body fun c f => do
  let dst ← vgprBaseP f.vdst .dst
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let m0 ← getCell .m0
  let base ← ldsBaseP
  let a : BitVec 64 := base.setWidth 64 + m0.setWidth 64 + BitVec.ofNat 64 f.offset
  pure { req 4 1 true with
    dstRegBase := some dst, atomicOp := op, execMask := exec, laneMask := exec,
    wgId := wg.toNat, wfId := wf.toNat
    perLaneAddr := Vector.ofFn fun l => if active c exec l then a else 0 }

/-- The addtid window: masks EXEC, workgroup and wave ids, and for every EXEC lane the 32-bit sum
`(M0 & 0xfffff) + offset + 4 * lane + lds_base`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3376-3391 @ e74d2436 -/
def addtidP (c : WaveConfig) (f : Fields) (d : VectorReq) : Rd VectorReq := do
  let exec ← execMaskP c
  let wg ← get64 .wgId
  let wf ← get64 .waveSlot
  let m0 ← getCell .m0
  let base ← ldsBaseP
  let byteBase := (m0 &&& 0xfffff) + BitVec.ofNat 32 f.offset
  pure { d with
    laneMask := exec, execMask := exec, wgId := wg.toNat, wfId := wf.toNat
    perLaneAddr := Vector.ofFn fun l =>
      if active c exec l then (byteBase + BitVec.ofNat 32 (l.val * 4) + base).setWidth 64
      else d.perLaneAddr[l] }

/-- `ds_store_addtid_b32`: DATA0 of each EXEC lane at its addtid address.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3369-3416 @ e74d2436 -/
def storeAddtid : MemFn := body fun c f => do
  let d ← addtidP c f (req 4 1 false)
  let exec ← execMaskP c
  let d0 ← vgprBaseP f.data0 .src1
  let bytes ← dsPayloadP c [d0] exec
  pure { d with storeData := bytes }

/-- `ds_load_addtid_b32`: one dword per EXEC lane from its addtid address into VDST.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:3418-3445 @ e74d2436 -/
def loadAddtid : MemFn := body fun c f => do
  let dst ← vgprBaseP f.vdst .dst
  addtidP c f { req 4 1 true with dstRegBase := some dst }

/-- `ds_condxchg32_rtn_b64`: the 64-bit `CONDXCHG32` returning into VDST with DATA0, DATA0 + 1;
after the address calculation every lane of the wave, EXEC or not, moves to
`lds_base + ((addr - lds_base) & 0xfff8)` (64-bit arithmetic).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2978-3009 @ e74d2436 -/
def condxchg : MemFn := body fun c f => do
  let d ← dataP true 8 1 .condxchg32 .none false c f
  let base := (← ldsBaseP).setWidth 64
  pure { d with
    perLaneAddr := Vector.ofFn fun l =>
      if l.val < c.lanes then base + ((d.perLaneAddr[l] - base) &&& 0xfff8) else d.perLaneAddr[l] }

/-- `ds_atomic_async_barrier_arrive_b64`: the 64-bit `BARRIER_ARRIVE` at the EXEC lanes'
addresses, with no destination and no payload (the LDS pipeline then updates by 1,
`Pipe.arrivalStore`), on `ASYNCCNT`. The returning `ds_atomic_barrier_arrive_rtn_b64` is
`data true 8 1 .barrierArrive .none false` (UPDATE_VAL is DATA0's low dword).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2131-2141 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2808-2836 @ e74d2436 -/
def asyncArrive : MemFn := body fun c f =>
  calculateP c f false
    { req 8 1 false with atomicOp := .barrierArrive, waitCounterType := .asynccnt }

end RjIsa.Mem.Cdna5.Vds
