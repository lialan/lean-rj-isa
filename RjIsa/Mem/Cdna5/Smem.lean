-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Glue

/-!
# cdna5 SMEM bodies

The gfx1250 scalar loads of family MEM_SMEM (`s_load_*`, `s_buffer_load_*`;
`generated/cdna5/smem_exec.cpp`): the destination range of SDATA must resolve
(`resolve_scalar_destination_range`), else the body hands over nothing; then a scalar request
(`KMCNT`, `mtype_from_flags_gfx12(scope, th)`) at the address of `smem_calculate_address`
(`addressP`), or nothing when that fails.

`addressP` reads the 64-bit base at selector `2 * SBASE` (`try_read_scalar_selector64`), adds the
signed 24-bit IOFFSET (a negative one on a buffer load reports undefined behavior) aligned down to
the access (at most 4 bytes), and SOFFSET unless it is NULL (`read_sreg_m0_operand`; scaled by
the access size with `scale_offset` on an ordinary load); a buffer load reads V# words 2 and 3 and
sets the dword mask against `NUM_RECORDS * STRIDE` (the scalar loads ignore `STRIDE_SCALE`).
-/

namespace RjIsa.Mem.Cdna5.Smem

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand RjIsa.Mem.Cdna5

/-- `SmemMachineInst` (the fields the bodies read).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:28-41 @ e74d2436 -/
structure Fields where
  sbase : Nat
  sdata : Nat
  op : Nat
  scope : Nat
  th : Nat
  ioffset : Nat
  scaleOffset : Bool
  soffset : Nat
  deriving Repr

/-- The fields of an SMEM instruction's two words. -/
def Fields.ofInst (i : Inst) : Fields :=
  { sbase := fieldAt i 0 0 6, sdata := fieldAt i 0 6 7, op := fieldAt i 0 13 6,
    scope := fieldAt i 0 21 2, th := fieldAt i 0 23 2, ioffset := fieldAt i 1 0 24,
    scaleOffset := fieldAt i 1 24 1 == 1, soffset := fieldAt i 1 25 7 }

/-- `gfx12_smem_is_buffer_load_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:93-95 @ e74d2436 -/
def isBufferLoadOp (op : Nat) : Bool := (16 ≤ op && op ≤ 21) || (24 ≤ op && op ≤ 27)

/-- The undefined-behavior reason of a negative buffer-load immediate.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:211 @ e74d2436 -/
def negativeBufferImmediate : String := "negative scalar-buffer load immediate"

/-- `smem_calculate_address` for an access of `size` bytes: the address and the request (its
dword mask set on a buffer load), or `none`; and the body's error writes and events.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:198-238 @ e74d2436 -/
def addressP (c : WaveConfig) (f : Fields) (size : Nat) (d : ScalarReq) :
    Rd (Option (BitVec 64 × ScalarReq) × List Write × List Event) := do
  let sel := f.sbase * 2
  match ← Glue.Mem.tryReadScalarSelector64P c sel with
  | none => pure (none, [], [])
  | some base =>
    let buffer := isBufferLoadOp f.op
    let ioff := signedIoffset f.ioffset
    let ev : List Event := if buffer && ioff < 0 then [.undefinedBehavior negativeBufferImmediate] else []
    let align : BitVec 64 := BitVec.ofNat 64 (min size 4 - 1)
    let scale := if f.scaleOffset && !buffer then size else 1
    let off := BitVec.ofInt 64 ioff &&& ~~~align
    let (so, err) ← if hasSmemOffset f.soffset then readSregM0P c f.soffset
      else pure (some 0, false)
    match so with
    | none => pure (none, unimplementedIf err, ev)
    | some so =>
      let off := off + ((so.setWidth 64 * BitVec.ofNat 64 scale) &&& ~~~align)
      if buffer then
        match ← Glue.Mem.tryReadScalarSelectorP c (sel + 2),
            ← Glue.Mem.tryReadScalarSelectorP c (sel + 3) with
        | some w2, some w3 =>
          let r := decodeResource (base.setWidth 32) ((base >>> 32).setWidth 32) w2 w3
          let stride := if r.rawStride != 0 then r.rawStride else 1
          let bound := (BitVec.ofNat 64 (r.numRecords * stride) &&& ~~~align).toNat
          pure (some ((r.base &&& ~~~align) + off,
            { d with loadDwordMask := Glue.Mem.scalarBufferLoadMask d.numDwords off.toInt bound }),
            [], ev)
        | _, _ => pure (none, [], ev)
      else pure (some ((base &&& ~~~align) + off, d), [], ev)

/-- A scalar load of `n` dwords (`esz`-byte elements, sign-extended with `sext`) into SDATA.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/smem_exec.cpp:28-446 @ e74d2436 -/
def load (n esz : Nat) (sext : Bool) : MemFn := fun c i => do
  let f := Fields.ofInst i
  match ← liftRd (Glue.Mem.resolveScalarDestinationRangeP c f.sdata n) with
  | none => pure { result := { writes := [] } }
  | some r =>
    let d : ScalarReq :=
      { dstRegister := r, numDwords := n, elemSize := esz, signExtend := sext, isLoad := true,
        waitCounterType := .kmcnt, mtype := mtypeFromFlagsGfx12 f.scope f.th }
    let (a, ws, ev) ← liftRd (addressP c f (esz * n) d)
    pure { result := { writes := ws, events := ev }, req := a.map fun (addr, d) => .scalar { d with addr } }

#guard isBufferLoadOp 16 && isBufferLoadOp 27 && !isBufferLoadOp 22 && !isBufferLoadOp 8

end RjIsa.Mem.Cdna5.Smem
