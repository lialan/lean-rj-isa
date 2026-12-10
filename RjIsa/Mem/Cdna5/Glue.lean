-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.MemForm
import RjIsa.Glue.MemDs
import RjIsa.Glue.MemSmem
import RjIsa.Glue.MemBuf

/-!
# cdna5 memory glue: encoding fields, VGPR bases, cache flags, scalar offsets

Pieces the gfx1250 memory bodies (`RjIsa.Mem.Cdna5.{Vds,Smem,Vbuffer}`) share:

* `fieldAt`: an encoding field of the instruction words (`inst_.<field>`, the machine-instruction
  bitfields of `generated/cdna5/machine_insts.h`);
* `vgprBaseP`: `wf.vgpr_alloc().base + *Isa::resolved_vgpr_offset(wf, OPR_VGPR, field, role)`,
  relative to the wave's VGPR allocation (the field plus 256 times the role's VGPR-MSB bank,
  `RjIsa.Operand.Cdna5.resolvedVgprOffsetP`; an `OPR_VGPR` field always resolves);
* `mtypeFromFlagsGfx12`, `gfx12AtomicReturns`: the gfx12 cache and return bits;
* `signedIoffset`: the 24-bit signed immediate offset of SMEM and VBUFFER;
* `readSregM0P`: the cdna5 SOFFSET read (`read_sreg_m0_operand`), which reports
  `UnimplementedInstruction` for a selector above M0.

The bodies reuse the generic cdna4 glue unchanged: VGPR regions and payloads
(`RjIsa.Glue.Mem.regionLanesP`, `dsPayloadP`, `dsBytePayloadP`; the single-wave assumption of
`RjIsa.Glue.MemDs` applies), scalar selectors (`RjIsa.Glue.MemScalar`) and
`scalarBufferLoadMask`. None of cdna4's pre- or post-callback steps applies on cdna5: no
destination out-of-range EXEC clear (`execute_with_backend`, cdna2-4 only) and no
`qualify_cdna4_memory_destination` (`compute_unit.h:1716-1718`, cdna4 only).
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand

/-- Bits `[lo, lo + len)` of word `k` of the instruction (0 past its words): an encoding field.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:28-125 @ e74d2436 -/
def fieldAt (i : Inst) (k lo len : Nat) : Nat := ((i.words.getD k 0).toNat >>> lo) % 2 ^ len

/-- The VGPR an `OPR_VGPR` field names under a VGPR-MSB role, relative to the wave's allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:65-69 @ e74d2436 -/
def vgprBaseP (field : Nat) (role : VgprMsbRole) : Rd Nat :=
  (·.getD field) <$> Operand.Cdna5.resolvedVgprOffsetP .vgpr field role

/-- `mtype_from_flags_gfx12`: the scope, and NT when the temporal hint is 1.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx12_cache_flags.h:132-134 @ e74d2436 -/
def mtypeFromFlagsGfx12 (scope th : Nat) : Mtype := Glue.Mem.mtypeFromScopeNt scope (th == 1)

/-- `gfx12_atomic_returns`: TH bit 0 asks for the old value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx12_cache_flags.h:137-139 @ e74d2436 -/
def gfx12AtomicReturns (th : Nat) : Bool := th % 2 == 1

/-- `signed_ioffset`: the 24-bit immediate offset, sign-extended.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.h:39 @ e74d2436 -/
def signedIoffset (v : Nat) : Int := (BitVec.ofNat 24 v).toInt

/-- `has_smem_offset`: SOFFSET is present unless it is the NULL selector (124).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:40 @ e74d2436 -/
def hasSmemOffset (sel : Nat) : Bool := sel != Sel.modernNull

/-- `read_sreg_m0_operand`: a selector up to M0 (125) reads like `try_read_scalar_selector`
(`none` when it does not resolve); a larger one reports `UnimplementedInstruction` (the `Bool`)
and reads nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:42-51 @ e74d2436 -/
def readSregM0P (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 32) × Bool) :=
  if sel ≤ Sel.modernM0 then (·, false) <$> Glue.Mem.tryReadScalarSelectorP c sel
  else pure (none, true)

/-- The `UnimplementedInstruction` report of `readSregM0P`, as the body's writes. -/
def unimplementedIf (b : Bool) : List Write := if b then [.error .unimplementedInstruction] else []

/-- `BufferResource`: a decoded cdna5 V# (57-bit base, 45-bit record count).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.h:25-34 @ e74d2436 -/
structure Resource where
  base : BitVec 64
  numRecords : Nat
  rawStride : Nat
  stride : Nat
  swizzle : Bool
  oobSelect : Bool
  type : Nat
  deriving Repr

/-- `decode_buffer_resource`: the stride is `STRIDE` times 1, 4, 8 or 32 (`STRIDE_SCALE`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:29 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/addr_calc.cpp:184-196 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:71-73 @ e74d2436 -/
def decodeResource (w0 w1 w2 w3 : BitVec 32) : Resource :=
  let n (w : BitVec 32) (lo len : Nat) : Nat := (w.toNat >>> lo) % 2 ^ len
  let rawStride := n w3 12 14
  { base := BitVec.ofNat 64 (n w1 0 25 * 2 ^ 32 + w0.toNat)
    numRecords := (n w3 0 6 * 2 ^ 32 + w2.toNat) * 2 ^ 7 + n w1 25 7
    rawStride
    stride := rawStride * [1, 4, 8, 32].getD (n w3 26 2) 1
    swizzle := n w3 28 1 == 1
    oobSelect := n w3 29 1 == 1
    type := n w3 30 2 }

/-- `read_buffer_resource`: the four words of the V# at `sel` when it is backed
(`buffer_resource_range_is_backed`: on cdna5 the descriptor at selector 104 is two pairs, SGPRs
and VCC), each read like `read_scalar_selector` (the SGPR-region fast path reads the same words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h:40-67 @ e74d2436 -/
def readBufferResourceP (c : WaveConfig) (sel : Nat) : Rd (Option (Vector (BitVec 32) 4)) := do
  if !(← Glue.Mem.bufferResourceRangeIsBackedP c sel) then return none
  let w0 ← Glue.Mem.readScalarSelectorP c sel
  let w1 ← Glue.Mem.readScalarSelectorP c (sel + 1)
  let w2 ← Glue.Mem.readScalarSelectorP c (sel + 2)
  let w3 ← Glue.Mem.readScalarSelectorP c (sel + 3)
  pure (some #v[w0, w1, w2, w3])

/-- A vector request handed to its pipeline with no register writes. -/
def vector (p : Pipeline) (d : VectorReq) : Res := handOver (.vector p d)

#guard fieldAt { cls := 0, words := #[0x12345678] } 0 8 8 == 0x56 &&
  fieldAt { cls := 0, words := #[0x12345678] } 2 0 8 == 0 &&
  fieldAt { cls := 0, words := #[0, 0xFF000000] } 1 24 8 == 0xFF
#guard signedIoffset 0x800000 == -0x800000 && signedIoffset 0x7FFFFF == 0x7FFFFF
#guard mtypeFromFlagsGfx12 0 1 == .nt && mtypeFromFlagsGfx12 2 0 == .uc &&
  mtypeFromFlagsGfx12 1 2 == .cc && mtypeFromFlagsGfx12 0 0 == .rw
#guard gfx12AtomicReturns 1 && !gfx12AtomicReturns 2 && gfx12AtomicReturns 7

end RjIsa.Mem.Cdna5
