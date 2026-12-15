-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Mirror
import RjIsa.Exec.Cdna4
import RjIsa.Glue.Diag
import RjArith.Core.Flags

/-!
# CDNA matrix glue (MFMA, SMFMAC)

Ports of the rocjitsu helpers the cdna4 matrix bodies call (`mma_exec.h`,
`rj_arith_dense_matrix_exec.h`, `rj_arith_exec.h`), at the granularity of the operand layer.
VGPR indices are wave-relative (`vgpr_alloc().base` is 0): ordinary VGPR `n` is unified VGPR
`n`, AccVGPR `n` is unified VGPR `256 + n` (`ACC_VGPR_OFFSET`).

* Register bases: `dstBase`, `srcBase`, `mmaBaseP` (`apply_gpr_idx_to_mma_base`: M0 GPR
  indexing for ordinary VGPRs only; a source outside the ordinary bank reads from v0) and
  `resolveAccP` (`resolve_acc`, `AccMode::Unified`: an accumulator selector 256-511 names an
  AccVGPR when the destination does).
* Lane maps: `aSourceLane` (`rj_arith_mfma_a_source_lane`, CBSZ/ABID), `permuteBLane` (BLGP)
  and `permutedLaneMask`. They decide which lanes a source read *observes* (plugin events); the
  values the arithmetic entry receives are every lane of every register (`lanes()` returns the
  raw register storage), and an observed mask is never empty (`permutedLaneMask_ne_zero`).
* `readRegionP` (`read_vgpr_region` + `read_matrix_pointers`): all 64 lanes of `count`
  registers, zeros when the range is outside the wave's storage block or the mask is empty.
* `execDense` (`exec_dense_fp_matrix`) and `execSparse` (`exec_sparse_matrix`): EXEC is
  ignored; a successful call writes every lane of the VGPR write mask in each of the result
  registers, and nothing when the destination range is outside the wave's block; a failed call
  reports `UnsupportedOperandValue` and writes nothing. The direct bulk store and the observed
  commit path write the same words (the bulk path runs only with a full write mask on owned
  storage; the library stages aliased inputs).
* The cdna4 body templates of `vop3p_exec.cpp` (`denseBody`, `sparseBody`), parameterized by the
  per-class expressions the generator (`tools/exec_gen/mfma.py`) reads from `execspec.jsonl`.
-/

namespace RjIsa.Glue.Mfma

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna4 RjArith

/-! ## Register bases -/

/-- `ACC_VGPR_OFFSET`: AccVGPR `n` is unified VGPR `256 + n`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/accvgpr_layout.h:14 @ e74d2436 -/
def accOffset : Nat := IsaFamily.accVgprOffset

/-- `dst_base` (relative to `vgpr_alloc().base`): encodings 768-1023 and 512-767 name
AccVGPRs, 0-255 an AccVGPR when `acc_cd` is set and an ordinary VGPR otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:75-86 @ e74d2436 -/
def dstBase (ev accCd : Nat) : Nat :=
  if 768 ≤ ev then accOffset + (ev - 768)
  else if 512 ≤ ev then accOffset + (ev - 512)
  else if accCd != 0 then accOffset + ev
  else ev

/-- `src_base` (relative to `vgpr_alloc().base`): 768-1023 AccVGPRs, 256-511 ordinary VGPRs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:90-95 @ e74d2436 -/
def srcBase (ev : Nat) : Nat :=
  if 768 ≤ ev then accOffset + (ev - 768) else if 256 ≤ ev then ev - 256 else ev

/-- `apply_gpr_idx_to_mma_base`: an AccVGPR base is unchanged; an ordinary base gets M0 GPR
indexing for `role`, and a source whose indexed register is outside the ordinary bank reads from
v0 (a destination keeps its indexed register).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:100-112 @ e74d2436 -/
def mmaBaseP (c : WaveConfig) (base : Nat) (role : VgprMsbRole) : Rd Nat :=
  if accOffset ≤ base then pure base
  else do
    let index ← applyGprIdxP c base role
    pure (if role != .dst && !(c.vgprBank false).contains index 1 then 0 else index)

/-- `ACC_FROM_VGPR`: the constant `resolve_acc` stores for a register accumulator.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:114-115 @ e74d2436 -/
def accFromVgpr : BitVec 32 := 0xFFFFFFFF#32

/-- `resolve_acc` (`AccMode::Unified`): the accumulator base for an encoding of 768-1023
(AccVGPR) or 256-511 (an AccVGPR when the destination is one, an ordinary VGPR otherwise), with
`const_acc = ACC_FROM_VGPR`; otherwise the destination and `const_acc = read_scalar(src2)`, with
the read's writes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:142-169 @ e74d2436 -/
def resolveAccP (c : WaveConfig) (dst : Nat) (src2 : Opnd) :
    Rd (Nat × BitVec 32 × List Write) :=
  let ev := src2.ev
  if 768 ≤ ev ∧ ev ≤ 1023 then pure (accOffset + (ev - 768), accFromVgpr, [])
  else if 256 ≤ ev ∧ ev ≤ 511 then
    pure (if accOffset ≤ dst then accOffset + (ev - 256) else ev - 256, accFromVgpr, [])
  else do
    let (v, ws) ← readScalar32P c src2
    pure (dst, v, ws)

/-! ## Lane maps -/

/-- `rj_arith_mfma_a_source_lane`: the A lane a Wave64 lane reads under CBSZ/ABID broadcast,
within groups of `2^cbsz` blocks of `block` lanes (0: `64 / 2^cbsz`); reserved CBSZ values and
groups wider than the wave leave the lane unchanged. A static inline function of the rj-arith
header, so not a lean-rj-arith mirror (P6).

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_mfma.h:74-85 @ e74d2436 -/
def aSourceLane (lane cbsz abid block : Nat) : Nat :=
  if cbsz == 0 || cbsz > 4 then lane
  else
    let blocks := 2 ^ cbsz
    let width := if block != 0 then block else 64 / blocks
    if width > 64 / blocks then lane
    else
      let group := width * blocks
      lane / group * group + abid % blocks * width + lane % width

/-- `permute_a_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:646-649 @ e74d2436 -/
def permuteALane (lane cbsz abid block : Nat) : Nat := aSourceLane lane cbsz abid block

/-- `permute_b_lane`: the B lane a Wave64 lane reads under BLGP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:662-683 @ e74d2436 -/
def permuteBLane (lane blgp : Nat) : Nat :=
  match blgp with
  | 0 => lane
  | 1 => lane % 32
  | 2 => lane % 32 + 32
  | 3 => (lane + 16) % 64
  | 4 => lane % 16
  | 5 => lane % 16 + 16
  | 6 => lane % 16 + 32
  | 7 => lane % 16 + 48
  | _ => lane

/-- `mfma_permuted_lane_mask`: the lanes `p` maps the 64 lanes to.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:762-768 @ e74d2436 -/
def permutedLaneMask (p : Nat → Nat) : BitVec 64 :=
  (List.range 64).foldl (fun m l => m ||| (1#64 <<< p l)) 0

/-! ## Block scales -/

/-- `mfma_inline_scale_e8m0`: the E8M0 exponent of an inline-constant scale selector (0.5, 1, 2,
4 and 1/(2*pi) of either sign), 0 for any other selector.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:770-789 @ e74d2436 -/
def inlineScaleE8m0 (sel : Nat) : BitVec 32 :=
  match sel with
  | 240 | 241 => 126
  | 242 | 243 => 127
  | 244 | 245 => 128
  | 246 | 247 => 129
  | 248 => 124
  | _ => 0

/-- `read_mfma_scale_e8m0`: an inline selector (240-248) gives its exponent; any other selector
reads byte `byte` of lane `lane` of the VGPR `src_base` names (0 outside the wave's block).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/mma_exec.h:791-799 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943 @ e74d2436 -/
def readScaleE8m0P (c : WaveConfig) (sel lane byte : Nat) : Rd (BitVec 32) :=
  if 240 ≤ sel ∧ sel ≤ 248 then pure (inlineScaleE8m0 sel)
  else do
    let raw ← readVgprP c (srcBase sel) lane
    pure ((raw >>> (byte * 8)) &&& 0xFF#32)

/-! ## Per-class expressions of the cdna4 bodies

The arguments of `exec_dense_fp_matrix` and `exec_sparse_matrix` that vary between classes, one
definition per expression the generator recognizes (`tools/exec_gen/mfma.py`). Flags take MODE
and `cu.arithmetic_flags()`; controls and lane masks take the CBSZ, ABID and BLGP fields. -/

/-- `cu.arithmetic_flags() | (wf.fp16_ovfl() ? RJ_ARITH_FP16_OVFL : 0)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:675 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:686 @ e74d2436 -/
def flagsOvfl (mode : BitVec 32) (arith : BitVec 64) : BitVec 64 :=
  arith ||| (if mode.getLsbD WaveState.modeFp16OvflBit then fp16Ovfl else 0)

/-- `cu.arithmetic_flags() | ((wf.fp_denorm_mode_f32() & 1u) ? 0 : RJ_ARITH_FP_FLUSH_INPUT_DENORMALS)
| ((wf.fp_denorm_mode_f32() & 2u) ? 0 : RJ_ARITH_FP_FLUSH_OUTPUT_DENORMALS)`
(`fp_denorm_mode_f32` is MODE bits 4-5).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:881-883 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:713 @ e74d2436 -/
def flagsF32Denorm (mode : BitVec 32) (arith : BitVec 64) : BitVec 64 :=
  arith ||| (if mode.getLsbD 4 then 0 else fpFlushInputDenormals) |||
    (if mode.getLsbD 5 then 0 else fpFlushOutputDenormals)

/-- `cu.arithmetic_flags()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:1112 @ e74d2436 -/
def flagsPlain (_mode : BitVec 32) (arith : BitVec 64) : BitVec 64 := arith

/-- `inst_.cbsz | (uint64_t(inst_.abid) << RJ_ARITH_MFMA_ABID_SHIFT) | (uint64_t(inst_.blgp) <<
RJ_ARITH_MFMA_BLGP_SHIFT)` (shifts 3 and 7; some bodies spell them as literals).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:663-664 @ e74d2436
Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_mfma.h:61-63 @ e74d2436 -/
def ctlMfma (cbsz abid blgp : Nat) : BitVec 64 :=
  BitVec.ofNat 64 cbsz ||| (BitVec.ofNat 64 abid <<< 3) ||| (BitVec.ofNat 64 blgp <<< 7)

/-- `inst_.cbsz | (uint64_t(inst_.blgp) << 3)` (`RJ_ARITH_MATRIX_FORMAT_B_SHIFT` in the mixed-format
bodies, a literal in the block-scaled ones).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:609 @ e74d2436
Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_mfma.h:524 @ e74d2436 -/
def ctlFormats (cbsz _abid blgp : Nat) : BitVec 64 :=
  BitVec.ofNat 64 cbsz ||| (BitVec.ofNat 64 blgp <<< 3)

/-- `inst_.blgp | (uint64_t(inst_.cbsz) << 3)` (FP64 NEG controls).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:1847 @ e74d2436 -/
def ctlF64 (cbsz _abid blgp : Nat) : BitVec 64 :=
  BitVec.ofNat 64 blgp ||| (BitVec.ofNat 64 cbsz <<< 3)

/-- `inst_.cbsz | (uint64_t(inst_.abid) << 3)` (SMFMAC index selection).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:773 @ e74d2436 -/
def ctlSparse (cbsz abid _blgp : Nat) : BitVec 64 :=
  BitVec.ofNat 64 cbsz ||| (BitVec.ofNat 64 abid <<< 3)

/-- `~uint64_t { 0 }`: every lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:696 @ e74d2436 -/
def lanesAll (_cbsz _abid _blgp : Nat) : BitVec 64 := BitVec.allOnes 64

/-- `inst_.cbsz == 0 ? ~uint64_t { 0 } : amdgpu::mfma_permuted_lane_mask([&](uint32_t lane) {
return amdgpu::permute_a_lane(lane, inst_.cbsz, inst_.abid[, block]); })` (`block` 0 when the
body omits it).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:665-668 @ e74d2436 -/
def aLanesPerm (block cbsz abid _blgp : Nat) : BitVec 64 :=
  if cbsz == 0 then BitVec.allOnes 64
  else permutedLaneMask fun l => permuteALane l cbsz abid block

/-- `inst_.cbsz == 0 ? ~uint64_t { 0 } : amdgpu::mfma_permuted_lane_mask([&](uint32_t lane) {
return (inst_.cbsz <= 4 && (1u << inst_.cbsz) > threshold) ? (lane % 16u) :
amdgpu::permute_a_lane(lane, inst_.cbsz, inst_.abid, block); })` (the single-K FP32 forms).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:869-874 @ e74d2436 -/
def aLanesPerm16 (threshold block cbsz abid _blgp : Nat) : BitVec 64 :=
  if cbsz == 0 then BitVec.allOnes 64
  else permutedLaneMask fun l =>
    if cbsz ≤ 4 && 2 ^ cbsz > threshold then l % 16 else permuteALane l cbsz abid block

/-- `inst_.blgp == 0 ? ~uint64_t { 0 } : amdgpu::mfma_permuted_lane_mask([&](uint32_t lane) {
return amdgpu::permute_b_lane(lane, inst_.blgp); })`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:669-672 @ e74d2436 -/
def bLanesPerm (_cbsz _abid blgp : Nat) : BitVec 64 :=
  if blgp == 0 then BitVec.allOnes 64 else permutedLaneMask fun l => permuteBLane l blgp

/-- `registers_for`: VGPRs per lane of a mixed-format factor (FP8/BF8 8, FP6/BF6 6, FP4 4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:601-603 @ e74d2436 -/
def registersFor (fmt : Nat) : Nat := if fmt < 2 then 8 else if fmt < 4 then 6 else 4

/-- `std::bit_cast<uint64_t>(double(std::bit_cast<float>(x)))` on the x86-64 host (SSE
`cvtss2sd`; MXCSR without DAZ): exact; a signaling NaN is quieted with its payload kept, a
denormal is normalized. The FP64 MFMA bodies widen a constant accumulator this way in
Compatibility semantics (U18).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:1842 @ e74d2436 -/
def f32ToF64Host (x : BitVec 32) : BitVec 64 :=
  let s : BitVec 64 := (x.extractLsb' 31 1).setWidth 64 <<< 63
  let e := (x.extractLsb' 23 8).toNat
  let m := (x.extractLsb' 0 23).toNat
  if e == 255 then
    if m == 0 then s ||| 0x7FF0000000000000#64
    else s ||| 0x7FF8000000000000#64 ||| BitVec.ofNat 64 (m <<< 29)
  else if e == 0 then
    if m == 0 then s
    else
      let k := Nat.log2 m
      s ||| BitVec.ofNat 64 ((k + 874) <<< 52) ||| BitVec.ofNat 64 ((m <<< (52 - k)) % 2 ^ 52)
  else s ||| BitVec.ofNat 64 ((e + 896) <<< 52) ||| BitVec.ofNat 64 (m <<< 29)

/-! ## Region reads and the result -/

/-- `RegisterAccess::read_vgpr_region` with `read_matrix_pointers`: `count` registers from
`base`, every lane of each (`lanes()` exposes the raw storage); all zeros when the range is
outside the wave's storage block (no owner) or the lane mask is empty (unobserved).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1995-2009 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:755-764 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:23-33 @ e74d2436 -/
def readRegionP (c : WaveConfig) (base count : Nat) (mask : BitVec 64) :
    Rd (Nat → Nat → BitVec 32) :=
  if !ownsVgpr c base count || mask == 0 then pure fun _ _ => 0
  else do
    let rows ← (List.range count).mapM fun r =>
      (List.range 64).mapM fun l => getCell (.vgpr (base + r) l)
    let arr := (rows.map List.toArray).toArray
    pure fun r l => (arr.getD r #[]).getD l 0

/-- A complete VGPR operand of `k` registers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:51-52 @ e74d2436 -/
def regsOp (k : Nat) (f : Nat → Nat → BitVec 32) : RjArith.Operand :=
  .ofVgprs (Vector.ofFn (n := k) fun r => vgprOf (f r.val))

/-- The constant accumulator registers: the low 32 bits in every register, or for a wide
(FP64) accumulator the low word in even and the high word in odd registers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:58-74 @ e74d2436 -/
def constRegs (wide : Bool) (k : BitVec 64) : Nat → Nat → BitVec 32 :=
  fun r _ => if wide && r % 2 == 1 then k.extractLsb' 32 32 else k.setWidth 32

/-- Word `(r, l)` of a VGPR output (0 outside it).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:52-59 @ e74d2436 -/
def outRegLane {n : Nat} (v : OutOperand n) (r l : Nat) : BitVec 32 :=
  if h : r < v.layout.regs then (v.rep[r]'h).lane l else 0

/-- Whether `w` in register `r`, lane `l` of output `v` is allowed: the output with that word
replaced passes `OutOperand.laneAllowed` at lane `l` (`RjIsa.Exec.laneOk` for any register).

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_mfma.h:370-385 @ e74d2436 -/
def regLaneOk {n : Nat} (v : OutOperand n) (r l : Nat) (w : BitVec 32) : Bool :=
  if h : r < v.layout.regs ∧ l < n then
    v.laneAllowed (v.rep.set r ((v.rep[r]'h.1).set l w h.2) h.1) ⟨l, h.2⟩
  else false

/-- Some element overlapping word `r` of lane `l` is a NaN the output's freedom map frees: the
only words whose allowed set (`regLaneOk`) has more than the representative.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_mfma.h:370-385 @ e74d2436 -/
def wordFreeNaN {n : Nat} (v : OutOperand n) (r l : Nat) : Bool :=
  if h : l < n then
    let w := v.layout.fmt.width
    (List.range v.layout.count).any fun e =>
      decide (e * w < 32 * (r + 1)) && decide (32 * r < (e + 1) * w) &&
        v.free ⟨l, h⟩ e && v.layout.fmt.isNaN (v.layout.elem v.rep ⟨l, h⟩ e)
  else false

/-- The cells a matrix result writes: every lane of the VGPR write mask `wm` in `count`
registers from `dst`, nothing when the range is outside the wave's block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:52-59 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2011-2031 @ e74d2436 -/
def resultCells (c : WaveConfig) (wm : BitVec 64) (dst count : Nat) : List (Nat × Nat) :=
  if ownsVgpr c dst count then
    (List.range count).flatMap fun r => ((List.range 64).filter wm.getLsbD).map fun l => (r, l)
  else []

/-- Publish output `d` of a successful matrix call to `count` registers from `dst`
(`try_bulk_write_vgprs` or `commit_matrix_result`): the writes of `resultCells`, with the NaN
allowances of the words whose element is a free NaN.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2053-2073 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_exec.h:37-61 @ e74d2436 -/
def publish (c : WaveConfig) (name : String) (out : MirrorOut) (dst count : Nat)
    (pre : List Write) : Body := do
  match outVgpr? out "d" with
  | none => gap s!"{name}: the mirror has no output d"
  | some v =>
    if v.layout.regs != count || out.lanes != 64 then
      gap s!"{name}: output d has {v.layout.regs} registers of {out.lanes} lanes, expected {count} of 64"
    else
      let wm ← liftRd (vgprWriteMaskP c)
      let cells := resultCells c wm dst count
      return { writes := pre ++ cells.map fun (r, l) => Write.word (.vgpr (dst + r) l) (outRegLane v r l)
               allow := cells.filterMap fun (r, l) =>
                 if wordFreeNaN v r l then
                   some { cell := .vgpr (dst + r) l, ok := regLaneOk v r l,
                          wire := nanSetOfV out v r l }
                 else none }

/-! ## The execution helpers -/

/-- `exec_dense_fp_matrix<F, R, 64, R, false, wide>`: after a failed read (`pre`) nothing;
a Wave32 wave or more factor registers than `F` report `UnsupportedOperandValue`; otherwise the
entry runs on `aRegs` A and `bRegs` B registers (padded with zero registers to `F`; the entry
reads only those) and `R` accumulator registers, from VGPRs or the constant `constC`, and the
result is published. `instr` passes the controls as `instruction_flags` (the entries whose mirror
frame has no `controls` word); `extra` holds further mirror operands (block scales).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:23-96 @ e74d2436 -/
def execDense (c : WaveConfig) (name : String) (m : Mirror) (instr : Bool) (factor result : Nat)
    (wide : Bool) (flags ctl : BitVec 64) (dst a b cBase : Nat) (constC : Option (BitVec 64))
    (aLanes bLanes : BitVec 64) (aRegs bRegs : Nat) (pre : List Write)
    (extra : List (String × RjArith.Operand) := []) : Body := do
  if failed pre then return { writes := pre }
  if c.waveSize != .w64 || aRegs > factor || bRegs > factor then
    return { writes := pre ++ [.error .unsupportedOperandValue] }
  let av ← liftRd (readRegionP c a aRegs aLanes)
  let bv ← liftRd (readRegionP c b bRegs bLanes)
  let cv ← match constC with
    | some k => pure (constRegs wide k)
    | none => liftRd (readRegionP c cBase result (BitVec.allOnes 64))
  let pad (k : Nat) (f : Nat → Nat → BitVec 32) : Nat → Nat → BitVec 32 :=
    fun r l => if r < k then f r l else 0
  let ops := [("a", regsOp factor (pad aRegs av)), ("b", regsOp factor (pad bRegs bv)),
    ("c", regsOp result cv)] ++ extra
  let frame : Frame :=
    if instr then .complete flags (some ctl) none ops
    else .complete flags none none (("controls", .ofWord ctl) :: ops)
  match ← callMirror name m frame with
  | none => return { writes := pre ++ [.error .unsupportedOperandValue] }
  | some out => publish c name out dst result pre

/-- `exec_sparse_matrix<A, B, D, Index, 64>` (C = D): a Wave32 wave reports
`UnsupportedOperandValue`; otherwise A, B, the index registers and the tied accumulator (the
destination registers) are read over every lane, and the entry's `d` is published to the
destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_dense_matrix_exec.h:100-170 @ e74d2436 -/
def execSparse (c : WaveConfig) (name : String) (m : Mirror) (aRegs bRegs dRegs idxRegs : Nat)
    (flags ctl : BitVec 64) (dst a b idx : Nat) : Body := do
  if c.waveSize != .w64 then return { writes := [.error .unsupportedOperandValue] }
  let all := BitVec.allOnes 64
  let av ← liftRd (readRegionP c a aRegs all)
  let bv ← liftRd (readRegionP c b bRegs all)
  let iv ← liftRd (readRegionP c idx idxRegs all)
  let dv ← liftRd (readRegionP c dst dRegs all)
  let frame : Frame := .complete flags none none
    [("controls", .ofWord ctl), ("d", regsOp dRegs dv), ("a", regsOp aRegs av),
     ("b", regsOp bRegs bv), ("index", regsOp idxRegs iv)]
  match ← callMirror name m frame with
  | none => return { writes := [.error .unsupportedOperandValue] }
  | some out => publish c name out dst dRegs []

/-! ## Body templates of `vop3p_exec.cpp` -/

/-- The dense MFMA body (`V_MFMA_*`, VOP3P-MFMA): destination and source bases with GPR
indexing, the accumulator (`resolve_acc`, then GPR indexing of a register accumulator), then
`exec_dense_fp_matrix` with the class's flags, controls and lane masks. `mixed` is the
mixed-format F8F6F4 shape (`registers_for` A/B counts, CBSZ/BLGP above 4 rejected); `f64` the
FP64 shape (wide accumulator; a constant accumulator is the host widening of `read_scalar` in
Compatibility semantics, `read_scalar64` otherwise).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:586-615 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:648-678 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:1822-1848 @ e74d2436 -/
def denseBody (c : WaveConfig) (entry : String) (m : Mirror) (instr : Bool) (factor result : Nat)
    (mixed f64 : Bool) (flags : BitVec 32 → BitVec 64 → BitVec 64)
    (controls aLanes bLanes : Nat → Nat → Nat → BitVec 64)
    (i : Decode.DecodedInst) (vdst src0 src1 src2 : Opnd) : Body := do
  let cbsz := fieldOf i "cbsz"
  let abid := fieldOf i "abid"
  let blgp := fieldOf i "blgp"
  let dst ← liftRd (mmaBaseP c (dstBase vdst.ev (fieldOf i "acc_cd")) .dst)
  let a ← liftRd (mmaBaseP c (srcBase src0.ev) .src0)
  let b ← liftRd (mmaBaseP c (srcBase src1.ev) .src1)
  let (s2, constAcc, ws) ← liftRd (resolveAccP c dst src2)
  let isReg := src2.decodedVgpr.isSome
  let s2 ← if isReg then liftRd (mmaBaseP c s2 .src2) else pure s2
  if mixed && (cbsz > 4 || blgp > 4) then
    return { writes := ws ++ [.error .unsupportedOperandValue] }
  let mode ← liftRd (getCell .mode)
  let arith := c.arithmeticFlags
  let (constC, ws) ←
    if isReg then pure (none, ws)
    else if !f64 then pure (some (constAcc.setWidth 64), ws)
    else if arith &&& semanticsMask == semCompatibility then pure (some (f32ToF64Host constAcc), ws)
    else do
      let (v, ws2) ← liftRd (readScalar64P c src2)
      pure (some v, ws ++ ws2)
  let aRegs := if mixed then registersFor cbsz else factor
  let bRegs := if mixed then registersFor blgp else factor
  execDense c entry m instr factor result f64 (flags mode arith) (controls cbsz abid blgp) dst a b
    s2 constC (aLanes cbsz abid blgp) (bLanes cbsz abid blgp) aRegs bRegs ws

/-- The diagnostics of `denseBody`: an FP64 shape with a constant accumulator outside
Compatibility semantics reads it with `read_scalar64` (`Glue.Diag.src64P`); nothing else reads a
64-bit scalar selector. Nothing returns before that read in the FP64 shape.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:1822-1848 @ e74d2436 -/
def denseUbP (c : WaveConfig) (f64 : Bool) (src2 : Opnd) : Rd (List Event) :=
  if src2.decodedVgpr.isNone && f64 && c.arithmeticFlags &&& semanticsMask != semCompatibility
  then Diag.src64P c src2 else pure []

/-- The sparse SMFMAC body (`V_SMFMAC_*`): destination, A, B and index bases with GPR indexing
(the index is `src2`), then `exec_sparse_matrix` with the FP16-overflow flags and the CBSZ/ABID
index selection.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:762-778 @ e74d2436 -/
def sparseBody (c : WaveConfig) (entry : String) (m : Mirror) (aRegs bRegs dRegs idxRegs : Nat)
    (i : Decode.DecodedInst) (vdst src0 src1 src2 : Opnd) : Body := do
  let dst ← liftRd (mmaBaseP c (dstBase vdst.ev (fieldOf i "acc_cd")) .dst)
  let a ← liftRd (mmaBaseP c (srcBase src0.ev) .src0)
  let b ← liftRd (mmaBaseP c (srcBase src1.ev) .src1)
  let idx ← liftRd (mmaBaseP c (srcBase src2.ev) .src2)
  let mode ← liftRd (getCell .mode)
  execSparse c entry m aRegs bRegs dRegs idxRegs (flagsOvfl mode c.arithmeticFlags)
    (ctlSparse (fieldOf i "cbsz") (fieldOf i "abid") (fieldOf i "blgp")) dst a b idx

/-- A dense MFMA class: VALU, VSKIP-affected (`Vop3pMfma`); sources `src0`, `src1`, `src2`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:1044-1052 @ e74d2436 -/
def denseForm (name entry : String) (m : Mirror) (instr : Bool) (factor result : Nat)
    (mixed f64 : Bool) (flags : BitVec 32 → BitVec 64 → BitVec 64)
    (controls aLanes bLanes : Nat → Nat → Nat → BitVec 64) : Form :=
  { name, isValu := true, isSalu := false, vskip := true
    body := fun c i srcs dsts =>
      Diag.withEvents (denseUbP c f64 (opnd srcs 2)) (fun _ => pure [])
        (denseBody c entry m instr factor result mixed f64 flags controls aLanes bLanes i
          (opnd dsts 0) (opnd srcs 0) (opnd srcs 1) (opnd srcs 2)) }

/-- A sparse SMFMAC class: VALU, VSKIP-affected; source 0 is the tied destination, then
`src0`, `src1` and the index `src2`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:1044-1052 @ e74d2436 -/
def sparseForm (name entry : String) (m : Mirror) (aRegs bRegs dRegs idxRegs : Nat) : Form :=
  { name, isValu := true, isSalu := false, vskip := true
    body := fun c i srcs dsts =>
      sparseBody c entry m aRegs bRegs dRegs idxRegs i
        (opnd dsts 0) (opnd srcs 1) (opnd srcs 2) (opnd srcs 3) }

end RjIsa.Glue.Mfma
