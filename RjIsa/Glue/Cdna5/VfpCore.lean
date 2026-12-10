-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VintCore
import RjIsa.Glue.VfpConv
import RjIsa.Exec.Families.Cdna5.Dpp

/-!
# VALU floating-point glue on cdna5: operands, destinations and the entry call (unit p8-vfp)

The cdna5 (gfx1250, Wave32) counterpart of `RjIsa.Glue.VfpCore`, over the cdna5 operand layer
(`RjIsa.Operand.Cdna5`) and the sources with their DPP read delegates (`RjIsa.Exec.Cdna5.Src`):

* sources: `VectorInput32` with a byte mask (`vin32`), `VectorInput64` (`vin64`), packed word
  pairs (`vinPair32`, `read_lane_pair32`), `PackedFloatInput` (`packedFloatInput`), and the
  true16 e32 operand rewrites (`e32_packed_vgpr_operand`, `e32_word_operand`);
* destinations: `write_vector32_result` / `write_vector64_result` with their direct bulk store
  (`try_bulk_write_operand`, VGPR-MSB banked: `RjIsa.Glue.Cdna5.bulkWritableP`) and their staged
  store (`write_operand` with the byte mask, `write_lane64`), and the physical-region stores of
  the wide conversions;
* `runCall`: one Wave32 entry call with a complete frame, its publication, the FP status
  (TRAPSTS and the pending ALU causes) and the NaN freedom of every written word.

The MODE controls, the flag translations, the FP16/BF16 narrowing and the entry record are the
cdna4 ones (`RjIsa.Glue.Vfp`, `RjIsa.Exec.Vfp.Entry`): MODE has the same layout on gfx1250.

Wave64 is not a gfx1250 wave size: every vector entry call (`runCall`) on a Wave64
configuration is a model gap. The pseudo-scalar entries (`RjIsa.Glue.Cdna5.Vfp.pseudoScalar`)
read and write no VGPR lane and have no Wave64 gap.
-/

namespace RjIsa.Exec.Cdna5.Vfp

open RjIsa.Operand (Rd Write failed getCell)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith
open RjIsa.Exec.Vfp (Entry outLaneReg)

/-- A complete Wave32 VGPR operand from VGPR-major lane functions. -/
def vgprs32 (regs : List (Nat → BitVec 32)) : RjArith.Operand :=
  .vgprs (regs.toArray.map fun f => (vgprOf32 f).toArray)

/-- A 64-bit lane function as a two-VGPR Wave32 operand (low word first). -/
def pairOf32 (f : Nat → BitVec 64) : RjArith.Operand :=
  vgprs32 [fun l => (f l).setWidth 32, fun l => (f l).extractLsb' 32 32]

/-- A one-VGPR Wave32 input operand. -/
def w1 (f : Nat → BitVec 32) : RjArith.Operand := vgprs32 [f]

/-- The encoding-struct field `n` of a decoded instruction as a 64-bit word. -/
def fld (d : Decode.Cdna5.DecodedInst) (n : String) : BitVec 64 := BitVec.ofNat 64 (d.get n)

/-- The lane words of VGPR `reg` as stored, on the lanes of `ls`. -/
def regLanes (reg : Nat) : List Nat → Rd (Nat → BitVec 32)
  | [] => pure fun _ => 0
  | l :: ls => do
    let v ← getCell (.vgpr reg l)
    let r ← regLanes reg ls
    pure fun k => if k = l then v else r k

/-- The lane words of `n` consecutive VGPRs from `base`, VGPR-major (Wave32). -/
def regs32 (c : WaveConfig) (base : Nat) : Nat → Rd (List (Nat → BitVec 32))
  | 0 => pure []
  | n + 1 => do
    let r ← regLanes base (List.range c.lanes)
    let rs ← regs32 c (base + 1) n
    pure (r :: rs)

/-- Whole-word stores of `regs` VGPRs from `base` on the lanes of `lanes` (`< c.lanes`). -/
def regWords32 (c : WaveConfig) (base : Nat) (lanes : BitVec 64) (val : Nat → Nat → BitVec 32)
    (regs : Nat) : List Write :=
  (List.range c.lanes).flatMap fun l =>
    if lanes.getLsbD l then (List.range regs).map fun r => .word (.vgpr (base + r) l) (val r l)
    else []

/-- A destination of a Wave32 entry call. -/
inductive Dst where
  /-- `write_vector32_result(destination, mask, invoke, allow_direct, byte_mask, preserve)`. -/
  | w32 (o : Opnd) (allowDirect : Bool) (bm : BitVec 4) (preserve : Bool)
  /-- `write_vector64_result(destination, mask, invoke, allow_direct)`. -/
  | w64 (o : Opnd) (allowDirect : Bool)
  /-- A physical VGPR range of the wave (`try_bulk_write_vgprs`, `write_vgpr_region`). -/
  | wide (base regs : Nat)
  /-- No destination: the entry runs with an empty mask (validation only). -/
  | none

/-- A Wave32 entry call (as `RjIsa.Exec.Vfp.Call`): entry, flags, instruction flags, the named
inputs, the destination and the mask handed to `write_vector*_result`; `dInit` gives the
destination words an accumulating entry reads; `extra` are further scalar operands; `causes`:
commit the reported FP status on success. -/
structure Call where
  entry : Entry
  flags : BitVec 64
  mods : BitVec 64
  inputs : List (String × RjArith.Operand)
  dst : Dst
  mask : BitVec 64
  dInit : Option (Nat → Nat → BitVec 32) := none
  extra : List (String × RjArith.Operand) := []
  causes : Bool := true

/-- The status words a Wave32 entry reads and reports its causes in, all zero on entry (the
helpers pass a zero `causes` word, whatever the entry calls it). -/
def statusWords : List (String × RjArith.Operand) :=
  [("trapsts", .ofWord (0 : BitVec 32)), ("state", .ofWord (0 : BitVec 32)),
   ("excp_flag_user", .ofWord (0 : BitVec 32)), ("fp_status", .ofWord (0 : BitVec 32))]

/-- The FP causes a Wave32 entry reports, under any of its status names. -/
def outCauses32 (m : MirrorOut) : BitVec 32 :=
  outStatus m "trapsts" ||| outWord m "state" ||| outStatus m "excp_flag_user" |||
    outStatus m "fp_status"

/-- The complete frame of a call with destination input `d` and mask `mask`. -/
def Call.frame (k : Call) (d : RjArith.Operand) (mask : BitVec 64) : Frame :=
  .complete k.flags (some k.mods) (some mask.toNat)
    ([("d", d)] ++ k.inputs ++ k.extra ++ statusWords ++ [("mode", .ofWord k.mods)])

/-- `d` with the accumulator words of the lanes of `mask`. -/
def Call.initD (k : Call) (mask : BitVec 64) (d : List (Nat → BitVec 32)) :
    List (Nat → BitVec 32) :=
  match k.dInit with
  | some f => d.mapIdx fun r g => fun l => if mask.getLsbD l then f r l else g l
  | none => d

/-- The outcome of a publication: the entry's outputs (none: the call failed), the writes and
their allowances. -/
structure Pub where
  out : Option MirrorOut
  writes : List Write
  allow : List Allow := []

/-- Call the entry of `k` (none: an upstream error code). -/
def invoke (k : Call) (d : List (Nat → BitVec 32)) (mask : BitVec 64) :
    BodyM (Option MirrorOut) :=
  callMirror k.entry.name k.entry.mirror (k.frame (vgprs32 d) mask)

/-- The bit a staged write places output `d`'s selected bytes at, above their own position: 16
for a packed 16-bit high-half destination (a VOP2 `.h` VGPR, `packedDst`), whose operand stores
the low half of the output word; otherwise 0. -/
def stagedShift (o : Opnd) : Nat := ((packedDst o).map (·.2)).getD 0

/-- `RjIsa.Exec.Vfp.stagedNanSet` with the output's bytes placed `shift` bits up: the register
word with the bytes `bits` does not select taken from `old`; register element `e` is free only
when the output frees the element `shift` bits below it and `bits` selects all of it. -/
def stagedNanSet (m : MirrorOut) (name : String) (old bits : BitVec 32) (shift l : Nat) :
    Option NanSet :=
  match nanSetOf m name 0 l with
  | some s =>
    if s.reps.size == 1 then
      let w := s.fmt.width
      some { s with
        reps := #[(old &&& ~~~bits) ||| ((s.reps.getD 0 0 <<< shift) &&& bits)],
        free := fun e => shift ≤ e * w && s.free (e - shift / w) &&
          (bits.toNat >>> (e * w)) % 2 ^ w == 2 ^ w - 1 }
    else none
  | none => none

/-- `RjIsa.Exec.Vfp.allowStaged` with the output's bytes placed `shift` bits up
(`stagedShift`): a byte-masked write admits a recorded word whose unselected bytes are the old
ones (`old l`) and whose selected bytes, moved back to the output's position and merged into the
representative, are allowed. With `shift = 0` it is `allowStaged`. -/
def allowStaged (m : MirrorOut) (name : String) (old : Nat → BitVec 32) (shift : Nat)
    (ws : List Write) : List Allow :=
  ws.filterMap fun w => match w with
    | .bits (.vgpr r l) bits _ =>
      some { cell := .vgpr r l,
             ok := fun x => (x &&& ~~~bits) == (old l &&& ~~~bits) &&
               laneOk m name 0 l ((outLaneReg m name 0 l &&& ~~~(bits >>> shift)) |||
                 ((x &&& bits) >>> shift)),
             wire := stagedNanSet m name (old l) bits shift l }
    | _ => none

end RjIsa.Exec.Cdna5.Vfp

namespace RjIsa.Glue.Cdna5.Vfp

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP ownsVgpr byteBitMask getCell
  validOperandVgprRange isSrcScalarRegisterPair resolveSrcScalarStatically)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vfp RjArith
open RjIsa.Exec.Hand.Cdna5 (srcSimdCapable srcLane32P srcLane64P srcScalar32P srcInput32P
  srcInput32BytesP srcInput64P)
open RjIsa.Exec.Vfp (Entry outLaneReg outWordN)
open RjIsa.Glue.Cdna5 (bulkWritableP writeLanesBytesP writeLanes64P)

/-! ## true16 e32 operands -/

/-- `e32_packed_vgpr_operand`: a 16-bit, undelegated source whose selector names a VGPR (an
`OPR_VGPR` field, or a VGPR-capable source type with a selector of 256 or more).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:126-130 @ e74d2436 -/
def e32Packed (s : Src) : Bool :=
  s.o.size == 16 && s.staged.isNone && (s.o.type == .vgpr || (s.o.isVgpr && 256 ≤ s.o.ev))

/-- `e32_word_operand`: the full-word `OPR_VGPR` operand of the register a packed e32 half names
(selector bits 6:0, the same VGPR-MSB role); any other operand, and a staged DPP source, as is.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:135-145 @ e74d2436 -/
def e32Word (s : Src) : Src :=
  if e32Packed s then { o := { type := .vgpr, size := 32, ev := s.o.ev % 128, role := s.o.role } }
  else s

/-- `e32_word_operand` of a destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:135-145 @ e74d2436 -/
def e32WordDst (o : Opnd) : Opnd := (e32Word { o }).o

/-! ## Sources -/

/-- `VectorInput32` with a byte mask: the lanes of `mask` (`srcInput32P`); a mask other than
`0xF` keeps only the selected bytes of a SIMD-capable source (`srcInput32BytesP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:133-191 @ e74d2436 -/
def vin32 (c : WaveConfig) (s : Src) (mask : BitVec 64) (bm : BitVec 4 := 0xF) :
    Rd ((Nat → BitVec 32) × List Write) :=
  if bm == 0xF then srcInput32P c s mask else srcInput32BytesP c s mask bm

/-- `VectorInput64` (numeric): `read_lane64` on each lane of `mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-320 @ e74d2436 -/
def vin64 (c : WaveConfig) (s : Src) (mask : BitVec 64) : Rd ((Nat → BitVec 64) × List Write) :=
  srcInput64P c s mask

/-- `Operand::const_value` on cdna5: the 64-bit literal, an immediate's 32-bit value, nothing for
a register, otherwise the static inline constant.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:843-854 @ e74d2436 -/
def constValue (o : Opnd) : Option (BitVec 64) :=
  match o.lit64 with
  | some v => some v
  | none =>
    if o.type.isImmediate then some ((BitVec.ofNat 32 o.ev).setWidth 64)
    else if (staticVgprOffset o.type o.ev).isSome then none
    else resolveSrcScalarStatically o.ev

/-- `RegisterAccess::read_lane_pair32`: a 64-bit literal splits; a constant splats its 32-bit
value; a 64-bit operand with a VGPR base (or, in `Preserve` mode, a scalar register pair
selector) reads its pair; anything else reads one word and splats it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1343-1374 @ e74d2436 -/
def readLanePair32P (c : WaveConfig) (s : Src) (preserve : Bool) (lane : Nat) :
    Rd (BitVec 64 × List Write) :=
  match s.o.lit64 with
  | some v => pure (v, [])
  | none =>
    match constValue s.o with
    | some v => let w := v.setWidth 32; pure (w ++ w, [])
    | none => do
      let base ← simdVgprBaseP c s.o false
      if 64 ≤ s.o.size && (base.isSome || (preserve && isSrcScalarRegisterPair s.o.ev)) then
        srcLane64P c s lane
      else do
        let (w, ws) ← srcLane32P c s lane
        pure (w ++ w, ws)

/-- The lane loop of `vinPair32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:265-277 @ e74d2436 -/
def pairLanes (c : WaveConfig) (s : Src) (preserve : Bool) (lanes : BitVec 64) :
    List Nat → Rd ((Nat → BitVec 64) × List Write)
  | [] => pure (fun _ => 0, [])
  | l :: ls => do
    let r ← if lanes.getLsbD l then readLanePair32P c s preserve l else pure (0, [])
    let rs ← pairLanes c s preserve lanes ls
    pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

/-- `VectorInput64` with `packed_words`: `read_lane_pair32` on each lane of `mask` (the constant
and SGPR fast paths read the same value on those lanes).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:254-280 @ e74d2436 -/
def vinPair32 (c : WaveConfig) (s : Src) (mask : BitVec 64) (preserve : Bool) :
    Rd ((Nat → BitVec 64) × List Write) :=
  if mask == 0 then pure (fun _ => 0, []) else pairLanes c s preserve mask (List.range c.lanes)

/-- `PackedFloatInput`: a `VectorInput32` (all bytes when narrowing, otherwise `bm`); narrowing
converts every lane's FP32 word to FP16 (or BF16) and replication copies the low half into both
halves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:326-357 @ e74d2436 -/
def packedFloatInput (c : WaveConfig) (s : Src) (mask : BitVec 64) (narrow replicate : Bool)
    (bf16 : Bool := false) (bm : BitVec 4 := 0xF) : Rd ((Nat → BitVec 32) × List Write) := do
  let (v, ws) ← vin32 c s mask (if narrow then 0xF else bm)
  if !narrow && !replicate then return (v, ws)
  let f := fun (x : BitVec 32) =>
    let x := if narrow then
        (if bf16 then Glue.Vfp.f32ToBf16 x else Glue.Vfp.f32ToF16 x).setWidth 32
      else x
    if replicate then (x.setWidth 16) ++ (x.setWidth 16) else x
  return (fun l => f (v l), ws)

/-! ## Destinations -/

/-- `write_vector32_result` / `write_vector64_result` / the wide region stores around a Wave32
call:

* direct (`try_bulk_write_operand`: a SIMD-capable VGPR destination of the call's width in the
  wave's storage, no partial byte mask unless the API preserves bytes): `d` is the destination
  storage and the mask narrows by the VGPR write mask; the written lanes are stored as whole
  words;
* staged: `d` is zero (or the destination's selected bytes when preserving), the mask is the
  caller's, and the lanes go through the write view (`writeLanesBytesP`, `writeLanes64P`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:358-412 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:517-558 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:145-180,248-276 @ e74d2436 -/
def publish (c : WaveConfig) (k : Call) : BodyM Pub := do
  let err : Pub := { out := none, writes := [.error .unsupportedOperandValue] }
  match k.dst with
  | .none =>
    let out? ← invoke k [fun _ => 0] 0
    match out? with
    | none => return err
    | some out => return { out := some out, writes := [] }
  | .w32 o allowDirect bm preserve =>
    let direct ← liftRd (if allowDirect && (bm == 0xF || preserve) then bulkWritableP c o 1
      else pure false)
    let base ← liftRd (simdVgprBaseP c o true)
    if direct then
      let b := base.getD 0
      let wm ← liftRd (vgprWriteMaskP c)
      let m := k.mask &&& wm
      let old ← liftRd (regs32 c b 1)
      let out? ← invoke k (k.initD m old) m
      match out? with
      | none => return err
      | some out =>
        let ws := regWords32 c b m (outLaneReg out "d") 1
        return { out := some out, writes := ws, allow := allowOf out "d" ws b }
    else
      let (d0, wr) ← if preserve then liftRd (vin32 c { o } k.mask bm) else pure (fun _ => 0, [])
      let out? ← invoke k (k.initD k.mask [d0]) k.mask
      match out? with
      | none => return { err with writes := wr ++ err.writes }
      | some out =>
        if failed wr then return { out := none, writes := wr }
        let ws ← liftRd (writeLanesBytesP c o k.mask (outLaneReg out "d" 0) bm)
        let old ← liftRd (regLanes (lowVgpr ws) (List.range c.lanes))
        return { out := some out, writes := wr ++ ws,
                 allow := allowStaged out "d" old (stagedShift o) ws }
  | .w64 o allowDirect =>
    let direct ← liftRd (if allowDirect then bulkWritableP c o 2 else pure false)
    let base ← liftRd (simdVgprBaseP c o true)
    if direct then
      let b := base.getD 0
      let wm ← liftRd (vgprWriteMaskP c)
      let m := k.mask &&& wm
      let old ← liftRd (regs32 c b 2)
      let out? ← invoke k (k.initD m old) m
      match out? with
      | none => return err
      | some out =>
        let ws := regWords32 c b m (outLaneReg out "d") 2
        return { out := some out, writes := ws, allow := allowOf out "d" ws b }
    else
      let out? ← invoke k (k.initD k.mask [fun _ => 0, fun _ => 0]) k.mask
      match out? with
      | none => return err
      | some out =>
        let ws ← liftRd (writeLanes64P c o k.mask
          (fun l => outLaneReg out "d" 1 l ++ outLaneReg out "d" 0 l))
        return { out := some out, writes := ws, allow := allowOf out "d" ws (base.getD 0) }
  | .wide b regs =>
    let out? ← invoke k ((List.range regs).map fun _ => fun _ => 0) k.mask
    match out? with
    | none => return err
    | some out =>
      let ws := regWords32 c b k.mask (outLaneReg out "d") regs
      return { out := some out, writes := ws, allow := allowOf out "d" ws b }

/-- Run one Wave32 entry call after the source reads `reads`: nothing more after a failed read;
otherwise publish; on success (the call succeeded and no write failed) TRAPSTS gains the
reported causes, which are also raised as pending ALU causes (unless the helper drops them). A
Wave64 configuration is a model gap (gfx1250 waves are Wave32).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:367-371 @ e74d2436 -/
def runCall (c : WaveConfig) (reads : List Write) (k : Call) : Body := do
  if c.waveSize != .w32 then gap s!"{k.entry.name}: Wave64 on cdna5 is not modeled"
  if failed reads then return { writes := reads }
  let p ← publish c k
  let ws := reads ++ p.writes
  match p.out with
  | none => return { writes := ws, allow := p.allow }
  | some out =>
    let causes := if k.causes && !failed p.writes then outCauses32 out else 0
    return { writes := ws ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes, allow := p.allow }

end RjIsa.Glue.Cdna5.Vfp
