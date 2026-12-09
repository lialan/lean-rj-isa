-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Vector
import RjIsa.Perf.Rd
import RjIsa.Glue.Diag

/-!
# VALU floating-point glue: operands, destinations and the entry call (U-VFP)

The shared pieces of the rj-arith VALU glue that the VFP bodies (`RjIsa.Glue.VfpFloat`) are
built from, at the granularity of the operand layer:

* MODE: the guest FP controls (`fp_round_mode_*`, `fp_denorm_mode_*`, IEEE, DX10_CLAMP,
  FP16_OVFL) and the flag translations `float16_f64_flags` / `float16_flags` (`float32_flags`
  is the pilot's `RjIsa.Glue.float32Flags`).
* Sources: `VectorInput32` with a byte mask (`vin32`), `VectorInput64` as numeric lane pairs
  (`vin64`) or packed word pairs (`vinPair32`, `read_lane_pair32`), `PackedFloatInput`
  (`packedFloatInput`, with the host `util::f32_to_f16` / `f32_to_bf16` narrowing).
* Destinations: `write_vector32_result` and `write_vector64_result` with their direct bulk store
  (the destination storage is the entry's `d`, written as whole words) and their staged store
  (zero or preserved `d`, published through the operand write view with the byte mask), and the
  physical-region stores of the wide conversions.
* `runCall`: one entry call with a complete frame, its publication, the FP status (TRAPSTS and
  the pending ALU causes) and the NaN freedom of every written word.

The vocabulary that ports no upstream code (the entry, destination and call records, the lane
loops, frames and mirror outputs, the staged NaN allowances) is `RjIsa.Exec.Vfp`; the
`RjIsa.Glue.Vfp` definitions are ports and cite their upstream code.

The C++ VectorInput classes also have bulk, region and uniform fast paths; they read the same
values on the lanes of their mask (`docs/operands.md`). Lanes outside the read mask hold 0 here;
the entries never read them, except where a body says otherwise.
-/

namespace RjIsa.Exec.Vfp

open RjIsa.Operand RjArith

/-- An rj-arith entry point the glue calls: its C name and its Lean mirror. -/
structure Entry where
  name : String
  mirror : Mirror

/-- The lane loop of a 64-bit input: `rd l` for each lane of `ls` in `lanes`, 0 elsewhere. -/
def readLanes64With (rd : Nat → Rd (BitVec 64 × List Write)) (lanes : BitVec 64) :
    List Nat → Rd ((Nat → BitVec 64) × List Write)
  | [] => pure (fun _ => 0, [])
  | l :: ls => do
    let r ← if lanes.getLsbD l then rd l else pure (0, [])
    let rs ← readLanes64With rd lanes ls
    pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

/-- `readLanes64With` with right-nested reads and an array-backed lane function (plan Phase 6,
`RjIsa.Perf`); the compiled code runs it (`readLanes64With_csimp`). -/
def _root_.RjIsa.Perf.readLanes64WithFast (rd : Nat → Rd (BitVec 64 × List Write))
    (lanes : BitVec 64) (ls : List Nat) :
    Rd ((Nat → BitVec 64) × List Write) :=
  Perf.listLoopWith (fun l => if lanes.getLsbD l then rd l else pure (0, [])) (Perf.readFinish 0) ls

theorem _root_.RjIsa.Perf.readLanes64With_eq (rd : Nat → Rd (BitVec 64 × List Write))
    (lanes : BitVec 64) :
    ∀ ls, readLanes64With rd lanes ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then rd l else pure (0, []))
        Perf.readComb (fun _ => 0, []) ls
  | [] => rfl
  | l :: ls => by
    rw [readLanes64With, Perf.readLanes64With_eq rd lanes ls, Perf.listLoop_cons, Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.readLanes64With_csimp :
    @readLanes64With = @Perf.readLanes64WithFast := by
  funext rd lanes ls
  rw [Perf.readLanes64With_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (Perf.readFinish_eq 0) ls

/-- The 64 lane words of VGPR `reg` as stored (the destination storage a direct store passes
as `d`). -/
def readRegLanesP (reg : Nat) : List Nat → Rd (Nat → BitVec 32)
  | [] => pure fun _ => 0
  | l :: ls => do
    let v ← getCell (.vgpr reg l)
    let r ← readRegLanesP reg ls
    pure fun k => if k = l then v else r k

/-- `readRegLanesP` with right-nested reads and an array-backed lane function (plan Phase 6,
`RjIsa.Perf`); the compiled code runs it (`readRegLanesP_csimp`). -/
def _root_.RjIsa.Perf.readRegLanesPFast (reg : Nat) (ls : List Nat) :
    Rd (Nat → BitVec 32) :=
  Perf.listLoopTable (fun l => getCell (.vgpr reg l)) 0 ls

theorem _root_.RjIsa.Perf.readRegLanesP_eq (reg : Nat) :
    ∀ ls, readRegLanesP reg ls =
      Perf.listLoop
        (fun l => getCell (.vgpr reg l))
        (fun l v r => fun k => if k = l then v else r k) (fun _ => 0) ls
  | [] => rfl
  | l :: ls => by
    rw [readRegLanesP, Perf.readRegLanesP_eq reg ls, Perf.listLoop_cons]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.readRegLanesP_csimp :
    @readRegLanesP = @Perf.readRegLanesPFast := by
  funext reg ls
  rw [Perf.readRegLanesP_eq]
  exact Perf.listLoop_eq_table _ 0 ls

/-- The lane words of `n` consecutive VGPRs from `base`, VGPR-major. -/
def readRegsP (base : Nat) : Nat → Rd (List (Nat → BitVec 32))
  | 0 => pure []
  | n + 1 => do
    let r ← readRegLanesP base (List.range 64)
    let rs ← readRegsP (base + 1) n
    pure (r :: rs)

/-! ## Frames and outputs -/

/-- A complete Wave64 VGPR operand from VGPR-major lane functions. -/
def vgprsOf (regs : List (Nat → BitVec 32)) : Operand :=
  .vgprs (regs.toArray.map fun f => (vgprOf f).toArray)

/-- A 64-bit lane function as a two-VGPR operand (low word first). -/
def pairOf (f : Nat → BitVec 64) : Operand :=
  vgprsOf [fun l => (f l).setWidth 32, fun l => (f l).extractLsb' 32 32]

/-- A one-VGPR input operand. -/
def v1 (f : Nat → BitVec 32) : Operand := vgprsOf [f]

/-- VGPR `r` of output `name` at lane `l` (0 if absent). -/
def outLaneReg (m : MirrorOut) (name : String) (r l : Nat) : BitVec 32 :=
  match outVgpr? m name with
  | some v => if h : r < v.layout.regs then (v.rep[r]'h).lane l else 0
  | none => 0

/-- The value of scalar output `name` as a 64-bit word (0 if absent). -/
def outWordN (m : MirrorOut) (name : String) : BitVec 64 :=
  match m.outs.findSome? fun o => match o with
    | .word w => if w.name == name then some w.rep.toNat else none
    | _ => none with
  | some v => BitVec.ofNat 64 v
  | none => 0

/-- The FP status an entry reports: its `trapsts` status output or its `state` word. -/
def outCauses (m : MirrorOut) : BitVec 32 := outStatus m "trapsts" ||| outWord m "state"

/-! ## Destinations and calls -/

/-- A destination of an entry call. -/
inductive Dst where
  /-- `write_vector32_result(destination, mask, invoke, allow_direct, byte_mask, preserve)`. -/
  | w32 (o : Opnd) (allowDirect : Bool) (bm : BitVec 4) (preserve : Bool)
  /-- `write_vector64_result(destination, mask, invoke, allow_direct)`. -/
  | w64 (o : Opnd) (allowDirect : Bool)
  /-- A physical VGPR range of the wave (`try_bulk_write_vgprs`, `write_vgpr_region`). -/
  | wide (base regs : Nat)
  /-- No destination: the entry runs with a null `d` and an empty mask (validation only). -/
  | none

/-- The lane loop of a publication: `w l` for each lane of `ls` in `lanes`, in lane order. -/
def lanesW (lanes : BitVec 64) (w : Nat → Rd (List Write)) : List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let x ← if lanes.getLsbD l then w l else pure []
    let xs ← lanesW lanes w ls
    pure (x ++ xs)

/-- `lanesW` with right-nested reads (plan Phase 6, `RjIsa.Perf`); the compiled code runs it
(`lanesW_csimp`). -/
def _root_.RjIsa.Perf.lanesWFast (lanes : BitVec 64) (w : Nat → Rd (List Write)) (ls : List Nat) :
    Rd (List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then w l else pure [])
    (Perf.combineAcc (fun _ w ws => w ++ ws) []) ls

theorem _root_.RjIsa.Perf.lanesW_eq (lanes : BitVec 64) (w : Nat → Rd (List Write)) :
    ∀ ls, lanesW lanes w ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then w l else pure [])
        (fun _ w ws => w ++ ws) [] ls
  | [] => rfl
  | l :: ls => by
    rw [lanesW, Perf.lanesW_eq lanes w ls, Perf.listLoop_cons, Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.lanesW_csimp : @lanesW = @Perf.lanesWFast := by
  funext lanes w ls
  rw [Perf.lanesW_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (fun _ => rfl) ls

/-- Whole-word stores of `regs` VGPRs from `base` on the lanes of `lanes` (the direct bulk store
and the physical region store). -/
def regWords (base : Nat) (lanes : BitVec 64) (val : Nat → Nat → BitVec 32) (regs : Nat) :
    List Write :=
  (List.range 64).flatMap fun l =>
    if lanes.getLsbD l then (List.range regs).map fun r => .word (.vgpr (base + r) l) (val r l)
    else []

/-- The data form of a staged allowance (`allowStaged`) of lane `l` of the one-register output
`name`: the word with the bytes `bits` does not select taken from `old`; an element is free only
when the output frees it and `bits` selects all of it. -/
def stagedNanSet (m : MirrorOut) (name : String) (old bits : BitVec 32) (l : Nat) :
    Option NanSet :=
  match nanSetOf m name 0 l with
  | some s =>
    if s.reps.size == 1 then
      let w := s.fmt.width
      some { s with
        reps := #[(old &&& ~~~bits) ||| (s.reps.getD 0 0 &&& bits)],
        free := fun e => s.free e && (bits.toNat >>> (e * w)) % 2 ^ w == 2 ^ w - 1 }
    else none
  | none => none

/-- The allowances of staged single-VGPR writes of output `name`: a byte-masked write admits a
recorded word whose unselected bytes are the old ones (`old l`) and whose selected bytes, merged
into the representative, are allowed. -/
def allowStaged (m : MirrorOut) (name : String) (old : Nat → BitVec 32) (ws : List Write) :
    List Allow :=
  ws.filterMap fun w => match w with
    | .bits (.vgpr r l) bits _ =>
      some { cell := .vgpr r l,
             ok := fun x => (x &&& ~~~bits) == (old l &&& ~~~bits) &&
               laneOk m name 0 l ((outLaneReg m name 0 l &&& ~~~bits) ||| (x &&& bits)),
             wire := stagedNanSet m name (old l) bits l }
    | _ => none

/-- An entry call: entry, flags, instruction flags, the named inputs, the destination and the
mask handed to `write_vector*_result` (the entry's `exec_mask` on the staged path; the direct
store narrows it by the VGPR write mask). `dInit` gives the destination words an accumulating
entry reads (`(reg, lane) ↦ word`, overriding the lanes of `mask`); `extra` are further scalar
operands (`condition`). `causes`: commit the reported FP status on success. -/
structure Call where
  entry : Entry
  flags : BitVec 64
  mods : BitVec 64
  inputs : List (String × Operand)
  dst : Dst
  mask : BitVec 64
  dInit : Option (Nat → Nat → BitVec 32) := none
  extra : List (String × Operand) := []
  causes : Bool := true

/-- The complete frame of a call with destination input `d` and mask `mask`. -/
def Call.frame (k : Call) (d : Operand) (mask : BitVec 64) : Frame :=
  .complete k.flags (some k.mods) (some mask.toNat)
    ([("d", d)] ++ k.inputs ++ k.extra ++
      [("trapsts", .ofWord (0 : BitVec 32)), ("state", .ofWord (0 : BitVec 32)),
       ("mode", .ofWord k.mods)])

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

/-- Call the entry and report an upstream error code as `UnsupportedOperandValue`. -/
def invoke (k : Call) (d : List (Nat → BitVec 32)) (mask : BitVec 64) : BodyM (Option MirrorOut) :=
  callMirror k.entry.name k.entry.mirror (k.frame (vgprsOf d) mask)

end RjIsa.Exec.Vfp

namespace RjIsa.Glue.Vfp

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjArith

/-! ## MODE -/

/-- `fp_round_mode_f32` (MODE bits 1:0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:711 @ e74d2436 -/
def modeRoundF32 (m : BitVec 32) : BitVec 64 := (m &&& 3).setWidth 64

/-- `fp_round_mode_f16_f64` (MODE bits 3:2).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:712 @ e74d2436 -/
def modeRoundF16F64 (m : BitVec 32) : BitVec 64 := ((m >>> 2) &&& 3).setWidth 64

/-- `fp_denorm_mode_f32` (MODE bits 5:4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:713 @ e74d2436 -/
def modeDenormF32 (m : BitVec 32) : BitVec 64 := ((m >>> 4) &&& 3).setWidth 64

/-- `fp_denorm_mode_f16_f64` (MODE bits 7:6).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:714 @ e74d2436 -/
def modeDenormF16F64 (m : BitVec 32) : BitVec 64 := ((m >>> 6) &&& 3).setWidth 64

/-- `ieee_mode` (MODE bit 9).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:684 @ e74d2436 -/
def modeIeee (m : BitVec 32) : Bool := m.getLsbD 9

/-- `dx10_clamp` (MODE bit 8).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:683 @ e74d2436 -/
def modeDx10Clamp (m : BitVec 32) : Bool := m.getLsbD 8

/-- `fp16_ovfl` (MODE bit 23).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:686 @ e74d2436 -/
def modeFp16Ovfl (m : BitVec 32) : Bool := m.getLsbD 23

/-- `float16_f64_flags`: the FP16/FP64 rounding mode, denormal controls, IEEE mode and the
RDNA3 DX10 clamp switch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:190-207 @ e74d2436 -/
def float16F64Flags (mode : BitVec 32) (flags : BitVec 64) (rdna3 : Bool) : BitVec 64 :=
  let flags := flags ||| (modeRoundF16F64 mode <<< 24)
  let denorm := modeDenormF16F64 mode
  let flags := if !denorm.getLsbD 0 then flags ||| fpFlushInputDenormals else flags
  let flags := if !denorm.getLsbD 1 then flags ||| fpFlushOutputDenormals else flags
  let flags := if modeIeee mode then flags ||| fpIeeeMode else flags
  if rdna3 && !modeDx10Clamp mode then flags ||| fpDx10ClampOff else flags

/-- `float16_flags`: `float16_f64_flags` and FP16_OVFL.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:209-213 @ e74d2436 -/
def float16Flags (mode : BitVec 32) (flags : BitVec 64) (rdna3 : Bool) : BitVec 64 :=
  let flags := float16F64Flags mode flags rdna3
  if modeFp16Ovfl mode then flags ||| fp16Ovfl else flags

/-! ## Dot-product instruction flags

The `RJ_ARITH_DOT_*` instruction flags of the dot entries (not in `RjArith.Core.Flags`).

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:78-90 @ e74d2436
Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:199 @ e74d2436 -/

/-- `RJ_ARITH_DOT_NEG_LO_A`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:78 @ e74d2436 -/
def dotNegLoA : BitVec 64 := 0x1
/-- `RJ_ARITH_DOT_NEG_LO_B`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:79 @ e74d2436 -/
def dotNegLoB : BitVec 64 := 0x2
/-- `RJ_ARITH_DOT_NEG_C`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:80 @ e74d2436 -/
def dotNegC : BitVec 64 := 0x4
/-- `RJ_ARITH_DOT_NEG_HI_A`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:81 @ e74d2436 -/
def dotNegHiA : BitVec 64 := 0x8
/-- `RJ_ARITH_DOT_NEG_HI_B`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:82 @ e74d2436 -/
def dotNegHiB : BitVec 64 := 0x10
/-- `RJ_ARITH_DOT_ABS_C`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:83 @ e74d2436 -/
def dotAbsC : BitVec 64 := 0x20
/-- `RJ_ARITH_DOT_CLAMP`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:199 @ e74d2436 -/
def dotClamp : BitVec 64 := 0x40
/-- `RJ_ARITH_DOT_LO_A_HIGH`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:87 @ e74d2436 -/
def dotLoAHigh : BitVec 64 := 0x80
/-- `RJ_ARITH_DOT_LO_B_HIGH`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:88 @ e74d2436 -/
def dotLoBHigh : BitVec 64 := 0x100
/-- `RJ_ARITH_DOT_HI_A_LOW`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:89 @ e74d2436 -/
def dotHiALow : BitVec 64 := 0x200
/-- `RJ_ARITH_DOT_HI_B_LOW`.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/detail/rj_arith_dot.h:90 @ e74d2436 -/
def dotHiBLow : BitVec 64 := 0x400

/-! ## Operand predicates -/

/-- `Operand::simd_capable` on cdna4: a value-reading operand that resolves to a VGPR, an
immediate, or a scalar selector the SIMD resolver handles.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:99-112 @ e74d2436 -/
def simdCapable (c : WaveConfig) (o : Opnd) : Bool :=
  o.readsValue && ((resolvedVgprOffset o.type o.ev).isSome || o.type.isImmediate ||
    canResolveSrcScalar c.family o.ev)

/-- `Operand::const_value` on cdna4 (no literal64 encodings): an immediate's 32-bit value, nothing
for a register, otherwise the static inline constant.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:298-309 @ e74d2436 -/
def constValue (o : Opnd) : Option (BitVec 64) :=
  if o.type.isImmediate then some ((BitVec.ofNat 32 o.ev).setWidth 64)
  else if o.toRegisterRef.isSome then none
  else resolveSrcScalarStatically o.ev

/-- `is_inline_float_src`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_static_resolve.h:15 @ e74d2436 -/
def inlineFloatSrc (sel : Nat) : Bool := 240 ≤ sel && sel ≤ 248

/-- `pk16_src_needs_narrowing`: an inline float constant read through a source that is not
16 bits wide.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:75-77 @ e74d2436 -/
def pk16SrcNeedsNarrowing (sel size : Nat) : Bool := inlineFloatSrc sel && size != 16

/-- `dot2_src_needs_half_replication`: integer and floating inline constants.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:80-82 @ e74d2436 -/
def dot2SrcNeedsHalfReplication (sel : Nat) : Bool := (128 ≤ sel && sel ≤ 208) || inlineFloatSrc sel

/-! ## Sources -/

/-- `VectorInput32` with a byte mask: the lanes of `mask` read with `read_lane`; a byte mask
other than `0xF` keeps only the selected bytes of a SIMD-capable operand (the masked read view);
an empty mask reads nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:133-191 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:140-148 @ e74d2436 -/
def vin32 (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (bm : BitVec 4 := 0xF) :
    Rd ((Nat → BitVec 32) × List Write) :=
  if bm == 0xF then vectorInput32P c o mask
  else if mask == 0 then pure (fun _ => 0, [])
  else if simdCapable c o then
    (fun r => (fun l => r.1 l &&& byteBitMask bm, r.2)) <$> readLanesP c o mask (List.range 64)
  else readLanesP c o mask (List.range 64)

/-- `VectorInput64` (numeric): each lane of `mask` reads `read_lane64` (a VGPR pair, or a
scalar source widened to 64 bits); an empty mask reads nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-320 @ e74d2436 -/
def vin64 (c : WaveConfig) (o : Opnd) (mask : BitVec 64) : Rd ((Nat → BitVec 64) × List Write) :=
  if mask == 0 then pure (fun _ => 0, [])
  else readLanes64With (readLane64P c o) mask (List.range 64)

/-- `RegisterAccess::read_lane_pair32`: a constant splats its 32-bit value; a 64-bit operand
with a VGPR base (or, in `Preserve` mode, a scalar register pair selector) reads its pair;
anything else reads one word and splats it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1343-1374 @ e74d2436 -/
def readLanePair32P (c : WaveConfig) (o : Opnd) (preserve : Bool) (lane : Nat) :
    Rd (BitVec 64 × List Write) :=
  match constValue o with
  | some v => let w := v.setWidth 32; pure (w ++ w, [])
  | none => do
    let base ← simdVgprBaseP c o false
    if 64 ≤ o.size && (base.isSome || (preserve && isSrcScalarRegisterPair o.ev)) then
      readLane64P c o lane
    else do
      let (w, ws) ← readLane32P c o lane
      pure (w ++ w, ws)

/-- `VectorInput64` with `packed_words`: `read_lane_pair32` on each lane of `mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:254-280 @ e74d2436 -/
def vinPair32 (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (preserve : Bool) :
    Rd ((Nat → BitVec 64) × List Write) :=
  if mask == 0 then pure (fun _ => 0, [])
  else readLanes64With (readLanePair32P c o preserve) mask (List.range 64)

/-- The diagnostics of `vin64` on the sources `srcs` (`Glue.Diag.vector64`), in source order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-319 @ e74d2436 -/
def vin64Ub (c : WaveConfig) (srcs : List Opnd) (mask : BitVec 64) : List Event :=
  srcs.flatMap fun o => Diag.vector64 c o mask

/-- The diagnostics of one `read_lane_pair32` (`readLanePair32P`): a 64-bit operand classified
as a scalar register pair (`Preserve`) reads it with `read_lane64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1352-1374 @ e74d2436 -/
def pair32Ub (c : WaveConfig) (o : Opnd) (preserve : Bool) : List Event :=
  if (constValue o).isNone && 64 ≤ o.size && preserve && isSrcScalarRegisterPair o.ev
  then Diag.lane64 c o else []

/-- The diagnostics of `vinPair32` on the sources `srcs`: `VectorInput64` with `packed_words`
reads a constant, or a non-delegated SGPR operand, once (the first lane of the mask), every
other operand once per lane of the mask. The CU observes no register access (a register
observer would make an SGPR operand read per lane).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:254-280 @ e74d2436 -/
def vinPair32Ub (c : WaveConfig) (srcs : List Opnd) (mask : BitVec 64) (preserve : Bool) :
    List Event :=
  if mask == 0 then [] else
  srcs.flatMap fun o =>
    let once := (constValue o).isSome ||
      (o.delegate.isNone && (o.toRegisterRef.map (·.cls == .sgpr)).getD false)
    if once then pair32Ub c o preserve
    else (List.replicate (Diag.maskLanes c mask) (pair32Ub c o preserve)).flatten

/-- `util::f32_to_f16`: round an FP32 encoding to FP16 (nearest-even), keeping the retained NaN
payload (bit 0 when truncation would drop it all). Integer code; no host floating point.

Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:43-88 @ e74d2436 -/
def f32ToF16 (f : BitVec 32) : BitVec 16 :=
  let fn := f.toNat
  let sign := (fn >>> 16) &&& 0x8000
  let fExp := (fn >>> 23) &&& 0xFF
  let fMant := fn &&& 0x7FFFFF
  if fExp == 0xFF then
    if fMant != 0 then
      let payload := fMant >>> 13
      BitVec.ofNat 16 (sign ||| 0x7C00 ||| (if payload != 0 then payload else 1))
    else BitVec.ofNat 16 (sign ||| 0x7C00)
  else
    let exp : Int := (fExp : Int) - 127 + 15
    if exp ≤ 0 then
      if exp < -10 then BitVec.ofNat 16 sign
      else
        let mant := fMant ||| 0x800000
        let shift := (14 - exp).toNat
        let roundBit := (mant >>> (shift - 1)) &&& 1
        let sticky := if mant &&& ((1 <<< (shift - 1)) - 1) != 0 then 1 else 0
        let result := mant >>> shift
        let result := result + (roundBit &&& (sticky ||| (result &&& 1)))
        BitVec.ofNat 16 (sign ||| result)
    else if 31 ≤ exp then BitVec.ofNat 16 (sign ||| 0x7C00)
    else
      let roundBit := (fMant >>> 12) &&& 1
      let sticky := if fMant &&& 0xFFF != 0 then 1 else 0
      let mant := fMant >>> 13
      let mant := mant + (roundBit &&& (sticky ||| (mant &&& 1)))
      if mant > 0x3FF then
        if 31 ≤ exp + 1 then BitVec.ofNat 16 (sign ||| 0x7C00)
        else BitVec.ofNat 16 (sign ||| ((exp + 1).toNat <<< 10))
      else BitVec.ofNat 16 (sign ||| (exp.toNat <<< 10) ||| mant)

/-- `util::f32_to_bf16`: the high 16 bits of the FP32 encoding (no rounding).

Upstream: emulation/rocjitsu/lib/util/include/util/data_types.h:132-136 @ e74d2436 -/
def f32ToBf16 (f : BitVec 32) : BitVec 16 := f.extractLsb' 16 16

/-- `PackedFloatInput`: a `VectorInput32` (all bytes when narrowing, otherwise `bm`); narrowing
converts every lane's FP32 word to FP16 (or BF16) and replication copies the low half into both
halves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:326-357 @ e74d2436 -/
def packedFloatInput (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (narrow replicate : Bool)
    (bf16 : Bool := false) (bm : BitVec 4 := 0xF) : Rd ((Nat → BitVec 32) × List Write) := do
  let (v, ws) ← vin32 c o mask (if narrow then 0xF else bm)
  if !narrow && !replicate then return (v, ws)
  let f := fun (x : BitVec 32) =>
    let x := if narrow then (if bf16 then f32ToBf16 x else f32ToF16 x).setWidth 32 else x
    if replicate then (x.setWidth 16) ++ (x.setWidth 16) else x
  return (fun l => f (v l), ws)

/-! ## Destinations -/

/-- The direct bulk store of `try_bulk_write_operand<regs>`: a non-delegated SIMD operand of
`32 * regs` bits with a VGPR base whose range the wave owns (no register observer).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2076-2105,2207-2220 @ e74d2436 -/
def directBaseP (c : WaveConfig) (o : Opnd) (regs : Nat) : Rd (Option Nat) :=
  if o.size != 32 * regs || !simdCapable c o then pure none
  else do
    let base ← simdVgprBaseP c o true
    match base with
    | some b => pure (if ownsVgpr c b regs then some b else none)
    | none => pure none

/-- One lane of the staged write view (`write_operand(destination, mask, byte_mask)`): the byte
mask narrowed by the operand's own (`operand_write_byte_mask`); a VGPR destination outside the
valid range is dropped, and only lanes of the VGPR write mask merge the selected bytes; another
destination writes the lane through the backend (whole words only).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:228-275,1632-1646 @ e74d2436 -/
def stageLane32P (c : WaveConfig) (o : Opnd) (bm : BitVec 4) (l : Nat) (v : BitVec 32) :
    Rd (List Write) := do
  let bm := bm &&& o.writeByteMask
  let base ← simdVgprBaseP c o true
  match base with
  | some b =>
    if !validOperandVgprRange c b 1 then pure []
    else do
      let wm ← vgprWriteMaskP c
      pure (if wm.getLsbD l then [.bits (.vgpr b l) (byteBitMask bm) v] else [])
  | none => if bm != 0xF then pure [.error .unsupportedOperandValue] else writeLaneExecP c o l v

/-- One lane of `write_operand_pair32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1662-1676 @ e74d2436 -/
def stageLane64P (c : WaveConfig) (o : Opnd) (l : Nat) (v : BitVec 64) : Rd (List Write) := do
  let base ← simdVgprBaseP c o true
  match base with
  | some b =>
    if !validOperandVgprRange c b 2 then pure []
    else do
      let wm ← vgprWriteMaskP c
      pure (if wm.getLsbD l then
        [.word (.vgpr b l) (v.setWidth 32), .word (.vgpr (b + 1) l) (v.extractLsb' 32 32)] else [])
  | none => writeLane64ExecP c o l v

/-- `write_vector32_result` / `write_vector64_result` / the wide region stores around the call.

* direct (an eligible destination, no partial byte mask unless the API preserves bytes): `d` is
  the destination storage and the mask narrows by the VGPR write mask; the written lanes are
  stored as whole words;
* staged: `d` is zero (or the destination's selected bytes when preserving), the mask is the
  caller's, and the lanes go through the write view.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:358-412 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:517-560 @ e74d2436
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
    let direct ← if allowDirect && (bm == 0xF || preserve) then liftRd (directBaseP c o 1)
      else pure none
    match direct with
    | some b =>
      let wm ← liftRd (vgprWriteMaskP c)
      let m := k.mask &&& wm
      let old ← liftRd (readRegsP b 1)
      let out? ← invoke k (k.initD m old) m
      match out? with
      | none => return err
      | some out =>
        let ws := regWords b m (outLaneReg out "d") 1
        return { out := some out, writes := ws, allow := allowOf out "d" ws b }
    | none =>
      let (d0, wr) ← if preserve then liftRd (vin32 c o k.mask bm) else pure (fun _ => 0, [])
      let out? ← invoke k (k.initD k.mask [d0]) k.mask
      match out? with
      | none => return { err with writes := wr ++ err.writes }
      | some out =>
        if failed wr then return { out := none, writes := wr }
        let ws ← liftRd (lanesW k.mask (fun l => stageLane32P c o bm l (outLaneReg out "d" 0 l))
          (List.range 64))
        let base ← liftRd (simdVgprBaseP c o true)
        let old ← liftRd (readRegLanesP (base.getD 0) (List.range 64))
        return { out := some out, writes := wr ++ ws, allow := allowStaged out "d" old ws }
  | .w64 o allowDirect =>
    let direct ← if allowDirect then liftRd (directBaseP c o 2) else pure none
    match direct with
    | some b =>
      let wm ← liftRd (vgprWriteMaskP c)
      let m := k.mask &&& wm
      let old ← liftRd (readRegsP b 2)
      let out? ← invoke k (k.initD m old) m
      match out? with
      | none => return err
      | some out =>
        let ws := regWords b m (outLaneReg out "d") 2
        return { out := some out, writes := ws, allow := allowOf out "d" ws b }
    | none =>
      let out? ← invoke k (k.initD k.mask [fun _ => 0, fun _ => 0]) k.mask
      match out? with
      | none => return err
      | some out =>
        let ws ← liftRd (lanesW k.mask (fun l => stageLane64P c o l
          (outLaneReg out "d" 1 l ++ outLaneReg out "d" 0 l)) (List.range 64))
        let base ← liftRd (simdVgprBaseP c o true)
        return { out := some out, writes := ws, allow := allowOf out "d" ws (base.getD 0) }
  | .wide base regs =>
    let out? ← invoke k ((List.range regs).map fun _ => fun _ => 0) k.mask
    match out? with
    | none => return err
    | some out =>
      let ws := regWords base k.mask (outLaneReg out "d") regs
      return { out := some out, writes := ws, allow := allowOf out "d" ws base }

/-- Run one entry call after the source reads `reads`: nothing more after a failed read;
otherwise publish; on success (the call succeeded and no write failed) TRAPSTS gains the
reported causes, which are also raised as pending ALU causes (unless the helper drops them).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:367-371 @ e74d2436 -/
def runCall (c : WaveConfig) (reads : List Write) (k : Call) : Body := do
  if failed reads then return { writes := reads }
  let p ← publish c k
  let ws := reads ++ p.writes
  match p.out with
  | none => return { writes := ws, allow := p.allow }
  | some out =>
    let causes := if k.causes && !failed p.writes then outCauses out else 0
    return { writes := ws ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes, allow := p.allow }

end RjIsa.Glue.Vfp
