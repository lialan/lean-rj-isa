-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Valu
import RjIsa.Glue.DppSdwa
import RjIsa.Decode.Cdna5.Core

/-!
# DPP16 and DPP8 modifier composition on cdna5

A cdna5 VALU class with a modifier path (VOP1, VOP2, VOPC, VOP3, VOP3P) sends `src0 = SRC_DPP`
(250, DPP16) and `src0 = 233/234` (`is_src_dpp8`, DPP8) to its generated `execute_modifier_impl`
before any other effect. Every such body is one template (cdna5 has no SDWA):

1. DPP16: the routing plan of the DPP controls on EXEC (`make_dpp_plan`, inactive sources follow
   BOUND_CTRL); `dpp_old_exec_ = exec`;
2. the staged permuted source (`apply_dpp` with the DPP16 plan, `apply_dpp8` with the DPP8 plan of
   `dpp8_lane_sel_` and FI), optionally with a true16 source byte mask
   (`true16_source_byte_mask(vop3_opsel(inst_), k)`);
3. the DPP16 float source modifiers (`apply_source_modifiers`, `dpp_modifiers_`), which stage an
   unpermuted source that has one;
4. the staged sources bound as read delegates (`ScopedOperandDelegate`);
5. DPP16 only: the VGPR write mask narrowed to `EXEC & row_bank_mask & source_write_mask`
   (`ScopedVgprWriteMask`) around the helper call, except for the compares;
6. the class's helper call, as in `execute_impl`, where the compares narrow their EXEC argument and
   their committed mask (`dpp_compare_result`) and the carry ops their carry-out by
   `row_bank_mask & source_write_mask` (DPP16 only).

`Spec` holds a class's static choices (the staged source, its byte mask, the sign modifiers,
whether the write-mask scope is bound); `Ctx` is what the helper call sees of the plan. `body`
runs the template around a tail that receives the `Ctx` and the sources with their delegates
(`RjIsa.Exec.Cdna5.Src`); `Ctx.plain` is the context of `execute_impl` itself, where every
narrowing is the identity, so that one tail serves both paths.

The routing plan (`dpp_permute`, `compute_dpp_plan`, `make_dpp_plan`) is shared with cdna4
(`RjIsa.Glue.DppSdwa`); the DPP8 plan, the staging on cdna5 operands and the source modifiers are
ported here.
-/

namespace RjIsa.Exec.Cdna5.Dpp

/-- The byte selection `apply_dpp`/`apply_dpp8` stage with (`source_byte_mask`). -/
inductive Bytes where
  /-- No argument: `0x3` for a 16-bit source, `0xF` otherwise. -/
  | dflt
  /-- `true16_source_byte_mask(vop3_opsel(inst_), k)`. -/
  | opsel (k : Nat)
  deriving DecidableEq, Repr

/-- One `apply_source_modifiers` call: the source's position in the decoded sources, its index in
`dpp_modifiers_` (`source_index`) and the sign bit. -/
structure Sign where
  pos : Nat
  idx : Nat
  sign : BitVec 64
  deriving DecidableEq, Repr

/-- The static choices of a class's `execute_modifier_impl`. -/
structure Spec where
  /-- The position, in the decoded sources, of the source `apply_dpp`/`apply_dpp8` stage. -/
  stage : Nat := 0
  bytes : Bytes := .dflt
  /-- `apply_source_modifiers` after the staging, in order. -/
  signs : List Sign := []
  /-- DPP16 binds `ScopedVgprWriteMask` around the helper call. -/
  scope : Bool := true
  /-- The template stages source `stage` (false: the class stages an operand of its own, as the
  `V_MOVRELS*` bodies stage their M0-relative source with `stageOpndP`). -/
  staged : Bool := true
  /-- A source without a decoded VGPR is staged as zeros (`dpp_src_.emplace(src, wf_size)`), as the
  VOP3 `V_SUBREV*` bodies do for `src1`. -/
  zeroUnlessVgpr : Bool := false
  /-- DPP8 selectors dispatch to the modifier body (false: `modifier_dispatch_dpp`, DPP16 only). -/
  dpp8 : Bool := true
  deriving DecidableEq, Repr

/-- What a modifier body's helper call sees of the routing: DPP16 or not, `dpp_old_exec_`, and
the DPP16 plan's `row_bank_mask` and `source_write_mask`. -/
structure Ctx where
  dpp16 : Bool := false
  oldExec : BitVec 64 := 0
  rowBank : BitVec 64 := BitVec.allOnes 64
  sw : BitVec 64 := BitVec.allOnes 64
  deriving DecidableEq, Repr

/-- The context of `execute_impl` (and of a DPP8 body): no narrowing. -/
def Ctx.plain : Ctx := {}

end RjIsa.Exec.Cdna5.Dpp

namespace RjIsa.Exec.Hand.Cdna5.Dpp

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP noW byteBitMask)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Dpp RjIsa.Exec.Hand.Cdna5
open RjIsa.Exec.DppSdwa (DppPlan)

/-! ## Narrowing -/

/-- The EXEC argument of a DPP16 float compare: `exec_mask &= row_bank_mask &
source_write_mask`; unchanged otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopc_exec_cmp.cpp:62-65 @ e74d2436 -/
def Ctx.execMask (x : Ctx) (exec : BitVec 64) : BitVec 64 :=
  if x.dpp16 then exec &&& x.rowBank &&& x.sw else exec

/-- The committed mask of a DPP16 compare (`dpp_compare_result`: the new result on the old EXEC,
row/bank and source-write lanes); unchanged otherwise. The VOPC bodies apply it after the commit
to the committed VCC (EXEC for CMPX), which keeps the same lane bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:520-523 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_cmp.cpp:2700-2707 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopc_exec_cmp.cpp:2289-2300 @ e74d2436 -/
def Ctx.cmpResult (x : Ctx) (r : BitVec 64) : BitVec 64 :=
  if x.dpp16 then r &&& x.oldExec &&& x.rowBank &&& x.sw else r

/-- The committed carry-out of a DPP16 carry op: `final_result &= row_bank_mask &
source_write_mask`; unchanged otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1288-1294 @ e74d2436 -/
def Ctx.carry (x : Ctx) (r : BitVec 64) : BitVec 64 :=
  if x.dpp16 then r &&& x.rowBank &&& x.sw else r

/-! ## Plans and staging -/

/-- `dpp8_src_lane`: lane `l` reads lane `lane_sel[3*(l%8)+2 : 3*(l%8)]` of its group of eight.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:726-729 @ e74d2436 -/
def dpp8SrcLane (lane laneSel : Nat) : Nat :=
  lane - lane % 8 + (laneSel >>> ((lane % 8) * 3)) % 8

/-- One lane of `make_dpp8_plan`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:583-596 @ e74d2436 -/
def dpp8PlanLane (wf laneSel fi : Nat) (exec : BitVec 64) (p : DppPlan) (lane : Nat) : DppPlan :=
  let s := dpp8SrcLane lane laneSel
  let lb := Glue.DppSdwa.bit lane
  let p := if s < wf then { p with src := p.src.setIfInBounds lane s } else p
  let p := if s < wf && (fi != 0 || exec.getLsbD s) then
      { p with physRead := p.physRead ||| lb, physSource := p.physSource ||| Glue.DppSdwa.bit s }
    else { p with zero := p.zero ||| lb }
  { p with sw := p.sw ||| lb }

/-- `make_dpp8_plan`: every lane is written; a lane whose source is out of the wave, or inactive
without FI, reads 0; the row/bank mask is all lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:580-600 @ e74d2436 -/
def makeDpp8Plan (wf laneSel fi : Nat) (exec : BitVec 64) : DppPlan :=
  (List.range wf).foldl (dpp8PlanLane wf laneSel fi exec) { rowBank := BitVec.allOnes 64 }

/-- `dpp_physical_source_mask`: the source lanes the destinations `dest` read.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:486-502 @ e74d2436 -/
def physSourceMask (p : DppPlan) (dest : BitVec 64) (wf : Nat) : BitVec 64 :=
  let rd := dest &&& p.physRead
  if rd == p.physRead then p.physSource
  else if p.fullRowShiftRight != 0 then rd >>> p.fullRowShiftRight
  else (List.range wf).foldl (fun acc l =>
    if rd.getLsbD l then acc ||| Glue.DppSdwa.bit (p.srcOf l) else acc) 0

/-- One lane of an `OperandReadView` (`RegisterAccess::read_operand` with byte mask `bm`): a VGPR
reads its storage lane, any other operand its scalar fallback `read_lane(wf, 0)`; the selected
bytes only.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:188-192,213-218,1546-1572 @ e74d2436 -/
def viewLaneP (c : WaveConfig) (o : Opnd) (base : Option Nat) (bm : BitVec 4) (lane : Nat) :
    Rd (BitVec 64 × List Write) := do
  let (v, w) ← readLane32P c o (if base.isSome then lane else 0)
  pure ((v &&& byteBitMask bm).setWidth 64, w)

/-- The staged lanes of `ls`, in order, with the writes of their reads (the staging loops).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:602-667 @ e74d2436 -/
def stageLanes (f : Nat → Rd (BitVec 64 × List Write)) :
    List Nat → Rd (List (BitVec 64) × List Write)
  | [] => pure ([], [])
  | l :: ls => do
    let r ← f l
    let rs ← stageLanes f ls
    pure (r.1 :: rs.1, r.2 ++ rs.2)

/-- `stage_dpp_operand` on a cdna5 operand with the destinations `dest` and the byte mask `bm`
(none: `0x3` for a 16-bit source, `0xF` otherwise): every wave lane holds its permuted source
(`physical_read_dest_mask`), else its own lane unless zero-sourced, else 0. A 64-bit source reads
lane pairs; a source that is not SIMD-capable (a packed 16-bit half, an unresolvable scalar)
reads the source lanes of `dest` once with `read_lane` (right-aligned halves) and permutes them;
a SIMD-capable one reads the view of the selected bytes. The full-row-shift and full-wave fast
paths store the same lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:602-667 @ e74d2436 -/
def stageDppP (c : WaveConfig) (o : Opnd) (p : DppPlan) (dest : BitVec 64)
    (bm : Option (BitVec 4)) : Rd (Array (BitVec 64) × List Write) := do
  if 32 < o.size then
    let (vs, ws) ← stageLanes (fun l =>
      if p.physRead.getLsbD l then readLane64P c o (p.srcOf l)
      else if !p.zero.getLsbD l then readLane64P c o l
      else pure (0, [])) (List.range c.lanes)
    pure (vs.toArray, ws)
  else if !srcSimdCapable c ⟨o, none⟩ then
    let srcMask := physSourceMask p dest c.lanes
    let (vals, ws) ← stageLanes (fun l =>
      if srcMask.getLsbD l then (fun r => (r.1.setWidth 64, r.2)) <$> readLane32P c o l
      else pure (0, [])) (List.range c.lanes)
    let vals := vals.toArray
    let reads := dest &&& p.physRead
    pure ((List.range c.lanes).toArray.map fun l =>
      if reads.getLsbD l then vals.getD (p.srcOf l) 0 else 0, ws)
  else
    let bm := bm.getD (if o.size == 16 then 0x3 else 0xF)
    let base ← simdVgprBaseP c o false
    let (vs, ws) ← stageLanes (fun l =>
      if p.physRead.getLsbD l then viewLaneP c o base bm (p.srcOf l)
      else if !p.zero.getLsbD l then viewLaneP c o base bm l
      else pure (0, [])) (List.range c.lanes)
    pure (vs.toArray, ws)

/-- `StagedOperand::apply_float_sign_modifiers`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:68-75 @ e74d2436 -/
def signMods (sign : BitVec 64) (abs neg : Bool) (d : Array (BitVec 64)) : Array (BitVec 64) :=
  d.map fun v => (v &&& (if abs then ~~~sign else BitVec.allOnes 64)) ^^^ (if neg then sign else 0)

/-- `apply_source_modifiers` for `dpp_modifiers_` index `k`: without ABS/NEG nothing; a source not
staged yet is staged unpermuted on EXEC (all wave lanes of a 64-bit view or of the view of a
SIMD-capable source, `0x3` bytes for a 16-bit one; the EXEC lanes of any other source); then the
sign modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:688-724 @ e74d2436 -/
def sourceModsP (c : WaveConfig) (o : Opnd) (staged : Option (Array (BitVec 64)))
    (sign : BitVec 64) (absM negM k : Nat) : Rd (Option (Array (BitVec 64)) × List Write) := do
  let abs := absM.testBit k
  let neg := negM.testBit k
  if !abs && !neg then return (staged, [])
  let (d, ws) ← match staged with
    | some d => pure (d, [])
    | none => do
      let exec ← execMaskP c
      if 32 < o.size then
        let (vs, ws) ← stageLanes (fun l => readLane64P c o l) (List.range c.lanes)
        pure (vs.toArray, ws)
      else if !srcSimdCapable c ⟨o, none⟩ then
        let (vs, ws) ← stageLanes (fun l =>
          if exec.getLsbD l then (fun r => (r.1.setWidth 64, r.2)) <$> readLane32P c o l
          else pure (0, [])) (List.range c.lanes)
        pure (vs.toArray, ws)
      else
        let base ← simdVgprBaseP c o false
        let (vs, ws) ← stageLanes (viewLaneP c o base (if o.size == 16 then 0x3 else 0xF))
          (List.range c.lanes)
        pure (vs.toArray, ws)
  return (some (signMods sign abs neg d), ws)

/-- `true16_source_byte_mask(opsel, k)`: the high half (`0xC`) when `opsel` bit `k` is set, else
the low half (`0x3`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:437-439 @ e74d2436 -/
def true16ByteMask (opsel k : Nat) : BitVec 4 := if opsel.testBit k then 0xC else 0x3

/-- `amdgpu::vop3_opsel(inst_)` on a cdna5 VOP3 encoding (the `op_sel` field; 0 on encodings
without one).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:732-740 @ e74d2436 -/
def vop3Opsel (d : Decode.Cdna5.DecodedInst) : Nat := d.get "opsel"

/-- `decoded_vgpr()` holds: a field-bearing operand whose selector names a VGPR (the VOP3
`V_SUBREV*` modifier bodies stage zeros for a `src1` without one).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:375-380 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_alu.cpp:3907-3914 @ e74d2436 -/
def decodedVgpr (o : Opnd) : Bool := !o.fieldless && (staticVgprOffset o.type o.ev).isSome

/-! ## The template -/

/-- The modifier-path selector of `execute_impl`: `src0 = SRC_DPP` or `is_src_dpp8(src0)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:32-35 @ e74d2436 -/
def isModifierPath (d : Decode.Cdna5.DecodedInst) : Bool := isDppSrc0 (d.get "src0")

/-- Bind staged lanes as the read delegate of source `k` (`ScopedOperandDelegate`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:822-832 @ e74d2436 -/
def delegateAt (srcs : List Src) (k : Nat) : Option (Array (BitVec 64)) → List Src
  | none => srcs
  | some d => srcs.set k { srcAt srcs k with staged := some d }

/-- The `apply_source_modifiers` calls of a body, in order, on the sources with their staged
copies (`dpp_modifiers_` is zero outside DPP16, so they change nothing there).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopc_exec_cmp.cpp:57-60 @ e74d2436 -/
def applySignsP (c : WaveConfig) (absM negM : Nat) :
    List Sign → List Src → Rd (List Src × List Write)
  | [], ss => pure (ss, [])
  | g :: gs, ss => do
    let s := srcAt ss g.pos
    let (st, w) ← sourceModsP c s.o s.staged g.sign absM negM g.idx
    let (ss', ws) ← applySignsP c absM negM gs (delegateAt ss g.pos st)
    pure (ss', w ++ ws)

/-- `execute_modifier_impl`: the DPP16 plan on EXEC, the staged source (DPP16 or DPP8), the
source modifiers, then the tail on the delegated sources with the DPP16 context, under DPP16
and `spec.scope` with the VGPR write mask narrowed to `EXEC & row_bank_mask &
source_write_mask`. After a failed staging read the body is that read's report (`withPre`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1411-1434 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopc_exec_cmp.cpp:37-80 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:540-576 @ e74d2436 -/
def modifierBody (name : String) (m : Spec) (c : WaveConfig) (d : Decode.Cdna5.DecodedInst)
    (srcs : List Opnd) (tail : Ctx → List Src → Body) : Body := do
  let some dp := d.dpp | gap s!"{name}: DPP selector without DPP controls"
  let dpp16 := d.get "src0" == 250
  let exec ← liftRd (execMaskP c)
  let bm := match m.bytes with
    | .dflt => none
    | .opsel k => some (true16ByteMask (vop3Opsel d) k)
  let plan : DppPlan := if dpp16 then
      Glue.DppSdwa.makeDppPlan c.lanes dp.ctrl dp.rowMask dp.bankMask dp.boundCtrl dp.fi exec true
    else makeDpp8Plan c.lanes dp.laneSel dp.fi exec
  let ss := Src.ofList srcs
  let o := (srcAt ss m.stage).o
  let (st, pre) ← liftRd (if !m.staged then pure (none, [])
    else if m.zeroUnlessVgpr && !decodedVgpr o then
      pure (some (Array.replicate c.lanes 0), [])
    else (fun r => (some r.1, r.2)) <$> stageDppP c o plan exec bm)
  let ss := delegateAt ss m.stage st
  let (absM, negM) := d.dppMods
  let (ss, pre2) ← liftRd (applySignsP c absM negM m.signs ss)
  let x : Ctx := if dpp16 then { dpp16, oldExec := exec, rowBank := plan.rowBank, sw := plan.sw }
    else Ctx.plain
  Glue.DppSdwa.withPre (pre ++ pre2)
    (if dpp16 && m.scope then Glue.DppSdwa.withWm (exec &&& plan.rowBank &&& plan.sw) (tail x ss)
     else tail x ss)

/-- A class body with a modifier path: `execute_modifier_impl` (`modifierBody`) on the DPP16/DPP8
selectors (DPP16 only without `spec.dpp8`: `modifier_dispatch_dpp`), otherwise the tail of
`execute_impl` on the undelegated sources (`Ctx.plain`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1402-1409 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_alu.cpp:3854-3858 @ e74d2436 -/
def body (name : String) (m : Spec) (c : WaveConfig) (d : Decode.Cdna5.DecodedInst)
    (srcs : List Opnd) (tail : Ctx → List Src → Body) : Body :=
  if isModifierPath d && (m.dpp8 || d.get "src0" == 250) then modifierBody name m c d srcs tail
  else tail Ctx.plain (Src.ofList srcs)

/-- `apply_dpp` / `apply_dpp8` of an operand a modifier body builds itself (the M0-relative
source of `V_MOVRELS*`): on the DPP16/DPP8 selectors, the plan of the controls on EXEC and the
operand staged with it; otherwise nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:2536-2548 @ e74d2436 -/
def stageOpndP (c : WaveConfig) (d : Decode.Cdna5.DecodedInst) (o : Opnd) :
    Rd (Option (Array (BitVec 64)) × List Write) :=
  match d.dpp with
  | some dp =>
    if !isModifierPath d then pure (none, [])
    else do
      let exec ← execMaskP c
      let plan : DppPlan := if d.get "src0" == 250 then
          Glue.DppSdwa.makeDppPlan c.lanes dp.ctrl dp.rowMask dp.bankMask dp.boundCtrl dp.fi exec true
        else makeDpp8Plan c.lanes dp.laneSel dp.fi exec
      (fun r => (some r.1, r.2)) <$> stageDppP c o plan exec none
  | none => pure (none, [])

end RjIsa.Exec.Hand.Cdna5.Dpp
