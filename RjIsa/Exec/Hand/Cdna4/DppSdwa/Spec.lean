-- SPDX-License-Identifier: MIT
import RjIsa.Glue.DppSdwaVfp
import RjIsa.Exec.Hand.Cdna4.Vint.Spec
import RjIsa.Exec.Hand.Cdna4.Vfp.Common

/-!
# U-DPPSDWA modifier descriptors and their interpreter (cdna4)

A VOP1/VOP2 class with a modifier path dispatches `src0 = SRC_DPP` (250) and `src0 = SRC_SDWA`
(249) to its generated `execute_modifier_impl` before any other effect; a VOPC class dispatches
`SRC_SDWA` only. Every such body is the same template: a DPP routing plan and the staged permuted
source, or the staged SDWA sources; the delegates bound; under DPP the VGPR write mask narrowed to
`EXEC & row_bank_mask & source_write_mask`; then one helper call. `tools/exec_gen/dppsdwa.py`
reads each body and emits a `ModSpec`: whether DPP is dispatched, the source `apply_dpp` stages,
the SDWA source formats, the conditional staging lanes of `V_CNDMASK`, and the tail. The tail
reuses the class's own helper call (its U-VINT descriptor, `RjIsa.Exec.Vint.Spec`) wherever the
generated body repeats that call; the generator checks the repetition. A VFP class's tail is its
whole `execute_impl` after the dispatch: on DPP its U-VFP form (`vfpBody`), on SDWA the
generated SDWA translation of the same statements (`RjIsa.Exec.Gen.Cdna4.DppSdwaVfp`).

`modBody` is the interpreter; `ModifierForm` is what `RjIsa.Exec.Families.DppSdwa.table` holds
and `compose` joins to the class's form.
-/

namespace RjIsa.Exec.DppSdwa

open RjIsa.Glue.DppSdwa

/-- The helper a modifier path ends in, after its staging. -/
inductive Tail where
  /-- The class's own helper call (`runShape` of its descriptor). -/
  | base
  /-- `try_execute_sdwa_integer32` with the base call's entry and sources, else the base call. -/
  | sdwaInt
  /-- `execute_move32(*this, ...)`. -/
  | move32
  /-- `execute_screen_partition(*this, ...)`. -/
  | screen
  /-- SDWA: `execute_saturating_pack_sdwa`; DPP: the base call. -/
  | satPack
  /-- `if (!wf.exec()) return; execute_conditional<false>(*this, ...)`. -/
  | cndmask
  /-- `commit_result` (DPP: `dpp_source_suppressed_result`) with `execute_sdwa_carry32` (SDWA) or
  the base `execute_carry32`. -/
  | carry
  /-- VOPC: the base compare, then the `sdwa_sd_` copy of VCC to SDST. -/
  | vopc
  /-- `V_ADD_F32` (VOP2): its ROW_SHARE and SDWA semantics checks, the DPP16 source modifiers and
  `execute_sdwa_binary32`. -/
  | addF32
  /-- A VFP class: its `execute_impl` after the dispatch (DPP: the U-VFP form; SDWA: the generated
  SDWA translation, or the U-VFP form when the statements do not depend on SDWA). -/
  | vfp
  deriving DecidableEq, Repr

/-- A generated modifier-path descriptor. -/
structure ModSpec where
  name : String
  /-- `execute_impl` dispatches `SRC_DPP` (VOP1, VOP2). -/
  dpp : Bool
  /-- `execute_impl` dispatches `SRC_SDWA` (VOP1, VOP2, VOPC). -/
  sdwa : Bool
  /-- The staged source `apply_dpp` fills: 0 (`src0`) or 1 (`vsrc1`). -/
  dppSrc : Nat
  /-- The SDWA format of `src0`, and of `vsrc1` when it is staged (`num_src_ > 1`). -/
  fmt0 : Fmt
  fmt1 : Option Fmt
  /-- `V_CNDMASK`: the SDWA sources are staged on `~vcc_mask()` and `vcc_mask()`. -/
  cnd : Bool
  tail : Tail
  /-- A DPP ROW_SHARE control with EXEC reports `UnsupportedOperandValue` in the strict modes
  before any staging. -/
  pre : Bool := false
  /-- `apply_source_modifiers` after the staging: the source position and its sign bit, in
  order (the DPP16 ABS/NEG bits of that position). -/
  signs : List (Nat × BitVec 64) := []
  /-- The SDWA path runs a generated translation (`Gen.Cdna4.DppSdwaVfp.sdwaTail`). -/
  sdwaGen : Bool := false
  /-- The positions of `src0` and `vsrc1` in the decoded sources (a tied destination first). -/
  pos : Nat × Nat := (0, 1)
  deriving Repr

/-- The generated SDWA translation of a VFP class's `execute_impl`. -/
abbrev SdwaTail :=
  WaveConfig → Decode.DecodedInst → Decode.Sdwa → List Operand.Opnd → List Operand.Opnd → Body

/-- What a modifier tail reuses: the class's U-VINT descriptor, its U-VFP form, and its generated
SDWA translation. -/
structure Bases where
  vint : Option Vint.Spec := none
  vfp : Option Cdna4.Form := none
  sdwa : Option SdwaTail := none

/-- Whether the decoded `src0` field selects the modifier path (`execute_impl`'s dispatch).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:2024-2028 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vopc_exec.cpp:1879-1883 @ e74d2436 -/
def ModSpec.sel (m : ModSpec) (src0 : Nat) : Bool := (m.sdwa && src0 == 249) || (m.dpp && src0 == 250)

/-- The position of staged source `k` (0: `src0`, 1: `vsrc1`) in the decoded sources. -/
def ModSpec.posOf (m : ModSpec) (k : Nat) : Nat := if k = 0 then m.pos.1 else m.pos.2

/-- A modifier path as the family table holds it: its dispatch and its body. -/
structure ModifierForm where
  name : String
  sel : Nat → Bool
  body : WaveConfig → Decode.DecodedInst → List Operand.Opnd → List Operand.Opnd → Body

end RjIsa.Exec.DppSdwa

namespace RjIsa.Exec.Hand.Cdna4.DppSdwa

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vint RjIsa.Exec.DppSdwa RjIsa.Exec.Hand.Cdna4.Vint
  RjIsa.Glue RjIsa.Glue.DppSdwa RjArith

/-- The DPP tail under the write-mask scope, on the delegated sources: `execute_move32` (its
non-SDWA branch, `execute_unary32` with `rj_arith_v_mov_b32_w64`), the carry call with the
DPP commit (`dpp_source_suppressed_result` of the old VCC, the old EXEC and the plan's
`source_write_mask`, then the base commit), or the base call.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:1421-1439 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1084-1121 @ e74d2436 -/
def dppTail (m : ModSpec) (base : Option Spec) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) (oldExec oldVcc sw : BitVec 64) : Body :=
  match m.tail, base with
  | .move32, _ => executeMove32 c false (Cdna4.opnd dsts 0) (Cdna4.opnd srcs 0)
  | .carry, some sp =>
    match sp.shape with
    | .carry mm mods d a b cin commit sd => do
      let op := slotGet srcs dsts
      let (ci, rs) ← liftRd (carryInRead c srcs dsts cin)
      executeCarry32 c sp.entry mm c.arithmeticFlags (evalMods i mods) (op d) (op a) (op b) ci rs
        fun raw => runMaskCommit c (op sd) commit (dppSuppressed raw oldVcc oldExec sw)
    | _ => gap s!"{m.name}: carry modifier tail on a non-carry descriptor"
  | _, some sp => runShape sp.shape sp.entry c i srcs dsts
  | _, none => gap s!"{m.name}: modifier tail without a descriptor"

/-- A DPP encoding: the plan of the DPP controls on EXEC (inactive sources follow BOUND_CTRL), the
staged permuted source read for the EXEC destinations, then the tail with that source delegated
and the VGPR write mask narrowed to `EXEC & row_bank_mask & source_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:3109-3146 @ e74d2436 -/
def dppBody (m : ModSpec) (base : Option Spec) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) : Body := do
  let some d := i.dpp | gap s!"{m.name}: DPP encoding without DPP controls"
  let exec ← liftRd (execMaskP c)
  let plan := makeDppPlan c.lanes d.ctrl d.rowMask d.bankMask d.boundCtrl d.fi exec true
  let oldVcc ← liftRd (vccRawP c)
  let (st, pre) ← liftRd (stageDppP c (Cdna4.opnd srcs m.dppSrc) plan exec)
  withPre pre (withWm (exec &&& plan.rowBank &&& plan.sw)
    (dppTail m base c i (delegateAt srcs m.dppSrc (some st)) dsts exec oldVcc plan.sw))

/-- The SDWA tail on the delegated sources, after the staging writes `pre`: the SDWA branch of
the tail's helper, or the base call (`withPre`); VOPC copies the committed VCC to SDST and
restores the old VCC when `sd` is set (wave64: an SGPR pair, wave32: one SGPR).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vopc_exec.cpp:1892-1923 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:99-110 @ e74d2436 -/
def sdwaTail (m : ModSpec) (base : Option Spec) (c : WaveConfig) (i : Decode.DecodedInst)
    (w : Decode.Sdwa) (srcs dsts : List Opnd) (pre : List Write) : Body :=
  let op := slotGet srcs dsts
  match m.tail, base with
  | .move32, _ => sdwaMove32 c w pre (op (.dst 0)) (op (.src 0))
  | .sdwaInt, some sp =>
    match sp.shape with
    | .unary mm _ d a _ => sdwaInteger32 c w sp.entry mm pre (op d) [op a] ["a"]
    | .binary mm _ d a b => sdwaInteger32 c w sp.entry mm pre (op d) [op a, op b] ["a", "b"]
    | .int16 mm _ _ _ _ d a b _ =>
      sdwaInteger32 c w sp.entry mm pre (op d) [op a, op b] ["a", "b", "c"]
    | _ => gap s!"{m.name}: SDWA integer tail on another descriptor"
  | .screen, some sp =>
    match sp.shape with
    | .unary mm _ d a _ => sdwaScreen c w sp.entry mm pre (op d) (op a)
    | _ => gap s!"{m.name}: screen-partition tail on another descriptor"
  | .satPack, some sp =>
    match sp.shape with
    | .unary mm _ d a _ => sdwaSatPack c w sp.entry mm pre (op d) (op a)
    | _ => gap s!"{m.name}: saturating-pack tail on another descriptor"
  | .cndmask, some sp =>
    match sp.shape with
    | .cndmask mm mods d a b _ => do
      let exec ← liftRd (execMaskP c)
      if exec == 0 then return { writes := pre }
      let cond ← liftRd (vccMaskP c)
      sdwaConditional c w sp.entry mm (evalMods i mods) pre (op d) (op a) (op b) cond
    | _ => gap s!"{m.name}: conditional tail on another descriptor"
  | .carry, some sp =>
    match sp.shape with
    | .carry mm mods d a b cin commit sd => do
      let (ci, rs) ← liftRd (carryInRead c srcs dsts cin)
      sdwaCarry32 c w sp.entry mm (evalMods i mods) pre (op d) (op a) (op b) ci rs
        (runMaskCommit c (op sd) commit)
    | _ => gap s!"{m.name}: carry tail on another descriptor"
  | .vopc, some sp => do
    let oldVcc ← liftRd (vccRawP c)
    let r ← withPre pre (runShape sp.shape sp.entry c i srcs dsts)
    if failed r.writes || !w.sd then return r
    let cmp := pack (cellAfter (c.vccCell true) (hi32 oldVcc) r.writes)
      (cellAfter (c.vccCell false) (lo32 oldVcc) r.writes)
    let sw := match c.waveSize with
      | .w32 => writeSgprW c w.sdst (lo32 cmp)
      | .w64 => writeSgpr64W c w.sdst cmp
    return { r with writes := r.writes ++ sw ++ setVccRawW c oldVcc }
  | .base, some sp => withPre pre (runShape sp.shape sp.entry c i srcs dsts)
  | _, _ => gap s!"{m.name}: SDWA tail without a descriptor"

/-- An SDWA encoding: `src0` staged (on `~vcc_mask()` for `V_CNDMASK`), then `vsrc1` when the
body stages it (on `vcc_mask()`), both delegated, then the tail.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:43-79 @ e74d2436 -/
def sdwaBody (m : ModSpec) (base : Option Spec) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) : Body := do
  let some w := i.sdwa | gap s!"{m.name}: SDWA encoding without SDWA controls"
  let (l0, l1) ← if m.cnd then do
      let v ← liftRd (vccMaskP c)
      pure (~~~v, v)
    else pure (BitVec.allOnes 64, BitVec.allOnes 64)
  let (s0, w0) ← liftRd
    (stageSdwaP c (Cdna4.opnd srcs 0) w.src0Sel w.src0Sext w.src0Neg w.src0Abs m.fmt0 l0)
  let (s1, w1) ← liftRd (match m.fmt1 with
    | some f => stageSdwaP c (Cdna4.opnd srcs 1) w.src1Sel w.src1Sext w.src1Neg w.src1Abs f l1
    | none => pure (none, []))
  sdwaTail m base c i w (delegateAt (delegateAt srcs 0 s0) 1 s1) dsts (w0 ++ w1)

/-- `VAddF32Vop2::execute_modifier_impl`: a ROW_SHARE control with EXEC in the strict modes
reports `UnsupportedOperandValue` first. DPP: the plan and permuted `src0`, the DPP16 ABS/NEG of
both sources (sign bit 31), the write-mask scope, nothing for an empty EXEC, the mode-3 (and
mode-2 ROW_SHARE) rejection, `execute_float_binary32`. SDWA: both sources staged as F32, nothing
for an empty EXEC, the mode-3 (and mode-2 OMOD without IEEE mode or FP32 output denormals)
rejection, the SDWA float binary.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:105-164 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:684,713 @ e74d2436 -/
def addF32Body (c : WaveConfig) (i : Decode.DecodedInst) (srcs dsts : List Opnd) : Body := do
  let name := "rj_arith_v_add_f32_w64"
  let mm := RjArith.Api.rj_arith_v_add_f32_w64
  let sem := c.arithmeticFlags &&& semanticsMask
  let exec ← liftRd (execMaskP c)
  let isDpp := i.get "src0" == 250
  let rowShare := match i.dpp with
    | some d => 0x150 ≤ d.ctrl && d.ctrl ≤ 0x15F
    | none => false
  if isDpp && rowShare && exec != 0 && (sem == semStrict || sem == semStrictWithFpStatus) then
    return { writes := [.error .unsupportedOperandValue] }
  let vdst := Cdna4.opnd dsts 0
  if isDpp then
    let some d := i.dpp | gap "v_add_f32: DPP encoding without DPP controls"
    let plan := makeDppPlan c.lanes d.ctrl d.rowMask d.bankMask d.boundCtrl d.fi exec true
    let (st, w0) ← liftRd (stageDppP c (Cdna4.opnd srcs 0) plan exec)
    let (s0, w1) ← liftRd
      (dppSourceModsP c (Cdna4.opnd srcs 0) (some st) 0x80000000 d.absolute d.negate 0)
    let (s1, w2) ← liftRd (dppSourceModsP c (Cdna4.opnd srcs 1) none 0x80000000 d.absolute d.negate 1)
    let srcs := delegateAt (delegateAt srcs 0 s0) 1 s1
    withPre (w0 ++ w1 ++ w2) (withWm (exec &&& plan.rowBank &&& plan.sw) (do
      if exec == 0 then return { writes := [] }
      if sem == semStrictWithFpStatus || (sem == semStrict && rowShare) then
        return { writes := [.error .unsupportedOperandValue] }
      executeFloatBinary32 c name mm c.arithmeticFlags 0 vdst (Cdna4.opnd srcs 0)
        (Cdna4.opnd srcs 1) true))
  else
    let some w := i.sdwa | gap "v_add_f32: SDWA encoding without SDWA controls"
    let (s0, w0) ← liftRd (stageSdwaP c (Cdna4.opnd srcs 0) w.src0Sel w.src0Sext w.src0Neg
      w.src0Abs .f32 (BitVec.allOnes 64))
    let (s1, w1) ← liftRd (stageSdwaP c (Cdna4.opnd srcs 1) w.src1Sel w.src1Sext w.src1Neg
      w.src1Abs .f32 (BitVec.allOnes 64))
    let srcs := delegateAt (delegateAt srcs 0 s0) 1 s1
    let pre := w0 ++ w1
    if exec == 0 then return { writes := pre }
    let mode ← liftRd (getCell .mode)
    if sem == semStrictWithFpStatus ||
        (sem == semStrict && w.omod != 0 && !mode.getLsbD 9 && !mode.getLsbD 5) then
      return { writes := pre ++ [.error .unsupportedOperandValue] }
    sdwaFloatBinary32 c w name mm 0 pre vdst (Cdna4.opnd srcs 0) (Cdna4.opnd srcs 1) true

/-- An instruction with its `src0` field replaced by a VGPR selector (256). A U-VFP form reads
the decoded `src0` only in its modifier dispatch (`modifierGap`) and, for `V_PK_FMAC_F16`, in the
inline-constant tests, which agree on 250 and 256 (`RjIsa.Exec.Families.DppSdwa`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:3095-3100 @ e74d2436 -/
def neutral (i : Decode.DecodedInst) : Decode.DecodedInst :=
  { i with words := i.words.modify 0 fun w => (w &&& ~~~0x1FF) ||| 0x100 }

/-- A ROW_SHARE DPP control (`ROW_SHARE_BASE` to `ROW_SHARE_MAX`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:471-475 @ e74d2436 -/
def rowShare (ctrl : Nat) : Bool := 0x150 ≤ ctrl && ctrl ≤ 0x15F

/-- `apply_source_modifiers` for each (position, sign bit) in order: the DPP16 ABS/NEG bits of
the position applied to its staged values (staged from the source on EXEC when none are).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:691-724 @ e74d2436 -/
def applySigns (c : WaveConfig) (srcs : List Opnd) (pos : Nat → Nat) (absM negM : Nat) :
    List (Nat × BitVec 64) → (Nat → Option (Array (BitVec 64))) →
      Rd ((Nat → Option (Array (BitVec 64))) × List Write)
  | [], st => pure (st, [])
  | (k, sign) :: rest, st => do
    let (s, ws) ← dppSourceModsP c (Cdna4.opnd srcs (pos k)) (st k) sign absM negM k
    let (st', ws') ← applySigns c srcs pos absM negM rest (fun j => if j = k then s else st j)
    pure (st', ws ++ ws')

/-- A VFP class's DPP encoding: the ROW_SHARE rejection in the strict modes (`pre`); the plan and
permuted source; the DPP16 source modifiers (`signs`); then, with the sources delegated and the
VGPR write mask narrowed, the class's U-VFP form on the instruction with a neutral `src0`. Its
`execute_impl` statements after the dispatch are those of the modifier body (generator check);
their `SRC_SDWA` branches are false on DPP, and their `SRC_DPP` ROW_SHARE conjuncts are false
once the `pre` check passed (generator check), as in the U-VFP form.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:1835-1898 @ e74d2436 -/
def vfpDppBody (m : ModSpec) (f : Cdna4.Form) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) : Body := do
  let some d := i.dpp | gap s!"{m.name}: DPP encoding without DPP controls"
  let exec ← liftRd (execMaskP c)
  let sem := c.arithmeticFlags &&& semanticsMask
  if m.pre && rowShare d.ctrl && exec != 0 && (sem == semStrict || sem == semStrictWithFpStatus) then
    return { writes := [.error .unsupportedOperandValue] }
  let plan := makeDppPlan c.lanes d.ctrl d.rowMask d.bankMask d.boundCtrl d.fi exec true
  let (st, w0) ← liftRd (stageDppP c (Cdna4.opnd srcs (m.posOf m.dppSrc)) plan exec)
  let (sts, w1) ← liftRd (applySigns c srcs m.posOf d.absolute d.negate m.signs
    (fun k => if k = m.dppSrc then some st else none))
  let srcs := delegateAt (delegateAt srcs (m.posOf 0) (sts 0)) (m.posOf 1) (sts 1)
  withPre (w0 ++ w1) (withWm (exec &&& plan.rowBank &&& plan.sw) (f.body c (neutral i) srcs dsts))

/-- A VFP class's SDWA encoding: the sources staged with their formats and delegated, then the
generated SDWA translation of the class's `execute_impl` statements, or (when they do not depend
on SDWA) the class's U-VFP form on the instruction with a neutral `src0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:1858-1868 @ e74d2436 -/
def vfpSdwaBody (m : ModSpec) (f : Cdna4.Form) (t : Option SdwaTail) (c : WaveConfig)
    (i : Decode.DecodedInst) (srcs dsts : List Opnd) : Body := do
  let some w := i.sdwa | gap s!"{m.name}: SDWA encoding without SDWA controls"
  let (s0, w0) ← liftRd (stageSdwaP c (Cdna4.opnd srcs (m.posOf 0)) w.src0Sel w.src0Sext
    w.src0Neg w.src0Abs m.fmt0 (BitVec.allOnes 64))
  let (s1, w1) ← liftRd (match m.fmt1 with
    | some fm => stageSdwaP c (Cdna4.opnd srcs (m.posOf 1)) w.src1Sel w.src1Sext w.src1Neg
        w.src1Abs fm (BitVec.allOnes 64)
    | none => pure (none, []))
  let srcs := delegateAt (delegateAt srcs (m.posOf 0) s0) (m.posOf 1) s1
  withPre (w0 ++ w1) (match t with
    | some t => t c i w srcs dsts
    | none => f.body c (neutral i) srcs dsts)

/-- The body of a modifier path (called when `ModSpec.sel` holds).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:3095-3146 @ e74d2436 -/
def modBody (m : ModSpec) (b : Bases) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) : Body :=
  if m.tail == .addF32 then addF32Body c i srcs dsts
  else if m.tail == .vfp then
    match b.vfp with
    | some f =>
      if m.dpp && i.get "src0" == 250 then vfpDppBody m f c i srcs dsts
      else vfpSdwaBody m f b.sdwa c i srcs dsts
    | none => gap s!"{m.name}: VFP modifier tail without a U-VFP form"
  else if m.dpp && i.get "src0" == 250 then dppBody m b.vint c i srcs dsts
  else sdwaBody m b.vint c i srcs dsts

/-- The family-table entry of a descriptor and what its tail reuses.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:3095-3100 @ e74d2436 -/
def modForm (m : ModSpec) (b : Bases) : ModifierForm :=
  { name := m.name, sel := m.sel, body := modBody m b }

/-- Whether a descriptor's tail matches the class's descriptor (the guard of
`RjIsa.Exec.Families.DppSdwa`): the reused helper call has the shape the tail expects.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:3095-3100 @ e74d2436 -/
def fits (m : ModSpec) (b : Bases) : Bool :=
  if m.tail == .vfp then b.vint.isNone && b.vfp.isSome && m.sdwaGen == b.sdwa.isSome
  else b.vfp.isNone && b.sdwa.isNone && !m.pre && m.signs.isEmpty && !m.sdwaGen &&
    m.pos == (0, 1) &&
  match m.tail, b.vint with
  | .addF32, none => true
  | .move32, _ => true
  | .base, some sp => match sp.shape with
    | .pairMove .. => true
    | _ => false
  | .sdwaInt, some sp => match sp.shape with
    | .unary .. | .binary .. | .int16 .. => true
    | _ => false
  | .screen, some sp | .satPack, some sp => match sp.shape with
    | .unary .. => true
    | _ => false
  | .cndmask, some sp => match sp.shape with
    | .cndmask _ _ _ _ _ .vcc => true
    | _ => false
  | .carry, some sp => match sp.shape with
    | .carry _ _ _ _ _ _ .vcc _ => true
    | _ => false
  | .vopc, some sp => match sp.shape with
    | .cmp _ _ _ _ _ _ .vcc _ | .cmp _ _ _ _ _ _ .vccExec _ => true
    | .fcmp _ _ _ _ _ .vcc _ | .fcmp _ _ _ _ _ .vccExec _ => true
    | _ => false
  | _, _ => false

end RjIsa.Exec.Hand.Cdna4.DppSdwa
