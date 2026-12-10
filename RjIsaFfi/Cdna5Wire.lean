-- SPDX-License-Identifier: MIT
import RjIsa.Arch
import RjIsaFfi.Slice

/-!
# Level B wire version 5: gfx1250 (`cdna5`) requests and replies

`docs/ffi.md` ("Wire version 5") specifies the bytes. Version 5 is the format of the cdna5
backend (`rjisa_ffi_exec_cdna5`); the cdna4 backend keeps version 4 byte for byte
(`RjIsaFfi.Slice.decodeRequest`, `encodeReply`), so cdna4 requests, replies, logs and replays are
unchanged. A version 5 request has version 4's header layout (offsets 0..255, the same fields and
checks) and its register batch, with these differences:

* the version field is 5 and the target is a cdna5 target, gfx1250 or gfx1251
  (`ROCJITSU_CODE_TARGET_GFX1250` 5, `ROCJITSU_CODE_TARGET_GFX1251` 6): the architecture of the
  request is its target (the wave configuration and the decoder's instruction features);
* the wave is wave32 (`wave size` 32) and has no AccVGPRs (`accum_vgpr_base` 0);
* a vector key is the **physical** VGPR the native body accesses: the operand's VGPR field plus
  `256 × bank`, where `bank` is the operand role's two-bit VGPR-MSB selector of MODE[19:12]
  (`vgpr_msb_for_role`), so keys go up to 1,023 (four banks of 256; `Cell.vgpr u` with `u < 1024`
  on gfx1250, `RjIsa.Operand.Cdna5`);
* the `literal` argument is 0: a cdna5 literal (32 or 64 bits) is part of the encoding words,
  which the Lean cdna5 decoder reads;
* the word after the wave slot (offset 156, reserved in version 4) is the wave's scratch lane
  size (`scratch_lane_size()`), which a VFLAT body reads to translate private addresses.

A reply has version 4's layout with version 5 in its version field. A VGPR write or allowance
names the physical VGPR with the VGPR kind (`kVgpr`, index below 1,024); the AccVGPR kind never
appears. One event kind exists in version 5 only: 24, `setreg_vgpr_msb_hazard` (no payload), which
arms the `S_SET_VGPR_MSB` hazard latch (`RjIsaFfi.Cdna5.evSetregVgprMsbHazard`).
-/

namespace RjIsaFfi.Cdna5Wire

open RjIsaFfi.Slice

/-- Level B request and reply format of the cdna5 backend. -/
def execWireVersion5 : UInt16 := 5

/-- `rj_code_target_id_t` of gfx1250.

Upstream: emulation/rocjitsu/lib/rocjitsu/include/rocjitsu/code/rj_code.h:49 @ e74d2436 -/
def targetGfx1250 : UInt32 := 5

/-- The cdna5 target a request names (`RjIsa.Arch.codeTargetId`), none for any other target. -/
def arch5 (target : UInt32) : Option RjIsa.Arch :=
  [RjIsa.Arch.gfx1250, .gfx1251].find? (·.codeTargetId == target.toNat)

#guard arch5 targetGfx1250 == some .gfx1250 && arch5 6 == some .gfx1251 && arch5 2 == none

/-- Bound on cdna5 vector keys: the physical VGPR, four VGPR-MSB banks of 256. -/
def vgprKeyBound5 : Nat := 1024

/-- `RjIsaFfi.Slice.keys16` with a bound (the version 5 vector keys). -/
def vkeyOk5 (k : Nat) : Bool := k < vgprKeyBound5

open Reader in
/-- Decode a version 5 request; `words` is the separate argument of the export, `literal` must
be 0. The header checks are version 4's (`RjIsaFfi.Slice.decodeRequest`), except that offset
156 is the scratch lane size, plus the cdna5 ones: a cdna5 target (`arch5`), wave32, no AccVGPR
split, vector keys below 1,024. -/
def decodeRequest5 (classId : UInt32) (encWords : Array UInt32) (literal : UInt64) :
    ReadM Request := do
  let magic ← u32
  unless magic == sliceMagic do fail s!"bad request magic {magic}"
  let ver ← u16
  unless ver == execWireVersion5 do
    fail s!"request wire version {ver}, expected {execWireVersion5}"
  let hdr ← u16
  unless hdr.toNat == requestHeaderBytes do fail s!"request header of {hdr} bytes"
  let target ← u32
  unless (arch5 target).isSome do fail s!"request target {target} is not a cdna5 target"
  let cls ← u32
  unless cls == classId do fail s!"request names class {cls}, call names {classId}"
  let flags ← u32
  let waveSize ← u8
  unless waveSize == 32 do fail s!"wave size {waveSize} (cdna5 is wave32)"
  let reserved0 ← u8
  let nwords ← u8
  unless nwords.toNat == encWords.size do
    fail s!"request names {nwords} encoding words, call passes {encWords.size}"
  let waveFlags ← u8
  unless waveFlags ≤ 1 do fail s!"wave flags {waveFlags}"
  let exec ← u64
  let vcc ← u64
  let vgprWriteMask ← u64
  let arithmeticFlags ← u64
  let pc ← u64
  let flatScratch ← u64
  let m0 ← u32
  let status ← u32
  let mode ← u32
  let trapsts ← u32
  let numSgprs ← u16
  let numVgprs ← u16
  let accumOffset ← u16
  unless accumOffset == 0 do fail s!"accum_vgpr_base {accumOffset} (cdna5 has no AccVGPRs)"
  let sgprsPerWf ← u16
  unless sgprsPerWf != 0 do fail "SGPR block (sgprs_per_wf) 0"
  let sharedApertureBase ← u64
  let sharedApertureLimit ← u64
  let privateApertureBase ← u64
  let privateApertureLimit ← u64
  let codeLoadBias ← u64
  let ldsBase ← u32
  let ldsSize ← u32
  let processId ← u32
  let wgId ← u32
  let waveSlot ← u32
  let scratchLaneSize ← u32
  let run ← u8
  unless run ≤ 9 do fail s!"run state {run}"
  let trapFlags ← u8
  unless trapFlags ≤ 15 do fail s!"trap flags {trapFlags}"
  let cuFlags ← u8
  unless cuFlags ≤ 7 do fail s!"CU flags {cuFlags}"
  let reserved2 ← u8
  let mut waitCounters := #[]
  for _ in [0:10] do
    waitCounters := waitCounters.push (← u8)
  let reserved3 ← u16
  let trapSavedStatus ← u32
  let sgprBase ← u32
  let vgprBase ← u32
  let shaderEngineId ← u32
  let shaderArrayCuId ← u32
  let cusPerShaderArray ← u32
  let shaderEngineCuCount ← u32
  let xccId ← u32
  let trapSavedExec ← u64
  let tba ← u64
  let tma ← u64
  let shaderCycles ← u64
  let realtime ← u64
  let nv ← u16
  let ns ← u16
  let reserved4 ← u32
  unless reserved0 == 0 && reserved2 == 0 && reserved3 == 0 && reserved4 == 0 do
    fail "reserved request header fields are not 0"
  unless cuFlags &&& 1 == 1 || xccId == 0 do fail s!"XCC id {xccId} without the XCC flag"
  unless nv.toNat ≤ maxBatchRegs && ns.toNat ≤ maxBatchRegs do
    fail s!"batch of {nv} vector and {ns} scalar registers"
  let flag (b : UInt8) (i : UInt8) : Bool := (b >>> i) &&& 1 == 1
  let vkeys ← keys16 nv.toNat vkeyOk5 "vector"
  let skeys ← keys16 ns.toNat (fun k => k % 2 == 0 || k < ttmpKey 16) "scalar"
  let vdata ← bitWords (nv.toNat * waveSize.toNat)
  let sdata ← bitWords ns.toNat
  expectEnd
  unless literal == 0 do fail s!"literal argument {literal} (cdna5 literals are encoding words)"
  return { target, classId, flags, waveSize := waveSize.toNat, inTrapHandler := waveFlags == 1,
           exec, vcc, vgprWriteMask, arithmeticFlags, pc, flatScratch, m0, status, mode, trapsts,
           numSgprs := numSgprs.toNat, numVgprs := numVgprs.toNat,
           accumOffset := accumOffset.toNat, sgprsPerWf := sgprsPerWf.toNat, sharedApertureBase,
           sharedApertureLimit, privateApertureBase, privateApertureLimit, codeLoadBias, ldsBase,
           ldsSize, processId, wgId, waveSlot, scratchLaneSize, run := run.toNat, waitCounters,
           trapSavedStatus, trapSavedExec, trapResumeExecEdited := flag trapFlags 0,
           selfHalted := flag trapFlags 1, debugHalted := flag trapFlags 2,
           interruptSent := flag trapFlags 3, sgprBase, vgprBase, shaderEngineId,
           shaderArrayCuId, cusPerShaderArray, shaderEngineCuCount,
           xccId := if flag cuFlags 0 then some xccId else none, tba, tma,
           multiwaveWorkgroup := flag cuFlags 1, trapDebugEnabled := flag cuFlags 2, shaderCycles,
           realtime, words := encWords, literal := none, vkeys, vdata, skeys, sdata }

/-- A cdna5 reply's VGPR names: the batch reply names a unified register `u ≥ 256` as AccVGPR
`u - 256` (`RjIsaFfi.Exec.vgprKind`, the cdna4 split); gfx1250 has no AccVGPRs, so it is physical
VGPR `u`. -/
def physicalKind (kind : UInt8) (index : UInt16) : UInt8 × UInt16 :=
  if kind == kAccVgpr then (kVgpr, index + 256) else (kind, index)

/-- The reply with every AccVGPR name turned into its physical VGPR (`physicalKind`). -/
def physicalReply (r : Reply) : Reply :=
  { r with
    writes := r.writes.map fun w =>
      let (kind, index) := physicalKind w.kind w.index
      { w with kind, index }
    allowances := r.allowances.map fun a =>
      let (kind, index) := physicalKind a.kind a.index
      { a with kind, index } }

/-- A version 5 reply: version 4's encoding (`encodeReply`) of the physical reply, with version 5
in its version field (bytes 4..5). -/
def encodeReply5 (classId : UInt32) (r : Reply) : ByteArray :=
  let b := encodeReply classId (physicalReply r)
  (b.set! 4 execWireVersion5.toUInt8).set! 5 (execWireVersion5 >>> 8).toUInt8

-- The version field of a version 5 reply.
#guard (encodeReply5 7 { status := .notCovered }).extract 0 8 ==
  ⟨#[0x52, 0x4A, 0x52, 0x50, 5, 0, 40, 0]⟩
-- AccVGPR 3 of the batch reply is physical VGPR 259.
#guard physicalKind kAccVgpr 3 == (kVgpr, 259) && physicalKind kVgpr 3 == (kVgpr, 3)

end RjIsaFfi.Cdna5Wire
