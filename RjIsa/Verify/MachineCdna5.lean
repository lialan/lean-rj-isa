-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Isa
import RjIsa.Machine.IsaDispatch

/-!
# The gfx1250 machine: smoke runs

gfx1250 programs (words from `llvm-mc -mcpu=gfx1250`) run on the one-wave machine of
`Isa.cdna5` from a flat executable image, a `WaveConfig.gfx1250Full` wave (wave32, 1,024 VGPRs):

* a counted loop (`s_add_co_u32`, `s_cmp_lg_u32`, `s_cbranch_scc1`), wave32 VALU, a VGPR-MSB bank
  switch (`s_set_vgpr_msb 0x40`: the destination in bank 1), the setreg hazard
  (`s_setreg_imm32_b32` to MODE drops the next `s_set_vgpr_msb`), `s_endpgm`;
* an ALU exception under the TRAP_CTRL enables (`v_mul_f32` overflowing): the offer is recorded and
  the PC advances (P149);
* `s_trap` with a handler: the trap entry at TBA; `s_set_pc_i64` to 0 ends the wave (U108);
  `s_code_end` without a handler cancels the dispatch;
* a pending memory trap delivered before the next fetch (`Machine.Cdna5.preIssue`): after the
  counters drain, into the handler, or, unmaskable without one, the aperture and execution-failure
  offers and the cancel;
* the counters gfx1250 adds (ASYNCcnt, TENSORcnt, KMcnt) released from outside the machine resume
  a wave waiting on them;
* the shared static ISA diagnostics (P153): `MISALIGNED_SCALAR_DATA` once per instruction, the
  family copies (`V_DOT4_I32_IU8`) once, and no class in both sets;
* several waves on one CU (`Isa.cdna5.runCu`) and a dispatch over two CUs (`Isa.cdna5.runDispatch`);
* the CU values of `Inputs.cuValues` reach `s_get_shader_cycles_u64` and `s_sendmsg_rtn_b64`;
* memory classes through `Mem.Cdna5.Issue` (`Machine.Cdna5.memIssue`, `retryStep`): an SMEM load,
  the same load retried after an `unavailable` access, an LDS store and load, and a misaligned DS
  atomic (`ds_memviol`) whose pending memory trap is delivered at the next issue (P167);
* `MISALIGNED_SCALAR_DATA` (P153) at the memory boundary (`Mem.Cdna5.Issue.issueWithEvents`) for
  a misaligned `s_load_b64`, and none for an aligned one;
* VGLOBAL and VFLAT (a global load, store, async store from the LDS, a FLAT load) and the
  memory classes being exactly the classes with a memory body;
* the tensor DMA (`Machine.Cdna5.tensorIssue`, `retryStep`): `tensor_load_to_lds` of a dense 2D
  tile into the LDS, completed at issue and resumed after an `unavailable` access (TENSORcnt held
  in the tensor DMA pipeline, then released), and a NULL descriptor.
-/

namespace RjIsa.Verify.MachineCdna5

open RjIsa.Exec RjIsa.Mem RjIsa.Machine

def cfg : WaveConfig := WaveConfig.gfx1250Full

/-- Byte `o` of a code image (little-endian words). -/
def codeByte (code : Array (BitVec 32)) (o : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((code.getD (o / 4) 0).toNat >>> (8 * (o % 4)))

/-- The code at `base`, zero elsewhere, in one executable page over the address space. -/
def image (base : Nat) (code : Array (BitVec 32)) : MemSys :=
  { vm := { layout := { runs := [{ base := 0, pages := 1, perm := { executable := true } }],
                        pageBytes := 2 ^ 64, codePages := [0] },
            mem := { init := fun a =>
              if base ≤ a ∧ a < base + 4 * code.size then codeByte code (a - base) else 0 } },
    lds := #[] }

/-- The machine at `pc` on `code` at `base`. -/
def start (base : Nat) (code : Array (BitVec 32)) (pc : Nat := base)
    (f : WaveState cfg → WaveState cfg := id) : Isa.cdna5.State cfg :=
  { slot := { wave := f (WaveState.dispatchRaw cfg {} (BitVec.ofNat 64 pc)) },
    cu := { mem := image base code } }

/-- Run at most `n` steps. -/
def runN (st : Isa.cdna5.State cfg) (n : Nat := 64) :
    Isa.cdna5.State cfg × RunEnd × Array StepRec :=
  Isa.cdna5.run Isa.cdna5.table {} n st #[]

def vgpr (st : Isa.cdna5.State cfg) (r l : Nat) : BitVec 32 := st.slot.wave.readCell (.vgpr r l)
def sgpr (st : Isa.cdna5.State cfg) (r : Nat) : BitVec 32 := st.slot.wave.readCell (.sgpr r)

def halted : RunEnd → Bool
  | .status .halted => true
  | _ => false

def cancelled : RunEnd → Bool
  | .status (.cancelled _) => true
  | _ => false

/-! ## Loop, wave32, banks, setreg hazard -/

def loopCode : Array (BitVec 32) :=
  #[0xbe800085, -- s_mov_b32 s0, 5
    0xbe810080, -- s_mov_b32 s1, 0
    0x7e000287, -- v_mov_b32 v0, 7
    0x4a020100, -- v_add_nc_u32 v1, v0, v0
    0x80018101, -- s_add_co_u32 s1, s1, 1
    0xbf070001, -- s_cmp_lg_u32 s1, s0
    0xbfa2fffd, -- s_cbranch_scc1 -3
    0xbf860040, -- s_set_vgpr_msb 0x40 (vdst bank 1)
    0x7e040301, -- v_mov_b32 v2, v1 -> v258
    0xbf860000, -- s_set_vgpr_msb 0
    0xb9800001, 0x00000000, -- s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 0, 1), 0
    0xbf860001, -- s_set_vgpr_msb 1 (dropped: the setreg armed the latch)
    0x7e060289, -- v_mov_b32 v3, 9 (bank 0)
    0xbfb00000] -- s_endpgm

def loopRun := runN (start 0x1000 loopCode)

#guard halted loopRun.2.1
#guard sgpr loopRun.1 0 == 5 && sgpr loopRun.1 1 == 5
#guard (List.range 32).all fun l => vgpr loopRun.1 1 l == 14 && vgpr loopRun.1 258 l == 14
#guard (List.range 32).all fun l => vgpr loopRun.1 2 l == 0 && vgpr loopRun.1 3 l == 9
#guard (List.range 32).all fun l => vgpr loopRun.1 259 l == 0
-- 4 + 5 * 3 + 7 instructions reach execution; every step returned true but the last.
#guard loopRun.1.slot.obs.executed.size == 26
#guard loopRun.2.2.size == 26
#guard loopRun.1.slot.obs.executed[6]!.2.2 == "s_cbranch_scc1"

/-! ## ALU exception offer (P149) -/

/-- Every lane of VGPR `r` holds `v`. -/
def fill (r : Nat) (v : BitVec 32) (s : WaveState cfg) : WaveState cfg :=
  (List.range 32).foldl (fun s l => s.writeCell (.vgpr r l) v) s

def excpCode : Array (BitVec 32) :=
  #[0x10020100, -- v_mul_f32 v1, v0, v0 (v0 = MAX_FLOAT: overflow, inexact)
    0xbfb00000] -- s_endpgm

/-- The wave with v0 = MAX_FLOAT and TRAP_CTRL holding `en`. -/
def excpWave (en : BitVec 32) (s : WaveState cfg) : WaveState cfg :=
  fill 0 0x7f7fffff { s with ext := { s.ext with gfx12TrapCtrl := en } }

def excpRun := runN (start 0x2000 excpCode (f := excpWave 0x7F))

-- The causes (TRAPSTS.EXCP overflow | inexact) are offered once, the PC advances to s_endpgm.
#guard halted excpRun.2.1
#guard excpRun.1.slot.obs.aluExceptions == #[0x28]
#guard excpRun.1.slot.wave.trapsts == 0x28 && excpRun.1.slot.obs.trapEntries == 0
#guard excpRun.1.slot.obs.executed.size == 2
#guard (List.range 32).all fun l => vgpr excpRun.1 1 l == 0x7f800000

-- Without the enables, nothing is offered.
#guard (runN (start 0x2000 excpCode (f := excpWave 0))).1.slot.obs.aluExceptions.size == 0

/-! ## Traps and PC writes -/

def trapCode : Array (BitVec 32) :=
  #[0xbf900002, -- s_trap 2
    0xbfb00000] -- s_endpgm

def trapRun := runN (start 0x3000 trapCode (f := fun s =>
  { s with cu := { s.cu with tba := 0x3004 } })) 2

#guard trapRun.1.slot.obs.trapEntries == 1
#guard halted trapRun.2.1 && trapRun.1.slot.wave.trap.inTrapHandler

-- No handler: `s_trap` only advances the PC.
#guard (runN (start 0x3000 trapCode)).1.slot.obs.trapEntries == 0
#guard halted (runN (start 0x3000 trapCode)).2.1

def nullPcCode : Array (BitVec 32) :=
  #[0xbe804802, -- s_set_pc_i64 s[2:3] (= 0)
    0xbfb00000]

#guard halted (runN (start 0x4000 nullPcCode)).2.1
#guard (runN (start 0x4000 nullPcCode)).1.slot.wave.pc == 0x4000

def codeEndCode : Array (BitVec 32) := #[0xbf9f0000] -- s_code_end

#guard cancelled (runN (start 0x5000 codeEndCode)).2.1
#guard (runN (start 0x5000 codeEndCode)).1.slot.wave.execError == some .illegalInstruction

/-! ## A pending memory trap (P167) -/

/-- `s_endpgm` at 0x6000 with a memory trap pending (`p`), TBA `tba`, `kmcnt` outstanding. -/
def trapPending (p : MemoryTrapDelivery) (tba : BitVec 64) (km : BitVec 8 := 0) :
    Isa.cdna5.State cfg :=
  start 0x6000 #[0xbfb00000, 0xbfb00000] (f := fun s =>
    { s with trap := { s.trap with pendingMemoryTrap := p }, cu := { s.cu with tba },
             wait := { s.wait with kmcnt := km, lgkmcnt := km } })

-- Unmaskable without a handler: the aperture and execution-failure offers, the dispatch cancelled
-- at the instruction (which never issues).
#guard cancelled (runN (trapPending .unmaskable 0)).2.1
#guard (runN (trapPending .unmaskable 0)).1.slot.obs.apertureViolations == 1
#guard (runN (trapPending .unmaskable 0)).1.slot.obs.executionFailures == 1
#guard (runN (trapPending .unmaskable 0)).1.slot.obs.executed.size == 0
#guard (runN (trapPending .unmaskable 0)).1.slot.wave.pc == 0x6000

-- With a handler: the trap entry (trap id 0) at the instruction's PC, no longer pending.
#guard (runN (trapPending .unmaskable 0x6004) 1).1.slot.obs.trapEntries == 1
#guard (runN (trapPending .unmaskable 0x6004) 1).1.slot.wave.pc == 0x6004
#guard (runN (trapPending .unmaskable 0x6004) 1).1.slot.wave.trap.pendingMemoryTrap ==
  .none
#guard halted (runN (trapPending .unmaskable 0x6004)).2.1

-- A maskable one without a handler is dropped and the instruction issues.
#guard halted (runN (trapPending .trapShaderOnly 0)).2.1
#guard (runN (trapPending .trapShaderOnly 0)).1.slot.obs.executed.size == 1

-- Outstanding counters first: the wave waits for all of them; KMcnt released at step 3.
def kmRelease : Inputs := { releases := fun n => if n = 3 then [.kmcnt] else [] }

def kmRun (n : Nat) := Isa.cdna5.run Isa.cdna5.table kmRelease n (trapPending .unmaskable 0 1) #[]

#guard (kmRun 3).1.slot.wave.run == .waitcnt
#guard (kmRun 3).1.slot.obs.apertureViolations == 0
#guard cancelled (kmRun 8).2.1

/-! ## ASYNCcnt, TENSORcnt, KMcnt released from outside -/

/-- `s_wait_<cnt> 0` (`w`), `v_mov_b32 v0, 1`, `s_endpgm` with one `t` outstanding, released
before step 4. -/
def waitRun (t : WaitCounterType) (w : BitVec 32) : Isa.cdna5.State cfg × RunEnd × Array StepRec :=
  let st := start 0x7000 #[w, 0x7e000281, 0xbfb00000] (f := fun s =>
    { s with wait := s.wait.increment t })
  Isa.cdna5.run Isa.cdna5.table { releases := fun n => if n = 4 then [t] else [] } 16 st #[]

#guard [(WaitCounterType.asynccnt, (0xbfca0000 : BitVec 32)), (.tensorcnt, 0xbfcb0000),
    (.kmcnt, 0xbfc70000)].all fun (t, w) =>
  let r := waitRun t w
  halted r.2.1 && r.1.slot.wave.wait.empty && vgpr r.1 0 0 == 1 &&
    -- steps 1-3 wait (WAITCNT), step 4 releases and issues `v_mov_b32`, step 5 `s_endpgm`
    r.2.2.size == 6 && r.2.2[1]?.any (·.run == .state .waitcnt) &&
    r.2.2[3]?.any (·.run == .state .waitcnt)

/-! ## Static ISA diagnostics (P153) -/

/-- The undefined-behavior reports of one issue of `w` at PC 0 (`["gap"]` on a gap). -/
def ubReports (w : Array (BitVec 32)) : List String :=
  match RjIsa.Step.Cdna5.issueWords cfg w (WaveState.dispatchRaw cfg {} 0) with
  | .done _ fx _ => fx.events.filterMap fun | .undefinedBehavior r => some r | _ => none
  | .gap _ => ["gap"]

-- `s_mov_b64` with an odd destination or source tuple: one report; aligned: none.
#guard ubReports #[0xbe810104] == [RjIsa.Step.Cdna5.misalignedReason]
#guard ubReports #[0xbe820105] == [RjIsa.Step.Cdna5.misalignedReason]
#guard ubReports #[0xbe820104] == []
-- `V_DOT4_I32_IU8` with NEG_LO[2]: the VFP body's report, once (the shared step adds none).
#guard ubReports #[0xcc164000, 0x9c0e0501] == [Glue.Cdna5.Wmma.iuModifiers]
#guard ubReports #[0xcc164000, 0x1c0e0501] == []

-- The SMEM loads (their forms come with the memory families): SDATA and SBASE alignment.
#guard RjIsa.Step.Cdna5.staticUb { cls := 264, words := #[0xf40020c0, 0xf8000000] } ==
  [.undefinedBehavior RjIsa.Step.Cdna5.misalignedReason] -- s_load_b64 s[3:4]
#guard RjIsa.Step.Cdna5.staticUb { cls := 264, words := #[0xf4002080, 0xf8000000] } == []
#guard RjIsa.Step.Cdna5.staticUb { cls := 273, words := #[0xf4020081, 0xf8000000] } ==
  [.undefinedBehavior RjIsa.Step.Cdna5.misalignedReason] -- s_buffer_load_b32, SBASE s[2:5]
#guard RjIsa.Step.Cdna5.staticUb { cls := 273, words := #[0xf4020082, 0xf8000000] } == []
-- A tuple that reaches VCC is not checked (`sdata + n <= 106`).
#guard RjIsa.Step.Cdna5.staticUb { cls := 265, words := #[0xf4000000 ||| (103 <<< 6), 0] } == []

-- No class reports a static diagnostic twice: the shared step's classes are SALU (`S_MOV_B64`)
-- and SMEM, none of the families whose bodies report theirs (VFP, WMMA, VOPD).
#guard RjIsa.Step.Cdna5.misalignedClasses.all fun k =>
  !Exec.Families.Cdna5.Vfp.classes.contains k && !Exec.Families.Cdna5.Wmma.classes.contains k &&
    !Exec.Families.Cdna5.Vopd.classes.contains k
#guard RjIsa.Step.Cdna5.misalignedClasses.all fun k =>
  k == 2 || (Decode.Cdna5.clsOf k).fam == .smem
#guard RjIsa.Step.Cdna5.misalignedReason != Glue.Cdna5.Wmma.iuModifiers &&
  RjIsa.Step.Cdna5.misalignedReason != Glue.Cdna5.Vopd.invalidReason

/-! ## Several waves -/

/-- Wave `k` of a two-wave workgroup: an `s4`-trip loop counting `s1` up to `s4`, then
`v1 = s1`. -/
def mwCode : Array (BitVec 32) :=
  #[0xbe810080, -- s_mov_b32 s1, 0
    0x80018101, -- s_add_co_u32 s1, s1, 1
    0xbf070401, -- s_cmp_lg_u32 s1, s4
    0xbfa2fffd, -- s_cbranch_scc1 -3
    0x7e020201, -- v_mov_b32 v1, s1
    0xbfb00000] -- s_endpgm

def mwWave (k : Nat) : WaveState cfg :=
  let s := WaveState.dispatchRaw cfg { slot := k } 0x8000
  s.writeCell (.sgpr 4) (BitVec.ofNat 32 (3 + 2 * k))

def cuRun : Isa.cdna5.CuState cfg × CuEnd × Array (Nat × Nat × Status) :=
  Isa.cdna5.runCu Isa.cdna5.table {} (fun _ => false) 64
    { slots := #[some { wave := mwWave 0 }, some { wave := mwWave 1 }],
      cu := { mem := image 0x8000 mwCode } }
    #[]

#guard match cuRun.2.1 with | .done => true | _ => false
#guard (cuRun.1.slot? 0).any fun sl => sl.wave.readCell (.vgpr 1 0) == 3
#guard (cuRun.1.slot? 1).any fun sl => sl.wave.readCell (.vgpr 1 31) == 5
-- Both waves issue every step in slot order: wave 0 (3 iterations) ends two loop trips before
-- wave 1 (5 iterations).
#guard cuRun.2.2.map (fun (n, i, _) => (n, i)) == #[(11, 0), (17, 1)]

/-- The two waves on two CUs of one dispatch. -/
def dispatchRun : Isa.cdna5.DState cfg × DEnd :=
  let seeds : Array (Seed cfg) := #[{ cu := 0, slot := 0, wave := mwWave 0 },
    { cu := 1, slot := 0, wave := mwWave 1 }]
  Isa.cdna5.runDispatch Isa.cdna5.table {} seeds (Sched.placeAll 2) 0 4
    (DStateOf.init 2 1 (fun _ => #[]) (image 0x8000 mwCode).vm)

#guard match dispatchRun.2 with | .completed => true | _ => false
#guard dispatchRun.1.retired.size == 2
#guard dispatchRun.1.retired.all fun r =>
  r.final.wave.readCell (.vgpr 1 0) == BitVec.ofNat 32 (3 + 2 * r.seed)

/-! ## CU inputs -/

/-- `s_get_shader_cycles_u64 s[2:3]`, `s_sendmsg_rtn_b64 s[4:5], GET_DOORBELL`,
`s_sendmsg_rtn_b64 s[6:7], GET_REALTIME`, `s_endpgm`, with CU values `v` from step 1 on. -/
def cuRunOf (v : Option Exec.Cdna5.CuInputs) : Isa.cdna5.State cfg × RunEnd × Array StepRec :=
  Isa.cdna5.run Isa.cdna5.table { cuValues := fun n _ => if n = 0 then none else v } 8
    (start 0x9000 #[0xbe820600, 0xbe844d80, 0xbe864d83, 0xbfb00000]) #[]

def cuVals : Exec.Cdna5.CuInputs := { globalTime := 0x1234, doorbell := 0x77, realtimeNs := 99 }

/-- A 64-bit SGPR pair. -/
def sgpr64 (st : Isa.cdna5.State cfg) (r : Nat) : BitVec 64 := sgpr st (r + 1) ++ sgpr st r

-- Step 0 (`s_get_shader_cycles_u64`) takes the defaults; steps 1 and 2 read the values.
#guard halted (cuRunOf (some cuVals)).2.1
#guard sgpr64 (cuRunOf (some cuVals)).1 2 == 0
#guard sgpr64 (cuRunOf (some cuVals)).1 4 == 0x77
#guard sgpr64 (cuRunOf (some cuVals)).1 6 == 99
-- Without values: the recorder's CU (no resolver: 0xbad; model time 0).
#guard sgpr64 (cuRunOf none).1 4 == 0xbad
#guard sgpr64 (cuRunOf none).1 6 == 0
-- With values at step 0: the engine's global time.
#guard sgpr64 (Isa.cdna5.run Isa.cdna5.table { cuValues := fun _ _ => some cuVals } 4
    (start 0x9000 #[0xbe820600, 0xbfb00000]) #[]).1 2 == 0x1234

/-! ## Memory -/

/-- `s_load_b32 s4, s[0:1], 0x40`, `s_wait_kmcnt 0`, `s_endpgm`. -/
def smemCode : Array (BitVec 32) := #[0xf4000100, 0xf8000040, 0xbfc70000, 0xbfb00000]

/-- Code at `base` in the code page 0 and 0xdeadbeef at 0x1_0000_0040 in the data page 1
(2^32-byte pages; a code-page read is a fetch, which takes no injected outcome). -/
def dataImage (base : Nat) (code : Array (BitVec 32)) : MemSys :=
  { vm := { layout := { runs := [{ base := 0, pages := 2, perm := { executable := true } }],
                        pageBytes := 2 ^ 32, codePages := [0] },
            mem := { init := fun a =>
              if base ≤ a ∧ a < base + 4 * code.size then codeByte code (a - base)
              else if 0x100000040 ≤ a ∧ a < 0x100000044 then codeByte #[0xdeadbeef] (a - 0x100000040)
              else 0 } },
    lds := #[] }

/-- The SMEM load at 0xa000 (`s[0:1]` = 0x1_0000_0000) with the data access outcomes `script`. -/
def smemRun (script : Nat → VmOutcome := fun _ => .complete) :=
  let m := dataImage 0xa000 smemCode
  runN { slot := { wave := (WaveState.dispatchRaw cfg {} 0xa000).writeCell (.sgpr 1) 1 },
         cu := { mem := { m with vm := { m.vm with script } } } }

#guard halted (smemRun).2.1
#guard sgpr (smemRun).1 4 == 0xdeadbeef
#guard (smemRun).2.2.size == 3

-- The first access `unavailable`: the wave waits in VM_RETRY, the next step's retry completes it
-- and the wave issues `s_wait_kmcnt` in the same step.
def smemRetry := smemRun fun n => if n = 0 then .unavailable else .complete

#guard halted smemRetry.2.1
#guard sgpr smemRetry.1 4 == 0xdeadbeef
#guard smemRetry.1.cu.mem.vm.index == 2
#guard smemRetry.2.2[0]?.any (·.run == .state .vmRetry)
#guard smemRetry.2.2.size == 3

/-- The memory boundary (`Mem.Cdna5.Issue.issueWithEvents`) on the SMEM load `w` at 0xa000
(`s[0:1]` = 0x1_0000_0000): its undefined-behavior reports and the loaded `s[3:4]` / `s[2:3]`
(`none` on a gap). -/
def smemUb (w : Array (BitVec 32)) (r : Nat) : Option (List String × BitVec 32) :=
  let s := (WaveState.dispatchRaw cfg {} 0xa000).writeCell (.sgpr 1) 1
  match Mem.Cdna5.Issue.issueWithEvents cfg Isa.cdna5.table 4 s (dataImage 0xa000 w) with
  | .ok (d, _) =>
    some (d.fx.events.filterMap (fun | .undefinedBehavior u => some u | _ => none),
      d.post.readCell (.sgpr r))
  | .error _ => none

-- P153 at the memory boundary: `s_load_b64 s[3:4], s[0:1], 0x40` reports MISALIGNED_SCALAR_DATA
-- once and loads; `s_load_b64 s[2:3]` reports none.
#guard smemUb #[0xf40020c0, 0xf8000040] 3 == some ([RjIsa.Step.Cdna5.misalignedReason], 0xdeadbeef)
#guard smemUb #[0xf4002080, 0xf8000040] 2 == some ([], 0xdeadbeef)

/-- The machine at 0x`base` on `code` with 64 KiB of LDS, all of it the wave's allocation. -/
def startLds (base : Nat) (code : Array (BitVec 32))
    (f : WaveState cfg → WaveState cfg := id) : Isa.cdna5.State cfg :=
  let st := start base code (f := fun s => f { s with lds := { base := 0, size := 65536 } })
  { st with cu := { st.cu with mem := { st.cu.mem with lds := Array.replicate 65536 0 } } }

def dsCode : Array (BitVec 32) :=
  #[0x7e000288,             -- v_mov_b32 v0, 8
    0x7e020285,             -- v_mov_b32 v1, 5
    0xd8340000, 0x00000100, -- ds_store_b32 v0, v1
    0xd8d80000, 0x02000000, -- ds_load_b32 v2, v0
    0xbfc60000,             -- s_wait_dscnt 0
    0xbfb00000]             -- s_endpgm

def dsRun := runN (startLds 0xb000 dsCode)

#guard halted dsRun.2.1
#guard (List.range 32).all fun l => vgpr dsRun.1 2 l == 5
#guard dsRun.1.cu.mem.lds[8]! == 5

/-- A misaligned DS atomic (`ds_memviol`): no access, PC past it, an unmaskable memory trap
pending, delivered at the next issue (`s_endpgm` at 0xc010). -/
def memviolCode : Array (BitVec 32) :=
  #[0x7e000282,             -- v_mov_b32 v0, 2
    0x7e020285,             -- v_mov_b32 v1, 5
    0xd8000000, 0x00000100, -- ds_add_u32 v0, v1
    0xbfb00000]             -- s_endpgm

def memviolRun (tba : BitVec 64) :=
  runN (startLds 0xc000 memviolCode (f := fun s => { s with cu := { s.cu with tba } }))

-- No handler: the aperture and execution-failure offers, the dispatch cancelled at 0xc010.
#guard cancelled (memviolRun 0).2.1
#guard (memviolRun 0).1.slot.wave.pc == 0xc010
#guard (memviolRun 0).1.slot.obs.apertureViolations == 1
#guard (memviolRun 0).1.slot.obs.executionFailures == 1
#guard (memviolRun 0).1.slot.obs.executed.size == 3
#guard (memviolRun 0).1.cu.mem.lds[0]! == 0 && (memviolRun 0).1.cu.mem.lds[2]! == 0
-- A handler at 0xc010: the trap entry there, whose `s_endpgm` ends the wave.
#guard halted (memviolRun 0xc010).2.1
#guard (memviolRun 0xc010).1.slot.obs.trapEntries == 1
#guard (memviolRun 0xc010).1.slot.wave.trap.inTrapHandler
#guard (memviolRun 0xc010).1.slot.obs.apertureViolations == 0

/-- VGLOBAL and VFLAT (p8-mem2's forms) at 0xd000 with `v[0:1]` = 0x1_0000_0040 and the LDS
dword at 24 = 5: a global load, a store and its reload, an async store from the LDS (source `v5` +
the offset 16 = 24, its payload read at issue, `Pipe.ldsSourceData`) and its reload, and a FLAT
load (a `memAt` form: its body reads the scratch lane size from the state). -/
def globalCode : Array (BitVec 32) :=
  #[0x7e0002c0,                         -- v_mov_b32 v0, 64
    0x7e020281,                         -- v_mov_b32 v1, 1
    0x7e060287,                         -- v_mov_b32 v3, 7
    0x7e0a0288,                         -- v_mov_b32 v5, 8
    0xee05007c, 0x00000002, 0x00000000, -- global_load_b32 v2, v[0:1], off
    0xee06807c, 0x01800000, 0x00000800, -- global_store_b32 v[0:1], v3, off offset:8
    0xbfc10000,                         -- s_wait_storecnt 0
    0xee05007c, 0x00000004, 0x00000800, -- global_load_b32 v4, v[0:1], off offset:8
    0xee19007c, 0x02800000, 0x00001000, -- global_store_async_from_lds_b32 v[0:1], v5, off offset:16
    0xbfca0000,                         -- s_wait_asynccnt 0
    0xee05007c, 0x00000008, 0x00001000, -- global_load_b32 v8, v[0:1], off offset:16
    0xec05007c, 0x00000007, 0x00000000, -- flat_load_b32 v7, v[0:1]
    0xbfc00000,                         -- s_wait_loadcnt 0
    0xbfc60000,                         -- s_wait_dscnt 0
    0xbfb00000]                         -- s_endpgm

/-- 64 KiB of LDS, the dword at 24 = 5. -/
def globalLds : Array (BitVec 8) := Array.replicate 24 0 ++ #[5] ++ Array.replicate (65536 - 25) 0

def globalRun :=
  let m := dataImage 0xd000 globalCode
  runN { slot := { wave := { WaveState.dispatchRaw cfg {} 0xd000 with
                             lds := { base := 0, size := 65536 } } },
         cu := { mem := { m with lds := globalLds } } }

#guard halted globalRun.2.1
#guard (List.range 32).all fun l =>
  vgpr globalRun.1 2 l == 0xdeadbeef && vgpr globalRun.1 4 l == 7 && vgpr globalRun.1 8 l == 5 &&
    vgpr globalRun.1 7 l == 0xdeadbeef

/-- `tensor_load_to_lds s[0:3], s[4:11]`, `s_wait_tensorcnt 0`, `s_endpgm`. -/
def tensorCode : Array (BitVec 32) :=
  #[0xd0710001, 0x7c000000, 0x7c7c0400, 0xbfcb0000, 0xbfb00000]

-- A NULL descriptor (all-zero SGPRs, count 0) transfers nothing; the wave goes on.
#guard halted (runN (start 0xe000 tensorCode)).2.1

/-- The tensor DMA descriptor groups in `s[0:3]` and `s[4:11]`: a dense 4x2 tile of dwords over a
4x2 tensor, row stride 4, global 0x1_0000_0040, LDS offset 0x100 (`RjIsa.Verify.Cdna5Mem2.tq`'s
layout). -/
def tensorSgprs : List (BitVec 32) :=
  [1, 0x100, 0x40, 1, 0x00020000, 0x00040000, 0x00020000, 0x00040000, 2, 4, 0, 0]

/-- Code at `base` in the code page 0 and the bytes 0-31 at 0x1_0000_0040 in the data page 1. -/
def tensorImage (base : Nat) (code : Array (BitVec 32)) : MemSys :=
  { vm := { layout := { runs := [{ base := 0, pages := 2, perm := { executable := true } }],
                        pageBytes := 2 ^ 32, codePages := [0] },
            mem := { init := fun a =>
              if base ≤ a ∧ a < base + 4 * code.size then codeByte code (a - base)
              else if 0x100000040 ≤ a ∧ a < 0x100000060 then BitVec.ofNat 8 (a - 0x100000040)
              else 0 } },
    lds := #[] }

/-- The tensor load at 0xe000 with the descriptors, 64 KiB of LDS (the wave's window) and the data
access outcomes `script`. -/
def tensorStart (script : Nat → VmOutcome := fun _ => .complete) : Isa.cdna5.State cfg :=
  let m := tensorImage 0xe000 tensorCode
  let w := (List.range 12).foldl (fun (s : WaveState cfg) k => s.writeCell (.sgpr k)
    (tensorSgprs.getD k 0)) (WaveState.dispatchRaw cfg {} 0xe000)
  { slot := { wave := { w with lds := { base := 0, size := 65536 } } },
    cu := { mem := { m with vm := { m.vm with script }, lds := Array.replicate 65536 0 } } }

def tensorRun (script : Nat → VmOutcome := fun _ => .complete) := runN (tensorStart script)

/-- The tile in the LDS at 0x100 (bytes 0-31, in order), nothing around it. -/
def tileInLds (lds : Array (BitVec 8)) : Bool :=
  (List.range 32).all (fun k => lds[0x100 + k]! == BitVec.ofNat 8 k) && lds[0xff]! == 0 &&
    lds[0x120]! == 0

-- The transfer completes at issue: the tile in the LDS, TENSORcnt back to 0, three steps.
#guard halted (tensorRun).2.1
#guard tileInLds (tensorRun).1.cu.mem.lds
#guard (tensorRun).1.slot.wave.wait.empty
#guard (tensorRun).2.2.size == 3

-- The first access `unavailable`: the tensor DMA pipeline keeps the transfer (TENSORcnt held, the
-- wave in VM_RETRY), the next step resumes it from that element and the wave issues
-- `s_wait_tensorcnt` in the same step.
def tensorRetry := tensorRun fun n => if n = 0 then .unavailable else .complete

#guard halted tensorRetry.2.1
#guard tileInLds tensorRetry.1.cu.mem.lds
#guard tensorRetry.1.slot.wave.wait.empty
#guard tensorRetry.2.2[0]?.any (·.run == .state .vmRetry)
#guard tensorRetry.2.2.size == 3
-- After the first step the transfer is in the tensor DMA pipeline with TENSORcnt held.
#guard
  let st := (Isa.cdna5.step Isa.cdna5.table {}
    (tensorStart fun n => if n = 0 then .unavailable else .complete)).1
  st.slot.retained.any (fun r => Machine.Cdna5.pendTensor r.pending && r.tokens == [.tensorcnt]) &&
    !st.slot.wave.wait.empty && st.slot.wave.run == .vmRetry

/-- A class has a memory body (`Form.mem`, `Form.memAt`) in the cdna5 table. -/
def memBody (k : Nat) : Bool := (Exec.Table.forms5 k).any fun f => f.mem.isSome || f.memAt.isSome

-- The memory classes are exactly the classes with a memory body (every class id, 0-1622): every
-- request reaches the machine's memory issue (`memIssueAll`), and no memory class stops at a
-- missing body.
#guard (List.range 1623).all fun k => memBody k == Machine.Cdna5.isMemClass k
#guard ((List.range 1623).filter Machine.Cdna5.isMemClass).length == 372

end RjIsa.Verify.MachineCdna5
