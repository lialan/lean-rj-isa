-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Gen.Cdna4.Sctrl
import RjIsa.Exec.Hand.Cdna4.Sctrl.Branch
import RjIsa.Exec.Hand.Cdna4.Sctrl.Program
import RjIsa.Exec.Hand.Cdna4.Sctrl.Hwreg
import RjIsa.Exec.Hand.Cdna4.Sctrl.Memory

/-!
# Family U-SCTRL (plan §4 Phase 2): control and program state (setpc/swappc/call/rfe, getreg/setreg, set_gpr_idx, setvskip, waitcnt, barrier, sleep, endpgm, trap, sendmsg, memtime, nop, cache ops)

Owned by the U-SCTRL unit. `table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`);
`classes` lists exactly the ids `table` covers, all assigned to SCTRL in
`inventory/isa/cdna4/families.json` (`tools/inventory/families.py`). `RjIsa.Exec.Table` joins the families after the
pilot table and checks that the lists are disjoint and match the tables. Bodies and glue live in
their own modules (`RjIsa.Exec.Hand.Cdna4.*`, `RjIsa.Glue.*`) imported here; their per-class O1
budgets live in `tools/isarec/budgets/sctrl.json`.

All 59 SCTRL classes are covered: the four ExecSpec `noop` classes (74 `s_nop`, 94
`s_incperflevel`, 95 `s_decperflevel`, 96 `s_ttracedata`) are generated
(`RjIsa.Exec.Gen.Cdna4.Sctrl`, `tools/exec_gen/sctrl.py`), the other 55 are hand ports
(`RjIsa.Exec.Hand.Cdna4.Sctrl`). The SOP* encodings are SALU; SMEM, DS and MUBUF are neither
SALU nor VALU. No SCTRL class is VSKIP-affected (rocjitsu flags only the VALU encodings).
`s_trap` is the software trap and `s_setpc_b64`/`s_swappc_b64` the indirect PC writes the issue
step handles before the body (`RjIsa.Step.issue`).
-/

namespace RjIsa.Exec.Families.Sctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Exec.Hand.Cdna4.Sctrl

/-- A scalar control form. -/
def mk (name : String) (salu : Bool)
    (body : (c : WaveConfig) → Decode.DecodedInst → List Opnd → List Opnd → Body) : Form :=
  { name, isValu := false, isSalu := salu, vskip := false, body }

/-- A SOPP-style form on `SIMM16` and the instruction size. -/
def sopp (name : String) (body : Nat → Nat → Body) : Form :=
  mk name true fun _ i _ _ => body (fieldOf i "simm16") i.size

/-- A SOPP-style form that also needs the wave configuration. -/
def soppC (name : String) (body : WaveConfig → Nat → Nat → Body) : Form :=
  mk name true fun c i _ _ => body c (fieldOf i "simm16") i.size

/-- The hand-written forms. -/
def hand : Nat → Option Form
  | 29 => some { mk "s_setpc_b64" true fun c i srcs _ => sSetpcB64Sop1 c (opnd srcs 0) i.size
                 with indirectPc := true }
  | 30 => some { mk "s_swappc_b64" true fun c i srcs dsts =>
                   sSwappcB64Sop1 c (opnd dsts 0) (opnd srcs 0) i.size
                 with indirectPc := true }
  | 31 => some (mk "s_rfe_b64" true fun c i srcs _ => sRfeB64 c (opnd srcs 0) i.size)
  | 46 => some (mk "s_cbranch_join" true fun c i srcs _ => sCbranchJoinSop1 c (opnd srcs 0) i.size)
  | 48 => some (mk "s_set_gpr_idx_idx" true fun c _ srcs _ => sSetGprIdxIdxSop1 c (opnd srcs 0))
  | 70 => some (mk "s_setvskip" true fun c _ srcs _ => sSetvskipSopc c (opnd srcs 0) (opnd srcs 1))
  | 71 => some (mk "s_set_gpr_idx_on" true fun c _ srcs _ =>
                 sSetGprIdxOnSopc c (opnd srcs 0) (opnd srcs 1))
  | 75 => some (sopp "s_endpgm" fun _ _ => sEndpgm .normal)
  | 76 => some (sopp "s_branch" sBranchSopp)
  | 77 => some (sopp "s_wakeup" fun _ _ => sWakeupSopp)
  | 78 => some (sopp "s_cbranch_scc0" sCbranchScc0Sopp)
  | 79 => some (sopp "s_cbranch_scc1" sCbranchScc1Sopp)
  | 80 => some (soppC "s_cbranch_vccz" sCbranchVcczSopp)
  | 81 => some (soppC "s_cbranch_vccnz" sCbranchVccnzSopp)
  | 82 => some (soppC "s_cbranch_execz" sCbranchExeczSopp)
  | 83 => some (soppC "s_cbranch_execnz" sCbranchExecnzSopp)
  | 84 => some (sopp "s_barrier" fun _ _ => sBarrierSopp)
  | 85 => some (sopp "s_setkill" fun s _ => sSetkillSopp s)
  | 86 => some (sopp "s_waitcnt" fun s _ => sWaitcntSopp s)
  | 87 => some (sopp "s_sethalt" fun s _ => sSethaltSopp s)
  | 88 => some (sopp "s_sleep" fun s _ => sSleepSopp s)
  | 89 => some (sopp "s_setprio" fun s _ => sSetprioSopp s)
  | 90 => some (sopp "s_sendmsg" fun s _ => sSendmsgSopp s)
  | 91 => some (sopp "s_sendmsghalt" fun s _ => sSendmsghaltSopp s)
  | 92 => some { sopp "s_trap" fun _ _ => emptyBody with softwareTrap := true }
  | 93 => some (sopp "s_icache_inv" fun _ _ => sIcacheInvSopp)
  | 97 => some (sopp "s_cbranch_cdbgsys" sCbranchCdbgsysSopp)
  | 98 => some (sopp "s_cbranch_cdbguser" sCbranchCdbguserSopp)
  | 99 => some (sopp "s_cbranch_cdbgsys_or_user" sCbranchCdbgsysOrUserSopp)
  | 100 => some (sopp "s_cbranch_cdbgsys_and_user" sCbranchCdbgsysAndUserSopp)
  | 101 => some (sopp "s_endpgm_saved" fun _ _ => sEndpgm .saved)
  | 102 => some (sopp "s_set_gpr_idx_off" fun _ _ => sSetGprIdxOffSopp)
  | 103 => some (mk "s_set_gpr_idx_mode" true fun c _ srcs _ => sSetGprIdxModeSopp c (opnd srcs 0))
  | 104 => some (sopp "s_endpgm_ordered_ps_done" fun _ _ => sEndpgm .orderedPsDone)
  | 105 => some (sopp "s_set_valu_coexec_mode" fun _ _ => emptyBody)
  | 122 => some (mk "s_cbranch_i_fork" true fun c i srcs _ =>
                  sCbranchIForkSopk c (opnd srcs 0) (fieldOf i "simm16") i.size)
  | 123 => some (mk "s_getreg_b32" true fun c i _ dsts =>
                  sGetregB32Sopk c (fieldOf i "simm16") (opnd dsts 0))
  | 124 => some (mk "s_setreg_b32" true fun c i srcs _ => sSetreg c (fieldOf i "simm16") (opnd srcs 0))
  | 125 => some (mk "s_setreg_imm32_b32" true fun c i srcs _ =>
                  sSetreg c (fieldOf i "simm16") (opnd srcs 0))
  | 126 => some (mk "s_call_b64" true fun c i _ dsts =>
                  sCallB64Sopk c (opnd dsts 0) (fieldOf i "simm16") i.size)
  | 168 => some (mk "s_cbranch_g_fork" true fun c i srcs _ =>
                  sCbranchGForkSop2 c (opnd srcs 0) (opnd srcs 1) i.size)
  | 170 => some (mk "s_rfe_restore_b64" true fun c i srcs _ => sRfeB64 c (opnd srcs 0) i.size)
  | 202 => some (mk "s_dcache_inv" false fun _ _ _ _ => sDcacheInv)
  | 203 => some (mk "s_dcache_wb" false fun _ _ _ _ => sDcacheWb)
  | 204 => some (mk "s_dcache_inv_vol" false fun _ _ _ _ => sDcacheInv)
  | 205 => some (mk "s_dcache_wb_vol" false fun _ _ _ _ => sDcacheWb)
  | 206 => some (mk "s_memtime" false fun c i _ _ => sClockRead c false (fieldOf i "sdata"))
  | 207 => some (mk "s_memrealtime" false fun c i _ _ => sClockRead c true (fieldOf i "sdata"))
  | 208 => some (mk "s_atc_probe" false fun _ _ _ _ => emptyBody)
  | 209 => some (mk "s_atc_probe_buffer" false fun _ _ _ _ => emptyBody)
  | 210 => some (mk "s_dcache_discard" false fun c i _ _ => sDcacheDiscard c i 1)
  | 211 => some (mk "s_dcache_discard_x2" false fun c i _ _ => sDcacheDiscard c i 2)
  | 1248 => some (mk "ds_nop" false fun _ _ _ _ => emptyBody)
  | 1394 => some (mk "buffer_wbl2" false fun _ _ _ _ => bufferWbl2Mubuf)
  | 1395 => some (mk "buffer_inv" false fun _ i _ _ =>
                   bufferInvMubuf (fieldOf i "sc0") (fieldOf i "sc1"))
  | _ => none

/-- The generated forms (`RjIsa.Exec.Gen.Cdna4.Sctrl.forms`). -/
def generated (cls : Nat) : Option Form :=
  (Gen.Cdna4.Sctrl.forms.find? (·.1 == cls)).map fun (_, name, salu, b) =>
    mk name salu fun _ _ _ _ => b

/-- The forms of this family. -/
def table (cls : Nat) : Option Form :=
  match hand cls with
  | some f => some f
  | none => generated cls

/-- The class ids `table` covers. -/
def classes : List Nat :=
  [29, 30, 31, 46, 48, 70, 71] ++ (List.range 32).map (· + 74) ++
    [122, 123, 124, 125, 126, 168, 170] ++ (List.range 10).map (· + 202) ++ [1248, 1394, 1395]

-- 59 classes, the four `noop` classes generated and the others hand-written.
#guard classes.length == 59
#guard (Gen.Cdna4.Sctrl.forms.map (·.1)) == [74, 94, 95, 96]
#guard classes.all fun c => (hand c).isSome != (generated c).isSome
-- The issue step never skips a software trap under VSKIP, and no SCTRL class is VSKIP-affected.
#guard classes.all fun c => match table c with
  | some f => !f.vskip && !f.isValu && (f.softwareTrap → c == 92) && (f.indirectPc → c == 29 || c == 30)
  | none => false

end RjIsa.Exec.Families.Sctrl
