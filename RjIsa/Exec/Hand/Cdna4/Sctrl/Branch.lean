-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Sctrl
import RjIsa.Glue.Diag

/-!
# SCTRL bodies: branches and PC writes (cdna4)

`s_branch`, the conditional branches on SCC, VCCZ, EXECZ and the debug STATUS bits,
`s_setpc_b64`, `s_swappc_b64`, `s_call_b64`, the trap returns `s_rfe_b64`/`s_rfe_restore_b64`
and the branch-stack forms `s_cbranch_g_fork`, `s_cbranch_i_fork`, `s_cbranch_join`.

Every body writes the PC as the target minus the instruction size (`size`, the decoded size in
bytes); a branch that is not taken writes nothing (`docs/control.md`).
-/

namespace RjIsa.Exec.Hand.Cdna4.Sctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Glue.Sctrl

/-- A relative branch on a condition: when taken, `wf.pc = wf.pc + 4 + int16(simm16) * 4 - size_`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:33-38 @ e74d2436 -/
def condBranch (taken : Rd Bool) (simm16 size : Nat) : Body := do
  if ← liftRd taken then
    let pc ← liftRd pcP
    return { writes := jumpW (branchTarget pc simm16) size }
  else return { writes := [] }

/-- `SBranchSopp::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:26-29 @ e74d2436 -/
def sBranchSopp (simm16 size : Nat) : Body := condBranch (pure true) simm16 size

/-- `SCbranchScc0Sopp::execute_impl`: taken when SCC is 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:33-38 @ e74d2436 -/
def sCbranchScc0Sopp (simm16 size : Nat) : Body := condBranch ((! ·) <$> sccP) simm16 size

/-- `SCbranchScc1Sopp::execute_impl`: taken when SCC is 1.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:40-45 @ e74d2436 -/
def sCbranchScc1Sopp (simm16 size : Nat) : Body := condBranch sccP simm16 size

/-- `SCbranchVcczSopp::execute_impl`: taken when the live VCC lanes are 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:47-53 @ e74d2436 -/
def sCbranchVcczSopp (c : WaveConfig) (simm16 size : Nat) : Body :=
  condBranch ((· == 0) <$> vccMaskP c) simm16 size

/-- `SCbranchVccnzSopp::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:55-61 @ e74d2436 -/
def sCbranchVccnzSopp (c : WaveConfig) (simm16 size : Nat) : Body :=
  condBranch ((· != 0) <$> vccMaskP c) simm16 size

/-- `SCbranchExeczSopp::execute_impl`: taken when no lane is active.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:63-68 @ e74d2436 -/
def sCbranchExeczSopp (c : WaveConfig) (simm16 size : Nat) : Body :=
  condBranch ((· == 0) <$> execMaskP c) simm16 size

/-- `SCbranchExecnzSopp::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:70-75 @ e74d2436 -/
def sCbranchExecnzSopp (c : WaveConfig) (simm16 size : Nat) : Body :=
  condBranch ((· != 0) <$> execMaskP c) simm16 size

/-- STATUS bits under a mask, compared with a value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:128-154 @ e74d2436 -/
def statusTest (mask : BitVec 32) (eq : Bool) (v : BitVec 32) : Rd Bool := do
  let st ← getCell .status
  pure ((st &&& mask == v) == eq)

/-- `SCbranchCdbgsysSopp::execute_impl`: taken when STATUS bit 21 is set.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:128-133 @ e74d2436 -/
def sCbranchCdbgsysSopp (simm16 size : Nat) : Body :=
  condBranch (statusTest (1#32 <<< 21) false 0) simm16 size

/-- `SCbranchCdbguserSopp::execute_impl`: taken when STATUS bit 20 is set.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:135-140 @ e74d2436 -/
def sCbranchCdbguserSopp (simm16 size : Nat) : Body :=
  condBranch (statusTest (1#32 <<< 20) false 0) simm16 size

/-- `SCbranchCdbgsysOrUserSopp::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:142-147 @ e74d2436 -/
def sCbranchCdbgsysOrUserSopp (simm16 size : Nat) : Body :=
  condBranch (statusTest (3#32 <<< 20) false 0) simm16 size

/-- `SCbranchCdbgsysAndUserSopp::execute_impl`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:149-154 @ e74d2436 -/
def sCbranchCdbgsysAndUserSopp (simm16 size : Nat) : Body :=
  condBranch (statusTest (3#32 <<< 20) true (3#32 <<< 20)) simm16 size

/-- `SSetpcB64Sop1::execute_impl`: jump to the source (`indirectTarget`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:514-522 @ e74d2436 -/
def sSetpcB64Sop1 (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) : Body := do
  let (enc, w) ← liftRd (readScalar64P c ssrc0)
  let ub ← liftRd (Glue.Diag.src64P c ssrc0)
  let bias ← liftRd (get64 .codeLoadBias)
  return { writes := w ++ jumpW (indirectTarget enc bias) size, events := ub }

/-- `SSwappcB64Sop1::execute_impl`: jump to the source and write the return address to `sdst`;
with a code-load bias a `0x1FFFF` source is relative to `pc + size - 20`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:524-537 @ e74d2436 -/
def sSwappcB64Sop1 (c : WaveConfig) (sdst ssrc0 : Opnd) (size : Nat) : Body := do
  let pc ← liftRd pcP
  let next := returnAddress pc size
  let (enc, w) ← liftRd (readScalar64P c ssrc0)
  let ub ← liftRd (Glue.Diag.src64P c ssrc0)
  let bias ← liftRd (get64 .codeLoadBias)
  let target := if enc >>> 32 == 0x1FFFF && bias != 0
    then pc + BitVec.ofNat 64 size - 20 + (enc.setWidth 32).signExtend 64
    else enc &&& pcAddressMask
  let ws ← liftRd (writeScalar64P c sdst next)
  let ubw ← liftRd (Glue.Diag.dst64P c sdst)
  return { writes := w ++ jumpW target size ++ ws, events := ub ++ ubw }

/-- `SCallB64Sopk::execute_impl`: write the return address to `sdst`, then branch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:340-349 @ e74d2436 -/
def sCallB64Sopk (c : WaveConfig) (sdst : Opnd) (simm16 size : Nat) : Body := do
  let pc ← liftRd pcP
  let ws ← liftRd (writeScalar64P c sdst (returnAddress pc size))
  let ubw ← liftRd (Glue.Diag.dst64P c sdst)
  return { writes := ws ++ jumpW (branchTarget pc simm16) size, events := ubw }

/-- `execute_s_rfe_b64_sop1` (and `_restore_b64_sop2`, which ignores `ssrc1`): jump to the
saved PC's address bits, then `returnFromTrapP`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:523-552 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:555-585 @ e74d2436 -/
def sRfeB64 (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) : Body := do
  let (saved, w) ← liftRd (readScalar64P c ssrc0)
  let ub ← liftRd (Glue.Diag.src64P c ssrc0)
  let (ws, ev) ← liftRd (returnFromTrapP c)
  return { writes := w ++ jumpW (saved &&& pcAddressMask) size ++ ws, events := ub ++ ev }

/-- `SCbranchGForkSop2::execute_impl`: fork on `ssrc0` to the indirect target `ssrc1`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop2_exec.cpp:837-846 @ e74d2436 -/
def sCbranchGForkSop2 (c : WaveConfig) (ssrc0 ssrc1 : Opnd) (size : Nat) : Body := do
  let (cmp, w0) ← liftRd (readScalar64P c ssrc0)
  let (enc, w1) ← liftRd (readScalar64P c ssrc1)
  let ub0 ← liftRd (Glue.Diag.src64P c ssrc0)
  let ub1 ← liftRd (Glue.Diag.src64P c ssrc1)
  let bias ← liftRd (get64 .codeLoadBias)
  let pc ← liftRd pcP
  let (ws, ev, npc) ← liftRd
    (cbranchForkP c cmp (indirectTarget enc bias) (pc + BitVec.ofNat 64 size))
  return { writes := w0 ++ w1 ++ ws ++ jumpW npc size, events := ub0 ++ ub1 ++ ev }

/-- `SCbranchIForkSopk::execute_impl`: fork on `sdst` to `pc + 4 + int16(simm16) * 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:302-307 @ e74d2436 -/
def sCbranchIForkSopk (c : WaveConfig) (sdst : Opnd) (simm16 size : Nat) : Body := do
  let (cmp, w) ← liftRd (readScalar64P c sdst)
  let ub ← liftRd (Glue.Diag.src64P c sdst)
  let pc ← liftRd pcP
  let (ws, ev, npc) ← liftRd
    (cbranchForkP c cmp (branchTarget pc simm16) (pc + BitVec.ofNat 64 size))
  return { writes := w ++ ws ++ jumpW npc size, events := ub ++ ev }

/-- `SCbranchJoinSop1::execute_impl`: join against the CSP saved in `ssrc0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:827-830 @ e74d2436 -/
def sCbranchJoinSop1 (c : WaveConfig) (ssrc0 : Opnd) (size : Nat) : Body := do
  let (saved, w) ← liftRd (readScalar32P c ssrc0)
  let pc ← liftRd pcP
  let (ws, ev, npc) ← liftRd (cbranchJoinP c saved (pc + BitVec.ofNat 64 size))
  return { writes := w ++ ws ++ jumpW npc size, events := ev }

end RjIsa.Exec.Hand.Cdna4.Sctrl
