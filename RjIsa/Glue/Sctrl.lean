-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Types
import RjIsa.Operand.Access
import RjIsa.State.Hwreg

/-!
# Scalar control glue

Ports of the shared helpers the scalar control bodies (`RjIsa.Exec.Hand.Cdna4.Sctrl`) call, as
read programs over the operand layer:

* the PC: `wf.pc` as the `pcLo`/`pcHi` words, the branch target `pc + 4 + 4 * simm16`, the
  indirect target of `s_setpc_b64`/`s_cbranch_g_fork` (`kPcAddressMask`, the code-load-bias
  form), the sign-extended return address of `s_swappc_b64`/`s_call_b64`;
* raw scalar selectors (`scalar_operand_read.h`): `try_read_scalar_selector(64)` and
  `write_scalar_selector`, which name registers by an instruction field instead of an operand
  (`s_memtime` SDATA, the SMEM SBASE/SOFFSET);
* `smem_calculate_address` for the non-buffer SMEM opcodes (the cache discards);
* the CDNA branch stack (`branch_stack.h`): `cbranch_fork`, `cbranch_join`;
* the HWREG view: the wave and CU state `RjIsa.Hwreg` reads, gathered by reads, and the writes
  and events a `write_hwreg_field` result amounts to.

Bodies write the PC as the target minus the instruction size (`wf.pc = target - size_`); the
issue step adds the size (`RjIsa.Step.finish`, `docs/control.md`).
-/

namespace RjIsa.Operand

/-- `ScalarRegisterStorage`: the register file a raw scalar selector names. -/
inductive ScalarStorage where
  | sgpr | flatScratch | vcc | ttmp | m0 | exec | discard
  deriving DecidableEq, Repr

/-- `ScalarRegisterRange`: the storage, the first index in it and the width in dwords. -/
structure ScalarRange where
  storage : ScalarStorage
  index : Nat
  width : Nat
  deriving DecidableEq, Repr

end RjIsa.Operand

namespace RjIsa.Glue.Sctrl

open RjIsa.Operand RjIsa.Exec

/-! ## PC -/

/-- `wf.pc`, the two PC words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:26-29 @ e74d2436 -/
def pcP : Rd (BitVec 64) := do
  let lo ← getCell .pcLo
  let hi ← getCell .pcHi
  pure (pack hi lo)

/-- `wf.pc = v`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:26-29 @ e74d2436 -/
def setPcW (v : BitVec 64) : List Write := [.word .pcLo (lo32 v), .word .pcHi (hi32 v)]

/-- `wf.pc = target - size_`: the common PC advance then lands on `target`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:521 @ e74d2436 -/
def jumpW (target : BitVec 64) (size : Nat) : List Write := setPcW (target - BitVec.ofNat 64 size)

/-- `kPcAddressMask`: the 48 PC address bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:515 @ e74d2436 -/
def pcAddressMask : BitVec 64 := 0x0000FFFFFFFFFFFF

/-- `wf.pc + 4 + int16(simm16) * 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopp_exec.cpp:27-28 @ e74d2436 -/
def branchTarget (pc : BitVec 64) (simm16 : Nat) : BitVec 64 :=
  pc + 4 + (BitVec.ofNat 16 simm16).signExtend 64 * 4

/-- The return address of `s_swappc_b64`/`s_call_b64`: `(pc + size) & kPcAddressMask`, with bit 47
copied into the upper bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sopk_exec.cpp:341-345 @ e74d2436 -/
def returnAddress (pc : BitVec 64) (size : Nat) : BitVec 64 :=
  let next := (pc + BitVec.ofNat 64 size) &&& pcAddressMask
  if next.getLsbD 47 then next ||| ~~~pcAddressMask else next

/-- The target of an indirect PC write: the address bits of the source, or `code_load_bias +
int32(source)` for a source whose high word is `0x1FFFF` when the code-load bias is set.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop1_exec.cpp:516-520 @ e74d2436 -/
def indirectTarget (encoded bias : BitVec 64) : BitVec 64 :=
  if encoded >>> 32 == 0x1FFFF && bias != 0 then bias + (encoded.setWidth 32).signExtend 64
  else encoded &&& pcAddressMask

/-! ## Raw scalar selectors -/

/-- `scalar_register_for_selector`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:22-52 @ e74d2436 -/
def scalarRegisterForSelector (c : WaveConfig) (sel : Nat) : Option ScalarRange :=
  let f := c.family
  if f.usesLegacyFlatScratchSgprs && Sel.flatScratchLo ≤ sel && sel ≤ Sel.flatScratchHi then
    some ⟨.flatScratch, sel - Sel.flatScratchLo, 1⟩
  else if sel ≤ Sel.sgprLast then some ⟨.sgpr, sel, 1⟩
  else if sel ≤ Sel.vccHi then some ⟨.vcc, sel - Sel.vccLo, 1⟩
  else if sel ≤ Sel.ttmpLast then some ⟨.ttmp, sel - Sel.ttmpFirst, 1⟩
  else if scalarSelectorIsNull f sel then some ⟨.discard, 0, 1⟩
  else if sel == scalarM0Selector f then some ⟨.m0, 0, 1⟩
  else if Sel.execLo ≤ sel && sel ≤ Sel.execHi then some ⟨.exec, sel - Sel.execLo, 1⟩
  else none

/-- `resolve_scalar_storage_range`: every dword names consecutive storage of one register file,
SGPRs inside the rounded allocation and the wave's block; NULL covers any width.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:58-90 @ e74d2436 -/
def resolveScalarStorageRange (c : WaveConfig) (sel count : Nat) : Option ScalarRange :=
  if count == 0 || count > 255 then none else
  match scalarRegisterForSelector c sel with
  | none => none
  | some first =>
    let first := { first with width := count }
    let consecutive := ((List.range count).drop 1).all fun o =>
      match scalarRegisterForSelector c (sel + o) with
      | some cur => cur.storage == first.storage && cur.index == first.index + o
      | none => false
    if first.storage == .sgpr && exceedsRoundedSgprAllocation c first.index count then none
    else if first.storage == .discard then some first
    else if !consecutive then none
    else if first.storage == .sgpr && !ownsSgpr c first.index count then none
    else some first

/-- `resolve_scalar_register_range`: a TTMP range without TTMP access is a discard.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:93-101 @ e74d2436 -/
def resolveScalarRegisterRangeP (c : WaveConfig) (sel count : Nat) : Rd (Option ScalarRange) :=
  match resolveScalarStorageRange c sel count with
  | none => pure none
  | some r =>
    if r.storage == .ttmp then do
      let ok ← shaderCanAccessTtmpP c
      pure (some (if ok then r else ⟨.discard, 0, r.width⟩))
    else pure (some r)

/-- `read_scalar_register`: one dword of a resolved range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:187-216 @ e74d2436 -/
def readScalarRegisterP (c : WaveConfig) (r : ScalarRange) (offset : Nat := 0) : Rd (BitVec 32) :=
  if offset ≥ r.width then pure 0 else
  let i := r.index + offset
  match r.storage with
  | .sgpr => readSgprP c i
  | .flatScratch => (fun v => if i == 0 then lo32 v else hi32 v) <$> flatScratchP c
  | .vcc => (fun v => if i == 0 then lo32 v else hi32 v) <$> vccRawP c
  | .ttmp => readTtmpP c i
  | .m0 => getCell .m0
  | .exec => (fun v => if i == 0 then lo32 v else hi32 v) <$> execRawP
  | .discard => pure 0

/-- `read_scalar_register64`: the first two dwords of a resolved range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:219-237 @ e74d2436 -/
def readScalarRegister64P (c : WaveConfig) (r : ScalarRange) : Rd (BitVec 64) :=
  if r.width < 2 then pure 0 else
  match r.storage with
  | .sgpr => readSgpr64P c r.index
  | .ttmp => readTtmp64P c r.index
  | .flatScratch => flatScratchP c
  | .vcc => vccRawP c
  | _ => do
    let lo ← readScalarRegisterP c r 0
    let hi ← readScalarRegisterP c r 1
    pure (pack hi lo)

/-- `try_read_scalar_selector`: `none` for a selector that does not resolve.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:263-270 @ e74d2436 -/
def tryReadScalarSelectorP (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 32)) := do
  match ← resolveScalarRegisterRangeP c sel 1 with
  | none => pure none
  | some r => some <$> readScalarRegisterP c r

/-- `try_read_scalar_selector64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:272-279 @ e74d2436 -/
def tryReadScalarSelector64P (c : WaveConfig) (sel : Nat) : Rd (Option (BitVec 64)) := do
  match ← resolveScalarRegisterRangeP c sel 2 with
  | none => pure none
  | some r => some <$> readScalarRegister64P c r

/-- `write_scalar_selector`: one dword through a raw selector; nothing for a selector that does
not resolve. A VCC or FLAT_SCRATCH word is written alone (`write_scalar_unobserved` rewrites the
pair with the other word unchanged), so two consecutive writes compose.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:284-309 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1781-1822 @ e74d2436 -/
def writeScalarSelectorP (c : WaveConfig) (sel : Nat) (v : BitVec 32) : Rd (List Write) := do
  match ← resolveScalarRegisterRangeP c sel 1 with
  | none => pure []
  | some r =>
    match r.storage with
    | .sgpr => pure (writeSgprW c r.index v)
    | .ttmp => writeTtmpP r.index v
    | .exec => pure [.word (if r.index == 0 then .execLo else .execHi) v]
    | .flatScratch => pure [.word (c.flatScratchCell (r.index != 0)) v]
    | .vcc => pure [.word (c.vccCell (r.index != 0)) v]
    | .m0 => pure (setM0W v)
    | .discard => pure []

/-! ## SMEM addresses -/

/-- `smem_is_scratch_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:98-100 @ e74d2436 -/
def smemIsScratchOp (op : Nat) : Bool := (5 ≤ op && op ≤ 7) || (21 ≤ op && op ≤ 23)

/-- `smem_calculate_address` with `check_negative_offset` (the cdna4 wrapper) for a non-buffer
opcode: SBASE pair (s0 when outside the rounded allocation) aligned to a dword, plus the signed
21-bit immediate and the SOFFSET (or OFFSET[6:0]) register, both aligned. `none` when a selector
does not resolve. A negative combined offset reports undefined behaviour.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/addr_calc_scalar.h:110-168 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/addr_calc.cpp:19-22 @ e74d2436 -/
def smemAddressP (c : WaveConfig) (i : Decode.DecodedInst) :
    Rd (Option (BitVec 64) × List Event) := do
  let f (n : String) := (i.fields.lookup n).getD 0
  let bs0 := f "sbase" * 2
  let bs := if bs0 ≤ Sel.sgprLast && exceedsRoundedSgprAllocation c bs0 2 then 0 else bs0
  match ← tryReadScalarSelector64P c bs with
  | none => pure (none, [])
  | some base =>
    let base := base &&& ~~~3#64
    let imm := f "imm" != 0
    let soe := f "soffset_en" != 0
    let instOff : BitVec 64 := if imm then (BitVec.ofNat 21 (f "offset")).signExtend 64 else 0
    let reg? ← if soe || !imm then
        tryReadScalarSelectorP c (if soe then f "soffset" else f "offset" % 128)
      else pure (some 0)
    match reg? with
    | none => pure (none, [])
    | some reg =>
      let regOff : BitVec 64 := reg.setWidth 64 * (if smemIsScratchOp (f "op") then 64 else 1)
      let ub := if instOff.toInt + (regOff.toNat : Int) < 0
        then [Event.undefinedBehavior "negative combined scalar-memory offset"] else []
      pure (some (base + (instOff &&& ~~~3#64) + (regOff &&& ~~~3#64)), ub)

/-! ## Branch stack -/

/-- `kBranchStackDepth`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:34 @ e74d2436 -/
def branchStackDepth : Nat := 6

/-- MODE.CSP (`cond_stack_ptr`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:689 @ e74d2436 -/
def cspOf (mode : BitVec 32) : Nat := ((mode &&& WaveState.modeCspMask) >>> WaveState.modeCspShift).toNat

/-- `set_cond_stack_ptr`: the low three bits of `csp` in MODE.CSP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:693-695 @ e74d2436 -/
def withCsp (mode : BitVec 32) (csp : BitVec 32) : BitVec 32 :=
  (mode &&& ~~~WaveState.modeCspMask) ||| (csp <<< WaveState.modeCspShift)

/-- The diagnostic of an entry outside the SGPR allocation (`check_branch_stack_entry_allocated`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:39-43 @ e74d2436 -/
def entryCheck (c : WaveConfig) (reg : Nat) : List Event :=
  if (RegAllocation.mk 0 c.numSgprs).contains reg 4 then []
  else [.undefinedBehavior "branch stack entry lies outside the wave's SGPR allocation"]

/-- `std::popcount` of a lane mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:127 @ e74d2436 -/
def popCount64 (x : BitVec 64) : Nat := (List.range 64).countP fun k => x.getLsbD k

/-- `fork_is_uniform`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:74-76 @ e74d2436 -/
def forkIsUniform (exec compare : BitVec 64) : Bool :=
  (compare &&& exec) == exec || (~~~compare &&& exec) == exec

/-- `push_branch_stack`: the entry `(lanes, resume)` at MODE.CSP (`s[4n..4n+3]`), then CSP + 1; a
failed SGPR write stops before CSP changes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:25-30 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:46-61 @ e74d2436 -/
def pushBranchStack (c : WaveConfig) (mode : BitVec 32) (lanes resume : BitVec 64) :
    List Write × List Event :=
  let csp := cspOf mode
  let deep := if csp ≥ branchStackDepth
    then [Event.undefinedBehavior "fork pushes past the six-entry branch stack"] else []
  let reg := csp * 4
  let ev := deep ++ entryCheck c reg
  if !ownsSgpr c reg 2 then ([], ev)
  else if !ownsSgpr c (reg + 2) 2 then (writeSgpr64W c reg lanes, ev)
  else (writeSgpr64W c reg lanes ++ writeSgpr64W c (reg + 2) resume ++
      [.word .mode (withCsp mode (BitVec.ofNat 32 (csp + 1)))], ev)

/-- `cbranch_fork`: a uniform fork changes nothing and continues at `target` when every active lane
passes (or none is active), else at `next`; a divergent fork runs the side with fewer lanes first
(ties to the passing side), pushes the other and sets EXEC. Returns the writes, the diagnostics
and the next PC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:115-135 @ e74d2436 -/
def cbranchForkP (c : WaveConfig) (compare target next : BitVec 64) :
    Rd (List Write × List Event × BitVec 64) := do
  let exec ← execRawP
  let mode ← getCell .mode
  let pass := compare &&& exec
  let fail := ~~~compare &&& exec
  if forkIsUniform exec compare then pure ([], [], if pass == exec then target else next)
  else
    let failFirst := popCount64 fail < popCount64 pass
    let (runL, runPc, waitL, waitPc) :=
      if failFirst then (fail, next, pass, target) else (pass, target, fail, next)
    let (ws, ev) := pushBranchStack c mode waitL waitPc
    pure (ws ++ writeExecW runL, ev, runPc)

/-- `cbranch_join`: at the saved CSP fall through; otherwise (diagnosing a CSP below the saved
value) pop the entry below CSP (CSP - 1, wrapped to three bits), set EXEC to its lanes and resume
there. Returns the writes, the diagnostics and the next PC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:64-71 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/branch_stack.h:144-157 @ e74d2436 -/
def cbranchJoinP (c : WaveConfig) (savedCsp : BitVec 32) (next : BitVec 64) :
    Rd (List Write × List Event × BitVec 64) := do
  let mode ← getCell .mode
  let csp := cspOf mode
  if csp == savedCsp.toNat then pure ([], [], next)
  else
    let below := if csp < savedCsp.toNat
      then [Event.undefinedBehavior "join finds MODE.CSP below its saved value"] else []
    let mode' := withCsp mode (BitVec.ofNat 32 csp - 1)
    let reg := cspOf mode' * 4
    let lanes ← readSgpr64P c reg
    let resume ← readSgpr64P c (reg + 2)
    pure ([.word .mode mode'] ++ writeExecW lanes, below ++ entryCheck c reg, resume)

/-! ## Trap return -/

/-- `return_from_trap` and the HALT handling of `s_rfe_b64`/`s_rfe_restore_b64` on CDNA (no
separate trap control): leave the handler (EXEC restored when the debugger edited it; STATUS.PRIV
cleared), then either keep the wave debug-halted (STATUS.HALT set by the handler) or drop a
stale self-halt latch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:528-551 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:171-191 @ e74d2436 -/
def returnFromTrapP (c : WaveConfig) : Rd (List Write × List Event) := do
  let status ← getCell .status
  let inTrap ← getFlag .inTrapHandler
  let edited ← getFlag (.trapField .resumeExecEdited)
  let savedExec ← get64 (.trapField .savedExec)
  let keepHalted := status.getLsbD WaveState.statusHaltBit
  let execW := if inTrap && edited then setExecW c savedExec else []
  let ws := execW ++ [.bits .status (WaveState.bitMask WaveState.statusPrivBit) 0]
  let ev := [Event.setInTrapHandler false] ++
    (if keepHalted then [.setDebugSingleStep false, .setDebugHalted true]
     else [.setSelfHalted false])
  pure (ws, ev)

/-! ## HWREG view -/

/-- The CU view (`CuView`) from its locations.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:529-533 @ e74d2436 -/
def cuViewP : Rd CuView := do
  let se ← get64 (.cu .shaderEngineId)
  let sa ← get64 (.cu .shaderArrayCuId)
  let cps ← get64 (.cu .cusPerShaderArray)
  let secc ← get64 (.cu .shaderEngineCuCount)
  let xp ← getFlag (.cu .xccPresent)
  let xid ← get64 (.cu .xccId)
  let tba ← get64 (.cu .tba)
  let tma ← get64 (.cu .tma)
  let mw ← getFlag (.cu .multiwaveWorkgroup)
  let dbg ← getFlag (.cu .trapDebugEnabled)
  let cyc ← get64 (.cu .shaderCycles)
  let rt ← get64 (.cu .realtime)
  pure { shaderEngineId := se.toNat, shaderArrayCuId := sa.toNat, cusPerShaderArray := cps.toNat,
         shaderEngineCuCount := secc.toNat, xccId := if xp then some xid.toNat else none,
         tba, tma, multiwaveWorkgroup := mw, trapDebugEnabled := dbg, shaderCycles := cyc,
         realtime := rt }

/-- The wave state `read_hwreg_field`/`write_hwreg_field` look at, from its locations: MODE,
STATUS, TRAPSTS, EXEC, VCC, the run state, the wait counters, the slot, the register and LDS
windows, the trap-handler flag and the self-halt latch. Everything else is the dispatch default.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:529-533 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:590-612 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:684-737 @ e74d2436 -/
def hwregViewP (c : WaveConfig) : Rd (WaveState c) := do
  let mode ← getCell .mode
  let status ← getCell .status
  let trapsts ← getCell .trapsts
  let elo ← getCell .execLo
  let ehi ← getCell .execHi
  let vlo ← getCell (c.vccCell false)
  let vhi ← getCell (c.vccCell true)
  let run ← get64 .run
  let vm ← get64 (.waitCounter 0)
  let lgkm ← get64 (.waitCounter 1)
  let exp ← get64 (.waitCounter 2)
  let slot ← get64 .waveSlot
  let sb ← get64 .sgprBase
  let vb ← get64 .vgprBase
  let lb ← get64 .ldsBase
  let ls ← get64 .ldsSize
  let inTrap ← getFlag .inTrapHandler
  let selfHalted ← getFlag (.trapField .selfHalted)
  let s0 := WaveState.dispatchRaw c { slot := slot.toNat, sgprBase := sb.toNat, vgprBase := vb.toNat } 0
  let s1 := { s0 with
    run := RunState.ofCode run.toNat
    wait := { vmcnt := vm.setWidth 8, lgkmcnt := lgkm.setWidth 8, expcnt := exp.setWidth 8 }
    lds := { base := lb.setWidth 32, size := ls.setWidth 32 }
    trap := { s0.trap with inTrapHandler := inTrap, selfHalted } }
  pure <| [(Cell.mode, mode), (.status, status), (.trapsts, trapsts), (.execLo, elo),
      (.execHi, ehi), (c.vccCell false, vlo), (c.vccCell true, vhi)].foldl
    (fun s (x, v) => s.writeCell x v) s1

/-- The effect of a `write_hwreg_field` outcome `t` on the view `s`: the changed MODE, STATUS and
TRAPSTS words, and the self-halt latch a STATUS write clears.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:757-761 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:771-775 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/hwreg.cpp:805-814 @ e74d2436 -/
def hwregDelta {c : WaveConfig} (s t : WaveState c) : List Write × List Event :=
  let w (x : Cell) := if t.readCell x == s.readCell x then [] else [Write.word x (t.readCell x)]
  (w .mode ++ w .status ++ w .trapsts,
   if t.trap.selfHalted == s.trap.selfHalted then [] else [.setSelfHalted t.trap.selfHalted])

end RjIsa.Glue.Sctrl
