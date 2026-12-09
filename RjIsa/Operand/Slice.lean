-- SPDX-License-Identifier: MIT
import RjIsa.State.Access

/-!
# Operand slice model

The execution model of plan §2.8 ("one execution model"), at the granularity of the operand
layer:

* `Loc` names every piece of wave state an operand access or an instruction body reads: a storage
  `Cell` or one of the non-register values the cdna4 bodies consult (`execspec.jsonl`: `lds_base`,
  `code_load_bias`, ...). `readLoc` is the projection of a full state onto one location.
* `Rd` is a read program: a tree of location reads ending in a value. `Rd.trace` lists the
  locations a run reads, `project` turns them into a `Slice` (an association list), and `run_congr`
  says a run depends on nothing else.
* `Write` is one architectural effect: a masked update of one cell (`(old & ~mask) | (v & mask)`,
  which covers whole-word, byte-window and lane-bit updates), an execution error, or the clearing
  of the error at instruction start. `applyWrites` applies a write list in order.
* `Eff` (`Rd (List Write)`) is an instruction-level effect program: all reads see the pre-state,
  and the returned writes are applied in native order (`exec`).
* `Prog` is a native-order program with interleaved reads and writes. `Prog.NoRaw` is the snapshot
  rule: no read observes a write of the same program. Under it, native execution equals reading
  the pre-state snapshot and applying the writes afterwards (`RjIsa.Verify.Operand`).

Wave-level reads (`execRawP`, `vccRawP`, `applyGprIdxP`, ...) and the implicit writers the bodies
use (`setExecW`, `setVccW`, `writeSccW`, ...) are defined here as programs and write lists.
-/

namespace RjIsa.Operand

open WaveState

/-! ## Locations -/

/-- Trap-handler state an instruction body reads (`trap_saved_status_`, `trap_saved_exec_`,
`trap_resume_exec_edited_`, `self_halted_`, `debug_halted_`, `trap_interrupt_sent_`). -/
inductive TrapField where
  | savedStatus | savedExec | resumeExecEdited | selfHalted | debugHalted | interruptSent
  deriving DecidableEq, Repr

/-- A value the CU supplies to the wave (`CuView`): topology, the trap handler of the wave's
process, the multiwave flag and the clocks. `xccPresent` is 1 when the CU reports an XCC id. -/
inductive CuField where
  | shaderEngineId | shaderArrayCuId | cusPerShaderArray | shaderEngineCuCount
  | xccPresent | xccId | tba | tma | multiwaveWorkgroup | trapDebugEnabled
  | shaderCycles | realtime
  deriving DecidableEq, Repr

/-- The code of a run state in a location value (`WfState` order). -/
def _root_.RjIsa.RunState.code : RunState → Nat
  | .halted => 0 | .running => 1 | .waitcnt => 2 | .vmRetry => 3 | .barrier => 4
  | .gwsWait => 5 | .ending => 6 | .exportWait => 7 | .paramWait => 8 | .memoryTrap => 9

/-- The run state of a code (`running` for codes outside the enumeration). -/
def _root_.RjIsa.RunState.ofCode : Nat → RunState
  | 0 => .halted | 2 => .waitcnt | 3 => .vmRetry | 4 => .barrier | 5 => .gwsWait
  | 6 => .ending | 7 => .exportWait | 8 => .paramWait | 9 => .memoryTrap | _ => .running

theorem _root_.RjIsa.RunState.ofCode_code (r : RunState) : RunState.ofCode r.code = r := by
  cases r <;> rfl

/-- Wait counter `i` in record order (vmcnt, lgkmcnt, expcnt, vscnt, dscnt, kmcnt, tensorcnt,
asynccnt, samplecnt, bvhcnt; 0 past the end). -/
def _root_.RjIsa.WaitCounters.get (w : WaitCounters) : Nat → BitVec 8
  | 0 => w.vmcnt | 1 => w.lgkmcnt | 2 => w.expcnt | 3 => w.vscnt | 4 => w.dscnt
  | 5 => w.kmcnt | 6 => w.tensorcnt | 7 => w.asynccnt | 8 => w.samplecnt | 9 => w.bvhcnt
  | _ => 0

/-- A readable piece of wave state. -/
inductive Loc where
  /-- A 32-bit storage word (SGPR, VGPR lane, EXEC, VCC, FLAT_SCRATCH, M0, STATUS, MODE, ...). -/
  | cell (x : Cell)
  /-- `in_trap_handler_` (TTMP access rights). -/
  | inTrapHandler
  /-- The flat apertures (`SRC_SHARED_BASE` ... `SRC_PRIVATE_LIMIT`). -/
  | sharedApertureBase | sharedApertureLimit | privateApertureBase | privateApertureLimit
  /-- The stored `vgpr_write_mask_`. -/
  | vgprWriteMask
  /-- The LDS window (`lds_base`, `lds_size`). -/
  | ldsBase | ldsSize
  /-- Identity values instruction bodies read (`code_load_bias`, `process_id`, `wg_id`,
  `wf_id`). -/
  | codeLoadBias | processId | wgId | waveSlot
  /-- The run state (`RunState.code`). -/
  | run
  /-- Wait counter `i` (`WaitCounters.get`). -/
  | waitCounter (i : Nat)
  /-- Trap-handler state. -/
  | trapField (f : TrapField)
  /-- A CU-supplied value. -/
  | cu (f : CuField)
  /-- Physical bases of the wave's register blocks (`sgpr_alloc_.base`, `vgpr_alloc_.base`). -/
  | sgprBase | vgprBase
  deriving DecidableEq, Repr

variable {c : WaveConfig}

/-- The value of a location, zero-extended to 64 bits (flags are 0 or 1). -/
def readLoc (s : WaveState c) : Loc → BitVec 64
  | .cell x => (s.readCell x).setWidth 64
  | .inTrapHandler => if s.trap.inTrapHandler then 1 else 0
  | .sharedApertureBase => s.scratch.sharedApertureBase
  | .sharedApertureLimit => s.scratch.sharedApertureLimit
  | .privateApertureBase => s.scratch.privateApertureBase
  | .privateApertureLimit => s.scratch.privateApertureLimit
  | .vgprWriteMask => s.vgprWriteMask
  | .ldsBase => s.lds.base.setWidth 64
  | .ldsSize => s.lds.size.setWidth 64
  | .codeLoadBias => s.ident.codeLoadBias
  | .processId => s.ident.processId.setWidth 64
  | .wgId => s.ident.wgId.setWidth 64
  | .waveSlot => BitVec.ofNat 64 s.ident.slot
  | .run => BitVec.ofNat 64 s.run.code
  | .waitCounter i => (s.wait.get i).setWidth 64
  | .trapField f => match f with
    | .savedStatus => s.trap.savedStatus.setWidth 64
    | .savedExec => s.trap.savedExec
    | .resumeExecEdited => if s.trap.resumeExecEdited then 1 else 0
    | .selfHalted => if s.trap.selfHalted then 1 else 0
    | .debugHalted => if s.trap.debugHalted then 1 else 0
    | .interruptSent => if s.trap.interruptSent then 1 else 0
  | .cu f => match f with
    | .shaderEngineId => BitVec.ofNat 64 s.cu.shaderEngineId
    | .shaderArrayCuId => BitVec.ofNat 64 s.cu.shaderArrayCuId
    | .cusPerShaderArray => BitVec.ofNat 64 s.cu.cusPerShaderArray
    | .shaderEngineCuCount => BitVec.ofNat 64 s.cu.shaderEngineCuCount
    | .xccPresent => if s.cu.xccId.isSome then 1 else 0
    | .xccId => BitVec.ofNat 64 (s.cu.xccId.getD 0)
    | .tba => s.cu.tba
    | .tma => s.cu.tma
    | .multiwaveWorkgroup => if s.cu.multiwaveWorkgroup then 1 else 0
    | .trapDebugEnabled => if s.cu.trapDebugEnabled then 1 else 0
    | .shaderCycles => s.cu.shaderCycles
    | .realtime => s.cu.realtime
  | .sgprBase => BitVec.ofNat 64 s.ident.sgprBase
  | .vgprBase => BitVec.ofNat 64 s.ident.vgprBase

/-! ## Read programs -/

/-- A read program: read locations, then return a value. -/
inductive Rd (α : Type) where
  | pure (a : α)
  | get (x : Loc) (k : BitVec 64 → Rd α)

namespace Rd

variable {α β : Type}

def bind : Rd α → (α → Rd β) → Rd β
  | .pure a, f => f a
  | .get x k, f => .get x fun v => (k v).bind f

instance : Monad Rd where
  pure := .pure
  bind := Rd.bind

/-- Run against a valuation of locations. -/
def run (g : Loc → BitVec 64) : Rd α → α
  | .pure a => a
  | .get x k => (k (g x)).run g

/-- The locations a run reads, in order. -/
def trace (g : Loc → BitVec 64) : Rd α → List Loc
  | .pure _ => []
  | .get x k => x :: (k (g x)).trace g

@[simp] theorem run_pure (g : Loc → BitVec 64) (a : α) : (Rd.pure a).run g = a := rfl
@[simp] theorem run_pure' (g : Loc → BitVec 64) (a : α) : (Pure.pure a : Rd α).run g = a := rfl
@[simp] theorem run_get (g : Loc → BitVec 64) (x : Loc) (k : BitVec 64 → Rd α) :
    (Rd.get x k).run g = (k (g x)).run g := rfl

@[simp] theorem run_bind (g : Loc → BitVec 64) (p : Rd α) (f : α → Rd β) :
    (p >>= f).run g = (f (p.run g)).run g := by
  show (p.bind f).run g = _
  induction p with
  | pure a => rfl
  | get x k ih => exact ih (g x)

@[simp] theorem run_map (g : Loc → BitVec 64) (p : Rd α) (f : α → β) :
    (f <$> p).run g = f (p.run g) := by
  show (p.bind (fun a => Rd.pure (f a))).run g = _
  induction p with
  | pure a => rfl
  | get x k ih => exact ih (g x)

theorem trace_bind (g : Loc → BitVec 64) (p : Rd α) (f : α → Rd β) :
    (p >>= f).trace g = p.trace g ++ (f (p.run g)).trace g := by
  show (p.bind f).trace g = _
  induction p with
  | pure a => rfl
  | get x k ih => simp only [Rd.bind, trace, run, List.cons_append]; rw [ih]

/-- A run depends only on the locations it reads. -/
theorem run_congr {g h : Loc → BitVec 64} (p : Rd α) (hgh : ∀ x ∈ p.trace g, g x = h x) :
    p.run h = p.run g ∧ p.trace h = p.trace g := by
  induction p with
  | pure a => exact ⟨rfl, rfl⟩
  | get x k ih =>
    simp only [trace, List.mem_cons] at hgh
    have hx : h x = g x := (hgh x (Or.inl rfl)).symm
    have := ih (g x) fun y hy => hgh y (Or.inr hy)
    simp only [run, trace, hx]
    exact ⟨this.1, by rw [this.2]⟩

end Rd

/-! ## Slices -/

/-- An operand slice: the locations a program reads, with their values. -/
abbrev Slice := List (Loc × BitVec 64)

/-- The value of a location in a slice (0 when absent). -/
def Slice.get (sl : Slice) (x : Loc) : BitVec 64 := (sl.lookup x).getD 0

/-- The slice of `s` a program reads: the projection of the full state. -/
def project {α : Type} (s : WaveState c) (p : Rd α) : Slice :=
  (p.trace (readLoc s)).map fun x => (x, readLoc s x)

/-! ## Writes -/

/-- One architectural effect. -/
inductive Write where
  /-- Masked update of a storage word: `(old & ~mask) | (v & mask)`. -/
  | bits (x : Cell) (mask v : BitVec 32)
  /-- `report_instruction_execution_error`. -/
  | error (e : ExecError)
  /-- `clear_instruction_execution_error` (instruction start). -/
  | clearError
  deriving DecidableEq, Repr

/-- A whole-word write. -/
def Write.word (x : Cell) (v : BitVec 32) : Write := .bits x (BitVec.allOnes 32) v

/-- The locations a write changes. -/
def Write.locs : Write → List Loc
  | .bits x _ _ => [.cell x]
  | _ => []

/-- The write reports an execution error. -/
def Write.isError : Write → Bool
  | .error _ => true
  | _ => false

/-- The write set of a write list. -/
def writeSet (ws : List Write) : List Loc := ws.flatMap Write.locs

/-- Some write reports an execution error (`instruction_execution_failed` after a fresh
`begin_instruction_execution`). -/
def failed (ws : List Write) : Bool := ws.any Write.isError

/-- Apply one write. -/
def applyWrite (s : WaveState c) : Write → WaveState c
  | .bits x mask v => s.writeCell x ((s.readCell x &&& ~~~mask) ||| (v &&& mask))
  | .error e => s.reportExecError e
  | .clearError => s.clearExecError

/-- `applyWrite` with a VGPR lane updated inside its register (`Array.modify` takes the register
out of the file first): `writeCell` reads the register while the file still holds it, so every
lane write copied the whole register. The compiled code runs it (`applyWrite_csimp`). -/
def applyWriteF (s : WaveState c) : Write → WaveState c
  | .bits (.vgpr r l) mask v =>
    { s with vgpr := ⟨s.vgpr.toArray.modify r fun row =>
        row.setIfInBounds l ((row.lane l &&& ~~~mask) ||| (v &&& mask)), by simp⟩ }
  | w => applyWrite s w

@[csimp] theorem applyWrite_csimp : @applyWrite = @applyWriteF := by
  funext c s w
  cases w with
  | bits x mask v =>
    cases x with
    | vgpr r l =>
      simp only [applyWrite, applyWriteF, WaveState.writeCell, WaveState.readCell]
      congr 1
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_setIfInBounds, Vector.getElem_mk, Array.getElem_modify]
      by_cases h : r = i
      · subst h
        simp [vget, hi]
      · simp [h]
    | _ => rfl
  | _ => rfl

/-- Apply a write list in native order. -/
def applyWrites (s : WaveState c) (ws : List Write) : WaveState c := ws.foldl applyWrite s

/-- An instruction-level effect program. -/
abbrev Eff := Rd (List Write)

/-- Full-state execution of an effect program: read the pre-state, then apply the writes. -/
def exec (p : Eff) (s : WaveState c) : WaveState c := applyWrites s (p.run (readLoc s))

/-- Slice execution: the writes a program produces from a slice. -/
def execSlice (p : Eff) (sl : Slice) : List Write := p.run sl.get

/-! ## Native-order programs and the snapshot rule -/

/-- A program in native order: reads and writes interleaved as the C++ body performs them. -/
inductive Prog (α : Type) where
  | done (a : α)
  | get (x : Loc) (k : BitVec 64 → Prog α)
  | put (w : Write) (k : Prog α)

namespace Prog

variable {α : Type}

/-- Native execution on the full state: each read sees every earlier write. -/
def execFull : Prog α → WaveState c → WaveState c × α
  | .done a, s => (s, a)
  | .get x k, s => (k (readLoc s x)).execFull s
  | .put w k, s => k.execFull (applyWrite s w)

/-- Snapshot execution: every read sees the valuation `g`; the writes are collected in order. -/
def snap (g : Loc → BitVec 64) : Prog α → List Write × α
  | .done a => ([], a)
  | .get x k => (k (g x)).snap g
  | .put w k => let r := k.snap g; (w :: r.1, r.2)

/-- The snapshot rule: along the path `g` selects, no read is of a location written earlier
(`written` holds the locations written before the program starts). -/
def NoRaw (g : Loc → BitVec 64) : Prog α → List Loc → Prop
  | .done _, _ => True
  | .get x k, written => x ∉ written ∧ (k (g x)).NoRaw g written
  | .put w k, written => k.NoRaw g (written ++ w.locs)

/-- An effect program as a native program: all reads, then all writes. -/
def ofEff : Eff → Prog Unit
  | .pure ws => ws.foldr (fun w k => .put w k) (.done ())
  | .get x k => .get x fun v => ofEff (k v)

end Prog

/-! ## Wave-level read programs -/

/-- Read a storage word. -/
def getCell (x : Cell) : Rd (BitVec 32) := .get (.cell x) fun v => .pure (v.setWidth 32)

/-- Read a 64-bit location. -/
def get64 (x : Loc) : Rd (BitVec 64) := .get x .pure

/-- Read a flag location. -/
def getFlag (x : Loc) : Rd Bool := .get x fun v => .pure (v != 0)

/-- `exec_raw()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:579 @ e74d2436 -/
def execRawP : Rd (BitVec 64) := do
  let lo ← getCell .execLo
  let hi ← getCell .execHi
  pure (pack hi lo)

/-- `exec()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:572 @ e74d2436 -/
def execMaskP (c : WaveConfig) : Rd (BitVec 64) := (· &&& c.laneMask) <$> execRawP

/-- `vcc()`: the raw pair, through the gfx942 SGPR alias.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:624 @ e74d2436 -/
def vccRawP (c : WaveConfig) : Rd (BitVec 64) := do
  let lo ← getCell (c.vccCell false)
  let hi ← getCell (c.vccCell true)
  pure (pack hi lo)

/-- `vcc_mask()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:628 @ e74d2436 -/
def vccMaskP (c : WaveConfig) : Rd (BitVec 64) := (· &&& c.laneMask) <$> vccRawP c

/-- `scratch_base()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:720 @ e74d2436 -/
def flatScratchP (c : WaveConfig) : Rd (BitVec 64) := do
  let lo ← getCell (c.flatScratchCell false)
  let hi ← getCell (c.flatScratchCell true)
  pure (pack hi lo)

/-- `read_scc()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:822 @ e74d2436 -/
def sccP : Rd Bool := do
  let st ← getCell .status
  pure (st.getLsbD 0)

/-- `shader_can_write_ttmp()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1008-1010 @ e74d2436 -/
def shaderCanWriteTtmpP : Rd Bool := do
  let t ← getFlag .inTrapHandler
  let st ← getCell .status
  pure (t || st.getLsbD statusPrivBit)

/-- `shader_can_access_ttmp()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1041-1046 @ e74d2436 -/
def shaderCanAccessTtmpP (c : WaveConfig) : Rd Bool := do
  let t ← getFlag .inTrapHandler
  let st ← getCell .status
  pure (!c.family.restrictsTtmpAccess || t || st.getLsbD statusPrivBit)

/-- `vgpr_write_mask()`: the stored mask restricted to the wave's lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:617 @ e74d2436 -/
def vgprWriteMaskP (c : WaveConfig) : Rd (BitVec 64) := (· &&& c.laneMask) <$> get64 .vgprWriteMask

/-- `apply_gpr_idx` as a read program over MODE and M0 (see `WaveState.applyGprIdx`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1737-1753 @ e74d2436 -/
def applyGprIdxP (c : WaveConfig) (vgprOff : Nat) (role : VgprMsbRole) : Rd Nat := do
  let cdna2 := c.family == .cdna2
  if cdna2 && decide (IsaFamily.accVgprOffset ≤ vgprOff) then pure vgprOff
  else
    let mode ← getCell .mode
    let m0 ← getCell .m0
    let en := c.family.modeHasGprIdxEn && mode.getLsbD modeGprIdxEnBit
    let idxMode := (m0 >>> 12) &&& 0xF#32
    let offset :=
      if en && gprIdxRoleEnabled idxMode role then vgprOff + (m0 &&& 0xFF#32).toNat else vgprOff
    pure <| if cdna2 && role != .dst && role != .none &&
        (decide (IsaFamily.accVgprOffset ≤ offset) || !c.unifiedVgprRangeIsAllocated offset 1)
      then 0 else offset

/-! ## Implicit writers -/

/-- `set_exec`: the lane bits of both words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:586-589 @ e74d2436 -/
def setExecW (c : WaveConfig) (v : BitVec 64) : List Write :=
  [.bits .execLo (lo32 c.laneMask) (lo32 v), .bits .execHi (hi32 c.laneMask) (hi32 v)]

/-- `write_exec`: both words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:592-595 @ e74d2436 -/
def writeExecW (v : BitVec 64) : List Write := [.word .execLo (lo32 v), .word .execHi (hi32 v)]

/-- `set_vcc_raw`: both words, through the gfx942 SGPR alias.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:640 @ e74d2436 -/
def setVccRawW (c : WaveConfig) (v : BitVec 64) : List Write :=
  [.word (c.vccCell false) (lo32 v), .word (c.vccCell true) (hi32 v)]

/-- `set_vcc` / `set_vcc_mask`: wave64 replaces the pair; wave32 replaces the lane bits and keeps
VCC_HI. Both words are written in either case (`set_vcc_raw`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:635-637,648 @ e74d2436 -/
def setVccW (c : WaveConfig) (v : BitVec 64) : List Write :=
  match c.waveSize with
  | .w64 => setVccRawW c v
  | .w32 => [.bits (c.vccCell false) (lo32 c.laneMask) (lo32 v),
             .bits (c.vccCell true) (hi32 c.laneMask) (hi32 v)]

/-- `set_scratch_base`: both FLAT_SCRATCH words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:724 @ e74d2436 -/
def setFlatScratchW (c : WaveConfig) (v : BitVec 64) : List Write :=
  [.word (c.flatScratchCell false) (lo32 v), .word (c.flatScratchCell true) (hi32 v)]

/-- `write_scc`: STATUS bit 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:826-829 @ e74d2436 -/
def writeSccW (b : Bool) : List Write := [.bits .status (bitMask 0) (if b then 1 else 0)]

/-- `set_m0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:656 @ e74d2436 -/
def setM0W (v : BitVec 32) : List Write := [.word .m0 v]

end RjIsa.Operand
