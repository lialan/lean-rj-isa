-- SPDX-License-Identifier: MIT
import RjIsa.Step
import RjIsa.Operand.Cdna5FromDecoded

/-!
# Executing one cdna5 instruction (walking skeleton)

The two boundaries of `RjIsa.Step` for a gfx1250 wave, over the cdna5 table (`Table.forms5`) and
the instruction carrier `Exec.Cdna5.Inst` (built by hand, or from the cdna5 decoder with
`instOfDecoded`; `issueWords` decodes and issues):

* `executeInstruction`: `execute_instruction_locked` (`executeLocked`), the causes and events;
* `issue`: clear the error and the pending ALU causes, execute locked, and finish like cdna4
  (`Step.finish`: a failed instruction halts with PC at the instruction, else PC advances).

Differences from the cdna4 locked step (`Step.lockedX`):

* the setreg hazard: every instruction that reaches `execute_instruction_locked` consumes the
  latch `S_SETREG_IMM32_B32` to MODE arms (`WaveState.consumeSetregVgprMsbHazard`); when it was
  armed, an `S_SET_VGPR_MSB` is dropped: it succeeds and changes nothing;
* no VALU result discard (`discards_valu_result` is false on cdna5);
* no VSKIP: no cdna5 class is VSKIP-affected.

Not modeled here (no skeleton class reaches them): static ISA diagnostics, `s_trap` and
`s_code_end` (which also clear the hazard latch), indirect PC writes, memory, the async window
(whose submit clears the latch), ALU exception delivery.
-/

namespace RjIsa.Step.Cdna5

open RjIsa.Exec RjIsa.Exec.Cdna5
open RjIsa.Operand (applyWrites readLoc sccP writeSccW)

variable {c : WaveConfig}

/-- The TTMP SCC rule of `execute_instruction_locked` around a body: a SALU instruction whose
first destination is a protected TTMP restores SCC after the body.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1692-1702 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1713-1715 @ e74d2436 -/
def lockedBody (f : Form) (i : Inst) (body : Body) : Body := do
  let preserve ← liftRd (Operand.Cdna5.preserveSccP f.isSalu i.dsts)
  let saved ← liftRd (if preserve then sccP else pure false)
  let r ← body
  return { r with writes := r.writes ++ (if preserve then writeSccW saved else []) }

/-- A form's kernel under the TTMP SCC rule (a full-state kernel restores SCC on its result
state). -/
def runKernel (c : WaveConfig) (f : Form) (i : Inst) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  match f.kernel with
  | .body b => runBody (lockedBody f i (b c i)) s
  | .full k =>
    let preserve := (Operand.Cdna5.preserveSccP f.isSalu i.dsts).run (readLoc s)
    let saved := sccP.run (readLoc s)
    (k c i s).map fun (t, r) => (if preserve then applyWrites t (writeSccW saved) else t, r)

/-- `execute_instruction_locked` on a gfx1250 wave: begin the instruction (clear the error),
consume the setreg hazard latch, drop an `S_SET_VGPR_MSB` when it was armed, otherwise run the
kernel (`discards_valu_result` is false on cdna5).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:249-253 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:197-213 @ e74d2436 -/
def executeLocked (c : WaveConfig) (f : Form) (i : Inst) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (armed, s) := s.clearExecError.consumeSetregVgprMsbHazard
  if armed && f.setVgprMsb then .ok (s, { writes := [] })
  else runKernel c f i s

/-- The drop: with the latch armed, an `S_SET_VGPR_MSB` form only clears the error and the
latch. -/
theorem executeLocked_drop (f : Form) (i : Inst) (s : WaveState c) (hf : f.setVgprMsb = true)
    (h : s.ext.setregVgprMsbHazard = true) :
    executeLocked c f i s = .ok (s.clearExecError.clearSetregVgprMsbHazard, { writes := [] }) := by
  simp [executeLocked, WaveState.consumeSetregVgprMsbHazard, WaveState.clearExecError, h, hf]

/-- Otherwise the kernel runs on the state with the error and the latch cleared: every
instruction that reaches `execute_instruction_locked` consumes the latch. -/
theorem executeLocked_run (f : Form) (i : Inst) (s : WaveState c)
    (h : (s.ext.setregVgprMsbHazard && f.setVgprMsb) = false) :
    executeLocked c f i s = runKernel c f i s.clearExecError.clearSetregVgprMsbHazard := by
  simp [executeLocked, WaveState.consumeSetregVgprMsbHazard, WaveState.clearExecError, h]

/-- The cdna5 table runs only on a cdna5 wave. -/
def wrongFamily (c : WaveConfig) : Option Gap :=
  if c.family == .cdna5 then none
  else some { reason := s!"the cdna5 table needs a cdna5 wave, not {repr c.family}" }

/-- `ComputeUnitCore::execute_instruction` on a cdna5 instruction: the locked kernel, its causes
and events; the callback result is failure when the instruction reported an execution error.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1668-1677 @ e74d2436 -/
def executeInstruction (c : WaveConfig) (i : Inst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Outcome c :=
  match wrongFamily c, table i.cls with
  | some g, _ => .gap g
  | none, none => .gap { reason := s!"cdna5 class {i.cls} is not covered" }
  | none, some f =>
    match executeLocked c f i s with
    | .error g => .gap g
    | .ok (t, r) =>
      let t := afterBody t r
      .done t { bodyEffects s t r with result := t.execError.isNone } r.allow

/-- One issue of a decoded cdna5 instruction (`i.words`: its words, so its size is
`4 * i.words.size`): clear the error (`begin_instruction_execution`), clear the pending ALU
causes, execute locked, finish (`Step.finish`). No cdna5 class is VSKIP-affected, so MODE.VSKIP
skips nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3441-3444 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3625 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3667-3731 @ e74d2436 -/
def issue (c : WaveConfig) (i : Inst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Outcome c :=
  match wrongFamily c, table i.cls with
  | some g, _ => .gap g
  | none, none => .gap { reason := s!"cdna5 class {i.cls} is not covered" }
  | none, some f =>
    let size : BitVec 64 := BitVec.ofNat 64 (4 * i.words.size)
    let s := s.clearExecError
    let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
    match executeLocked c f i s with
    | .error g => .gap g
    | .ok (t, r) => finish s size t r

/-- Issue a straight-line sequence: the state after the last instruction, or the first gap. -/
def issueAll (c : WaveConfig) (is : List Inst) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Except Gap (WaveState c) :=
  is.foldlM (fun s i => match issue c i s table with
    | .done t _ _ => .ok t
    | .gap g => .error g) s

/-- The carrier of a decoded cdna5 instruction: its class, words and operands
(`Operand.Cdna5.srcOperands` / `dstOperands`). -/
def instOfDecoded (d : Decode.Cdna5.DecodedInst) : Inst :=
  { cls := d.cls, words := d.words, srcs := Operand.Cdna5.srcOperands d,
    dsts := Operand.Cdna5.dstOperands d }

/-- Decode the first instruction of `ws` for gfx1250 and issue it; a decode error is a gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:82-121 @ e74d2436 -/
def issueWords (c : WaveConfig) (ws : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form := Table.forms5) : Outcome c :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features ws with
  | .error e => .gap { reason := s!"cdna5 decode: {e}" }
  | .ok (d, _) => issue c (instOfDecoded d) s table

end RjIsa.Step.Cdna5
