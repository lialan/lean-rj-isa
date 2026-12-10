-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecCdna5Pilot
import RjIsa.Verify.Cdna5Wmma

/-!
# Lemmas and guards about the cdna5 VOPD family (p8-wmma)

* Slot opcodes: every opcode pair the decoder accepts (`Decode.Cdna5.vopdValidate`, VOPDXY and
  VOPD3) names two of the 26 slot opcodes `Glue.Cdna5.Vopd.runSlot` runs (`vopd_ops`,
  `vopd3_ops`), and each of them runs on an issued pair without a gap or an execution error.
* The static operand check (`INVALID_VOPD_OPERANDS`): a `src0` bank conflict reports once on a
  wave with EXEC, not without EXEC, and a pair without a conflict does not report.
* 64-bit slots and the pair commit: a VOPD3 `v_dual_add_f64` writes both words of its
  destination pair, and the Y slot reads X's destination before the pair commits.
* Slice factoring at the callback boundary (`vopd_eq_slice`, through the generic cdna5 body-form
  lemma `Cdna5Wmma.boundary_slice`).
-/

namespace RjIsa.Verify.Cdna5Vopd

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Glue.Cdna5.Vopd RjIsa.Verify.ExecCdna5Pilot

/-- The 26 slot opcodes `runSlot` runs. -/
def slotOps : List Nat :=
  [opFmacF32, opFmaakF32, opFmamkF32, opMulF32, opAddF32, opSubF32, opSubrevF32, opMulDx9ZeroF32,
   opMovB32, opCndmaskB32, opMaxNumF32, opMinNumF32, opAddNcU32, opLshlrevB32, opBitop2B32,
   opFmaF32, opSubNcU32, opLshrrevB32, opAshrrevI32, opMaxI32, opMinI32, opFmaF64, opAddF64,
   opMulF64, opMaxNumF64, opMinNumF64]

/-- Whether the decoder's encoding check accepts a window. -/
def accepts (w0 w1 w2 : Nat) : Bool :=
  match Decode.Cdna5.vopdValidate w0 w1 w2 with
  | .ok _ => true
  | .error _ => false

/-- A VOPDXY opcode pair (4-bit X, 5-bit Y opcode) the decoder accepts names two slot opcodes
`runSlot` runs. -/
theorem vopd_ops : ((List.range 16).all fun opx => (List.range 32).all fun opy =>
    !accepts (0xC8000000 + opx * 2 ^ 22 + opy * 2 ^ 17) 0 0 ||
      (slotOps.contains opx && slotOps.contains opy)) = true := by
  decide +kernel

/-- A VOPD3 opcode pair (6-bit opcodes) the decoder accepts names two slot opcodes `runSlot`
runs (the destinations `v0` and `v2` do not overlap, so only the opcodes decide). -/
theorem vopd3_ops : ((List.range 64).all fun opx => (List.range 64).all fun opy =>
    !accepts (0xCF000000 + opx * 2 ^ 18 + opy * 2 ^ 12) 0 (2 * 2 ^ 24) ||
      (slotOps.contains opx && slotOps.contains opy)) = true := by
  decide +kernel

/-- A VOPD3 window: X `v[dx] = opx(srcx0, v[x1], v[x2])`, Y `v[dy] = opy(srcy0, v[y1], v[y2])`
(source selectors: VGPR `r` is `256 + r`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:249-325 @ e74d2436 -/
def vopd3 (opx opy dx x0 x1 x2 dy y0 y1 y2 : Nat) : Inst :=
  { cls := 0,
    words := #[BitVec.ofNat 32 (0xCF000000 + opx * 2 ^ 18 + opy * 2 ^ 12 + x0),
               BitVec.ofNat 32 (y0 + x1 * 2 ^ 16 + x2 * 2 ^ 24),
               BitVec.ofNat 32 (dx + y1 * 2 ^ 8 + y2 * 2 ^ 16 + dy * 2 ^ 24)] }

/-- The post-state and events of one issue (none on a gap). -/
def issued (i : Inst) (s : WaveState cfg) : Option (WaveState cfg × List Event) :=
  match Step.Cdna5.issue cfg i s with
  | .done t fx _ => some (t, fx.events)
  | .gap _ => none

/-- The issue runs without a gap or an execution error and advances the PC past the pair. -/
def clean (i : Inst) (s : WaveState cfg := s0) : Bool :=
  match issued i s with
  | some (t, _) => t.execError.isNone && t.pc == BitVec.ofNat 64 (4 * i.words.size)
  | none => false

/-- The undefined-behaviour reports of `es`. -/
def ubs (es : List Event) : List String :=
  es.filterMap fun | .undefinedBehavior r => some r | _ => none

-- Every slot opcode runs: each VOPD3 X opcode with a Y move, each VOPD3-only-Y opcode with an X
-- move, and FMAAK/FMAMK as VOPDXY X slots with a literal (sources v0-v3, destinations v8/v10).
#guard [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 19, 20, 21, 22, 32, 33, 34, 35, 36].all fun op =>
  clean (vopd3 op opMovB32 8 256 1 2 10 259 0 0)
#guard [18, 23, 24].all fun op => clean (vopd3 opMovB32 op 8 256 0 0 10 257 2 3)
#guard [opFmaakF32, opFmamkF32].all fun op =>
  clean { vopd op opMovB32 8 (256 + 1) 2 11 (256 + 3) 0 with
          words := (vopd op opMovB32 8 (256 + 1) 2 11 (256 + 3) 0).words.push 0x3F800000 }
#guard slotOps.length == 26 && slotOps.eraseDups.length == 26

-- The static operand check: X and Y `src0` in bank 1 (v1, v5) report once; EXEC = 0 does not;
-- Y `src0` in bank 2 (v6) does not.
#guard ((issued (vopd 4 16 4 (256 + 1) 0 5 (256 + 5) 2) s0).map fun (_, es) => ubs es) ==
  some [invalidReason]
#guard ((issued (vopd 4 16 4 (256 + 1) 0 5 (256 + 5) 2) { s0 with exec := 0 }).map
  fun (_, es) => ubs es) == some []
#guard ((issued (vopd 4 16 4 (256 + 1) 0 5 (256 + 6) 2) s0).map fun (_, es) => ubs es) == some []

-- VOPD3 v_dual_add_f64 v[4:5], v[0:1], v[2:3] (1.0 + 2.0) :: v_dual_mov_b32 v6, v4: X writes
-- 3.0 to both words; Y reads v4 before the pair commits (1234).
#guard match issued (vopd3 opAddF64 opMovB32 4 256 2 0 6 260 0 0)
    (fill (fill (fill (fill s0 1 fun _ => 0x3FF00000) 3 fun _ => 0x40000000) 4 fun _ => 1234) 0
      fun _ => 0) with
  | some (t, _) => lane t 4 0 == 0 && lane t 5 0 == 0x40080000 && lane t 5 31 == 0x40080000 &&
      lane t 6 0 == 1234 && t.pc == 12
  | none => false

/-! ## The callback boundary -/

variable {c : WaveConfig}

open RjIsa.Operand (applyWrites execSlice project)

/-- Slice factoring: VOPD (class 0) at the callback boundary of `Table.forms5` runs as the slice
execution of its locked body (`Hand.Cdna5.vopd` on the window). -/
theorem vopd_eq_slice {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    (hk : i.cls ∈ Families.Cdna5.Vopd.classes) (hf : Families.Cdna5.Vopd.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    ∃ r, t = Step.afterBody (applyWrites s.clearExecError.clearSetregVgprMsbHazard
      (execSlice (Step.Cdna5.lockedBody f i (Hand.Cdna5.vopd c i.words)).eff
        (project s.clearExecError.clearSetregVgprMsbHazard
          (Step.Cdna5.lockedBody f i (Hand.Cdna5.vopd c i.words)).eff))) r := by
  have hf5 : Table.forms5 i.cls = some f := by
    rw [Table.forms5_of_family (t := Families.Cdna5.Vopd.table) (by simp [Table.families5]) hk, hf]
  have h0 : i.cls = 0 := by simpa [Families.Cdna5.Vopd.classes] using hk
  rw [h0] at hf
  simp only [Families.Cdna5.Vopd.table, Option.some.injEq] at hf
  subst hf
  exact Cdna5Wmma.boundary_slice (b := fun c i => Hand.Cdna5.vopd c i.words) hf5 rfl rfl h

end RjIsa.Verify.Cdna5Vopd
