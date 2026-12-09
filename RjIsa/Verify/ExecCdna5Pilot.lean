-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Step

/-!
# The cdna5 walking skeleton through `Step.Cdna5.issue`

Hand-built gfx1250 instructions (words as the hardware encodes them, operands in rocjitsu order)
issued on a `WaveConfig.gfx1250Full` wave (wave32, 106 SGPRs, 1,024 VGPRs):

* SALU: `s_add_co_u32` (sum, carry into SCC, PC advance);
* VALU wave32: `v_add_nc_u32`, `v_mov_b32` (only EXEC's low 32 lanes run; lanes 32-63 do not
  exist);
* MSB-banked VGPRs: `s_set_vgpr_msb`, then a VALU whose `src0` and `vdst` resolve in banks 2
  and 1;
* VOPD: `v_dual_mov_b32` and `v_dual_add_nc_u32`, Y reading X's destination before the pair
  commits;
* the setreg hazard, replaying the p8-isarec native gate facts.
-/

namespace RjIsa.Verify.ExecCdna5Pilot

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Step.Cdna5

def cfg : WaveConfig := WaveConfig.gfx1250Full

def s0 : WaveState cfg := WaveState.dispatchRaw cfg {} 0

/-- VGPR `r`, lane `l`. -/
def lane (s : WaveState cfg) (r l : Nat) : BitVec 32 := s.readCell (.vgpr r l)

/-- VGPR `r` holds `f l` in every lane `l < 32`. -/
def fill (s : WaveState cfg) (r : Nat) (f : Nat → BitVec 32) : WaveState cfg :=
  (List.range 32).foldl (fun s l => s.writeCell (.vgpr r l) (f l)) s

/-- The state after issuing `is` (none on a gap). -/
def run (is : List Inst) (s : WaveState cfg := s0) : Option (WaveState cfg) :=
  match issueAll cfg is s with
  | .ok t => some t
  | .error _ => none

/-- Whether issuing `is` reports a gap. -/
def gaps (is : List Inst) (s : WaveState cfg := s0) : Bool := (run is s).isNone

/-! ## Instructions -/

/-- `s_add_co_u32 s[d], s[a], s[b]` (SOP2, opcode 0). -/
def sAddCo (d a b : Nat) : Inst :=
  { cls := 189, words := #[BitVec.ofNat 32 (0x80000000 + d * 0x10000 + b * 0x100 + a)],
    srcs := [Opnd.reg .ssrc 32 a, Opnd.reg .ssrc 32 b], dsts := [Opnd.reg .sdst 32 d] }

/-- `v_add_nc_u32_e32 v[d], v[a], v[b]` (VOP2, opcode 37; `src0 = 256 + a`). -/
def vAddNc (d a b : Nat) : Inst :=
  { cls := 597, words := #[BitVec.ofNat 32 (37 * 2 ^ 25 + d * 2 ^ 17 + b * 2 ^ 9 + (256 + a))],
    srcs := [Opnd.reg .src 32 (256 + a) .src0, Opnd.reg .vgpr 32 b .src1],
    dsts := [Opnd.reg .vgpr 32 d .dst] }

/-- `v_mov_b32_e32 v[d], v[a]` (VOP1, opcode 1). -/
def vMov (d a : Nat) : Inst :=
  { cls := 292, words := #[BitVec.ofNat 32 (0x7E000000 + d * 2 ^ 17 + 1 * 2 ^ 9 + (256 + a))],
    srcs := [Opnd.reg .src 32 (256 + a) .src0], dsts := [Opnd.reg .vgpr 32 d .dst] }

/-- `s_set_vgpr_msb v` (SOPP, opcode 6). -/
def sSetVgprMsb (v : Nat) : Inst :=
  { cls := 142, words := #[BitVec.ofNat 32 (0xBF800000 + 6 * 0x10000 + v)],
    srcs := [Opnd.imm .setVgprMsb 16 (BitVec.ofNat 32 v)] }

/-- `s_nop 0` (SOPP, opcode 0). -/
def sNop : Inst := { cls := 137, words := #[0xBF800000], srcs := [Opnd.imm .simm16 16 0] }

/-- `hwreg(id, offset, size)` as a SIMM16. -/
def hwreg (id offset size : Nat) : Nat := id + offset * 2 ^ 6 + (size - 1) * 2 ^ 11

/-- `s_setreg_imm32_b32 hwreg, lit` (SOPK, opcode 19, literal word). -/
def sSetregImm32 (h : Nat) (lit : BitVec 32) : Inst :=
  { cls := 187, words := #[BitVec.ofNat 32 (0xB0000000 + 19 * 2 ^ 23 + h), lit],
    srcs := [Opnd.imm .simm32 32 lit], dsts := [Opnd.imm .hwreg 16 (BitVec.ofNat 32 h)] }

/-- `s_setreg_b32 hwreg, s[r]` (SOPK, opcode 18). -/
def sSetreg (h r : Nat) : Inst :=
  { cls := 186, words := #[BitVec.ofNat 32 (0xB0000000 + 18 * 2 ^ 23 + r * 0x10000 + h)],
    srcs := [Opnd.reg .sdst 32 r], dsts := [Opnd.imm .hwreg 16 (BitVec.ofNat 32 h)] }

/-- A VOPDXY pair: `opx`/`opy` slot opcodes, X `v[dx] = op(srcx0, v[x1])`,
Y `v[dy] = op(srcy0, v[y1])` (`dy` must have the other low bit than `dx`). -/
def vopd (opx opy dx x0 x1 dy y0 y1 : Nat) : Inst :=
  { cls := 0,
    words := #[BitVec.ofNat 32 (0xC8000000 + opx * 2 ^ 22 + opy * 2 ^ 17 + x1 * 2 ^ 9 + x0),
               BitVec.ofNat 32 (dx * 2 ^ 24 + dy / 2 * 2 ^ 17 + y1 * 2 ^ 9 + y0)] }

/-! ## SALU -/

-- s_add_co_u32 s2, s0, s1: 0xFFFFFFFF + 2 = 1, carry 1; PC advances by 4.
#guard match run [sAddCo 2 0 1] ((s0.writeSgpr 0 0xFFFFFFFF).writeSgpr 1 2) with
  | some t => t.readCell (.sgpr 2) == 1 && t.readScc && t.pc == 4
  | none => false
-- No carry: SCC cleared.
#guard match run [sAddCo 2 0 1] (((s0.writeSgpr 0 5).writeSgpr 1 7).writeScc true) with
  | some t => t.readCell (.sgpr 2) == 12 && !t.readScc
  | none => false

/-! ## VALU wave32 -/

def vin : WaveState cfg := fill (fill s0 1 fun l => BitVec.ofNat 32 l) 2 fun _ => 100

-- v_add_nc_u32 v3, v1, v2 on all 32 lanes.
#guard match run [vAddNc 3 1 2] vin with
  | some t => lane t 3 0 == 100 && lane t 3 31 == 131 && t.pc == 4
  | none => false
-- Only the low 32 EXEC bits select lanes: EXEC = 0xFFFFFFFF_00000005 runs lanes 0 and 2.
#guard match run [vAddNc 3 1 2] { vin with exec := 0xFFFFFFFF00000005 } with
  | some t => lane t 3 0 == 100 && lane t 3 1 == 0 && lane t 3 2 == 102 && lane t 3 31 == 0
  | none => false
-- An empty EXEC (low half) writes nothing, even with EXEC_HI set.
#guard match run [vAddNc 3 1 2] { vin with exec := 0xFFFFFFFF00000000 } with
  | some t => (List.range 32).all fun l => lane t 3 l == 0
  | none => false
-- v_mov_b32 v4, v1.
#guard match run [vMov 4 1] vin with
  | some t => lane t 4 7 == 7 && lane t 4 31 == 31
  | none => false
-- DPP16 / DPP8 sources are a model gap.
#guard gaps [{ vAddNc 3 1 2 with words := #[BitVec.ofNat 32 (37 * 2 ^ 25 + 3 * 2 ^ 17 + 250)] }]
#guard gaps [{ vMov 4 1 with words := #[BitVec.ofNat 32 (0x7E000000 + 2 ^ 9 + 233)] }]

/-! ## MSB-banked VGPRs -/

def vbank : WaveState cfg := fill (fill s0 (512 + 1) fun l => BitVec.ofNat 32 (1000 + l)) 2 fun _ => 5

-- s_set_vgpr_msb 0x42 (src0 bank 2, dst bank 1): v_add_nc_u32 v3, v1, v2 reads v513 and v2 and
-- writes v259; v3 is untouched.
#guard match run [sSetVgprMsb 0x42, vAddNc 3 1 2] vbank with
  | some t => t.vgprMsbMode == 0x42 && lane t 259 0 == 1005 && lane t 259 31 == 1036 &&
      lane t 3 0 == 0 && t.pc == 8
  | none => false
-- src1 bank 3 (0x0C): vsrc1 v2 reads v770.
#guard match run [sSetVgprMsb 0x0C, vAddNc 3 1 2] (fill vin (768 + 2) fun _ => 7) with
  | some t => lane t 3 4 == 11
  | none => false

/-! ## VOPD -/

/-- The slot opcodes `V_DUAL_MOV_B32` and `V_DUAL_ADD_NC_U32`. -/
def xMov : Nat := Hand.Cdna5.vopdMovB32
def xAdd : Nat := Hand.Cdna5.vopdAddNcU32

-- v_dual_mov_b32 v4, v1 :: v_dual_add_nc_u32 v5, v4, v2: Y reads v4 before X's write commits.
def vdin : WaveState cfg := fill vin 4 fun _ => 1000

#guard match run [vopd xMov xAdd 4 (256 + 1) 0 5 (256 + 4) 2] vdin with
  | some t => lane t 4 9 == 9 && lane t 5 9 == 1100 && lane t 5 31 == 1100 && t.pc == 8
  | none => false
-- VOPD under the MSB banks: dst bank 1 sends X to v260 and Y to v261; src0 bank 0.
#guard match run [sSetVgprMsb 0x40, vopd xMov xAdd 4 (256 + 1) 0 5 (256 + 1) 2]
    vdin with
  | some t => lane t 260 3 == 3 && lane t 261 3 == 103 && lane t 4 3 == 1000
  | none => false
-- EXEC selects the lanes of both slots.
#guard match run [vopd xMov xAdd 4 (256 + 1) 0 5 (256 + 4) 2]
    { vdin with exec := 0x2 } with
  | some t => lane t 4 1 == 1 && lane t 4 0 == 1000 && lane t 5 1 == 1100 && lane t 5 0 == 0
  | none => false
-- Other slot opcodes (v_dual_add_f32 = 4) and VOPD3 are model gaps.
#guard gaps [vopd 4 xAdd 4 (256 + 1) 0 5 (256 + 4) 2] vdin
#guard gaps [{ cls := 0, words := #[0xCF000000, 0, 0, 0] }]

/-! ## The setreg hazard (p8-isarec native gate facts)

`hwreg(MODE, 0, 4)` with source 0x9003 sets the MSB selectors to dst 1 / src0 2 (0x42) through the
gfx1250 MODE fixup. -/

def modeLo : Nat := hwreg 1 0 4

-- S_SETREG_IMM32_B32 to MODE arms the latch; the following S_SET_VGPR_MSB is dropped.
#guard match run [sSetregImm32 modeLo 0x9003, sSetVgprMsb 0] with
  | some t => t.vgprMsbMode == 0x42 && !t.ext.setregVgprMsbHazard && t.pc == 12
  | none => false
-- The drop consumes the latch: a second S_SET_VGPR_MSB takes effect.
#guard match run [sSetregImm32 modeLo 0x9003, sSetVgprMsb 0, sSetVgprMsb 0] with
  | some t => t.vgprMsbMode == 0
  | none => false
-- An S_NOP in between clears the latch.
#guard match run [sSetregImm32 modeLo 0x9003, sNop, sSetVgprMsb 0] with
  | some t => t.vgprMsbMode == 0
  | none => false
-- An S_SETREG_B32 in between clears the latch (it applies the fixup again, 0x42, without arming).
#guard match run [sSetregImm32 modeLo 0x9003, sSetreg modeLo 0, sSetVgprMsb 0]
    (s0.writeSgpr 0 0x9003) with
  | some t => t.vgprMsbMode == 0
  | none => false
-- A second S_SETREG_IMM32_B32 takes effect and re-arms the latch.
#guard match run [sSetregImm32 modeLo 0x9003, sSetregImm32 modeLo 0x9003, sSetVgprMsb 0] with
  | some t => t.vgprMsbMode == 0x42
  | none => false
#guard match run [sSetregImm32 modeLo 0x1003, sSetregImm32 modeLo 0x9003, sSetVgprMsb 0] with
  | some t => t.vgprMsbMode == 0x42
  | none => false
-- S_SETREG_B32 never arms it.
#guard match run [sSetreg modeLo 0, sSetVgprMsb 0] (s0.writeSgpr 0 0x9003) with
  | some t => t.vgprMsbMode == 0
  | none => false
-- hwreg(MODE, 12, 8) with source 0x9 leaves the selectors at 0 (the fixup recomputes them).
#guard match run [sSetregImm32 (hwreg 1 12 8) 0x9] with
  | some t => t.vgprMsbMode == 0 && t.ext.setregVgprMsbHazard
  | none => false
-- A VALU between the setreg and S_SET_VGPR_MSB consumes the latch; the VALU reads the fixed-up
-- banks (v513 through src0 bank 2, written to v259 through dst bank 1).
#guard match run [sSetregImm32 modeLo 0x9003, vAddNc 3 1 2, sSetVgprMsb 0] vbank with
  | some t => lane t 259 0 == 1005 && t.vgprMsbMode == 0
  | none => false
-- The gate replay end to end: setreg (arms), S_SET_VGPR_MSB 0 (dropped), VALU on banks 2 / 1.
#guard match run [sSetregImm32 modeLo 0x9003, sSetVgprMsb 0, vAddNc 3 1 2] vbank with
  | some t => lane t 259 0 == 1005 && lane t 3 0 == 0
  | none => false

/-! ## Table and family -/

-- Every class outside the skeleton is a reported gap.
#guard gaps [{ cls := 1, words := #[0] }]
#guard (Table.forms5 1622).isNone
-- The cdna5 table refuses a cdna4 wave.
#guard match issue WaveConfig.gfx950Full sNop (WaveState.dispatchRaw _ {} 0) with
  | .gap _ => true
  | .done .. => false

end RjIsa.Verify.ExecCdna5Pilot
