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
* the setreg hazard, after the p8-isarec native gate facts;
* the twelve native `S_SETREG*` / `S_SET_VGPR_MSB` gate sequences of the p8-isarec fixtures,
  step by step (MODE, latch, the banks of the closing `v_mov_b32`), hand-built and decoded;
* the decoder hookup: the cdna5 decoder gives every hand-built word the same class and operands,
  and `issueWords` decodes and issues.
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

/-! ## Decoded instructions -/

/-- The decoder's instruction for a hand-built one's words (`none` on a decode error or a
different length). -/
def decoded (i : Inst) : Option Inst :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features i.words with
  | .ok (d, n) => if n == i.words.size then some (instOfDecoded d) else none
  | .error _ => none

/-- The decoded counterpart of a hand-built instruction (an uncovered class on a decode error,
which gaps). -/
def dec (i : Inst) : Inst := (decoded i).getD { cls := Table.classCount5, words := i.words }

/-- The operands that carry a value (the decoder also lists fieldless ones). -/
def live (l : List Opnd) : List Opnd := l.filter (!·.fieldless)

/-- The decoder agrees with a hand-built instruction: class, words and operands (fieldless ones
aside). -/
def agrees (i : Inst) : Bool :=
  match decoded i with
  | some d => d.cls == i.cls && d.words == i.words && live d.srcs == i.srcs &&
      live d.dsts == i.dsts
  | none => false

#guard [sAddCo 2 0 1, sAddCo 105 104 0, vAddNc 3 1 2, vAddNc 255 255 0, vMov 20 10, vMov 0 255,
  sSetVgprMsb 0xC0, sSetVgprMsb 0x42, sNop, sSetregImm32 (hwreg 1 0 32) 0x93F0,
  sSetregImm32 (hwreg 1 0 4) 0x9003, sSetreg (hwreg 1 0 32) 34].all agrees
-- The decoder adds the fieldless SCC destination of s_add_co_u32.
#guard ((decoded (sAddCo 2 0 1)).map fun d => d.dsts.map fun o => (o.type, o.fieldless)) ==
  some [(OprType.sdst, false), (OprType.ssrcSpecialScc, true)]
-- issueWords decodes the first instruction of the window (two words here) and issues it.
#guard match issueWords cfg #[0xB980F801, 0x93F0, 0xBF800000] s0 with
  | .done t _ _ => t.mode == 0x93F0 && t.pc == 8 && t.ext.setregVgprMsbHazard
  | .gap _ => false
#guard match issueWords cfg (sAddCo 2 0 1).words ((s0.writeSgpr 0 0xFFFFFFFF).writeSgpr 1 2) with
  | .done t _ _ => t.readCell (.sgpr 2) == 1 && t.readScc && t.pc == 4
  | .gap _ => false
-- A window the decoder rejects is a gap.
#guard match issueWords cfg #[] s0 with
  | .gap _ => true
  | .done .. => false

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
-- DPP16 / DPP8 sources run the modifier path: v_add_nc_u32_dpp v3, v1, v2 row_shr:1 (without
-- BOUND_CTRL the first lane of each row keeps v3), v_mov_b32 v4, v1 dpp8:[7,6,5,4,3,2,1,0].
#guard match run [dec { vAddNc 3 1 2 with
    words := #[BitVec.ofNat 32 (37 * 2 ^ 25 + 3 * 2 ^ 17 + 2 * 2 ^ 9 + 250), 0xFF011101] }] vin with
  | some t => lane t 3 0 == 0 && lane t 3 1 == 100 && lane t 3 15 == 114 && lane t 3 16 == 0 &&
      lane t 3 17 == 116
  | none => false
#guard match run [dec { vMov 4 1 with
    words := #[BitVec.ofNat 32 (0x7E000000 + 4 * 2 ^ 17 + 2 ^ 9 + 233), 0x05397701] }] vin with
  | some t => lane t 4 0 == 7 && lane t 4 7 == 0 && lane t 4 9 == 14 && lane t 4 31 == 24
  | none => false

/-! ## MSB-banked VGPRs -/

def vbank : WaveState cfg :=
  fill (fill s0 (512 + 1) fun l => BitVec.ofNat 32 (1000 + l)) 2 fun _ => 5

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
-- The other slot opcodes run too: v_dual_add_f32 v4, v1, v0 (v0 = 1.0; v1 holds denormals or 0,
-- so every lane sums to 1.0) :: v_dual_add_nc_u32 v5, v4, v2.
#guard match run [vopd 4 xAdd 4 (256 + 1) 0 5 (256 + 4) 2] (fill vdin 0 fun _ => 0x3F800000) with
  | some t => lane t 4 0 == 0x3F800000 && lane t 4 9 == 0x3F800000 && lane t 5 9 == 1100 &&
      t.pc == 8
  | none => false
-- Decoded, the pair lists X src0, Y src0, Y vsrc1 (v_dual_mov_b32 has no vsrc1) and both
-- destinations with their MSB roles, and runs the same.
#guard ((decoded (vopd xMov xAdd 4 (256 + 1) 0 5 (256 + 4) 2)).map fun d =>
    (d.cls, d.srcs.map (fun o => (o.type, o.ev, o.role)),
      d.dsts.map fun o => (o.type, o.ev, o.role))) ==
  some (0, [(OprType.src, 257, VgprMsbRole.src0), (.src, 260, .src0), (.vgpr, 2, .src1)],
    [(OprType.vgpr, 4, VgprMsbRole.dst), (.vgpr, 5, .dst)])
#guard match run [dec (vopd xMov xAdd 4 (256 + 1) 0 5 (256 + 4) 2)] vdin with
  | some t => lane t 4 9 == 9 && lane t 5 9 == 1100 && t.pc == 8
  | none => false
-- VOPD3 runs: v_dual_fmac_f32 v0, s0, v0 :: v_dual_fmac_f32 v0, s0, v0 (s0 = 1.0, v0 = 2.0):
-- both slots read v0 = 2.0 and compute 4.0; Y commits last.
#guard match run [{ cls := 0, words := #[0xCF000000, 0, 0, 0] }]
    (fill (s0.writeSgpr 0 0x3F800000) 0 fun _ => 0x40000000) with
  | some t => lane t 0 0 == 0x40800000 && lane t 0 31 == 0x40800000
  | none => false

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

/-! ## The native gate sequences

The twelve `S_SETREG*` / `S_SET_VGPR_MSB` sequences p8-isarec recorded on native rocjitsu
(`oracle/isarec/fixtures/cdna5/SOPK-00.jsonl.gz` and `SOPP-00.jsonl.gz`, controls `gate_setreg_*`
and `gate_msb_*`, corpus `e4d9b492`), replayed from the recorded words: MODE and the latch after
every step as the recorder reports them (`sequence.steps`), and the register the closing
`v_mov_b32 v20, v10` writes with the source bank it reads (`post.v`). Before each sequence MODE is
0x3F0 and lane 0 of v10, v266, v522, v778 holds 0xB0000000, 0xB1000000, 0xB2000000, 0xB3000000. -/

/-- The recorded pre-state of the gate sequences (only the fields the sequences read). -/
def gpre : WaveState cfg :=
  let s := s0.setModeRaw 0x3F0
  let s := fill s 10 fun l => 0xB0000000 + BitVec.ofNat 32 l
  let s := fill s 266 fun l => 0xB1000000 + BitVec.ofNat 32 l
  let s := fill s 522 fun l => 0xB2000000 + BitVec.ofNat 32 l
  fill s 778 fun l => 0xB3000000 + BitVec.ofNat 32 l

/-- MODE and the latch after each issued instruction, and the final state (none on a gap). -/
def trace (is : List Inst) (s : WaveState cfg) : List (BitVec 32 × Bool) × Option (WaveState cfg) :=
  is.foldl (fun (acc, st?) i =>
    match st? with
    | none => (acc, none)
    | some st =>
      match issue cfg i st with
      | .done t _ _ => (acc ++ [(t.mode, t.ext.setregVgprMsbHazard)], some t)
      | .gap _ => (acc, none)) ([], some s)

/-- One replay agrees with the record: the per-step MODE and latch, the closing move's
destination register `dst` holding `v` in lane 0, and v20 untouched unless it is `dst`. -/
def gate1 (is : List Inst) (s : WaveState cfg) (modes : List (BitVec 32)) (latch : List Bool)
    (dst : Nat) (v : BitVec 32) : Bool :=
  match trace is s with
  | (tr, some t) => tr.map (·.1) == modes && tr.map (·.2) == latch && lane t dst 0 == v &&
      (dst == 20 || lane t 20 0 == 0)
  | (_, none) => false

/-- A gate sequence agrees with its record, hand-built and decoded from its words. -/
def gate (is : List Inst) (s : WaveState cfg) (modes : List (BitVec 32)) (latch : List Bool)
    (dst : Nat) (v : BitVec 32) : Bool :=
  gate1 is s modes latch dst v && gate1 (is.map dec) s modes latch dst v

/-- `hwreg(MODE, 0, 32)` (SIMM16 0xF801) and the closing `v_mov_b32 v20, v10` (0x7E28030A). -/
def modeAll : Nat := 0xF801
def gmov : Inst := vMov 20 10

#guard (gmov.words, (sSetregImm32 modeAll 0x93F0).words, (sSetreg modeAll 34).words,
  (sSetVgprMsb 0xC0).words, (sSetVgprMsb 0x81).words, (sSetregImm32 (hwreg 1 0 4) 0x9003).words,
  (sSetregImm32 (hwreg 1 12 8) 0x9).words) ==
  (#[0x7E28030A], #[0xB980F801, 0x93F0], #[0xB922F801], #[0xBF8600C0], #[0xBF860081],
   #[0xB9801801, 0x9003], #[0xB9803B01, 0x9])

-- gate_setreg_then_msb: the imm32 write arms the latch; S_SET_VGPR_MSB 0xC0 is dropped.
#guard gate [sSetregImm32 modeAll 0x93F0, sSetVgprMsb 0xC0, gmov] gpre
  [0x93F0, 0x93F0, 0x93F0] [true, false, false] 276 0xB2000000
-- gate_setreg_nop_msb: S_NOP clears the latch; S_SET_VGPR_MSB 0xC0 takes effect.
#guard gate [sSetregImm32 modeAll 0x93F0, sNop, sSetVgprMsb 0xC0, gmov] gpre
  [0x93F0, 0x93F0, 0x33F0, 0x33F0] [true, false, false, false] 788 0xB0000000
-- gate_setreg_setreg: a second imm32 write takes effect and re-arms.
#guard gate [sSetregImm32 modeAll 0x93F0, sSetregImm32 modeAll 0x33F0, gmov] gpre
  [0x93F0, 0x33F0, 0x33F0] [true, true, false] 788 0xB0000000
-- gate_setreg_setreg_msb: ... so the following S_SET_VGPR_MSB 0x81 is dropped.
#guard gate [sSetregImm32 modeAll 0x93F0, sSetregImm32 modeAll 0x33F0, sSetVgprMsb 0x81, gmov]
  gpre [0x93F0, 0x33F0, 0x33F0, 0x33F0] [true, true, false, false] 788 0xB0000000
-- gate_setreg_slice: hwreg(MODE, 0, 4) with 0x9003 sets the selectors to 0x42 (MODE 0x93F3).
#guard gate [sSetregImm32 (hwreg 1 0 4) 0x9003, gmov] gpre
  [0x93F3, 0x93F3] [true, false] 276 0xB2000000
-- gate_setreg_field: hwreg(MODE, 12, 8) with 0x9 leaves MODE (and the selectors) unchanged.
#guard gate [sSetregImm32 (hwreg 1 12 8) 0x9, gmov] gpre
  [0x3F0, 0x3F0] [true, false] 20 0xB0000000
-- gate_setreg_b32_msb: S_SETREG_B32 does not arm; S_SET_VGPR_MSB 0xC0 takes effect.
#guard gate [sSetreg modeAll 34, sSetVgprMsb 0xC0, gmov] (gpre.writeSgpr 34 0x93F0)
  [0x93F0, 0x33F0, 0x33F0] [false, false, false] 788 0xB0000000
-- gate_setreg_b32_setreg_b32.
#guard gate [sSetreg modeAll 78, sSetreg modeAll 77, gmov]
  ((gpre.writeSgpr 78 0x93F0).writeSgpr 77 0x33F0)
  [0x93F0, 0x33F0, 0x33F0] [false, false, false] 788 0xB0000000
-- gate_setreg_imm_then_setreg_b32_msb: S_SETREG_B32 consumes the latch; 0x81 takes effect.
#guard gate [sSetregImm32 modeAll 0x93F0, sSetreg modeAll 91, sSetVgprMsb 0x81, gmov]
  (gpre.writeSgpr 91 0x33F0) [0x93F0, 0x33F0, 0x63F0, 0x63F0] [true, false, false, false]
  532 0xB1000000
-- gate_msb_hazard: an armed latch at entry drops S_SET_VGPR_MSB 0xC0.
#guard gate [sSetVgprMsb 0xC0, gmov] gpre.armSetregVgprMsbHazard
  [0x3F0, 0x3F0] [false, false] 20 0xB0000000
-- gate_msb_no_hazard.
#guard gate [sSetVgprMsb 0xC0, gmov] gpre [0x33F0, 0x33F0] [false, false] 788 0xB0000000
-- gate_msb_msb: back-to-back S_SET_VGPR_MSB both take effect.
#guard gate [sSetVgprMsb 0xC0, sSetVgprMsb 0x81, gmov] gpre
  [0x33F0, 0x63F0, 0x63F0] [false, false, false] 532 0xB1000000

/-! ## Table and family -/

-- Class 1 (`s_mov_b32`, SALU) is covered: s_mov_b32 s2, s0 copies and advances PC by 4.
#guard match issueWords cfg #[0xBE820000] (s0.writeSgpr 0 7) with
  | .done t _ _ => t.readCell (.sgpr 2) == 7 && t.pc == 4
  | .gap _ => false
-- A class id outside the cdna5 classes is a reported gap.
#guard gaps [{ cls := Table.classCount5, words := #[0] }]
-- A VGLOBAL transpose load (class 1622, `global_load_tr6_b96 v[30:32], v[10:11], off`) has its
-- form and issues (p8-mem2).
#guard (Table.forms5 1622).isSome
#guard !gaps [{ cls := 1622, words := #[0xEE1D007C, 0x0A00001E, 0x0000000A] }]
-- The cdna5 table refuses a cdna4 wave.
#guard match issue WaveConfig.gfx950Full sNop (WaveState.dispatchRaw _ {} 0) with
  | .gap _ => true
  | .done .. => false

end RjIsa.Verify.ExecCdna5Pilot
