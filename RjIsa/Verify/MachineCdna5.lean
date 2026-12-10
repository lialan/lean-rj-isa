-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Isa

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
  `s_code_end` without a handler cancels the dispatch.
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

end RjIsa.Verify.MachineCdna5
