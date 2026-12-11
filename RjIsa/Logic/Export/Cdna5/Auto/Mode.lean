-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Adapt

/-!
# Exported gfx1250 goals: the contract MODE's VGPR-MSB field

The only fact the generated proofs (`tools/isadiff/auto5.py`) take from the contract's MODE is
that it selects VGPR-MSB bank 0 (`hb` of `goal_of_auto`, `keep_of_auto`), i.e. that MODE[19:12]
is 0 (`WaveState.vgprMsbMode`). `Proofs.Pr247220.msb_f0` states it for MODE 0xf0;
`msb_of_mode` states it for every MODE whose field is 0, decided on the literal. A kernel's
region runs after its prologue's `s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1`, so its
entry MODE is 0x020000f0. Bit 25 is no field of the model's MODE (`State/Access.lean`, "MODE").
-/

namespace RjIsa.Logic.Export.Cdna5.Auto

open RjIsa RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Export (Contract)

/-- A contract MODE `m` whose VGPR-MSB field MODE[19:12] is 0 selects VGPR-MSB bank 0. -/
theorem msb_of_mode {k : Contract} {m : BitVec 32} (h : k.mode = m)
    (hm : (m >>> WaveState.vgprMsbModeShift).setWidth 8 = 0) (s : WaveState cfg)
    (hs : s.mode = k.mode) : s.vgprMsbMode = 0 := by
  rw [WaveState.vgprMsbMode, hs, h, hm]
  decide

end RjIsa.Logic.Export.Cdna5.Auto
