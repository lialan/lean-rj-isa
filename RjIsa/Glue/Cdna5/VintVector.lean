-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VintCore
import RjArith.Api.Register
import RjArith.Api.IntegerBits
import RjArith.Api.IntegerWide

/-!
# Integer VALU glue on cdna5 (unit p8-vint)

Ports of the shared integer helpers of `rj_arith_vector_exec.h` with Wave32 entries, over the
sources with their DPP read delegates (`RjIsa.Exec.Cdna5.Src`): `execute_unary32`,
`execute_binary32`, `execute_move32`, `execute_ternary32`, `execute_integer16`,
`execute_carry32<_, false>`, `execute_conditional`, `execute_binary64`, `execute_shift64`,
`execute_shift_add64`, `execute_mad64`, `execute_mad64_nc`, `execute_pair_move<false>`,
`execute_qsad` and `execute_packed_permutation`.

Every helper publishes through `vector32ResultP` or `vector64ResultP` (`RjIsa.Glue.Cdna5`):
nothing after a failed source read; the entry runs on the destination storage with `lanes &
vgpr_write_mask` when the direct path admits the destination, otherwise on a staged copy with
the caller's lanes (helpers whose callback ignores its mask pass their own); an error code
reports `UnsupportedOperandValue`; otherwise `d` is written on the lanes, narrowed by the VGPR
write mask.

The fast paths the generated bodies try first (`try_move_vgpr_half`, `try_vop2_logic`,
`try_add_shift2`, `try_cndmask_inplace_ones`) run the same entry on the same lanes of the same
registers when they apply, so the helpers here are the specification of both.
-/

namespace RjIsa.Glue.Cdna5

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP byteBitMask)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5 RjArith

/-- `execute_unary32`: an empty EXEC does nothing; the source on EXEC with bytes `aB`; the
destination bytes `dB` (`0xF` admits the direct path).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1032-1050 @ e74d2436 -/
def executeUnary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a : Src) (aB dB : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput32BytesP c a exec aB)
  let (ws, _) ← vector32ResultP c name m flags mods dst exec wa [("a", lanes32 va)] (dB == 0xF)
    dB none
  return { writes := ws }

/-- `execute_binary32` (no packed negations): an empty EXEC does nothing; A (bytes `aB`) and B on
EXEC; the destination bytes `dB`, preserved when `preserve` (`preserve_destination`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1003-1030 @ e74d2436 -/
def executeBinary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b : Src) (dB : BitVec 4 := 0xF) (aB : BitVec 4 := 0xF)
    (preserve : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput32BytesP c a exec aB)
  let (vb, wb) ← liftRd (srcInput32P c b exec)
  let (ws, _) ← vector32ResultP c name m flags mods dst exec (wa ++ wb)
    [("a", lanes32 va), ("b", lanes32 vb)] (dB == 0xF || preserve) dB none preserve
  return { writes := ws }

/-- `execute_move32` without SDWA (cdna5 has none): `execute_unary32` with
`rj_arith_v_mov_b32_w32`, the CU flags and no modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1087-1121 @ e74d2436 -/
def executeMove32 (c : WaveConfig) (dst : Opnd) (a : Src) : Body :=
  executeUnary32 c "rj_arith_v_mov_b32_w32" Api.rj_arith_v_mov_b32_w32 c.arithmeticFlags 0 dst a
    0xF 0xF

/-- `execute_ternary32` (no packed negations, full source mask, no count byte): an empty EXEC
does nothing; A and B keep bytes `aB`/`bB`, C whole words, all on EXEC; the result is published
on `EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1175-1205 @ e74d2436 -/
def executeTernary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) (aB bB : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput32BytesP c a exec aB)
  let (vb, wb) ← liftRd (srcInput32BytesP c b exec bB)
  let (vc, wc) ← liftRd (srcInput32P c cc exec)
  let (ws, _) ← vector32ResultP c name m flags mods dst (exec &&& wm) (wa ++ wb ++ wc)
    [("a", lanes32 va), ("b", lanes32 vb), ("c", lanes32 vc)] true 0xF none
  return { writes := ws }

/-- `execute_integer16<n, zeroHigh, full>`: an empty EXEC does nothing; the `n` sources on EXEC,
each keeping the half its HIGH bit selects (whole words with `full`); the staged result is
published on the half HIGH_D selects, or the whole word with `zeroHigh`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:457-513 @ e74d2436 -/
def executeInteger16 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (n : Nat) (zeroHigh full : Bool) (dst : Opnd) (a b cc : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let sel (hi : BitVec 64) : BitVec 4 :=
    if full then 0xF else if mods &&& hi != 0 then 0xC else 0x3
  let (va, wa) ← liftRd (srcInput32BytesP c a exec (sel aluHighA))
  let (vb, wb) ← liftRd (if 2 ≤ n then srcInput32BytesP c b exec (sel aluHighB)
    else pure (zeroLanes, []))
  let (vc, wc) ← liftRd (if n == 3 then srcInput32BytesP c cc exec (sel aluHighC)
    else pure (zeroLanes, []))
  let dB : BitVec 4 := if mods &&& aluHighD != 0 then 0xC else if zeroHigh then 0xF else 0x3
  let ops : List (String × RjArith.Operand) :=
    [("a", lanes32 va)] ++ (if 2 ≤ n then [("b", lanes32 vb)] else []) ++
      (if n == 3 then [("c", lanes32 vc)] else [])
  let (ws, _) ← vector32ResultP c name m flags mods dst exec (wa ++ wb ++ wc) ops false dB none
  return { writes := ws }

/-- `execute_carry32<withCarry, false>`: A and B on EXEC (none for an empty EXEC); the entry runs
with EXEC and the Wave32 carry-in word `cin` (directly only when EXEC lies in the VGPR write
mask); `d` is published on `EXEC & vgpr_write_mask`; after a successful publication the commit
receives the carry-out mask (an empty EXEC still commits the entry's mask). `rs` are the
carry-in reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:719-757 @ e74d2436 -/
def executeCarry32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b : Src) (withCarry : Bool) (cin : BitVec 64) (rs : List Write)
    (commit : BitVec 64 → Rd (List Write)) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (srcInput32P c a exec)
  let (vb, wb) ← liftRd (srcInput32P c b exec)
  let (ws, out?) ← vector32ResultP c name m flags mods dst (exec &&& wm) (rs ++ wa ++ wb)
    ([("a", lanes32 va), ("b", lanes32 vb)] ++
      (if withCarry then [("input_carry", .ofWord (lo32 cin))] else []))
    (exec &&& ~~~wm == 0) 0xF (some exec)
  match out? with
  | none => return { writes := ws }
  | some out =>
    let cw ← liftRd (commit (outMask out "carry"))
    return { writes := ws ++ cw }

/-- `execute_conditional<half>` behind the generated `if (!wf.exec()) return;`: A on the EXEC
lanes the condition clears, B on those it sets (the halves HIGH_A/HIGH_B select for `half`); the
entry gets the Wave32 condition word; published on `EXEC & vgpr_write_mask` (the half HIGH_D
selects, staged, for `half`). `rs` are the condition reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:412-455 @ e74d2436 -/
def executeConditional (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (half : Bool) (dst : Opnd) (a b : Src) (cond : BitVec 64) (rs : List Write) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let hb (hi : BitVec 64) : BitVec 4 := if !half then 0xF else if mods &&& hi != 0 then 0xC else 0x3
  let (va, wa) ← liftRd (srcInput32BytesP c a (exec &&& ~~~cond) (hb aluHighA))
  let (vb, wb) ← liftRd (srcInput32BytesP c b (exec &&& cond) (hb aluHighB))
  let (ws, _) ← vector32ResultP c name m flags mods dst (exec &&& wm) (rs ++ wa ++ wb)
    [("a", lanes32 va), ("b", lanes32 vb), ("condition", .ofWord (lo32 cond))] (!half)
    (hb aluHighD) none
  return { writes := ws }

/-- `execute_binary64`: an empty EXEC does nothing; the 64-bit A and B on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:593-610 @ e74d2436 -/
def executeBinary64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput64P c a exec)
  let (vb, wb) ← liftRd (srcInput64P c b exec)
  let (ws, _) ← vector64ResultP c name m flags mods dst exec (wa ++ wb)
    [("a", pair32 va), ("b", pair32 vb)] true none
  return { writes := ws }

/-- `execute_shift64`: an empty EXEC does nothing; the 32-bit count A and the 64-bit B on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:635-654 @ e74d2436 -/
def executeShift64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput32P c a exec)
  let (vb, wb) ← liftRd (srcInput64P c b exec)
  let (ws, _) ← vector64ResultP c name m flags mods dst exec (wa ++ wb)
    [("a", lanes32 va), ("b", pair32 vb)] true none
  return { writes := ws }

/-- `execute_shift_add64`: an empty EXEC does nothing; the 64-bit A, the 32-bit count B and the
64-bit C on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:612-634 @ e74d2436 -/
def executeShiftAdd64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput64P c a exec)
  let (vb, wb) ← liftRd (srcInput32P c b exec)
  let (vc, wc) ← liftRd (srcInput64P c cc exec)
  let (ws, _) ← vector64ResultP c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", pair32 va), ("b", lanes32 vb), ("c", pair32 vc)] true none
  return { writes := ws }

/-- `execute_mad64`: an empty EXEC only validates (the entry with no lanes) and commits a zero
carry mask; otherwise A, B and the 64-bit C on EXEC, the entry with EXEC (directly only when EXEC
lies in the write mask), `d` published on EXEC (narrowed by the VGPR write mask) and the carry
mask committed after a successful publication.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:656-697 @ e74d2436 -/
def executeMad64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) (commit : BitVec 64 → Rd (List Write)) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then
    let out? ← callMirror name m (frame32 flags mods 0
      [("d", zeros32 2), ("a", zeros32 1), ("b", zeros32 1), ("c", zeros32 2)])
    match out? with
    | none => return { writes := [.error .unsupportedOperandValue] }
    | some _ =>
      let cw ← liftRd (commit 0)
      return { writes := cw }
  let (va, wa) ← liftRd (srcInput32P c a exec)
  let (vb, wb) ← liftRd (srcInput32P c b exec)
  let (vc, wc) ← liftRd (srcInput64P c cc exec)
  let (ws, out?) ← vector64ResultP c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", lanes32 va), ("b", lanes32 vb), ("c", pair32 vc)] (exec &&& ~~~wm == 0) (some exec)
  match out? with
  | none => return { writes := ws }
  | some out =>
    let cw ← liftRd (commit (outMask out "carry"))
    return { writes := ws ++ cw }

/-- `execute_mad64_nc`: A, B and the 64-bit C on EXEC (none for an empty EXEC), `d` published on
EXEC (an empty EXEC still runs the entry with no lanes).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:699-717 @ e74d2436 -/
def executeMad64Nc (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  let (va, wa) ← liftRd (srcInput32P c a exec)
  let (vb, wb) ← liftRd (srcInput32P c b exec)
  let (vc, wc) ← liftRd (srcInput64P c cc exec)
  let (ws, _) ← vector64ResultP c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", lanes32 va), ("b", lanes32 vb), ("c", pair32 vc)] true none
  return { writes := ws }

/-- `execute_pair_move<false>` (`V_MOV_B64`): an empty EXEC does nothing; the 64-bit source on
EXEC; `rj_arith_v_mov_b64_w32` with the CU flags and no modifiers, published on
`EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:562-591 @ e74d2436 -/
def executePairMove (c : WaveConfig) (dst : Opnd) (a : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (srcInput64P c a exec)
  let (ws, _) ← vector64ResultP c "rj_arith_v_mov_b64_w32" Api.rj_arith_v_mov_b64_w32
    c.arithmeticFlags 0 dst (exec &&& wm) wa [("a", pair32 va)] true none
  return { writes := ws }

/-- Operand `o` advanced by `r` registers as a 32-bit word (`encoding_value_ + reg`, same type
and VGPR-MSB role).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:876-880 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:495-498 @ e74d2436 -/
def wordOf (o : Opnd) (r : Nat) : Opnd := { o with ev := o.ev + r, size := 32 }

/-- The words `0..n-1` of a multi-word result written on `lanes` (`wordOf dst r` with
`write_lane`, or the byte-mask view of the same words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:911-928 @ e74d2436 -/
def writeWordsP (c : WaveConfig) (dst : Opnd) (lanes : BitVec 64) (out : MirrorOut) :
    List Nat → Rd (List Write)
  | [] => pure []
  | r :: rs => do
    let w ← writeLanes32P c (wordOf dst r) lanes (outLaneR out "d" r)
    let ws ← writeWordsP c dst lanes out rs
    pure (w ++ ws)

/-- The four C words of the unpacked `execute_qsad` (`wordOf cc r` on `lanes`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:873-880 @ e74d2436 -/
def readWords4P (c : WaveConfig) (cc : Src) (lanes : BitVec 64) :
    Rd (Vector (RjArith.Vgpr 32) 4 × List Write) := do
  let (c0, w0) ← srcInput32P c { cc with o := wordOf cc.o 0 } lanes
  let (c1, w1) ← srcInput32P c { cc with o := wordOf cc.o 1 } lanes
  let (c2, w2) ← srcInput32P c { cc with o := wordOf cc.o 2 } lanes
  let (c3, w3) ← srcInput32P c { cc with o := wordOf cc.o 3 } lanes
  pure (#v[vgprOf32 c0, vgprOf32 c1, vgprOf32 c2, vgprOf32 c3], w0 ++ w1 ++ w2 ++ w3)

/-- `execute_qsad`: an empty `EXEC & vgpr_write_mask` does nothing; A (64-bit) and B on those
lanes, C as a pair (`packed`) or four words; nothing after a failed read; the packed form
publishes a pair (`write_vector64_result`), the four-word form writes the four destination words
on those lanes (directly or staged).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:840-929 @ e74d2436 -/
def executeQsad (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) (packed : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let (va, wa) ← liftRd (srcInput64P c a mask)
  let (vb, wb) ← liftRd (srcInput32P c b mask)
  if packed then
    let (vc, wc) ← liftRd (srcInput64P c cc mask)
    let (ws, _) ← vector64ResultP c name m flags mods dst mask (wa ++ wb ++ wc)
      [("a", pair32 va), ("b", lanes32 vb), ("c", pair32 vc)] true none
    return { writes := ws }
  let (vc, wc) ← liftRd (readWords4P c cc mask)
  let rs := wa ++ wb ++ wc
  if failed rs then return { writes := rs }
  let out? ← callMirror name m (frame32 flags mods mask
    [("d", zeros32 4), ("a", pair32 va), ("b", lanes32 vb), ("c", .ofVgprs vc)])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeWordsP c dst mask out (List.range 4))
    return { writes := rs ++ ws }

/-- An entry operand of `k` Wave32 VGPRs of a source read as a word (`k = 1`) or a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:460-478 @ e74d2436 -/
def regsOf (k : Nat) (v1 : Nat → BitVec 32) (v2 : Nat → BitVec 64) : RjArith.Operand :=
  if k == 1 then lanes32 v1 else pair32 v2

/-- `execute_packed_permutation<bits>`: an empty `EXEC & vgpr_write_mask` does nothing; A (a pair
for 8-bit selectors), B (a word for 4-bit values, else a pair) and the C pair on those lanes;
nothing after a failed read; the `bits / 2` result words are written on those lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:451-506 @ e74d2436 -/
def executePackedPermutation (c : WaveConfig) (name : String) (m : Mirror) (bits : Nat)
    (dst : Opnd) (a b cc : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let aRegs := if bits == 8 then 2 else 1
  let bRegs := if bits == 4 then 1 else 2
  let (a1, wa1) ← liftRd (if aRegs == 1 then srcInput32P c a mask else pure (zeroLanes, []))
  let (a2, wa2) ← liftRd (if aRegs == 2 then srcInput64P c a mask else pure (fun _ => 0, []))
  let (b1, wb1) ← liftRd (if bRegs == 1 then srcInput32P c b mask else pure (zeroLanes, []))
  let (b2, wb2) ← liftRd (if bRegs == 2 then srcInput64P c b mask else pure (fun _ => 0, []))
  let (vc, wc) ← liftRd (srcInput64P c cc mask)
  let rs := wa1 ++ wa2 ++ wb1 ++ wb2 ++ wc
  if failed rs then return { writes := rs }
  let out? ← callMirror name m (frame32 c.arithmeticFlags 0 mask
    [("d", zeros32 (bits / 2)), ("a", regsOf aRegs a1 a2), ("b", regsOf bRegs b1 b2),
     ("c", pair32 vc)])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeWordsP c dst mask out (List.range (bits / 2)))
    return { writes := rs ++ ws }

end RjIsa.Glue.Cdna5
