-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintCompare
import RjArith.Api.Register
import RjArith.Api.IntegerBits

/-!
# Integer VALU glue (unit U-VINT)

Ports of the shared integer helpers of `rj_arith_vector_exec.h` with Wave64 entries:
`execute_unary32`, `execute_binary32`, `execute_ternary32` (with the CDNA4 `V_PERM_B32` direct
path), `execute_integer16`, `execute_carry32`, `execute_conditional`, `execute_shift64`,
`execute_shift_add64`, `execute_mad64`, `execute_pair_move` and `execute_qsad`.

Every helper publishes through `vector32ResultP` (`write_vector32_result`) or `vector64ResultP`
(`write_vector64_result`):

* nothing after a failed source read;
* the entry runs on the destination storage with `lanes & vgpr_write_mask` when the direct path
  admits the destination (`bulkWritableP`), otherwise on zeros with `lanes`; helpers whose
  callback ignores its mask argument pass their own EXEC (`fixed`);
* an error code reports `UnsupportedOperandValue`;
* otherwise the entry's `d` is written on `lanes`, narrowed by the VGPR write mask (direct
  stores and staged views write the same lanes); the result carries the entry's outputs when the
  publication did not fail (the `success` the carry and MAD commits test).

The DPP/SDWA paths of the VOP1/VOP2 bodies (`execute_modifier_impl`, `try_execute_sdwa_*`,
`execute_sdwa_carry32`) are model gaps; the bodies detect them before calling these helpers.
-/

namespace RjIsa.Glue

open RjIsa.Operand RjIsa.Exec RjArith

/-- `write_vector32_result` (without `preserve_destination`): see the module docstring. `rs` are
the source reads, `ops` the entry's source operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:364-410 @ e74d2436 -/
def vector32ResultP (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × Operand))
    (allowDirect : Bool) (bm : BitVec 4) (fixed : Option (BitVec 64)) :
    BodyM (List Write × Option MirrorOut) := do
  if failed rs then return (rs, none)
  let direct ← liftRd (if allowDirect && bm == 0xF then bulkWritableP c dst 1 else pure false)
  let wm ← liftRd (vgprWriteMaskP c)
  let exec := fixed.getD (if direct then lanes &&& wm else lanes)
  let out? ← callMirror name m (kernelFrame flags mods exec (("d", .ofVgprs (zeroVgprs 1)) :: ops))
  match out? with
  | none => return (rs ++ [.error .unsupportedOperandValue], none)
  | some out =>
    let ws ← liftRd (writeLanesBytesP c dst lanes (outLane out "d") bm)
    return (rs ++ ws, if failed ws then none else some out)

/-- `write_vector64_result`: as `vector32ResultP` for a VGPR-pair destination (`d` two
registers), published with `write_lane64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:517-558 @ e74d2436 -/
def vector64ResultP (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × Operand))
    (allowDirect : Bool) (fixed : Option (BitVec 64)) :
    BodyM (List Write × Option MirrorOut) := do
  if failed rs then return (rs, none)
  let direct ← liftRd (if allowDirect then bulkWritableP c dst 2 else pure false)
  let wm ← liftRd (vgprWriteMaskP c)
  let exec := fixed.getD (if direct then lanes &&& wm else lanes)
  let out? ← callMirror name m (kernelFrame flags mods exec (("d", .ofVgprs (zeroVgprs 2)) :: ops))
  match out? with
  | none => return (rs ++ [.error .unsupportedOperandValue], none)
  | some out =>
    let ws ← liftRd (writeLanes64P c dst lanes
      (fun l => pack (outLaneR out "d" 1 l) (outLaneR out "d" 0 l)))
    return (rs ++ ws, if failed ws then none else some out)

/-- A one-VGPR entry operand. -/
private abbrev v1 (f : Nat → BitVec 32) : Operand := .ofVgpr (vgprOf f)

/-- `execute_unary32` (source bytes `0xF`): an empty EXEC does nothing; the source on EXEC; the
destination bytes `dBytes` (`0xF` admits the direct path).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1032-1050 @ e74d2436 -/
def executeUnary32B (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a : Opnd) (dBytes : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (ws, _) ← vector32ResultP c name m flags mods dst exec wa [("a", v1 va)] (dBytes == 0xF)
    dBytes none
  return { writes := ws }

/-- `execute_binary32` (default bytes, no packed negations): an empty EXEC does nothing; A and B
on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1003-1030 @ e74d2436 -/
def executeBinary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  let (ws, _) ← vector32ResultP c name m flags mods dst exec (wa ++ wb)
    [("a", v1 va), ("b", v1 vb)] true 0xF none
  return { writes := ws }

/-- `execute_ternary32` (no packed negations, full source mask): an empty EXEC does nothing; A
and B keep bytes `aB`/`bB`, C is shifted down by `countByte` bytes (CDNA ALIGN); the result is
published on `EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1175-1205 @ e74d2436 -/
def executeTernary32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (aB bB : BitVec 4) (countByte : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32BytesP c a exec aB)
  let (vb, wb) ← liftRd (vectorInput32BytesP c b exec bB)
  let (vc, wc) ← liftRd (vectorInput32P c cc exec)
  let vc := if countByte == 0 then vc else fun l => vc l >>> (8 * countByte)
  let (ws, _) ← vector32ResultP c name m flags mods dst (exec &&& wm) (wa ++ wb ++ wc)
    [("a", v1 va), ("b", v1 vb), ("c", v1 vc)] true 0xF none
  return { writes := ws }

/-- `execute_integer16<n, zeroHigh, full>`: an empty EXEC does nothing; the `n` sources on EXEC,
each keeping the half its HIGH bit selects (whole words with `full`); the staged result is
published on the half HIGH_D selects, or the whole word with `zeroHigh`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:457-513 @ e74d2436 -/
def executeInteger16 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (n : Nat) (zeroHigh full : Bool) (dst a b cc : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let sel (hi : BitVec 64) : BitVec 4 :=
    if full then 0xF else if mods &&& hi != 0 then 0xC else 0x3
  let (va, wa) ← liftRd (vectorInput32BytesP c a exec (sel aluHighA))
  let (vb, wb) ← liftRd (if 2 ≤ n then vectorInput32BytesP c b exec (sel aluHighB)
    else pure (fun _ => 0, []))
  let (vc, wc) ← liftRd (if n == 3 then vectorInput32BytesP c cc exec (sel aluHighC)
    else pure (fun _ => 0, []))
  let dB : BitVec 4 := if mods &&& aluHighD != 0 then 0xC else if zeroHigh then 0xF else 0x3
  let (ws, _) ← vector32ResultP c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", v1 va), ("b", v1 vb), ("c", v1 vc)] false dB none
  return { writes := ws }

/-- `execute_carry32<withCarry, false>` (legacy CDNA carry): A and B on EXEC (none for an empty
EXEC); the entry runs with EXEC and the carry-in mask `cin`, directly only when EXEC lies in the
VGPR write mask; `d` is published on `EXEC & vgpr_write_mask`; after a successful publication
the commit receives the carry-out mask (an empty EXEC still commits the entry's mask). `rs` are
the carry-in reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:719-757 @ e74d2436 -/
def executeCarry32 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) (cin : BitVec 64) (rs : List Write) (commit : BitVec 64 → Rd (List Write)) :
    Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  let (ws, out?) ← vector32ResultP c name m flags mods dst (exec &&& wm) (rs ++ wa ++ wb)
    [("a", v1 va), ("b", v1 vb), ("input_carry", .ofWord cin)] (exec &&& ~~~wm == 0) 0xF
    (some exec)
  match out? with
  | none => return { writes := ws }
  | some out =>
    let cw ← liftRd (commit (outMask out "carry"))
    return { writes := ws ++ cw }

/-- `execute_conditional<false>` behind the generated `if (!wf.exec()) return;`: A on the EXEC
lanes the condition clears, B on those it sets; published on `EXEC & vgpr_write_mask`. `rs` are
the condition reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:412-455 @ e74d2436 -/
def executeConditional (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) (cond : BitVec 64) (rs : List Write) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (vectorInput32P c a (exec &&& ~~~cond))
  let (vb, wb) ← liftRd (vectorInput32P c b (exec &&& cond))
  let (ws, _) ← vector32ResultP c name m flags mods dst (exec &&& wm) (rs ++ wa ++ wb)
    [("a", v1 va), ("b", v1 vb), ("condition", .ofWord cond)] true 0xF none
  return { writes := ws }

/-- `execute_shift64`: an empty EXEC does nothing; the 32-bit count A and the 64-bit B on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:635-654 @ e74d2436 -/
def executeShift64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput64P c b exec)
  let (ws, _) ← vector64ResultP c name m flags mods dst exec (wa ++ wb)
    [("a", v1 va), ("b", .ofVgprs (vgprPairOf vb))] true none
  return { writes := ws }

/-- `execute_shift_add64`: an empty EXEC does nothing; the 64-bit A, the 32-bit count B and the
64-bit C on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:612-634 @ e74d2436 -/
def executeShiftAdd64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput64P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  let (vc, wc) ← liftRd (vectorInput64P c cc exec)
  let (ws, _) ← vector64ResultP c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", .ofVgprs (vgprPairOf va)), ("b", v1 vb), ("c", .ofVgprs (vgprPairOf vc))] true none
  return { writes := ws }

/-- `execute_mad64`: an empty EXEC only validates (the entry with no lanes) and commits a zero
carry mask; otherwise A, B and the 64-bit C on EXEC, the entry with EXEC (directly only when EXEC
lies in the write mask), `d` published on `EXEC & vgpr_write_mask` and the carry mask committed
after a successful publication.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:656-697 @ e74d2436 -/
def executeMad64 (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (commit : BitVec 64 → Rd (List Write)) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then
    let out? ← callMirror name m (kernelFrame flags mods 0
      [("d", .ofVgprs (zeroVgprs 2)), ("a", .ofVgprs (zeroVgprs 1)), ("b", .ofVgprs (zeroVgprs 1)),
       ("c", .ofVgprs (zeroVgprs 2))])
    match out? with
    | none => return { writes := [.error .unsupportedOperandValue] }
    | some _ =>
      let cw ← liftRd (commit 0)
      return { writes := cw }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  let (vc, wc) ← liftRd (vectorInput64P c cc exec)
  let (ws, out?) ← vector64ResultP c name m flags mods dst (exec &&& wm) (wa ++ wb ++ wc)
    [("a", v1 va), ("b", v1 vb), ("c", .ofVgprs (vgprPairOf vc))] (exec &&& ~~~wm == 0)
    (some exec)
  match out? with
  | none => return { writes := ws }
  | some out =>
    let cw ← liftRd (commit (outMask out "carry"))
    return { writes := ws ++ cw }

/-- `execute_pair_move<false>` (`V_MOV_B64`): an empty EXEC does nothing; the 64-bit source on
EXEC; `rj_arith_v_mov_b64_w64` with the CU flags and no modifiers, published on
`EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:562-591 @ e74d2436 -/
def executePairMove (c : WaveConfig) (dst a : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (vectorInput64P c a exec)
  let (ws, _) ← vector64ResultP c "rj_arith_v_mov_b64_w64" Api.rj_arith_v_mov_b64_w64
    c.arithmeticFlags 0 dst (exec &&& wm) wa [("a", .ofVgprs (vgprPairOf va))] true none
  return { writes := ws }

/-- Operand `o` advanced by `r` registers as a 32-bit word (`word.encoding_value_ = ... + reg`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:876 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:908 @ e74d2436 -/
def wordOf (o : Opnd) (r : Nat) : Opnd := { o with ev := o.ev + r, size := 32 }

/-- `execute_qsad`: an empty `EXEC & vgpr_write_mask` does nothing; A (64-bit) and B on those
lanes, C as a pair (`packed`) or four words; nothing after a failed read; the packed form
publishes a pair (`write_vector64_result`), the four-word form writes the four destination words
on those lanes (directly or staged).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:840-929 @ e74d2436 -/
def executeQsad (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (packed : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput64P c a mask)
  let (vb, wb) ← liftRd (vectorInput32P c b mask)
  if packed then
    let (vc, wc) ← liftRd (vectorInput64P c cc mask)
    let (ws, _) ← vector64ResultP c name m flags mods dst mask (wa ++ wb ++ wc)
      [("a", .ofVgprs (vgprPairOf va)), ("b", v1 vb), ("c", .ofVgprs (vgprPairOf vc))] true none
    return { writes := ws }
  let (c0, w0) ← liftRd (vectorInput32P c (wordOf cc 0) mask)
  let (c1, w1) ← liftRd (vectorInput32P c (wordOf cc 1) mask)
  let (c2, w2) ← liftRd (vectorInput32P c (wordOf cc 2) mask)
  let (c3, w3) ← liftRd (vectorInput32P c (wordOf cc 3) mask)
  let rs := wa ++ wb ++ w0 ++ w1 ++ w2 ++ w3
  if failed rs then return { writes := rs }
  let out? ← callMirror name m (kernelFrame flags mods mask
    [("d", .ofVgprs (zeroVgprs 4)), ("a", .ofVgprs (vgprPairOf va)), ("b", v1 vb),
     ("c", .ofVgprs #v[vgprOf c0, vgprOf c1, vgprOf c2, vgprOf c3])])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let w0 ← liftRd (writeLanes32P c (wordOf dst 0) mask (outLaneR out "d" 0))
    let w1 ← liftRd (writeLanes32P c (wordOf dst 1) mask (outLaneR out "d" 1))
    let w2 ← liftRd (writeLanes32P c (wordOf dst 2) mask (outLaneR out "d" 2))
    let w3 ← liftRd (writeLanes32P c (wordOf dst 3) mask (outLaneR out "d" 3))
    return { writes := rs ++ w0 ++ w1 ++ w2 ++ w3 }

/-- `decoded_vgpr()` index of a field-bearing operand (none for scalars and constants). -/
private def decodedVgpr (o : Opnd) : Option Nat :=
  if o.fieldless then none else resolvedVgprOffset o.type o.ev

/-- The `V_PERM_B32` CDNA4 direct path applies: Wave64, GPR indexing off, the destination and
every VGPR source in the ordinary VGPR bank (scalar sources are uniform).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1273-1322 @ e74d2436 -/
def permDirectP (c : WaveConfig) (dst a b sel : Opnd) : Rd Bool := do
  let mode ← getCell .mode
  let inBank (o : Opnd) : Bool := match decodedVgpr o with
    | some r => (c.vgprBank false).contains r 1
    | none => true
  let gprIdx := c.family.modeHasGprIdxEn && mode.getLsbD WaveState.modeGprIdxEnBit
  pure (c.waveSize == .w64 && !gprIdx && (decodedVgpr dst).isSome && inBank dst && inBank a &&
    inBank b && inBank sel)

/-- One `V_PERM_B32` direct-path source: a VGPR's lanes, or a uniform scalar on every lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1298-1315 @ e74d2436 -/
def permSourceP (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 32) × List Write) :=
  match decodedVgpr o with
  | some _ => vectorInput32P c o exec
  | none => do
    let (v, ws) ← readScalar32P c o
    pure (fun _ => v, ws)

/-- `V_PERM_B32` (VOP3): an empty EXEC does nothing; the CDNA4 direct path (`permDirectP`) runs
`rj_arith_v_perm_b32_w64` without modifiers on `EXEC & vgpr_write_mask`, or the uniform-selector
entry when the selector is scalar; otherwise `execute_ternary32` with CLAMP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:2072-2079 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1270-1338 @ e74d2436 -/
def executePermB32 (c : WaveConfig) (mods : BitVec 64) (dst a b sel : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let direct ← liftRd (permDirectP c dst a b sel)
  if !direct then
    return ← executeTernary32 c "rj_arith_v_perm_b32_w64" Api.rj_arith_v_perm_b32_w64
      c.arithmeticFlags mods dst a b sel 0xF 0xF 0
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  let (va, wa) ← liftRd (permSourceP c a exec)
  let (vb, wb) ← liftRd (permSourceP c b exec)
  match decodedVgpr sel with
  | some _ =>
    let (vs, wsel) ← liftRd (vectorInput32P c sel exec)
    let rs := wa ++ wb ++ wsel
    if failed rs then return { writes := rs }
    let out? ← callMirror "rj_arith_v_perm_b32_w64" Api.rj_arith_v_perm_b32_w64
      (kernelFrame c.arithmeticFlags 0 mask
        [("d", .ofVgprs (zeroVgprs 1)), ("a", v1 va), ("b", v1 vb), ("c", v1 vs)])
    match out? with
    | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
    | some out =>
      let ws ← liftRd (writeLanes32P c dst mask (outLane out "d"))
      return { writes := rs ++ ws }
  | none =>
    let (s, wsel) ← liftRd (readScalar32P c sel)
    let rs := wa ++ wb ++ wsel
    if failed rs then return { writes := rs }
    let out? ← callMirror "rj_arith_v_perm_b32_uniform_w64" Api.rj_arith_v_perm_b32_uniform_w64
      { flags := c.arithmeticFlags, exec? := some mask.toNat,
        operands := [("d", .ofElems (Vector.replicate 64 (0 : BitVec 32))),
          ("a", .ofElems (Vector.ofFn fun (l : Fin 64) => va l.val)),
          ("b", .ofElems (Vector.ofFn fun (l : Fin 64) => vb l.val)),
          ("selector", .ofWord s)] }
    match out? with
    | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
    | some out =>
      let ws ← liftRd (writeLanes32P c dst mask (outElem out "d"))
      return { writes := rs ++ ws }

/-! ## Diagnostics

The undefined-behaviour reports of the shapes (`Glue.Diag`), added around a body with
`Diag.withEvents`: the 64-bit sources (`VectorInput64`, `Diag.vector64`), the wave-mask reads of
carry-in and condition operands and the wave-mask commit of a scalar destination
(`write_wave_mask_scalar`). A commit runs exactly on a body's path without an execution error:
the paths that skip it report one, and a crossing destination (the only one with a diagnostic)
writes nothing. -/

/-- The diagnostics of a mask commit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:90-97,112-115 @ e74d2436 -/
def commitUbP (c : WaveConfig) (sd : Opnd) : Vint.MaskCommit → Rd (List Event)
  | .sdst | .sdstExec => Diag.maskDstP c sd
  | _ => pure []

/-- The diagnostics of `with_compare_inputs` (`compareInputsP`): the 64-bit sources, unless the
predicate is constant (`skip`) or EXEC is empty.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:22-50 @ e74d2436 -/
def compareInputsUbP (c : WaveConfig) (a b : Opnd) (bitsA bitsB : Nat) (skip : Bool) :
    Rd (List Event) := do
  let exec ← execMaskP c
  pure (if skip || exec == 0 then []
    else (if bitsA == 64 then Diag.vector64 c a exec else []) ++
      (if bitsB == 64 then Diag.vector64 c b exec else []))

/-- The diagnostics of `executeFloatCompare`'s reads: its `skip` for a constant predicate.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:97-142 @ e74d2436 -/
def floatCompareInputsUbP (c : WaveConfig) (m : Vint.CmpMirror) (bits : Nat) (a b : Opnd) :
    Rd (List Event) := do
  let mode ← getCell .mode
  compareInputsUbP c a b bits bits
    (cmpConstant m && !gfx950ConstantCompareReadsInputs c.arithmeticFlags (mode.getLsbD 8))

/-- The diagnostics of the 64-bit sources a shape reads on the lanes of EXEC (`sources`), or of
`EXEC & vgpr_write_mask` (`masked`, `execute_qsad`); none when that mask is empty.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:612-697 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:840-873 @ e74d2436 -/
def vector64UbP (c : WaveConfig) (sources : List Opnd) (masked : Bool := false) :
    Rd (List Event) := do
  let exec ← execMaskP c
  let wm ← vgprWriteMaskP c
  let mask := if masked then exec &&& wm else exec
  pure (sources.flatMap fun o => Diag.vector64 c o mask)

end RjIsa.Glue
