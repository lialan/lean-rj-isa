# The Phase 1 pilot (unit 1e)

The walking skeleton: four gfx950 forms (rocjitsu `cdna4`, Wave64) executed by Lean end to end,
checked against rocjitsu at the instruction level (O1) and inside rocjitsu (the FFI backend,
`lean` and `shadow` modes), with frame and functional lemmas.

| cdna4 class | Form | Body (`RjIsa.Exec.Hand.Cdna4`) |
|---|---|---|
| 127 `SAddU32Sop2` | `s_add_u32` (SOP2) | `sAddU32Sop2` |
| 265 `VMovB32Vop1` | `v_mov_b32_e32` (VOP1) | `vMovB32Vop1` |
| 551 `VAddF32Vop2` | `v_add_f32_e32` (VOP2) | `vAddF32Vop2` |
| 805 `VAddF32Vop3` | `v_add_f32_e64` (VOP3) | `vAddF32Vop3` |

## One execution model

A decoded instruction (`RjIsa.Decode.DecodedInst`) gives its operands with the setters the
decoder records (`srcOperandsMeta`, `dstOperandsMeta`, `docs/operands.md`). A class body reads
them through the operand layer (`readScalar32P`, `readLane32P`, ...), calls the rj-arith entry
through its Lean mirror (`RjIsa.Exec.callMirror`; `lean-rj-arith`, modes 0, 1, 2, 3, 7) and
returns its writes:

- `RjIsa.Exec.Body := ExceptT Gap Rd Result`: a read program ending in a `Result` (writes,
  ALU causes for `raise_alu_causes`, NaN allowances of written words) or a model `Gap`.
- A mirror error code (`RjError` codes 1-3) is the C entry's failure: the glue reports
  `UnsupportedOperandValue`, as the C++ helpers do. `notTranslated` or `badFrame` is a gap.
- Shared glue (`RjIsa.Glue`, cited ports of `rj_arith_vector_exec.h`/`rj_arith_float_exec.h`):
  `vectorInput32P` (lane-wise `read_lane` over EXEC, zeros elsewhere), `executeUnary32`,
  `executeMove32`, `executeFloatBinary32` (guest FP controls from MODE via `float32Flags`:
  rounding, FP32 denormals, DX10 clamp, IEEE; publication mask `EXEC & vgpr_write_mask`; TRAPSTS
  and pending causes on success).
- `RjIsa.Exec.Cdna4.forms` maps the class id to the body and the instruction kind (VALU, SALU,
  VSKIP). `Form.callback` is the class callback (`inst->execute`) on a decoded instruction; both
  the O1 executor and the FFI handlers run it.

Modifier paths:

- Literals and inline constants: the operand layer (`resolveSrcScalarP` and the lane readers).
- VOP3 `neg`, `abs`, `clamp`, `omod`: rj-arith instruction flags (`vop3Modifiers`).
- EXEC = 0: `v_add_f32` returns before the mode-3 rejection; `v_mov_b32` writes nothing.
- Mode 3 (strict with FP status): `v_add_f32` reports `UnsupportedOperandValue`.
- DPP and SDWA (`src0` = 250 or 249) of `v_mov_b32` and `v_add_f32` VOP2 are model gaps (not
  modeled, so the backend falls back; never a mismatch).

Boundaries (`RjIsa.Step`):

- `executeInstruction` (`ComputeUnitCore::execute_instruction`): `lockedX` around the callback:
  clear the error, `discards_valu_result`, the protected-TTMP SCC restore.
- `issue` (one ALU instruction at PC): decode the window, clear the error, VSKIP, clear pending
  causes, run locked; an execution error fails the instruction (PC unchanged, dispatch
  cancelled); otherwise PC advances. Decode failures and ALU exception delivery are gaps.

## O1

`RjIsaTest/O1/Compare.lean` registers `leanExecutor` (the callback and issue boundaries) and
compares post-slice, full state, effects and the execution error. NaN freedom is generic: a
written word passes when the mirror's allowed set (`MirrorOut`, via `RjIsa.Exec.Allow`) admits
it (`mirrorAllowance`). The generator gives the four classes a
`pilot` budget (`tools/isarec/gen.py` `BUDGETS`): per mode 0-3 EXEC = 0, sweeps, random sources,
VOP3 modifiers, a random VGPR write mask and the issue boundary, MODE variants in modes 0 and 2;
every record of these classes is a fixture.

Results on the committed corpus (pass; gaps in brackets):

| class | boundary | m0 | m1 | m2 | m3 | m7 |
|---|---|---|---|---|---|---|
| 127 | callback | 24 | 24 | 24 | 23 | 93 |
| 127 | issue | 1 | 1 | 1 | 2 | 4 |
| 265 | callback | 10 | 10 | 10 | 13 [2] | 44 [18] |
| 265 | issue | 1 | 1 | 1 | 2 | 4 |
| 551 | callback | 21 | 10 | 21 | 10 | 64 [18] |
| 551 | issue | 1 | 1 | 1 | 2 | 4 |
| 805 | callback | 38 | 27 | 38 | 19 | 119 |
| 805 | issue | 1 | 1 | 1 | 2 | 4 |

678 pass, 38 gaps (all DPP/SDWA), 0 failures. With `--no-nan-allowance` the same 678 pass: no
record needs the allowance.

## Through rocjitsu

`RjIsaFfi.Cdna4.handlers` registers the four classes; each handler is `Form.callback` converted
by `ofExec` (the adapter runs the locked wrapper). Wire version 2 carries the pending ALU causes
and the NaN allowances of the written words (docs/ffi.md, "Allowances"), so neither is a model gap
any more. `scripts/run_ffi_rocjitsu.sh` checks:

| launch | mode | result |
|---|---|---|
| `matmul_tiled` (baseline) | lean, shadow | equal to `oracle/baseline/manifest.json`; 265 served 45, compared 45, 0 gaps, 0 mismatches |
| pilot fixture (`oracle/pilot`) | native, lean, shadow | equal to `oracle/pilot/manifest.json`; served and compared 127: 20, 265: 46, 551: 52, 805: 71 (the manifest's dynamic counts), 0 gaps, 0 mismatches |

## Seeded wrong write mask

A test-only variant of the VOP2 `v_add_f32` body publishes every lane
(`RjIsa.Exec.Cdna4.formsWith (some fun _ => allOnes)`); the production table is
`forms = formsWith none`, and no production entry passes anything else.

- O1: `isatest_o1 --seed-wrong-mask` (`seededExecutor`) fails 20 class-551 fixture records at a
  VGPR word and nothing else. Four of them are preserved in `oracle/pilot/o1/VOP2-00.jsonl`
  (replay with `--subset`).
- Shadow (O4): `RJISA_STUB_INJECT=551:wmask` (the FFI test library's hook) serves the same
  variant; on the pilot fixture shadow mode logs 3 VOP2 mismatches (wave 1, partial EXEC).
  `oracle/pilot/ffi/shadow_wmask.jsonl` holds the log (wire version 3, re-recorded with the
  same seed: the bytes after each request header and the details are unchanged);
  `ffi_contract_test --test-lib LIB --replay` reproduces every reply.

## Verification (`RjIsa/Verify/ExecPilot.lean`)

- `runBody_eq_slice`, `executeInstruction_eq_slice`: a body runs as its effect program, and the
  callback boundary's post-state is the slice execution (`exec_eq_slice`) for every covered
  class.
- Frames: `executeUnary32_frame`, `vMovB32Vop1_frame` (VGPR words of EXEC lanes in the write
  mask), `executeFloatBinary32_frame`, `vAddF32Vop2_frame`, `vAddF32Vop3_frame` (VGPR words of
  `EXEC & vgpr_write_mask` lanes, TRAPSTS), `sAddU32Sop2_frame` (the destination, STATUS),
  `lockedX_frame` (adds at most STATUS).
- Inactive lanes: `vMovB32Vop1_inactive`, `vAddF32Vop2_inactive`, `vAddF32Vop3_inactive`.
- `sAddU32Sop2_spec`: the destination receives `a + b`, SCC `BitVec.uaddOverflow a b`.
- `vMovB32Vop1_copies`: without modifiers, the destination is written over EXEC with each
  lane's source value.

## Scripts

| script | checks |
|---|---|
| `scripts/ci_pilot.sh` (in `scripts/ci.sh`) | fixture replay of the four classes (`tools/pilot/check_o1_pilot.py`), wrong-mask detection in O1, replay of the preserved shadow record |
| `scripts/pilot_full.sh` (on demand) | `scripts/isarec_full.sh`, the pilot shards of the full corpus, the NaN-allowance count, wrong-mask detection, `scripts/pilot_native.sh` |
| `scripts/pilot_native.sh` | the native pilot fixture against its manifest (`oracle/pilot/README.md`) |
| `scripts/run_ffi_rocjitsu.sh` | the table above |
