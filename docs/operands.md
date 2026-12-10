# Operand layer (gfx950)

Plan Phase 1, unit 1c. The layer ports rocjitsu's cdna4 operand objects, the shared scalar
selector resolvers and the `RegisterAccess` accessors over raw hardware selector values, and gives
every read and write an explicit slice (plan §2.8). The spec is rocjitsu at `e74d2436`. Paths
below are relative to `emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/`. Every Lean definition
cites its exact lines.

| module | contents |
|---|---|
| `RjIsa/Operand/Types.lean` | `OprType`, selector landmarks `Sel.*`, `Opnd` (the cdna4 `Operand`), literal widening, decoder AccVGPR offsets, decode-time `selectorValid`, register identity (`toRegisterRef`) |
| `RjIsa/Operand/Slice.lean` | `Loc`, `readLoc`, read programs `Rd`, `project`, `Write`, `writeSet`, `applyWrites`, `Eff`, `exec`, native-order `Prog`, and wave readers and writers (`execRawP`, `setVccW`, `writeSccW`, ...) |
| `RjIsa/Operand/Scalar.lean` | inline constants, SGPR allocation checks, `resolveSrcScalarP` / `16P` / `64P`, `resolveDstWriteP` / `64P` |
| `RjIsa/Operand/Access.lean` | VGPR selectors, GPR indexing, storage checks, the out-of-allocation remap, the operand backend (`operand_exec.cpp`), and the `RegisterAccess` accessors `readScalar32/64`, `readLane32/64`, `writeScalar32/64`, `writeLane32/64`, `writeLanes32` |
| `RjIsa/Operand/Guard.lean` | `execute_instruction_locked`: error clear, `discards_valu_result`, SCC preservation for protected TTMPs |
| `RjIsa/Operand/FromDecoded.lean` | adapter from `RjIsa.Decode.Opnd` / `DecodedInst` to `Opnd` (decoder-derived and caller-supplied setters), and the source slice of a decoded instruction |
| `RjIsa/Verify/Operand.lean` | slice, write-set, snapshot, lane-mask and guard lemmas |
| `RjIsa/Verify/OperandSmoke.lean`, `RjIsa/Verify/OperandFromDecoded.lean` | `#guard` smoke tests, the decoded-slice lemmas, and the agreement of the two adapter paths |
| `RjIsa/Operand/Cdna5.lean`, `RjIsa/Verify/OperandCdna5.lean` | the gfx1250 operand layer and its lemmas and gate checks (section "gfx1250 (cdna5)" at the end) |
| `RjIsa/Operand/Cdna5FromDecoded.lean` | adapter from `RjIsa.Decode.Cdna5.Opnd` / `DecodedInst` to the cdna5 `Opnd` |

## API

Each accessor is a read program `Rd (value × List Write)`. Its writes are error reports, and
`RegisterAccess` reads have no other effect. Each writer is an `Eff = Rd (List Write)`. The
full-state wrappers run them:

| Lean | rocjitsu | result |
|---|---|---|
| `readScalar32 s o` | `RegisterAccess::read_scalar` (typed overload, `register_access.h:1235-1254`) | `BitVec 32 × WaveState c` |
| `readScalar64 s o` | `read_scalar64` (`:1255-1266`) | `BitVec 64 × WaveState c` |
| `readLane32 s o lane` | `read_lane` (`:1267-1293`) | `BitVec 32 × WaveState c` |
| `readLane64 s o lane` | `read_lane64` (`:1329-1341`) | `BitVec 64 × WaveState c` |
| `writeScalar32/64 s o v` | `write_scalar` / `write_scalar64` (`:1385-1407`) | `WaveState c` |
| `writeLane32/64 s o lane v` | `write_lane` / `write_lane64` (`:1425-1442`, `:1487-1497`) | `WaveState c` |
| `writeLanes32 s o lanes vals` | the per-lane loop of a VALU body | `WaveState c` |

The returned state differs from `s` only by error reports. The operand descriptor `Opnd` holds
the following fields:

- `type`, `size` and `ev`. `ev` is the encoding value with the decoder's AccVGPR offsets; for an
  immediate it is the unsigned 32-bit pattern.
- `widening`, the 64/128-bit literal policy.
- `laneFloat`, `role`, the capability flags (`readsValue`, `writable`, `fieldless`), and the byte
  window (`preserveBytes`, `byteMask`: op_sel VOP3 destinations, VOP3P mix sources, sub-dword store
  data; no SDWA operand sets them on cdna4).

## Scalar selectors 0-511 (gfx950)

How a 9-bit source selector reads through `resolve_src_scalar` (32-bit), `resolve_src_scalar16`
(16-bit lane reads) and `resolve_src_scalar64`, and how a scalar destination selector writes
through `resolve_dst_write` / `_write64`. The Decode column gives the selectors that
`OPR_SRC`/`OPR_SSRC` accept (`selectorValid`, `generated/cdna4/operand.cpp:31-251`). A rejected
selector fails decoding with `InvalidSelector`.

The functions are in `isa/arch/amdgpu/shared/scalar_operand_resolve.h`:

| function | lines | Lean |
|---|---|---|
| `resolve_src_scalar_value` | 47-172 | `resolveSrcScalarP` |
| `resolve_src_scalar16` | 190-198 | `resolveSrcScalar16P` |
| `resolve_src_scalar64` | 221-311 | `resolveSrcScalar64P` |
| `resolve_dst_write` | 313-367 | `resolveDstWriteP` |
| `resolve_dst_write64` | 369-408 | `resolveDstWrite64P` |

Terms in the table:

- **error**: the selector reads 0 and reports `InvalidInstructionEncoding` (`invalidEncoding`).
- **SGPR range check**: an SGPR selector outside the 16-rounded allocation reads s0 and drops a
  write (`scalarGprOutOfRange`, `:21-24`).
- **crossing pair**: a 64-bit pair that crosses its register region reads 0 and drops a write
  (`scalarPairCrossesRegion`, `:26-34`).

<!-- selectors:begin -->
| selectors | name | 32-bit / 16-bit read | 64-bit read | destination | decode | Lean |
|---|---|---|---|---|---|---|
| 0-101 | s0-s101 | SGPR, range-checked | SGPR pair `s[n:n+1]`, range-checked; 101 is a crossing pair | SGPR write; 64-bit pair write | accepted | `readSgprP`, `readSgpr64P`, `writeSgprW`, `writeSgpr64W` |
| 102-103 | FLAT_SCRATCH lo/hi (legacy, `usesLegacyFlatScratchSgprs`) | `lo32`/`hi32` of the FLAT_SCRATCH pair | 102: the pair; 103 is a crossing pair | 32-bit: rewrites one half of the pair; 64-bit at 102: the pair | accepted | `flatScratchP`, `setFlatScratchW` |
| 104-105 | (amdisa XNACK_MASK) | SGPR storage s104/s105, range-checked | 104: SGPR pair s104:s105; 105 is a crossing pair | SGPR write | accepted | `readSgprP`, `readSgpr64P` |
| 106-107 | VCC lo/hi | `lo32`/`hi32` of raw VCC | 106: raw VCC; 107 is a crossing pair | rewrites one half of VCC; 64-bit at 106: VCC | accepted | `vccRawP`, `setVccRawW` |
| 108-123 | TTMP0-15 | TTMP if the shader may access TTMPs (trap handler or STATUS.PRIV), else 0 | any start 108-122: TTMP pair under the same access rule; 123 is a crossing pair | dropped unless `shader_can_write_ttmp`; a SALU write to a protected TTMP also preserves SCC | accepted | `readTtmpP`, `readTtmp64P`, `writeTtmpP`, `writeTtmp64P`, `preserveSccP` |
| 124 | M0 | M0 | M0 zero-extended | 32-bit: M0; 64-bit: error | accepted | `getCell .m0`, `setM0W` |
| 125 | reserved (NULL on RDNA3+/CDNA5) | error | error | error | rejected | `scalarSelectorIsNull` (false on gfx950) |
| 126-127 | EXEC lo/hi | `lo32`/`hi32` of raw EXEC | 126: raw EXEC; 127 is a crossing pair | one half of EXEC; 64-bit at 126: EXEC | accepted | `execRawP`, `writeExecW` |
| 128-192 | inline 0..64 | the integer | sign-extended | error | accepted | `inlineInt32` |
| 193-208 | inline -1..-16 | the integer (32-bit pattern) | sign-extended | error | accepted | `inlineInt32` |
| 209-229 | reserved | error | error | error | rejected | |
| 230-231 | FLAT_SCRATCH_BASE lo/hi (GFX12) | `lo32`/`hi32` of FLAT_SCRATCH (see issues) | 230: FLAT_SCRATCH; 231: error | error | rejected | `Sel.flatScratchBaseLo` |
| 232-234 | reserved | error | error | error | rejected | |
| 235-238 | SHARED_BASE, SHARED_LIMIT, PRIVATE_BASE, PRIVATE_LIMIT | high 32 bits of the aperture (low 32 on RDNA2) | the 64-bit aperture | error | accepted | `apertureLoc` |
| 239 | POPS_EXITING_WAVE_ID | 0 | 0 | error | accepted | |
| 240-248 | inline 0.5, -0.5, 1.0, -1.0, 2.0, -2.0, 4.0, -4.0, 1/(2π) | F32 pattern; 16-bit lane reads: the `laneFloat` format (F16 default, BF16, F32) | F64 pattern | error | accepted | `inlineF32`, `inlineF16`, `inlineBF16`, `inlineF64`, `resolveLaneInlineFloat` |
| 249 | reserved | error | error | error | rejected | |
| 250 | DPP marker | 0 | error | error | rejected | |
| 251 | VCCZ | 1 iff `vcc_mask() == 0` | zero-extended | error | accepted | `vccMaskP` |
| 252 | EXECZ | 1 iff `exec() == 0` | zero-extended | error | accepted | `execMaskP` |
| 253 | SCC | STATUS bit 0 | zero-extended | error | accepted | `sccP` |
| 254 | reserved (LDS_DIRECT) | error | error | error | rejected | |
| 255 | literal | not read: the decoder substitutes an `OPR_SIMM32` operand (below) | | | accepted (`OPR_SRC`, `OPR_SSRC`) | `Opnd.literal32` |
| 256-511 | v0-v255 (`OPR_SRC*` fields) | lane reads: the VGPR lane (below); `read_scalar` of an in-storage VGPR resolves `ev` as a scalar selector: error (see issues) | VGPR pair lane | VGPR lane write | accepted | `resolvedVgprOffset`, `readLane32P`, `readScalar32P` |
<!-- selectors:end -->

On gfx950, `scalar_m0_selector` is 124 and the cdna4 backend passes M0 as 124 (`kM0EncodingValue`,
`generated/cdna4/operand_exec.cpp:25`).

Static helpers have their own contracts. `can_resolve_src_scalar` (`canResolveSrcScalar`,
`:204-219`) is the SIMD fast-path gate. `resolve_src_scalar_statically` (`:48-83`) gives the
inline values that need no state.

### Literals (selector 255)

The decoder replaces the operand by `Operand(size, OPR_SIMM32, literal)`. For a 64- or 128-bit
input it uses `Operand::make_literal32(size, literal, widening)` instead
(`emulation/rocjitsu/lib/python/amdisa/codegen/_generator.py:1816-1891`). A 16-bit operand keeps
the literal's low 16 bits, except `S_CVT_HI_F32_F16`. The widening policy is in
`literal32Widening`, `_generator.py:104-134`, and `widened_literal32_value`, `operand.cpp:276-289`:

| source width, data format | widening | 64-bit value of literal `L` |
|---|---|---|
| 64, `FMT_NUM_F64` | `f64HighBits` | `L << 32` |
| 128, `FMT_NUM_PK2_F64` | `f64HighBits` | `L << 32` |
| 64, `FMT_NUM_I64` | `signExtend` | `sext(L)` |
| 64, `FMT_NUM_PK2_F32` / `FMT_NUM_PK2_U32` | `replicate32` | `L ++ L` |
| 64, every other listed format (`B32`, `B64`, `U64`, `F32`, ...) | `zeroExtend` | `zext(L)` |
| 32 or narrower, or not an input | none | `read_immediate64`: `OPR_SIMM32` zero-extends, other immediates sign-extend |

### VGPR and AccVGPR encoding values

The decoder adds an AccVGPR offset to the raw field, so `ev` can exceed 511. `vgprIndex` and
`resolvedVgprOffset` (`generated/cdna4/operand_exec.cpp:34-67,80-97`) map `ev` to a unified VGPR
`u`: `u < 256` is `v[u]` and `u ≥ 256` is `a[u - 256]`.

| operand type | `ev` | unified VGPR | decoder (Lean) |
|---|---|---|---|
| `OPR_VGPR`, `OPR_VGPR_OR_ACCVGPR` | 0-255 / 512-767 (`acc`) | `ev` / `256 + (ev - 512)` | `encVgprOrAcc` (`ds.cpp:21-25`) |
| `OPR_ACCVGPR` | 512-767 | `256 + (ev - 512)` | `encAccvgpr` (`vop3.cpp:2300-2301`) |
| `OPR_SRC_ACCVGPR` | 768-1023 (field ≥ 256); a field below 256 is kept | `256 + (ev - 768)`; `ev` for 256-767; `256 + ev` below 256 | `encSrcAccvgpr` (`vop3.cpp:2302-2306`) |
| `OPR_SRC_VGPR_OR_ACCVGPR` (MFMA src0/src1) | 256-511 / 768-1023 (`acc`) | `ev - 256` / `256 + (ev - 768)` | `encSrcVgprOrAcc` (`vop3p.cpp:1223-1230`) |
| `OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST` (MFMA src2) | 256-511 / 768-1023 (`acc_cd`); scalar selectors stay | as above | `encMfmaSrc2` (`vop3p.cpp:35-43`) |
| `OPR_SRC*`, `OPR_SRC_VGPR`, `OPR_VGPR_OR_LDS` | 256-511 | `ev - 256` | none |

A VGPR read or write first resolves the base and then checks it:

1. **GPR indexing.** `applyGprIdxP` (`vm/amdgpu/wavefront.h:1737-1753`) offsets the unified index
   by `M0[7:0]` when `MODE.gpr_idx_en` is set and the operand's role is enabled in `M0[15:12]`
   (bits: src0, src1, src2, dst). On gfx950 this also applies to AccVGPR selectors.
   - Reads use the decoded role, and role `none` is never indexed.
   - Writes take role `none` as `Dst` (`isa_operand_simd_inl.h:43-46`).
   - The CDNA2 variant (contrast only) leaves AccVGPRs alone, and redirects an indexed non-`Dst`
     source outside the allocation to v0.
2. **Remap.** On cdna4 a VALU operand (role set) whose tuple lies outside its bank reads the bank
   base for each word outside the bank (`remappedValuSource`, `register_access.h:2173-2204`).
3. **Storage.** A register outside the wave's storage block (`validOperandVgprRange`,
   `ownsVgpr`) reads 0 (`readUnownedWordP`) and drops a write.
4. **Lane write mask.** Lane writes need the lane in `vgpr_write_mask()` (`writeVgprP`). An SDWA
   destination with `preserveBytes` merges its `byteMask` bytes (`writeLaneMaskedP`).
5. **Operand capabilities.** A fieldless operand is inert: it reads 0 and writes nothing.
   `write_lane` on a non-VGPR operand reports `UnsupportedOperandValue` (`writeLaneExecP`).

## Instruction guard

`lockedP c isValu isSalu dsts body` is `execute_instruction_locked`
(`vm/amdgpu/compute_unit.h:1680-1723`):

1. It clears the execution error (`begin_instruction_execution`).
2. If `discards_valu_result` holds, the body is dropped. This is a VALU instruction on CDNA1/3/4
   with a destination outside its allocated bank after GPR indexing (`wavefront.cpp:28-58,197-213`).
3. Otherwise the body runs. When a SALU instruction's first destination is a protected TTMP, SCC
   is restored afterwards (`compute_unit.h:1692-1701`).

## Slice and write-set contract (plan §2.8)

### Locations

`Loc` names every wave location an operand access can read: a `Cell` (SGPR, VGPR lane, EXEC,
VCC, FLAT_SCRATCH halves, M0, STATUS, MODE, TRAPSTS, TTMP, PC halves) or one of these:

- `inTrapHandler`;
- the four aperture registers;
- `vgprWriteMask`;
- `ldsBase` and `ldsSize`;
- `codeLoadBias`, `processId`, `wgId` and `waveSlot`.

`readLoc s` reads one location.

### Read programs

`Rd α` is a free read monad, and `p.trace g` lists the locations `p` reads under `g`. The slice of
`p` at `s` is `project s p`: the traced locations with their values.

- `run_project`: `p.run (project s p).get = p.run (readLoc s)`. A read depends only on its slice.
- The instances `readScalar32_slice`, `readScalar64_slice`, `readLane32_slice` and
  `readLane64_slice` apply this to the four accessors.
- `srcLaneReads_slice` applies it to the source reads of a decoded instruction.
- `readScalar32_congr` and its siblings: two states that agree on the traced locations give the
  same result.

### Writes

A write is one of:

- `.bits x mask v`: a masked update of a cell;
- `.error e`: report an execution error (`reportExecError` overwrites, so the last report wins);
- `.clearError`.

`writeSet ws` is the list of cells written. `applyWrites s ws` applies the writes in order.

- `readLoc_applyWrites`: a location outside `writeSet ws` is unchanged.
- `applyWrites_frame`: trap, `vgprWriteMask`, LDS window, identity, wait counters, run state,
  extension state, apertures and the other non-cell fields are unchanged.

### Snapshot rule and aliasing

An `Eff` reads the pre-instruction state, computes its write list, and `exec p s` applies the
list. Reads therefore never observe the instruction's own writes. When two writes hit the same
cell, the later one wins on the bits it masks.

`Prog` is the native order: reads and writes interleaved, as the C++ executes them.

- `Prog.execFull_eq_snap`: if no location is read after the program wrote it (`NoRaw`), native
  order equals the snapshot.
- `ofEff_noRaw` and `Prog.execFull_ofEff`: every `Eff` replayed in native order satisfies
  `NoRaw`.

A body that reads a location it has already written, for example a VCC destination that is also
a later source, cannot be one `Eff`. It is sequenced as several.

### Full-state equivalence

`exec_eq_slice` states `exec p s = applyWrites s (execSlice p (project s p))`. Full-state
execution equals running the program on its slice and applying the resulting writes.

### Lemmas

- **Lanes.**
  - `writeLane32P_lane`: every write `write_lane` emits targets its own lane, and only when that
    lane is in `vgpr_write_mask()`.
  - `writeLanes32_inactive`: a lane outside `EXEC ∧ vgprWriteMask` is unchanged in every VGPR.
- **Guard.**
  - `exec_lockedP_discard`: a discarded VALU result leaves only the error clear.
  - `readScc_exec_lockedP_preserve`: SCC is preserved for a protected TTMP destination.
- **Writers.** `applyWrites_setExecW`, `applyWrites_setVccW`, `applyWrites_writeSccW` and the
  other `applyWrites_*` lemmas show that each writer list has the effect of the full-state
  setter.

## Implicit accesses in the cdna4 bodies

The `wf.*` accessors, `wf.cu().*` queries and `RegisterAccess` methods in
`inventory/isa/cdna4/execspec.jsonl` (counts are classes using each), with their place in the
slice model. Per-lane operand reads and writes happen inside the `amdgpu::arith` glue helpers
(`isa/arch/amdgpu/shared/rj_arith_*_exec.h`, `dpp_sdwa_ops.h`) through these `RegisterAccess`
methods:

- `read_lane` / `read_lane64` (`readLane32P` / `readLane64P`);
- `write_lane` / `write_lane_masked` (`writeLane32P` / `writeLaneMaskedP`);
- `read_vgpr` / `write_vgpr` (`readVgprP` / `writeVgprP`).

`scripts/ci_operand.sh` checks that every accessor in the records has a row.

<!-- accessors:begin -->
| accessor | classes | slice model |
|---|---|---|
| `wf.exec` | 599 | read `execMaskP` (cells `execLo`/`execHi`, masked by the configuration's lane mask) |
| `wf.exec_raw` | 12 | read `execRawP` |
| `wf.set_exec` | 264 | write `setExecW` |
| `wf.write_exec` | 12 | write `writeExecW` |
| `wf.vcc` | 141 | read `vccRawP` |
| `wf.vcc_mask` | 4 | read `vccMaskP` |
| `wf.set_vcc_raw` | 132 | write `setVccRawW` |
| `wf.set_vcc_mask` | 342 | write `setVccW` (`set_vcc_mask` is `set_vcc`) |
| `wf.read_scc` | 9 | read `sccP` (cell `status`, bit 0) |
| `wf.write_scc` | 95 | write `writeSccW` |
| `wf.status_raw` | 4 | read cell `status` |
| `wf.m0` | 43 | read cell `m0`; write `setM0W` |
| `wf.vgpr_write_mask` | 4 | read `vgprWriteMaskP` (`Loc.vgprWriteMask`); DPP/SDWA narrowing writes are deferred |
| `wf.dx10_clamp` | 280 | read cell `mode` (field) |
| `wf.ieee_mode` | 58 | read cell `mode` (field) |
| `wf.fp16_ovfl` | 104 | read cell `mode` (field) |
| `wf.fp_denorm_mode_f32` | 85 | read cell `mode` (field) |
| `wf.fp_denorm_mode_f16_f64` | 76 | read cell `mode` (field) |
| `wf.fp_round_mode_f32` | 11 | read cell `mode` (field) |
| `wf.fp_round_mode_f16_f64` | 16 | read cell `mode` (field) |
| `wf.lds_base` | 52 | read `Loc.ldsBase` |
| `wf.lds_size` | 35 | read `Loc.ldsSize` |
| `wf.process_id` | 4 | read `Loc.processId` |
| `wf.wg_id` | 4 | read `Loc.wgId` |
| `wf.wf_id` | 4 | read `Loc.waveSlot` |
| `wf.code_load_bias` | 3 | read `Loc.codeLoadBias` (hand bodies) |
| `wf.pc` | 18 | cells `pcLo`/`pcHi` (hand bodies; the step layer owns PC) |
| `wf.sgpr_alloc` | 132 | configuration (`numSgprs`; wave-relative base 0), not a location |
| `wf.vgpr_alloc` | 350 | configuration (`numVgprs`, `accumOffset`), not a location |
| `wf.wf_size` | 308 | configuration (`waveSize`), not a location |
| `wf.cu` | 1517 | the `wf.cu().*` queries below |
| `wf.cu().arithmetic_flags` | 1262 | configuration (`WaveConfig.arithmeticFlags`) |
| `wf.cu().arch` | 14 | configuration (`family`) |
| `wf.cu().l1_scalar` | 6 | outside the operand slice: cache maintenance (hand bodies) |
| `wf.cu().l1_vector` | 1 | outside the operand slice: cache maintenance (hand bodies) |
| `wf.cu().l2` | 1 | outside the operand slice: cache maintenance (hand bodies) |
| `wf.cu().request_functional_yield` | 1 | outside the operand slice: scheduling (`s_sleep`, hand body) |
| `wf.end` | 3 | outside the operand slice: wave end (hand bodies) |
| `wf.set_sleep_cycles` | 1 | outside the operand slice: sleep state (hand body) |
| `wf.set_wait_target` | 1 | outside the operand slice: wait target (hand body) |
| `registers.read_scalar` | 94 | `readScalar32P` |
| `registers.read_scalar64` | 46 | `readScalar64P` |
| `registers.write_scalar` | 65 | `writeScalar32P` |
| `registers.write_scalar64` | 38 | `writeScalar64P` |
<!-- accessors:end -->

`amdgpu::` helpers that the records call, with their accesses:

- **Scalar register paths.** `read_wave_mask_scalar` maps to `readWaveMaskScalarP`.
  `read_scalar_register`, `resolve_scalar_register_range`, `resolve_scalar_destination_range`,
  `scalar_write_range` and `relative_scalar_selector` are the SMEM and `s_movrel` paths. They read
  and write SGPR, VCC and TTMP cells.
- **GPR indexing and MFMA bases.** `apply_gpr_idx` maps to `applyGprIdxP`.
  `apply_gpr_idx_to_mma_base`, `src_base`, `dst_base` and `resolve_acc` compute MFMA register
  bases that are read through VGPR cells.
- **Hardware registers.** `read_hwreg_field` and `write_hwreg_field` (`s_getreg` / `s_setreg`)
  also read state that is not yet a `Loc`: wait counters (IB_STS), run state, and
  `ident.sgprBase` / `vgprBase` (HW_ID). `RjIsa.State.Hwreg` models them. Unit 1e must add `Loc`
  constructors when it ports those hand bodies.

## Decoded instructions

`RjIsa/Operand/FromDecoded.lean` maps the decoder's operand objects (`RjIsa.Decode.Opnd`) to
`Opnd`:

- `OprType.ofDecode` keeps the enumerator name; `OprType.name_ofDecode` proves it.
- `Literal32Widening.ofDecode` maps the literal widening.
- `evOfInt` maps an immediate to its unsigned 32-bit pattern, since the decoder's literal `val` is
  a signed `int`.
- A fieldless operand becomes `Opnd.inert`, because every cdna4 constructor applies
  `apply_fieldless_caps(false, false, false)`.

The decoder records the construction-time setters each generated constructor applies after the
literal, DPP and SDWA fix-ups, as `RjIsa.Decode.Opnd` fields. The emitter derives them from the
constructors (`Act.role`, `Act.laneFmt`, `Act.bmask`, `Act.preserve`). It fails on any setter
it cannot match, on a setter of a fieldless slot, and on a mask outside 0-15. O0 compares them
on every record:

| setter (`isa/operand.h`) | `Decode.Opnd` | `Opnd` | set by |
|---|---|---|---|
| `set_vgpr_msb_role` (`:350`) | `role` | `role` (`VgprMsbRole.ofDecode`) | 2489 calls, by operand name, not by list position. `v_fmamk_f32` gives `vsrc1` (source 2) the role `Src2`. Read-modify-write forms list `vdst` as a source with role `Dst`. |
| `set_lane_inline_float_format` (`:273-275`) | `laneFmt` | `laneFloat` (`LaneFloatFormat.ofDecode`) | 221 calls, `F32` or `BF16` |
| `set_register_byte_mask` (`:264`) | `bmask` | `byteMask` | 34 calls: VOP3P mix sources (a VGPR source with its op_sel_hi bit gets 0xC or 0x3 by op_sel), op_sel VOP3 destinations, sub-dword store data (byte, short, D16) |
| `set_preserve_unwritten_bytes` (`:280`) | `preserve` | `preserveBytes` | 8 calls, op_sel VOP3 destinations; no SDWA operand |

`Decode.Opnd.decodedVgpr` is `decoded_vgpr()`. `DecodedInst.opSel`/`opSelHi` are the op_sel
fields, and `DecodedInst.sdwa`/`dpp` are the SDWA/DPP members (`dpp_modifiers_` included) that the
bodies' modifier paths read. This layer does not read them (see *Not modelled here*).

There are two adapter paths:

| Lean | setters |
|---|---|
| `Opnd.ofDecodedMeta o`, `srcOperandsMeta i`, `dstOperandsMeta i`, `srcLaneReadsMetaP`, `srcLaneSliceMeta` | the decoder's |
| `Opnd.ofDecoded o x`, `srcOperands i set`, `dstOperands i set`, `srcLaneReadsP`, `srcLaneSlice` | the caller's `Setters` (default: none) |

`srcLaneReadsP` reads every source for one lane, and `srcLaneSlice` is its slice. The lemmas in
`RjIsa/Verify/OperandFromDecoded.lean`:

- `ofDecodedMeta_eq`, `srcOperandsMeta_eq`, `dstOperandsMeta_eq`, `srcLaneReadsMetaP_eq` and
  `srcLaneSliceMeta_eq`: the decoder-derived path is the setters path with the decoder's setters
  (`Setters.ofDecoded`, `decodedSetters`).
- `ofDecoded_default_eq`: the default setters give the same operand when the constructor applies
  no setter.
- `ofDecodedMeta_writeByteMask`: a write's byte mask is `operand_write_byte_mask` over the
  recorded mask and preservation.
- `srcLaneReads_slice`, `srcLaneReadsMeta_slice`: the reads depend only on their slice.
- `ofDecoded_fieldless`, `ofDecodedMeta_fieldless`: fieldless operands are inert.

## Upstream behaviours the port keeps (issues)

The port reproduces these behaviours as written. Each is pinned by a smoke test.

- **Scalar reads and writes of VGPR operands.** `read_scalar_exec` and `write_scalar_exec`
  resolve a VGPR-typed operand's `ev` as a scalar selector (`generated/cdna4/operand_exec.cpp:170-188,215-224`).
  An in-storage `OPR_VGPR` v5 therefore reads s5, and `ev ≥ 256` reports
  `InvalidInstructionEncoding`.
- **Selectors 104/105** read SGPR storage (`scalar_operand_resolve.h:57-58`).
- **Selectors 230/231** resolve in `resolve_src_scalar` on cdna4 but not in
  `can_resolve_src_scalar` (`:94-99` against `:213-217`). The decoder rejects them.
- **Selector 250** reads 0 at 32 bits and reports an error at 64 bits (`:148-150` against
  `:306-310`).
- **`OPR_SRC_ACCVGPR` with a field below 256** still names an AccVGPR (`operand_exec.cpp:47-55`).
  The operand constructor has no range check for it (`operand.cpp:95-100`).
- **GPR indexing of writes.** Writes map role `None` to `Dst` (`operand_exec.cpp:235-237`), so
  GPR indexing also offsets VGPR destinations of non-VALU instructions (DS, FLAT, MUBUF). On
  gfx950 it also offsets AccVGPR selectors (`wavefront.h:1737-1753`).
- **Out-of-allocation VALU sources** read the bank base: the high word of a 64-bit v255 source
  reads v0 (`register_access.h:2173-2204`).

## Not modelled here

- **Operand delegates and DPP/SDWA source staging, including narrowing `vgpr_write_mask`.** This
  belongs to the modifier paths of the bodies (unit 1e and later). The layer reads
  `vgprWriteMask` as state.
- **The chunked and SIMD fast paths of `RegisterAccess`.** They are equivalent to the lane-wise
  accessors, and the lane-wise form is the spec.
- **The RDNA3.5 compact true16 read in `read_remapped_valu_word`.** It is not a gfx950 path.
- **`literal16_display` and the other disassembly-only values.** They are not semantics.
- **Static ISA diagnostics and memory destination qualification.** They belong to the decoder and
  memory units.
- **The RDNA arms of `discards_valu_result`.** Only the CDNA arm is ported. The RDNA arm returns
  `false` here and is not used on gfx950.

## gfx1250 (cdna5)

`RjIsa/Operand/Cdna5.lean` (namespace `RjIsa.Operand.Cdna5`) ports the cdna5 operand backend
(`generated/cdna5/operand_exec.cpp`, `operand.h`, `operand.cpp`) under the same typed
`RegisterAccess` accessors, as read programs over `Loc`. The cdna4 layer above is unchanged; the
cdna5 names shadow it inside the namespace. `RjIsa/Operand/Cdna5FromDecoded.lean` adapts the
cdna5 decoder's operands (`RjIsa.Decode.Cdna5.Opnd`, below).

| Topic | Lean | Upstream |
|---|---|---|
| Operand types | `OprType` (42 `OPR_*` tags, `name`, `ofName?`), `isImmediate`, `isVgprType`, `isVgprOnly` | `generated/cdna5/operand_types.h:13-54` |
| Descriptor | `Opnd`: type, size, `ev`, 32-bit literal widening, `lit64` (`has_literal64_`), lane float format, VGPR-MSB `role`, capability flags, `packedSrc16`/`packedDst16`, byte window | `generated/cdna5/operand.h:19-151`, `isa/operand.h:509-560` |
| VGPR resolution | `vgprIndex`, `staticVgprOffset` (`OPR_VGPR` 0-255, VGPR-typed `OPR_SRC*` 256-511), `resolvedVgprOffsetP t ev role` = offset + 256 x `vgprMsbForRole role` | `operand_exec.cpp:93-113` |
| Roles | every access resolves the bank of its decoded role (`Src0`, `Src1`, `Src2`, `Dst`; `None` = bank 0). Writes use `writeRole` (`None` as `Dst`) only for GPR indexing, which gfx1250 does not have (`applyGprIdxP_run_cdna5`) | `operand_exec.cpp:271-300`, `wavefront.h:293-301` |
| Bounds | the resolved register must be in the 1,024-VGPR block; a 64-bit pair continues across banks (dst bank 1, field 255: v511, v512); a 64-bit destination at v1023 is dropped without an error; a 64-bit source at v1023 reads 0 in both words | `register_access.h:1336-1338`, `:1487-1491`, `:2143-2150` |
| Wave32 | lane loops over `c.lanes` (`writeLanes32P`, `vectorInput32P`); lane masks are the low EXEC/VCC words; `readWaveMaskScalarP`/`writeWaveMaskScalarP` keep the high word | `rj_arith_vector_exec.h:365-410`, `wavefront.h` `lane_mask()` |
| Packed 16-bit | `packedSrc`/`packedDst`: selectors 0-127 low half, 128-255 high half of `sel - 128` (after the 256 offset for `OPR_SRC`); reads extract the half, writes merge it with byte mask 0x3 / 0xC | `operand_exec.cpp:23-60`, `:271-290` |
| Literals | `OPR_SIMM32` with widening as on cdna4; `Opnd.literal64`: 32-bit reads see the low word, 64-bit reads the full value (`readImmediate64`) | `operand.cpp:807-813`, `operand_exec.cpp` `read_scalar64_exec` |
| Inline constants | the shared resolvers: a BF16 lane read of a floating inline selector is the high half of the F32 pattern (1.0 = 0x3F80), F16 reads the F16 pattern; op_sel picks the half through `packedSrc`/`packedDst` and the decoder's byte masks | `scalar_operand_resolve.h` |
| Special selectors | M0 = 125 (`m0Ev`, `kM0EncodingValue`), NULL = 124; `OPR_SRC` 237-239 and 251-252 are rejected by the decoder (`operand.cpp:127-131`), not here | `generated/cdna5/operand.cpp:127-131` |
| VOPD | `VopdXy.ofWords` (opx/opy, src fields, `vdsty` from `vdstx`'s low bit, literal), `VopdXy.operands` (roles: dst `Dst`, src0 `Src0`, vsrc1 `Src1` or `Src2` for FMAMK); both slots read pre-instruction storage | `generated/cdna5/vopd.cpp:55-60`, `:298-337` |
| SCC guard | `preserveSccP` (protected TTMP first destination of a SALU instruction) | `compute_unit.h:1692-1702` |
| Decoded operands | `OprType.ofDecode` (the decoder's 40 `OPR_*` constructors; `name_ofDecode` keeps the name), `Opnd.ofDecoded` (type, size, `ev` as the unsigned 32-bit pattern, widening, `lit64` when `has64`, role, lane float format, packed flags, byte window; fieldless operands inert), `srcOperands`/`dstOperands`. The decoder's `waveMask` flag is not carried | `generated/cdna5/operand.h:19-151` |

Lemmas (`RjIsa/Verify/OperandCdna5.lean`, V1 style): `applyGprIdxP_run_cdna5` (no GPR indexing),
`vgprMsbForRoleP_run`, `resolvedVgprOffsetP_run`, `validOperandVgprRange_cdna5`,
`readUnownedWordP_run_cdna5`, `simdVgprBaseP_run`; `readLane32P_banked` / `readLane32P_unowned`
(a lane read is the banked register's cell, or 0 outside the block); `writeLane32P_banked`,
`writeVgprMaskedP_lane`, `writeLaneExecP_lane`, `writeLaneMaskedP_lane`, `writeLane32P_lane`
(a lane write touches only that lane of the banked register, under the VGPR write mask);
`writeLanesAux_lane`, `writeLanes32_inactive` (lanes outside the mask, and lanes 32-63, are
unchanged). `#guard` checks replay the p8-isarec gate facts (bank selection, the 64-bit
bank-spanning and v1023 cases), wave32 lane 40, packed halves, literal64, the BF16 inline 1.0,
M0/NULL and the VOPD fields.

The walking skeleton (its forms in `RjIsa/Exec/Families/Cdna5/{Salu,Sctrl,Vint,Vopd}.lean`,
`Cdna5Valu.lean`, `Cdna5Step.lean`, `RjIsa/Verify/ExecCdna5Pilot.lean`) runs `s_add_co_u32`,
`v_mov_b32`, `v_add_nc_u32`, VOPD (`v_dual_mov_b32`, `v_dual_add_nc_u32`), `s_nop`,
`s_set_vgpr_msb` and `s_setreg(_imm32)_b32` through this layer. `Step.Cdna5.instOfDecoded`
builds the skeleton's instruction from a decoded one, `issueWords` decodes a word window for
gfx1250 and issues it. Checks pin that the decoder's operands equal the hand-built ones for every
skeleton word (the decoder adds a fieldless SCC destination to `s_add_co_u32`) and replay the
twelve native gate sequences from decoded words.

Upstream behaviours the cdna5 port keeps:

- **`None`-role VGPR writes use bank 0** (pinned by a check). `write_lane_exec` resolves the
  bank with the decoded role and maps `None` to `Dst` only for `apply_gpr_idx`
  (`operand_exec.cpp:271-300`), so a destination the decoder leaves at role `None` ignores the
  dst selector.
- **`write_lane_masked` does not place a packed half.** A byte-window destination goes to
  `write_lane_masked`, which stores `value & mask` as given (`register_access.h:1469-1485`),
  while `write_lane_exec` shifts a packed high half into place (`operand_exec.cpp:280-290`); a
  body must pass the placed value. No skeleton form reaches it.

Not modelled here: DPP16/DPP8 delegates (model gaps in the bodies), the SIMD bulk paths,
observer notifications.
