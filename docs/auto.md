# Automated gfx1250 region proofs

For a hand-written gfx1250 equivalence (`docs/v5.md`, "How to prove a gfx1250 equivalence"), the
proof is the only manual step. That means per-instruction step lemmas, symbolic runs of both sides,
a closed-form comparison, then `equivAt`, the machine lift and the goal adapter. For straight-line
ALU regions (VALU, VOPD dual issue and SALU, with SGPR, VCC and SCC writes), this unit
automates that step. One command takes an exported rj_isa_diff region pair to one of two
results:

* a checked proof: the V5 theorem at issue level and machine level, the exported `goal`, and its
  keep-inactive clause;
* a failure that names the instruction, or the live-out lane or cell, it could not handle.

A second command writes a V6 kernel for every proved region, so V6 evidence needs no
hand-written kernel.

## Use

1. **Region pair.** Get the case with `rj_isa_diff analyze ... --target gfx1250 --wave-size 32
   --context 1` and `rj_isa_diff test --case case --seed 1` (`docs/v5.md` step 2). For a
   hand-written pair, add a spec `oracle/isadiff/cdna5/auto/corpus/<name>.json`:
   * `old`, `new`: the instruction lines;
   * `entry_vgprs`;
   * optional `strict_nan`.

   Then run `tools/isadiff/auto5_corpus.py --tool DIR --llvm-bin DIR --only <name>` on nod. It
   assembles the two functions, runs analyze and test, and copies the case to
   `oracle/isadiff/cdna5/auto/<name>/`.
2. **Manifest.** Add an entry to `oracle/isadiff/cdna5/auto/manifest.json` with these fields:
   * `case`, `module`, `title`, `provenance`;
   * optional `region`. Without it the entry proves the region rj_isa_diff's rule picks
     (below, "Which region is proved");
   * optional `goal`: the cdna5 export's goal module, when `export_lean.py --arch cdna5` already
     exports the region, as it does for #247220;
   * optional `pr`;
   * optional `expect`: `PROVED` or `FAILED`. `prove` exits 1 when the result differs.
3. **Prove.** Run `python3 -I tools/isadiff/auto5.py prove [--only MODULE ...]` from the
   repository root on nod. It writes:
   * the goal `RjIsa/Logic/Export/Cdna5/Auto/Gen/<Module>.lean`. This is the
     `export_lean.py --arch cdna5` goal, written unless the entry has `goal`;
   * the proof `RjIsa/Logic/Export/Cdna5/Auto/<Module>.lean`, which `lake env lean` elaborates;
   * `oracle/isadiff/cdna5/auto/status.json`;
   * the index `RjIsa/Logic/Export/Cdna5/Auto.lean`, which imports the goals and the proved
     modules;
   * the `auto5` block of `RjIsa.lean`, which imports the index and every generated module
     (`scripts/ci_logic.sh` wants every `RjIsa/Logic` module there).

   It prints one line per entry, with the elaboration time:
   * `PROVED`;
   * `FAILED instruction k (old|new) <mnemonic>: <reason>`: the instruction is not a plain ALU
     issue, no family lemma covers it, its operands are outside the family, or its body did not
     reduce;
   * `FAILED compare v<r> lane l: <residual goal>`: `lane_equiv` could not show that the two
     exit states agree on that live-out lane. The residual is the lane goal left after
     rewriting;
   * `FAILED compare <cell>: <residual goal>`: the same for a written live-out cell (`s<k>`,
     `VCC_LO`, `VCC_HI`, `SCC`) and `cell_equiv`;
   * `FAILED <export refusal>`: `export_lean.py` refused the region. `gen` writes no goal or
     proof for it.

   A failed module stays under `.lake/auto5-failed/` with its log.
4. **V6.** Run `python3 -I tools/isadiff/auto5_v6.py` to write the kernels
   (`oracle/v6/cdna5/auto/<Module>.hip`). Then run `scripts/v6_kernels5.sh` (or
   `KERNELS="auto/<Module>" scripts/v6_kernels5.sh` for one kernel), followed by
   `tools/v6_report.py --arch cdna5 --refresh-auto --kernels-root OUT` and
   `tools/v6_report.py --arch cdna5`. The report registers the proved entries itself:
   `THEOREMS5` is not edited.
5. **Check.** `scripts/ci_auto5.sh` (below).

## What the generated module contains

Each module holds only applications of the generic lemmas and tactics below. Per side:

* one `InstOk` instance theorem per instruction. It applies the instruction's family lemma to the
  decoded words: `old<k>` / `new<k>`, where `k` is the word index, and the doc comment names the
  form's class;
* the program `oldProg` / `newProg` (`Prog`: the length and the writes of each instruction),
  with `oldProg_ok` (`ProgOk`);
* the footprint `oldFp` / `newFp`: the PC and the written cells (VGPR lanes, SGPRs, VCC_LO and
  VCC_HI, STATUS for SCC), with `oldProg_fp` (`FpOk`).

Then the theorems:

* `equivAt b₁ b₂`: V5 on `aluMachine` (the plain issue machine), from every `Ready` wave. It
  comes from `equiv_of_progs`; then `lane_equiv` for each live-out lane, and `cell_equiv` for each
  live-out cell a side writes (an SGPR, VCC_LO, VCC_HI, or STATUS for SCC).
* `equiv b`: V5 on the cdna5 issue machine (`Logic.Cdna5.Equiv.of_alu`).
* `machine`: V5 on the gfx1250 wave machine (`Examples.Cdna5.Machine.lift`).
* `goal_holds : goal` and `keep_holds : keep`: the exported goal and its keep-inactive clause,
  through `goal_of_auto` (`goal_of_auto'` when a side writes a live-out cell) / `keep_of_auto`
  (`Export/Cdna5/Auto/Adapt.lean`).

A region entered with memory in flight (below, "Memory in flight at the entry") has, in addition,
`oldProg_wf` / `newProg_wf` (`ProgWF`: no write reads the wait counters) and `machineRel` (V5 on
the wave machine for any inputs); its `goal_holds` / `keep_holds` go through `goal_of_autoI`
(`goal_of_autoI'`) / `keep_of_autoI`.

A region that waits, or whose goal is over `PreWait` (below, "Waits in the region"), goes through
the wait layer instead: `InstOkW` instances for its waits (the other instructions' `InstOk`
lifted by `InstOk.w`), the targets `oldWaits` / `newWaits`, `oldProg_ok : ProgOkW ...`,
`oldProg_tf` (`ProgTF`), `waits_ok`, and `equivAt` / `equiv` over `ReadyW waits`; `machine` is
`liftW`, `machineRel` (memory in flight) `mequiv_of_progsW`, and `goal_holds` / `keep_holds` go
through `goal_of_autoW` / `keep_of_autoW`.

A region with memory of its own (below, "Memory in the region") has a memory goal: its module
holds `LoadOk`/`StoreAt` instances for the loads and stores, the machine-level programs
`oldProg` / `newProg : MProg` with `MOk` and `MFpOk`, and `goal_holds` only (`memGoal_of`).

## The layers

### Generic step (`RjIsa/Logic/Cdna5/Auto/Step.lean`)

* `PlainAlu cls` is decidable from the class's form metadata. It holds exactly under the side
  conditions of `step_of` (`Examples/Cdna5/Bodies.lean`):
  * the class is not a memory class and not a CU-value class;
  * no software trap, code end, indirect PC or `S_SET_VGPR_MSB`;
  * the kernel is `.body`;
  * the class is not in `misalignedClasses`.
* `writesOf d s` is the locked body's writes on `s`. `BodyOk d s` says the body succeeds with no
  ALU exception causes and no events, and writes only plain cells (`PlainW`: in-bounds words
  outside the PC, MODE and EXEC; STATUS off bits 5, 13 and 23).
* `step_alu`: `PlainAlu`, `Ready`, the fetch, the decode and `BodyOk` give
  `(aluMachine cfg).step b code s = .next (issuePost s (writesOf d s) n)`.
* `ready_post'`: a plain issue keeps `Ready`. `execOf_post'`: it keeps EXEC.
* `readCell_issuePost_eq` / `cellAfter`: a read after the issue.

### Families

The families live in `Vint.lean`, `Ternary.lean`, `Perm.lean`, `PermFb.lean`, `Family.lean`,
`Salu.lean`, `Cnd.lean`, `Cmp.lean`, `Carry.lean`, `Vfp.lean`, `Vopd.lean`, `PermK.lean`,
`PermFbK.lean`, `Movk.lean` and `ReadFirstLane.lean`. `InstOk b code k n W` says that from every
`Ready` wave at word `k`, the instruction issues as `issuePost s (W s) n` with `PlainW (W s)`.
The family lemmas prove it from decode facts (`rfl`, `decide`) and the class's body. The body is
the
shape's helper on the decoded operands (`body_rfl`: `specBody_off_modifier`, then `rfl`), or for
SALU the SALU spec's run (below).

| family | lemma | writes | instructions |
|---|---|---|---|
| empty body | `instOk_empty` | `wNone` | classes with an empty locked body and no destination (`s_delay_alu`, ...; among the VINT classes `V_NOP` and `V_PIPEFLUSH`, VOP1 and VOP3) |
| VINT unary | `instOk_unary` + `MirrorU` | `wUnary r F a` | 14 classes: `V_MOV_B32`, `V_NOT_B32`, `V_BFREV_B32`, `V_CLZ_I32_U32`, `V_CTZ_I32_B32`, `V_CLS_I32`, `V_PRNG_B32`, e32 and e64 |
| VINT binary | `instOk_binary` + `MirrorB` | `wBinary r F a c` | 45 classes: add/sub/subrev (u32, i32), the 24- and 32-bit multiplies, min/max, the shifts, and/or/xor/xnor, `V_BFM_B32`, `V_BCNT_U32_B32`, `V_CVT_PK_U16_U32`/`I16_I32`, e32 and e64 |
| VINT binary, lane-indexed | `instOk_binaryL` + `MirrorBL` | `wBinaryL r F a c` | `V_MBCNT_LO/HI_U32_B32` (the lane function takes the lane index) |
| VINT ternary | `instOk_ternary` + `MirrorT` | `wTernary r F a b c` | 38 VOP3 classes: mad (24- and 32-bit), bfe/bfi, alignbit/alignbyte, perm, lerp, min3/max3/med3, the add-min/max and min-max forms, SAD (u8, hi_u8, u16, u32, msad), xor3/or3/and_or, lshl_add/add_lshl/lshl_or, xad, add3, `V_BITOP3_B32` (`MirrorT` under its truth-table modifier word) |
| lane op | `instOk_perm` | `wPerm cross r a k₁ k₂` | `V_PERMLANE16_B32`, `V_PERMLANEX16_B32` (no FI, no BOUND_CTRL), SGPR selectors s0-s101 |
| lane op, FI or BOUND_CTRL | `instOk_permFb` | `wPermFb cross fi r a k₁ k₂` | the same two with FI (`op_sel[0]`) and/or BOUND_CTRL (`op_sel[1]`): every EXEC lane, the source lane's value when that lane is in EXEC or FI is set, else zero (`permValFb`) |
| lane op, constant selectors | `instOk_permK` | `wPermK cross r a k₁ k₂` | `instOk_perm` with each selector an SGPR s0-s101 or a constant (inline, or a 32-bit literal), at least one a constant |
| lane op, constant selectors, FI or BOUND_CTRL | `instOk_permFbK` | `wPermFbK cross fi r a k₁ k₂` | `instOk_permFb` with each selector an SGPR s0-s101 or a constant, at least one a constant (`permValFbK`) |
| SALU `S_MOVK_I32` | `instOk_movk` | `wMovk k v` | `S_MOVK_I32` into an SGPR s0-s101; `v` is the sign-extended immediate, decided on the instance |
| lane read | `instOk_rfl` | `wRfl k a` | `V_READFIRSTLANE_B32` (VOP1, VOP3) into an SGPR s0-s101, from a VGPR (an SGPR or a constant also) |
| SALU | `instOk_salu` + `MirrorS` | `wSalu d c K a b` | 60 SALU classes of the 32-bit shapes of `SShape` (`s1`, `s1c`, `s2`, `s2c`, `scmp`, `sci`, `csel`): moves, bit reversal and counts, sign extension and abs, the bit ops, add/sub with and without carry, absdiff, the shifts and shift-adds, min/max, the bit fields, the multiplies, the compares and bit compares into SCC, `S_CSELECT_B32`, the packs |
| select | `instOk_cnd` + `MirrorC` | `wCnd r a b x` | `V_CNDMASK_B32`, VOP2 (condition VCC) and VOP3 (VCC_LO or an SGPR s0-s101) |
| compare | `instOk_cmp` + `MirrorK` | `wCmp x hi P a b` | the 24 32-bit integer compares `V_CMP_{EQ,NE,LT,LE,GT,GE}_{U,I}32`, VOPC (mask to VCC_LO, VCC_HI cleared) and VOP3 (mask to an SGPR s0-s101) |
| carry | `instOk_carry` + `MirrorY` | `wCarry r x hi op a b wc xc` | the 9 carry ops `V_ADD/SUB/SUBREV_CO_U32` (VOP3) and `V_ADD/SUB/SUBREV_CO_CI_U32` (VOP2, VOP3) without CLAMP: the lane results on EXEC, the carry-out of the EXEC lanes to VCC (VOP2) or an SGPR s0-s101 (VOP3), the carry-in from VCC, VCC_LO or an SGPR |
| VFP (FP32 binary) | `instOk_vfpB`, `instOk_vfpB0` + `MirrorF` | `wVfpB r m mods a b` | the 12 classes of `V_ADD_F32`, `V_SUB_F32`, `V_SUBREV_F32`, `V_MIN_NUM_F32`, `V_MAX_NUM_F32` (VOP2, VOP3) and `V_MINIMUM_F32`, `V_MAXIMUM_F32` (VOP3), without ABS/NEG/OMOD/CLAMP and off the DPP path: the entry's lane result on EXEC |
| VOPD (dual issue) | `instOk_vopd` + `SlotOk` | `wVopd rx Fx ax bx ry Fy ay by'` | class 0, VOPDXY (2 words, 3 with a literal) and VOPD3, whose X and Y slots are both among `v_dual_mov_b32`, `v_dual_add_nc_u32`, `v_dual_sub_nc_u32`, `v_dual_lshlrev_b32`, `v_dual_lshrrev_b32`, `v_dual_ashrrev_i32`, `v_dual_max_i32`, `v_dual_min_i32` and `v_dual_bitop2_b32` (its truth table a parameter) with a 32-bit VGPR destination, and whose operands pass the decode-time check: X's lane writes on EXEC, then Y's, every source read before the issue |

`oracle/isadiff/cdna5/auto/coverage.json` lists every class (see "Coverage" below).

* **Sources.** A VGPR, an SGPR s0-s101 (`ssrcOf?`) or an inline constant (`SrcK`, `srcK?`). A
  SALU source is an SGPR s0-s101 or a constant.
* **Destination.** A VGPR, written on the EXEC lanes (`vWrites`); a SALU SGPR s0-s101 and/or
  SCC; a lane mask (VCC_LO with VCC_HI cleared, or an SGPR s0-s101).
* **Modifiers.** The lane-wise families take a zero modifier word (no CLAMP, ABS/NEG or OP_SEL),
  whole-VGPR byte selections (0xF) and no DPP/SDWA path; the generator refuses other encodings
  with that reason. `V_BITOP3_B32` is the exception: its modifier word is its truth table, a
  parameter of `mirrorT_bitop3_b32` (side conditions decided on the instance).
* **Lane functions.** `MirrorU` / `MirrorB` / `MirrorBL` / `MirrorT` state the lane-wise function
  of the arithmetic entry over a 32-lane frame. `tools/isadiff/auto5_lanes.py` generates
  `RjIsa/Logic/Cdna5/Auto/Lanes.lean`: for each entry the lane function `lane_<stem>` (a term of
  the lean-rj-arith kernel the entry runs) and its mirror lemma, all proved by one script per
  shape (`MirrorTac.lean`): `mirror_unfold` unfolds the entry, its prologue and kernel on the
  call frame and `rfl` closes. Two groups need more:
  * the pack conversions (`V_CVT_PK_U16_U32`, `V_CVT_PK_I16_I32`) return
    `ConversionBasic.out`, so their lane is read through `outLane` (`mirror_lanes`);
  * the single SAD entries return `outD` of `mapExecRegs`, and their kernel `sad` types A, C and
    D by `SadOp.inputs`/`outputs` while the frame hands it one-element vectors. `1` and
    `SadOp.u8.inputs` agree only after unfolding a plain definition, so `simp` can not rewrite
    through those vectors (the goal is not type-correct at instance transparency). Their script
    decides the two operand counts, reads `a l`, `c l`, `d l` as `(vgprOf32 _)[l]`
    (`ofFn_lane`) and closes by `ite_congr` and `sadLane_c` (the kernel reads `c` only at the
    output it computes).
* **Adding an entry.** Add a row (stem, shape, lane term, route) to `ROWS` in
  `tools/isadiff/auto5_lanes.py` and run it; `auto5.py` reads the tables `MIRROR_U`, `MIRROR_B`,
  `MIRROR_BL`, `MIRROR_T` from there. `V_MOV_B32`, `V_AND/OR/XOR_B32` and `V_ADD_NC_U32` keep their
  hand-written lemmas of `Vint.lean`.
* **SALU (`Salu.lean`, `SaluLanes.lean`).** A SALU body is data-driven (`Glue.Cdna5.Scalar.run
  spec ops`); `instOk_salu` takes a spec of one of the 32-bit shapes (`SShape`) and a kernel
  `K a b c` (sources, input SCC) of the lean-rj-arith function the entry runs (`MirrorS`).
  `tools/isadiff/auto5_salu.py` generates `SaluLanes.lean`, one mirror lemma per entry, and the
  table `MIRROR_S`. The writes `wSalu d c K a b` are the SGPR word and SCC, written as the
  STATUS bit (`okWrite_scc`); the locked body's TTMP rule is excluded by `noTtmp`.
* **Lane masks (`Cnd.lean`, `Cmp.lean`, `Carry.lean`).** A Wave32 lane mask is one 32-bit cell:
  `cmpMask e f` sets bit `l` when EXEC bit `l` and `f l` hold (`getLsbD_cmpMask`). A VOPC or VOP2
  commit writes VCC_LO and clears VCC_HI, a VOP3 commit writes one SGPR (`wMask x hi v`,
  `CommitIs`: `commitIs_vcc`, `commitIs_sdst`, `commitIs_carry_vcc`, `commitIs_carry_sdst`).
  A mask read is a cell (`CondIs`, `CarryInIs`, through `ScalarIs` for an SGPR or VCC_LO).
  `MirrorC`, `MirrorK` and `MirrorY` state the Wave32 entries: the selected word, the compare
  predicate `icmp` (from `laneCompare`), and the carry lane `cyLane op` (`carryLane` without
  CLAMP) with its carry-out; an empty EXEC writes nothing to the VGPRs and a zero mask.
* **VFP (`Vfp.lean`).** The VFP classes whose generated tail is the FP32 binary call
  (`arith:execute_float_binary32`, the glue helper `floatBinary32`). `MirrorF m mods` states, for
  every FP32 flags word the CU flags (Compatibility, `cfg.arithmeticFlags`) and any MODE give
  (`FlagsOk`, `flagsOk_mode`: the 32 round, denormal and IEEE cases decided) and every nonempty
  EXEC, that the entry succeeds, reports no FP exception causes (`outCauses32` is 0) and that its
  `d` on the EXEC lanes does not depend on the destination's old value (the direct publication
  hands the entry the stored words, the staged one zeros). So the instruction is a plain issue
  (`BodyOk` takes causes = 0): no TRAPSTS write, no pending ALU cause, no ALU exception offer.
  `mirrorF_add`, `_sub`, `_subrev` (`binaryPolicy`: under Compatibility gfx1250 runs the exact FMA
  model without causes) and `mirrorF_minNum`, `_maxNum`, `_minimum`, `_maximum` (`binaryEntry`)
  are proved from the entry's definition (`vfp_policy`, `vfp_entry`); `V_MUL_F32` reports causes
  ("Limits"). The lane value stays the entry's own (`vfpLane`, from the MODE controls `vfpFlags`
  and the sources on EXEC), so a comparison closes only when both sides call the same entry on
  the same inputs; no FP identity or commutation is used. `exec_floatBinary32` runs the helper
  for either publication path (`bulkWritableP`); `vfpTail` is the tail with the EXEC and
  semantics guards (ADD, SUB, SUBREV), `vfpTail0` the one without (MIN/MAX: the helper writes
  nothing on an empty EXEC itself); `vfp_body_rfl` rewrites the class body off the modifier path
  (`kernelOf_off`) and closes by `rfl`.
* **Constant permlane selectors (`PermK.lean`).** The glue reads the two selectors with
  `srcScalar32P`; `exec_permlaneV` (`Perm.lean`) runs PERMLANE16/X16 on the selector words as the
  values of those reads, and `instOk_permK` takes each selector as a SALU scalar source (`SSrc`:
  an SGPR s0-s101, or a state-independent constant: `v_permlane16_b32 v1, v1, 1, 2`, or
  `v_permlane16_b32 v1, v1, s2, 0xc1d1`, VOP3 with a literal, three words). `instOk_perm` and
  `exec_permlane` are the SGPR instances (`wPerm_eq_wPermK`); the generator keeps them for two
  SGPR selectors, so the committed modules do not change. `PermFbK.lean` does the same under FI
  or BOUND_CTRL: `exec_permlaneFbV` (`PermFb.lean`) runs on the selector words, `instOk_permFbK`
  takes `SSrc` selectors, and `exec_permlaneFb`, `instOk_permFb` are the SGPR instances
  (`wPermFb_eq_wPermFbK`). The generator reads the modifier word first (any bit beyond FI and
  BOUND_CTRL is refused), then picks the lemma by selectors (SGPRs or not) and modifiers (zero or
  not).
* **`S_MOVK_I32` (`Movk.lean`).** Its spec reads the encoded immediate (`In.enc16`, the operand's
  encoding value), so it is outside `SShape`. `instOk_movk` decides the spec (`movkSpec`), its
  entry (`rj_arith_s_movk_i32`), the absence of a crossing selector number (as `instOk_salu`) and
  the word `movkI32 (BitVec.ofNat 16 ev) = v` on the instance, so the writes carry the literal
  (`movkI32_eq`: the sign extension). No SCC write.
* **`V_READFIRSTLANE_B32` (`ReadFirstLane.lean`).** The glue reads the source on the lane
  `firstLane (execOf s)`: the lowest EXEC lane below 32, lane 0 for an empty EXEC (the entry's
  `firstActiveLane` agrees: `firstActiveLane_eq`), and writes the word to the SGPR, also on an
  empty EXEC (`wRfl k a`, `exec_rfl`). The closer keeps `firstLane (execOf s)` as an opaque lane
  below 32 (`firstLane_lt`).
* **PERMLANE16/X16 with FI or BOUND_CTRL (`PermFb.lean`).** The class body runs
  `executePermlane16` with the modifier word `plMods fi bc` (FI bit 0, BOUND_CTRL bit 1; the
  generator reads it from `describe`, `vint.mods`, and refuses any other bit). With either
  set the routing writes every EXEC lane (`permLanesFb_wr`) and stages the source of each lane
  whose source is in EXEC or under FI (`permLanes_specFb`); `perm_mirrorFb` states the entry
  on the four modifier words. FI reads an inactive source lane as it is, so a lane can take a
  value the region did not write (the entry state's inactive lane).
* **VOPD (`Vopd.lean`).** The class body is `Glue.Cdna5.Vopd.pair` on the instruction's words,
  so one lemma takes both encodings: it works on the decoded slots (`slots`: opcode,
  destination, sources, `src2_imm`), not on the format. `MirrorDU` / `MirrorDB m mods F` state a
  slot entry of `RjArith.Api.Dual` on the slot's call frame (the CU flags, the shared status word
  0): on a nonempty EXEC it succeeds, leaves the status word 0, and its `d` is `F` of the sources
  on the EXEC lanes. `mirrorD_mov`, `_add`, `_lshlrev` go through the `rdna` builder (the CU
  flags resolved to strict, `_eq` with `validS`), `_sub`, `_lshrrev`, `_ashrrev` through
  `gfx1250` with zero controls, `_max`, `_min` and `_bitop2` through `gfx1250_eq` and
  `forward_complete` (their controls go to the ordinary entry as `mode`, or as BITOP3's table
  with a zero `c`); then the ordinary entry is unfolded as for the VINT mirrors
  (`dual_unfold`). The lane functions are the VINT ones of `Lanes.lean`, `movL a _ = a` and
  `bitop2L t a b = lane_bitop3_b32 t a b 0`. `SlotOk x r F a b`: slot `x` has the 32-bit VGPR
  destination `r`, and on a wave with VGPR-MSB mode 0 and a nonempty EXEC, `runSlot` reads its
  sources without writes and yields status 0 and `d` lanes `F (srcV s a l) (srcV s b l)` on EXEC
  (`slotOk_mov`, `slotOk_add`, ..., `slotOk_bitop2`: from the opcode, `wide` false, the
  destination and `SrcIs` of the sources; BITOP2 also decides `src2_imm` as its table, inside
  the table mask). `exec_pair` runs `pair`: no events (`invalidOperands` false), an empty EXEC
  writes nothing, else both slots run on the pre-issue state, X's `d` is committed on `EXEC &
  vgpr_write_mask` (= EXEC on a `Ready` wave), then Y's, with no causes. The writes are `wVopd`:
  `wBinary` of X then `wBinary` of Y. VOPD3's NEG bits are not read by these slots (`runSlot`
  gives the integer and move entries a zero modifier word).

### Run (`Prog.lean`)

* `Prog` is the list of `(length, writes)` of a straight-line window.
* `ProgOk b code k P` chains the `InstOk` of its instructions to the window's end.
* `run_prog` runs a `ProgOk` program from a `Ready` wave to the region exit at the nested
  `issuePost` state (`runW`). This is the `run_region` of the plan, as a lemma that the
  generator instantiates.
* `equiv_of_progs` turns two such runs and a per-cell comparison into `Equiv`.

### Lane comparison (`Tactic.lean`)

* `lane_equiv` closes `readCell (runW s P₁) x = readCell (runW s P₂) x` for a lane
  `x = .vgpr r l`. It rewrites with `simp +contextual -implicitDefEqProofs` ("Kernel depth"
  in "Limits") over:
  * the programs;
  * the families' closed forms (`permWr_getLsbD`, `cellAfter_vWrites_*`);
  * reads at the region entry;
  * EXEC kept across issues;
  * commutativity and associativity of the lane functions (`addNc_eq` and the BitVec `+`, `*`,
    `&&&`, `|||`, `^^^` laws, `x ^^^ x = 0`, `x - y = x + -y`, `x + -x = 0`, the all-ones
    literal with `&&&` and `|||`);
  * the closer facts of `Closer.lean`: closed forms of the generated lane functions (`lane_*_eq`:
    not, xnor, sub/subrev, the i32 add/sub, add3, mul_lo, the shifts with their count masked to
    5 bits, bfm, bfe_u32, bfi, or3, xor3, and_or, lshl_or, lshl_add, add_lshl, xad, mad_u32) and
    the symmetries of the others (`lane_*_comm`: min/max i32/u32, mul_hi u32/i32, the 24-bit
    multiplies). Each is a rewrite proved once, mostly by `rfl` on the kernel; no `bv_decide`.
  * for the SALU, select, compare, carry and VFP writes: their write lists (`wSalu`, `wCnd`,
    `wCmp`, `wMask`, `wCarry`, `wVfpB` with `vfpFlags`), the mask bits (`getLsbD_cmpMask`), and
    the symmetries proved for the whole lean-rj-arith result, flags included: the SALU
    carry-out and SCC (`addCoU32_comm`, `addCoCiU32_comm`, `addCoI32_comm`, the min/max and
    `mul_hi` facts, `integerScc_*`), the compare predicates (`icmp_*_swap`, `icmp_*_comm`) and
    the carry lane with its carry-out (`cyLane_add_comm`, `cyLane_subrev`). The VFP lane
    (`vfpLane`) has no rewrite: two VFP writes agree when they are the same term.
  * for VOPD, `wVopd` (the two slots' `wBinary`, X first) with `movL` and `bitop2L` unfolded, so
    a dual move compares with `V_MOV_B32` and BITOP2 with `V_BITOP3_B32` on a zero `C`.
  * BITOP3 with a zero `C` (and so BITOP2) under a literal table: `lane_bitop3_b32_c0` (`Bitop2.lean`)
    rewrites the lane to `bop2` of the table bits 6, 4, 2, 0 (the values on `(a, b)` = (1, 1),
    (1, 0), (0, 1), (0, 0); bit `a·4 + b·2 + c` of the table, as `truthTableWords` reads it), and
    `bop2` of literal bits is the two-input function in `&&&`, `|||`, `^^^`, `~~~`, `0` or the
    all-ones literal (AND 0x40 or 0xc0 is `a &&& b`, OR 0x54, XOR 0x14, ANDN 0x10 `a &&& ~~~b`,
    NOT 0x05 `~~~a`). So BITOP2 AND compares with `V_AND_B32`. Proved bit by bit by rewriting.
  * the bits the bitfield extracts read (`Bfe.lean`, #251310): `lane_bfe_i32_eq`, the closed
    form of `V_BFE_I32`'s lane (with `lane_bfe_u32_eq`, a literal offset or width folds to its
    low five bits); `bfeU_eq_field` and `bfeI_eq_field`, the `S_BFE_U32`/`S_BFE_I32` kernels as
    `sbfeU`/`sbfeI` of `src1 &&& 0x7F001F`, the bits they read (a new head symbol, so the rewrite
    does not loop); `or_and_field` and `field_and_or`, that mask through `|||`, so the literal of
    an `S_OR_B32` that builds `src1` folds (`59 &&& 0x7F001F = 27`). No `bv_decide`.

  The case split on the lane's EXEC bit is contextual. On failure it prints the residual goal.
* `cell_equiv` closes `readCell (runW s P₁) x = readCell (runW s P₂) x` for a written live-out
  cell `x`: an SGPR, VCC_LO, VCC_HI, or STATUS for SCC. It uses the same rewrites as
  `lane_equiv` and fails with the residual goal.
* `body_rfl` proves a family's body hypothesis.

### Decoding for the generator (`Describe.lean`)

* `describe code` prints one JSON object per instruction:
  * the class, the length and the words;
  * `PlainAlu`, the form and the VINT entry/shape;
  * whether the body is empty;
  * the sources and destinations as VGPR / SGPR / constant;
  * for a VINT shape, its modifier word and byte selections (`mods`) and whether the instruction
    takes the DPP/SDWA path (`modpath`);
  * for `V_CNDMASK`, `V_CMP` and the carry ops, their operands (`cnd`, `cmp`, `carry`): the
    modifier word, the source widths, the condition or carry-in (VCC or a scalar source), the
    commit (VCC, EXEC or an SGPR) and the scalar destination;
  * for a SALU class, its entry, its `SShape`, its body operands and their encoding values
    (`ev`: `S_MOVK_I32`'s immediate), and whether a TTMP destination or a 64-bit selector region
    is involved (`salu`);
  * the VINT `readLane` shape as `readfirstlane` or `readlane`;
  * for every class, the DPP path and the VOP3 ABS, NEG, OMOD and CLAMP fields (`vfp`). The VFP
    entry and call shape come from the generated bodies (`auto5.vfp_calls`, which reads
    `RjIsa/Exec/Families/Cdna5/Gen/Vfp*.lean`);
  * for the VOPD class, the decode-time operand check (`invalidOperands`) and both slots
    (`vopd`): opcode, 64-bit flag, `src2_imm`, negations, destination and sources.
* The generator `#eval`s it, so it decides families with the same decoder the proof uses.

### Exported goal (`RjIsa/Logic/Export/Cdna5/Auto/Adapt.lean`)

* `progA_of` turns a `ProgOk` program and its footprint (`FpOk`, `nw_*`) into the
  step-at-a-time form the cdna5 adapters need (`ProgA`).
* `goal_of_auto` / `keep_of_auto` close `goal` / `keep` from `equivAt`, as `goal_of_v5` /
  `keep_of_v5` do for the hand-written proofs.
* `goal_of_auto'` is `goal_of_auto` for regions that write a live-out cell. `equiv_of_cells`
  admits the cells `xs` that `equivAt` compares (`frameOkC`; a contract `.scc` item through
  STATUS). The `nw_*` lemmas give the footprint of each family's writes (`nw_wSalu`, `nw_wCnd`,
  `nw_wCmp`, `nw_wMask`, `nw_wCarry`, `nw_wVfpB`, `nw_wPermK`, `nw_wPermFbK`, `nw_wMovk`,
  `nw_wRfl`).
* MODE. The proofs take one fact from the contract's MODE: it selects VGPR-MSB bank 0 (`hb`),
  i.e. MODE[19:12] is 0. For MODE 0xf0 the generator passes `Proofs.Pr247220.msb_f0`; for any
  other MODE with that field 0 it passes `msb_of_mode` (`Mode.lean`), the field decided on the
  literal. A kernel's regions run after its prologue sets MODE bit 25 (REPLAY_MODE, no field of
  the model's MODE), so their entry MODE is 0x020000f0. A MODE with a nonzero field fails with
  `FAILED compare: MODE ...`.

## Coverage

`tools/isadiff/auto5_cover.py gen --llvm-bin DIR` (on nod) takes every gfx1250 VINT, SALU and
VFP class, and every slot operation of the VOPD class, and writes a sample instruction of its
shape:

* lane-wise: `v_<op> v1, v2[, v3[, v4]]`, with `.l` operands where the plain spelling does not
  assemble;
* compare: into VCC_LO (VOPC) or `s3` (VOP3);
* carry: through VCC_LO (VOP2) or `s3`, `s4` (VOP3);
* select: on VCC_LO or `s3`;
* lane read (`readLane`): `s1` from `v2` (`V_READLANE_B32`: lane `s3`, spelled without `_e64`);
* SALU: `s1` from `s2`, `s3`, or a 64-bit spelling (SOPK: `s1, 0x1234`);
* VFP: `v1` from `v2`, `v3` (e32 or e64) for the classes whose generated tail is the FP32
  binary call; the other VFP classes are excluded by call shape (the tag of their generated
  body, `auto5.vfp_calls`);
* VOPD: `v_dual_<op> v1, v2, v3` in the X slot beside `v_dual_mov_b32 v4, v5` in Y, or in Y
  after it where llvm-mc takes the operation only there (BITOP2, `max_i32`, `min_i32`); the FP64
  slots write `v[2:3]` beside `v_dual_mov_b32 v1, v10`.

It assembles the sample, decodes it with `describe` and classifies it as `auto5.py` would (a
refusal is the class's reason). It writes:

* `RjIsa/Logic/Export/Cdna5/Auto/Smoke.lean`: one `InstOk` instance theorem `c<cls>` per covered
  class (`vopd<op>` per covered VOPD slot operation), the family lemma applied to the sample's
  words. A class counts as covered only when its theorem elaborates (666 s on nod, 8 threads);
* `oracle/isadiff/cdna5/auto/coverage.json`:
  * per class (`classes`, `salu_classes`, `vfp_classes`) its mnemonic, encoding, shape (and for
    VFP its call shape), sample and words, and its family or the reason it is excluded; per VOPD
    slot operation (`vopd_slots`) the same, with its slot opcode;
  * `families`: per issue family, the classes of its shapes, how many it covers and the reasons
    of the others.

`auto5_cover.py check` (CI) regenerates both from the recorded words without llvm-mc.

| | classes |
|---|---|
| VINT classes | 539 |
| covered | 141: `wBinary` 45, `wTernary` 38, `wCmp` 24, `wUnary` 14, `wCarry` 9, `wNone` 4, `wBinaryL` 2, `wCnd` 2, `wPerm` 2, `wRfl` 1 |
| same-shape 32-bit lane-wise (unary, binary, ternary) | 99, all covered |
| excluded | 398 |
| SALU classes | 201, 61 covered (`wSalu` 60, `wMovk` 1) |
| VFP classes | 394, 12 covered (`wVfpB`) |
| VOPD slot operations (class 0) | 26, 9 covered (`wVopd`) |

Per family, among the classes of its shapes:

| family | classes | covered | the others |
|---|---|---|---|
| lane-wise (unary, binary, ternary) | 111 | 99 | 12 read or write a 16-bit half (byte selections `[15, 3]` 6, `[3, 15]` 4, `[3, 3]` 2) |
| empty body | 4 | 4 | |
| permlane16 | 4 | 2 | 2 with per-lane VGPR selectors (`V_PERMLANE16_VAR_B32`, `V_PERMLANEX16_VAR_B32`) |
| lane read (`readLane`) | 3 | 1 | `V_READFIRSTLANE_B32` VOP3 (no sample: llvm-mc assembles no `_e64` spelling); `V_READLANE_B32` (lane from an SGPR: no family lemma) |
| select (`cndmask`) | 3 | 2 | `V_CNDMASK_B16` (16-bit half) |
| compare (`cmp`) | 156 | 24 | 104 with 16-bit (52) or 64-bit (48, and 4 64/32-bit) sources; 26 CMPX (commit EXEC); 2 `V_CMP_CLASS_F32` (no compare mirror: a class test) |
| carry | 9 | 9 | |
| SALU | 201 | 61 | 128 specs outside the 32-bit shapes (64-bit operands, SCC guard, MODE flags, EXEC argument, 16-bit immediate; `S_MOVK_I32` is `wMovk`'s); 4 with a 16-bit source (`S_SEXT_I32_I16`, `S_PACK_LL/LH/HL_B32_B16`); 7 forms with no generated SALU entry (`S_MOVRELS_B32/B64`, `S_MOVRELD_B32/B64`, `S_MOVRELSD_2_B32`, `S_ROUND_MODE`, `S_DENORM_MODE`); `S_MOV_B64` (not `PlainAlu`: a misaligned-SGPR diagnostic class) |
| VOPD slot operations (class 0) | 26 | 9 | 16 FP slots (11 F32, 5 F64: MODE flags and FP status), `V_DUAL_CNDMASK_B32` (reads VCC or an SGPR lane mask) |
| VFP | 394 | 12 | of the 17 FP32 binary classes (`arith:execute_float_binary32`): `V_MUL_F32` 2 (reports FP causes under Compatibility), `V_MUL_DX9_ZERO_F32` 2 and `V_LDEXP_F32` 1 (no mirror lemma: `FpMisc.out1` entries); 377 of the other call shapes, by call (`unary32` 38, `float_unary16` 34, `wide_scaled_narrow` 30, `cdna_integral_unary` 24, `float_conversion` 24, `binary32` 22, `float_unary64` 20, `ternary32` 20, `float_unary32` 19, `float_binary16` 16, `float_ternary16` 15, hand-written bodies 15, `float_binary64` 10, `float_ternary32` 10, `pseudo_scalar` 10, 70 in 19 smaller call shapes) ("Limits") |

The excluded VINT classes, by shape and reason:

| shape | classes | reason |
|---|---|---|
| `fcmp` | 168 | float compare: its entries report FP exception causes (TRAPSTS and the pending ALU causes), which the plain issue step does not take (`BodyOk`) |
| `cmp` | 132 | 16- and 64-bit sources, CMPX, `V_CMP_CLASS_F32` (above) |
| `int16` | 30 | 16-bit operands (True16 halves, op_sel) |
| `unary`, `ternary` | 12 | a 16-bit half read or written (byte selections `[15, 3]`, `[3, 15]`, `[3, 3]`): `V_CVT_I32_I16`, `V_CVT_U32_U16`, `V_SAT_PK_U8_I16`, `V_SAT_PK4_I4_I8`, `V_SAT_PK4_U4_U8` (VOP1 and VOP3), `V_MAD_U32_U16`, `V_MAD_I32_I16`; the families read and write whole 32-bit VGPRs |
| `binary64`, `shift64`, `shiftAdd64`, `pairMove`, `mad64nc` | 19 | 64-bit operands or result (VGPR pairs) |
| `movrel`, `swaprel` | 9 | M0-relative VGPR operands |
| cross-lane (`dsPermute`, `dsSwizzle`, `groupPerm`, `permlane64`, `permlaneIdx`, `permlaneSwap`, `writeLane`) | 13 | lanes chosen by a VGPR, an SGPR or LDS addresses |
| `readLane` | 2 | `V_READFIRSTLANE_B32` VOP3: no sample instruction (llvm-mc rejects `_e64`); `V_READLANE_B32`: lane from an SGPR, no family lemma |
| `qsad`, `packedPerm` | 6 | multi-VGPR operands |
| `mad64` | 2 | 64-bit result and a carry-out lane mask |
| `swap` | 2 | writes two VGPRs |
| `permlane16` | 2 | `V_PERMLANE16_VAR_B32`, `V_PERMLANEX16_VAR_B32`: per-lane VGPR selectors; the permlane16 families take SGPR or constant selectors |
| `cndmask` | 1 | `V_CNDMASK_B16`: a 16-bit half; the select family takes the B32 select |

## The corpus

`oracle/isadiff/cdna5/auto/manifest.json` holds 80 gfx1250 region pairs:

* the two #247220 regions. These are the llc output of the PR (`docs/v5.md`), with the goals of
  the cdna5 export;
* two regions of the `isadiff-bot prove 247220` run (GlobalISel `v_permlane16_b32_vss_fi_f64`
  and `v_permlanex16_b32_vss_fi_bc_f64`, `oracle/isadiff/cdna5/pr247220/`). Their two sides read
  different undefined lanes outside EXEC, and they prove the refinement goal `goalU`
  ("Undefined inactive lanes");
* the GlobalISel `v_permlanex16_convergent` region of that run (`pr247220/x16_convergent_gisel`),
  a memory goal across `S_CBRANCH_EXECZ` ("Branches and CMPX in memory programs");
* the 14 #251310 regions ("PR #251310" below);
* 61 hand-written function bodies (`corpus/*.json`). Each went through `rj_isa_diff analyze
  --target gfx1250 --wave-size 32 --calling-convention c --context 1` and `test --seed 1`
  (`--strict-nan` for the VFP pair), and the provenance line of each entry says so. Ten exercise
  the lane-wise families: identities that need the closer's closed forms and symmetries, and
  folds of two instructions into one ternary. Seventeen exercise the SALU, select, compare and
  carry families, one the VFP family (the same `V_ADD_F32` in its e32 and e64 encodings), four
  the VOPD family, four PERMLANE16/X16 with FI or BOUND_CTRL (two with constant selectors), two
  the wait layer (waits under `Pre`, and a scalar load in flight under `PreWait`), and seven the
  memory goal (scalar loads and global stores, one with a load in flight at the entry, one
  reading a dword through two offsets of one base, one `s_load_b32` against `s_load_b64`,
  "Memory in the region"). A corpus
  function returns `v0`, so its SALU and mask results reach `v0` through a move or a select; the
  region rj_isa_diff picks may still end at the SGPR, VCC or SCC write, and those cells are then
  live-outs (column "covers"). Seven exercise the constant-selector permlane, `S_MOVK_I32` and
  `V_READFIRSTLANE_B32` families; three of them are #247220 SDAG regions
  (`v_permlane16_b32_vll_f64`, `_vii_i64`, `_vvv_f32`, from the isadiff-bot results of PR head
  b87bcbc7) with each VOPD pair written as two `v_mov_b32_e32` and the `s_wait_kmcnt` dropped
  (`pr247220_*_split`). Those return `v0`-`v2` and read `s2`, `s3`: a corpus spec may set
  `return_vgprs` and `entry_sgprs` (default 1 and 3; `auto5_corpus.py` passes them to
  `rj_isa_diff analyze`).
* Commutations are used only where lean-rj-arith's result, flags included, is proved symmetric
  here ("Lane comparison").

The cdna4 PR test IRs compiled for gfx1250 were scanned first. Their regions load and wait
(`s_load_*`, `s_wait_kmcnt`), and some are whole functions, so none is a straight-line ALU region.

The PROVED/FAILED status and the time to elaborate each proof module on nod are those
of the last `auto5.py prove` (`status.json`, 8 threads).

| module | old → new | covers | result | time |
|---|---|---|---|---|
| `Pr247220_permlane16_uniform` | `v_mov_b32 v0, s0; s_delay_alu; v_permlane16_b32 v0, v0, s1, s2` → `v_mov_b32 v0, s0` | lane op, VOP3, lengths differ, EXEC-dependent writes | PROVED | 16.0 s |
| `Pr247220_permlanex16_uniform` | the same with `v_permlanex16_b32` | lane op, VOP3, lengths differ | PROVED | 15.8 s |
| `Pr247220_fi_vss_f64_gisel` | two `v_permlane16_b32 ... op_sel:[1,0]` (FI) of `v2`, `v3` → of `v0`, `v1` after moves of `s2`, `s3` (kernel, prefetch in flight) | PERMLANE16 with FI, undefined inactive lanes (`goalU`) | PROVED (refinement over undefined inactive lanes) | 49.6 s |
| `Pr247220_x16_fi_bc_vss_f64_gisel` | the same with `v_permlanex16_b32 ... op_sel:[1,1]` (FI, BOUND_CTRL) | PERMLANEX16 with FI and BOUND_CTRL, undefined inactive lanes (`goalU`) | PROVED (refinement over undefined inactive lanes) | 50.0 s |
| `Pr247220_x16_convergent_gisel` | `s_load_b96; ...; v_permlanex16_b32 v1, v1, s1, s2; v_cmpx_eq_u32 0, v0; s_cbranch_execz <end>; s_load_b64; ...; global_store_b32 v0, v1` → the permlane dropped, the loads after the branch, `global_store_b32 v1, v0` (rj_isa_diff's merged region) | memory goal with CMPX, `S_CBRANCH_EXECZ` to the end, EXEC_LO as an SALU source | PROVED | 55.7 s |
| `Corpus_add_reassoc` | `v_add_nc_u32 v0, s0, v0; v_add_nc_u32 v0, s1, v0` → s1 first | VINT, associativity | PROVED | 26.2 s |
| `Corpus_add_vop3` | `v_add_nc_u32_e32 v0, v1, v0` → `_e64` | VINT, 64-bit (VOP3) encoding | PROVED | 11.6 s |
| `Corpus_and_commute` | `v_and_b32_e32 v0, 1, v0` → `v_and_b32_e64 v0, v0, 1` | VINT, inline constant, VOP3 | PROVED | 11.9 s |
| `Corpus_cndmask_vop3` | `v_cmp_eq_u32 vcc_lo, 0, v0; v_cndmask_b32_e64 v0, 0, v1, vcc_lo` → `_e32` | compare and select through VCC (VOP3 and VOP2 select) | PROVED | 14.3 s |
| `Corpus_mov_or_fold` | `v_mov_b32 v0, s0; v_or_b32 v0, s1, v0` → s1 and s0 swapped | VINT, EXEC-dependent write read back | PROVED | 26.6 s |
| `Corpus_or_sgpr_vop3` | `v_or_b32_e32 v0, s0, v0` → `v_or_b32_e64 v0, v0, s0` | VINT, SGPR source, VOP3 | PROVED | 11.7 s |
| `Corpus_permlane_uniform_sel` | `v_mov_b32 v0, s0; v_permlane16_b32 v0, v0, s2, s1` → `v_mov_b32 v0, s0` | lane op, other selectors | PROVED | 15.8 s |
| `Corpus_permlane_const_sel` | `v_mov_b32 v0, s0; s_delay_alu; v_permlane16_b32 v0, v0, 1, 2` → `v_mov_b32 v0, s0` | lane op, inline-constant selectors (`instOk_permK`) | PROVED | 19.3 s |
| `Corpus_permlanex16_literal_sel` | `v_mov_b32 v0, s0; s_delay_alu; v_permlanex16_b32 v0, v0, s1, 0xc1d1` → `v_mov_b32 v0, s0` | PERMLANEX16, an SGPR and a literal selector (VOP3 + literal) | PROVED | 17.7 s |
| `Corpus_movk_sext` | `s_movk_i32 s0, 0x8001` → `s_mov_b32 s0, 0xffff8001` | `S_MOVK_I32` (`instOk_movk`), sign extension; live-out `s0` | PROVED | 12.2 s |
| `Corpus_readfirstlane_sgpr` | `v_readfirstlane_b32 s0, v1; v_mov_b32 v0, s0` → `s1` for `s0` | `V_READFIRSTLANE_B32` (`instOk_rfl`), the first lane through an SGPR to `v0` | PROVED | 17.3 s |
| `Corpus_pr247220_vll_f64_split` | #247220 SDAG `vll_f64`, VOPD split: `v_mov_b32 v2, 0; v_mov_b32 v1, s3; v_mov_b32 v0, s2; s_movk_i32 s2, 0x1234; v_permlane16_b32 v1, v1, s2, 0xc1d1; v_permlane16_b32 v0, v0, s2, 0xc1d1` → the three moves | `S_MOVK_I32` feeding literal-selector permlanes of uniform VGPRs; live-out lanes of `v0`-`v2` | PROVED | 50.8 s |
| `Corpus_pr247220_vii_i64_split` | #247220 SDAG `vii_i64`, VOPD split: the three moves, then `v_permlane16_b32 v1, v1, 1, 2; v_permlane16_b32 v0, v0, 1, 2` → the three moves | inline-constant selectors, two permlanes | PROVED | 46.0 s |
| `Corpus_pr247220_vvv_f32_split` | #247220 SDAG `vvv_f32`, VOPD split, no `s_wait_kmcnt`: `v_and_b32 v1, 0x3ff, v0; v_bfe_u32 v0, v0, 10, 10; v_readfirstlane_b32 s3, v1; v_mov_b32 v1, s2; v_readfirstlane_b32 s2, v0; v_mov_b32 v0, 0; v_permlane16_b32 v1, v1, s3, s2` → `v_mov_b32 v0, 0; v_mov_b32 v1, s2` | `V_READFIRSTLANE_B32` selectors | PROVED | 34.2 s |
| `Corpus_salu_add_commute` | `s_add_co_i32 s0, s0, s1; v_mov_b32 v0, s0` → `s_add_co_i32 s0, s1, s0; ...` | SALU, commuted add with its SCC (`addCoI32_comm`); live-out `s0` | PROVED | 8.9 s |
| `Corpus_vfp_add_vop3` | `v_add_f32_e32 v0, v0, v1` → `_e64` | VFP, VOP3 (`instOk_vfpB`, `mirrorF_add`) | PROVED | 11.7 s |
| `Corpus_xor_twice` | `v_xor_b32 v0, v0, v1` twice → `v_mov_b32 v0, v0` | VINT, lengths differ, `x ^ y ^ y = x` | PROVED | 18.4 s |
| `Corpus_sub_subrev` | `v_sub_nc_u32_e32 v0, v1, v0` → `v_subrev_nc_u32_e32 v0, v0, v1` | binary, closed forms of sub and subrev | PROVED | 11.4 s |
| `Corpus_sub_addneg` | `v_sub_nc_u32_e64 v0, v0, 1` → `v_add_nc_u32_e32 v0, -1, v0` | binary, `x - y = x + -y` | PROVED | 12.2 s |
| `Corpus_mul_commute` | `v_mul_lo_u32 v0, v0, v1` → `v_mul_lo_u32 v0, v1, v0` | binary, commutativity of `*` | PROVED | 12.2 s |
| `Corpus_shift_mask` | `v_lshlrev_b32_e32 v0, 4, v0` → `v_lshlrev_b32_e64 v0, 36, v0` | binary, count masked to 5 bits | PROVED | 11.7 s |
| `Corpus_min_commute` | `v_min_u32_e32 v0, v0, v1` → `v_min_u32_e32 v0, v1, v0` | binary, symmetry of min | PROVED | 11.7 s |
| `Corpus_bfe_and` | `v_bfe_u32 v0, v0, 0, 8` → `v_and_b32_e32 v0, 0xff, v0` | ternary against binary, closed form of bfe | PROVED | 12.4 s |
| `Corpus_bfi_zero_mask` | `v_bfi_b32 v0, 0, v1, v2` → `v_mov_b32_e32 v0, v2` | ternary against unary, closed form of bfi | PROVED | 12.1 s |
| `Corpus_lshl_add_fold` | `v_lshlrev_b32 v0, 4, v0; s_delay_alu; v_add_nc_u32 v0, v0, v1` → `v_lshl_add_u32 v0, v0, 4, v1` | fold into a ternary, lengths differ | PROVED | 18.3 s |
| `Corpus_add3_fold` | `v_add_nc_u32 v0, v0, v1; s_delay_alu; v_add_nc_u32 v0, v0, v2` → `v_add3_u32 v0, v0, v1, v2` | fold into a ternary, associativity | PROVED | 19.2 s |
| `Corpus_or3_fold` | `v_or_b32 v0, v0, v1; s_delay_alu; v_or_b32 v0, v0, v2` → `v_or3_b32 v0, v0, v1, v2` | fold into a ternary, associativity | PROVED | 19.1 s |
| `Corpus_salu_and_scc` | `s_and_b32 s0, s0, s1; s_cselect_b32 s0, s0, 7; v_mov_b32 v0, s0` → `s_and_b32 s0, s1, s0; ...` | SALU, SCC read by `S_CSELECT_B32`; live-outs `s0`, SCC | PROVED | 9.0 s |
| `Corpus_salu_min_commute` | `s_min_u32 s0, s0, s1; v_mov_b32 v0, s0` → `s_min_u32 s0, s1, s0; ...` | SALU, symmetry of min (SCC not live); live-out `s0` | PROVED | 8.8 s |
| `Corpus_salu_cmp_swap` | `s_cmp_lt_u32 s0, s1; s_cselect_b32 s0, s0, s1; v_mov_b32 v0, s0` → `s_cmp_gt_u32 s1, s0; ...` | SALU compare, swapped predicate (`integerScc_greater`); live-out SCC | PROVED | 8.8 s |
| `Corpus_salu_addc_commute` | `s_add_co_u32 s0, s0, s1; s_add_co_ci_u32 s2, s2, 0; v_mov_b32 v0, s2` → `s_add_co_u32 s0, s1, s0; ...` | SALU, carry-out in SCC (`addCoU32_comm`); live-out SCC | PROVED | 8.8 s |
| `Corpus_cndmask_same` | `v_cndmask_b32_e64 v0, v1, v1, s0` → `v_mov_b32_e32 v0, v1` | select of one value under an SGPR mask | PROVED | 11.9 s |
| `Corpus_cndmask_not_cond` | `v_cndmask_b32_e64 v0, v1, v2, s0` → `s_not_b32 s1, s0; v_cndmask_b32_e64 v0, v2, v1, s1` | select with swapped sources under the negated mask, SALU and VALU, lengths differ | PROVED | 14.7 s |
| `Corpus_cmp_gt_lt_swap` | `v_cmp_gt_u32_e32 vcc_lo, v1, v0; s_delay_alu; v_cndmask_b32_e64 v0, 0, 1, vcc_lo` → `v_cmp_lt_u32_e32 vcc_lo, v0, v1; ...` | compare (VOPC), swapped predicate (`icmp_greater_swap`); live-out VCC_LO | PROVED | 11.8 s |
| `Corpus_cmp_eq_sgpr_commute` | `v_cmp_eq_u32_e64 s2, v0, v1; s_delay_alu; v_cndmask_b32_e64 v0, 0, 1, s2` → `v_cmp_eq_u32_e64 s2, v1, v0; ...` | compare (VOP3, SGPR mask), commuted EQ; live-out `s2` | PROVED | 12.2 s |
| `Corpus_cmp_ge_le_i32_max` | `v_cmp_ge_i32_e32 vcc_lo, v1, v0; s_delay_alu; v_cndmask_b32_e32 v0, v0, v1, vcc_lo` → `v_cmp_le_i32_e32 vcc_lo, v0, v1; ...` | signed compare, swapped, selecting the maximum; live-outs `v0`, VCC_LO | PROVED | 11.7 s |
| `Corpus_carry_add_commute` | `v_add_co_u32 v0, s2, v0, v1` → `v_add_co_u32 v0, s2, v1, v0` | carry (VOP3), commuted add (`cyLane_add_comm`) | PROVED | 12.3 s |
| `Corpus_carry_ci_commute` | `v_cmp_gt_u32_e32 vcc_lo, v0, v1; s_delay_alu; v_add_co_ci_u32_e32 v0, vcc_lo, v0, v1, vcc_lo` → `..., v1, v0, vcc_lo` | carry (VOP2), carry-in and carry-out through VCC, the carry-in set by a compare | PROVED | 14.3 s |
| `Corpus_carry_ci_sgpr_commute` | `v_add_co_ci_u32_e64 v0, s3, v0, v1, s2` → `v_add_co_ci_u32_e64 v0, s3, v1, v0, s2` | carry (VOP3), carry-in from an SGPR | PROVED | 12.4 s |
| `Corpus_carry_cmp_ci_commute` | `v_cmp_gt_u32_e64 s2, v0, v1; s_delay_alu; v_add_co_ci_u32_e64 v0, s3, v0, v1, s2` → `..., v1, v0, s2` | carry (VOP3), the carry-in set by a VOP3 compare | PROVED | 14.8 s |
| `Corpus_carry_sel_commute` | `v_add_co_u32 v0, s2, v0, v2; s_delay_alu; v_cndmask_b32_e64 v0, v1, v0, s2` → `v_add_co_u32 v0, s2, v2, v0; ...` | carry-out selecting with `V_CNDMASK_B32`; live-out `s2` | PROVED | 12.7 s |
| `Corpus_carry_sub_subrev` | `v_sub_co_u32 v0, s2, v0, v1; s_delay_alu; v_cndmask_b32_e64 v0, v0, 0, s2` → `v_subrev_co_u32 v0, s2, v1, v0; ...` | sub as subrev with its borrow (`cyLane_subrev`); live-out `s2` | PROVED | 12.5 s |
| `Corpus_carry_hi_commute` | `v_add_co_u32 v0, s2, v0, v2; s_delay_alu; v_add_co_ci_u32_e64 v0, s3, v1, v3, s2` → high add `v3, v1` | 64-bit add, the high half commuted, the low carry feeding it | PROVED | 15.6 s |
| `Corpus_vopd_mov_pair` | `v_mov_b32 v1, s1; v_mov_b32 v0, s0; s_delay_alu; v_add_nc_u32 v0, v0, v1` → `v_dual_mov_b32 v0, s0 :: v_dual_mov_b32 v1, s1; ...` | VOPD (VOPDXY), two moves from SGPRs | PROVED | 15.0 s |
| `Corpus_vopd_bitop2` | `v_bitop3_b32 v0, v1, v2, 0 bitop3:0xc0; v_mov_b32 v9, v4; s_delay_alu; v_add_nc_u32 v0, v0, v9` → `v_dual_mov_b32 v9, v4 :: v_dual_bitop2_b32 v0, v1, v2 bitop3:0xc0; ...` | VOPD (VOPD3), BITOP2 against `V_BITOP3_B32` | PROVED | 13.0 s |
| `Corpus_vopd_bitop2_and` | `v_and_b32 v0, v1, v2; v_mov_b32 v9, v4; s_delay_alu; v_add_nc_u32 v0, v0, v9` → `v_dual_mov_b32 v9, v4 :: v_dual_bitop2_b32 v0, v1, v2 bitop3:0x40; ...` | VOPD (VOPD3), BITOP2 with the AND table of the `c = 0` minterm against `V_AND_B32` (`lane_bitop3_b32_c0`) | PROVED | 16.8 s |
| `Corpus_vopd_pre_issue_read` | `v_mov_b32 v9, v0; v_add_nc_u32 v0, v1, v2; s_delay_alu; v_add_nc_u32 v0, v0, v9` → `v_dual_add_nc_u32 v0, v1, v2 :: v_dual_mov_b32 v9, v0; ...` | VOPD (VOPD3), Y reads X's destination before the issue | PROVED | 14.6 s |
| `Corpus_perm_bc_copy` | `v_mov_b32 v0, v1; s_delay_alu; v_permlane16_b32 v0, v0, s0, s1 op_sel:[0,1]` → `v_permlane16_b32 v0, v1, s0, s1 op_sel:[0,1]` | lane op, BOUND_CTRL (`instOk_permFb`) | PROVED | 18.4 s |
| `Corpus_perm_fi_bc` | `v_permlanex16_b32 v0, v1, s0, s1 op_sel:[1,0]` → `op_sel:[1,1]` | lane op, FI with BOUND_CTRL clear and set | PROVED | 12.7 s |
| `Corpus_perm_bc_const_copy` | `v_mov_b32 v0, v1; s_delay_alu; v_permlane16_b32 v0, v0, 0x76543210, 1 op_sel:[0,1]` → `v_permlane16_b32 v0, v1, 0x76543210, 1 op_sel:[0,1]` | lane op, BOUND_CTRL, a literal and an inline-constant selector (`instOk_permFbK`) | PROVED | 18.1 s |
| `Corpus_perm_fi_bc_const` | `v_permlanex16_b32 v0, v1, 3, 0xfedcba98 op_sel:[1,0]` → `op_sel:[1,1]` | lane op, FI with BOUND_CTRL clear and set, an inline-constant and a literal selector (`instOk_permFbK`) | PROVED | 13.0 s |
| `Corpus_wait_permlane_sel` | `v_mov_b32 v0, s1; v_mov_b32 v0, s0; s_wait_loadcnt 0; s_delay_alu; v_permlane16_b32 v0, v0, s2, s1` → `v_mov_b32 v0, s1; s_wait_kmcnt 0; v_mov_b32 v0, s0` | waits under `Pre` (two targets), lane op folded | PROVED | 44.0 s |
| `Corpus_wait_inflight_load` | `s_load_b64 s[4:5], s[0:1], 0x0` in flight; `v_mov_b32 v0, s0; v_mov_b32 v0, s2; s_wait_kmcnt 0; s_delay_alu; v_permlane16_b32 v0, v0, s4, s5` → `v_mov_b32 v0, s0; s_wait_kmcnt 0; v_mov_b32 v0, s2` | `PreWait`: a load in flight with destinations s4, s5 read after the wait; `machineRel` | PROVED | 41.6 s |
| `Corpus_mem_store_kernarg` | `s_load_b64 s[4:5], s[0:1], 0x10; s_wait_kmcnt 0; v_mov_b32 v1, 0; global_store_b32 v1, v0, s[4:5]` → the pointer in `s[6:7]` | memory goal: a loaded pointer, a store of `v0` through it; new code placed at 0x11280 | PROVED | 21.9 s |
| `Corpus_mem_store_extra_load` | `s_load_b64 s[4:5], ...; v_mov_b32 v1, 0; s_wait_kmcnt 0; global_store_b64 v1, v[2:3], s[4:5]` → `s_load_b96 s[8:10], ...; ...; s[8:9]` | memory goal: loads of different sizes, a 64-bit store | PROVED | 23.4 s |
| `Corpus_mem_load_extra` | `s_load_b64 s[4:5], s[0:1], 0x10` → `s_load_b96 s[4:6], ...` | memory goal, loads only; live-outs `s4`, `s5` | PROVED | 7.4 s |
| `Corpus_mem_two_loads_store` | `s_load_b64 s[4:5], s[0:1], 0x0; s_load_b64 s[6:7], s[0:1], 0x10; v_mov_b32 v1, 0; s_wait_kmcnt 0; v_mov_b32 v2, s4; global_store_b32 v1, v2, s[6:7]` → the pointer in `s[8:9]` | memory goal: a loaded dword stored through a loaded pointer | PROVED | 31.6 s |
| `Corpus_mem_inflight_store` | `s_load_b64 s[4:5], ...` and `s_setreg_imm32_b32` before the region; `s_load_b64 s[6:7], s[0:1], 0x10; v_mov_b32 v1, 0; s_wait_kmcnt 0; v_mov_b32 v2, s4; global_store_b32 v1, v2, s[6:7]` → the pointer in `s[8:9]` | memory goal with a load in flight at the entry (destinations s4, s5, read after the wait); MODE 0x020000f0 (`msb_of_mode`) | PROVED | 31.7 s |
| `Corpus_mem_load_offsets` | `s_load_b96 s[4:6], s[0:1], 0x8; s_load_b64 s[8:9], s[0:1], 0x0; v_mov_b32 v1, 0; s_wait_kmcnt 0; v_mov_b32 v2, s4; global_store_b32 v1, v2, s[8:9]` → `s_load_b128 s[4:7], s[0:1], 0x0; v_mov_b32 v1, 0; s_wait_kmcnt 0; v_mov_b32 v2, s6; global_store_b32 v1, v2, s[4:5]` | memory goal: the dword at offset 8 read by a load at 8 and as the third dword of a load at 0 (`smemAddr_toNat_shift`) | PROVED | 33.2 s |
| `Corpus_mem_load_b32` | `s_load_b32 s4, s[0:1], 0x10; s_load_b32 s5, s[0:1], 0x14` → `s_load_b64 s[4:5], s[0:1], 0x10` (then, outside the region, the pointer load, the wait, the moves and a `global_store_b64`) | memory goal: two `s_load_b32` (one KMcnt token each, `kmTok`) against one `s_load_b64` (two), `s4`, `s5` live out; the dword at 20 through `smemAddr_toNat_shift` | PROVED | 9.1 s |
| `Corpus_carry_add64_commute` | the same → both halves commuted (`v2, v0` and `v3, v1`) | 64-bit add, both halves commuted | PROVED | 27.5 s |

### PR #251310

LLVM #251310 ("[AMDGPU] Use only the low 5 bits of a constant BFE offset", base 46df0d77, head
eaacf882) replaces a constant BFE offset by its low five bits. The scripts and inputs are in
`oracle/isadiff/cdna5/corpus/pr251310/`:

* `sweep.py` compiles the PR's four test files (`llvm.amdgcn.{s,u}bfe.ll` and their
  `GlobalISel/` copies, at head) with llc at base and head, for gfx1250 and gfx950, SelectionDAG
  and GlobalISel. `functions.txt` lists the functions whose body changes; gfx950 has the same
  list.
* `regions.py` runs `rj_isa_diff analyze --context 0` and `test --seed 1` on each changed
  gfx1250 function. The case is named after the function, with `_gisel` for GlobalISel. A
  function with the same output in a second test file is listed in the provenance as an alias.
  All 18 cases test NO_MISMATCH_FOUND.
* `add_entries.py` copies the function cases to `oracle/isadiff/cdna5/pr251310/` and writes
  their manifest entries. It skips the kernels.
* `inflight.py` handles the four kernel cases. `run` re-cuts them from the listings in the tree,
  prologue prefetch kept, with an rj_isa_diff that reports the MODE at the region entry, the
  structured pending state and widened regions (rocjitsu 1e8824e185a6). Every case runs with
  the same flags (`--function-mode 0xf0 --context 0`). `apply` checks the facts below, copies
  the cases and writes their entries.

The kernels raise three points. Each is settled by the tool and the export, with no hand step.

* **Entry MODE.** A kernel is tested as its body. Its prologue sets MODE.REPLAY_MODE (bit 25)
  before every region. The cases run from the dispatch MODE 0xf0, as the functions do. The
  tool folds the prologue's `s_setreg_imm32_b32` into the contract's MODE at the region entry,
  0x020000f0 ("MODE at the entry"), and the theorems take that MODE ("Exported goal").
* **Prefetch in flight.** The gfx1250 entry prologue issues `global_prefetch_b8 v0, s[64:65]`.
  It has no destination and is still in flight at the region entry (pending effects DISJOINT).
  The export takes it ("Memory in flight at the entry"): the goals state `PreInflight`, and
  the modules also prove `machineRel`. The earlier `<case>_noprefetch` copies, whose listings
  dropped that line, are removed.
* **GlobalISel `s_or_b32`.** In GlobalISel `bfe_*32_arg_imm_arg`, the change is
  `s_or_b32 s3, 59, s3` → `27`, and the next instruction `s_bfe_* s2, s2, s3` reads `s3`.
  * The tool's `r0` is the `s_or_b32`. It has `s3` live-out, and the two sides differ there
    (LOCAL_MISMATCH).
  * `test` widens it to `r0.ctx-b0f1` (`s_or_b32; s_bfe_*`): NO_MISMATCH_FOUND, contract
    ESTABLISHED, entry constraint `s3` known_zero 0x0000ffff.
  * The entries name no region, so the region rule picks `r0.ctx-b0f1` ("Which region is
    proved").
  * The earlier hand-cut manual region `m0` and the `ctx1/` runs are removed.

| module | old → new | dwords | result | time |
|---|---|---|---|---|
| `Pr251310_bfe_i32_offset_72_width_8` | `v_bfe_i32 v0, v0, 0x48, 8` → `v_bfe_i32 v0, v0, 8, 8` | 3 → 2 | PROVED | 17.5 s |
| `Pr251310_bfe_u32_offset_72_width_8` | `v_bfe_u32 v0, v0, 0x48, 8` → `v_bfe_u32 v0, v0, 8, 8` | 3 → 2 | PROVED | 15.1 s |
| `Pr251310_v_bfe_i32_offset_72_width_8` | the same as `bfe_i32_offset_72_width_8` | 3 → 2 | PROVED | 13.9 s |
| `Pr251310_v_bfe_u32_offset_72_width_8` | the same as `bfe_u32_offset_72_width_8` | 3 → 2 | PROVED | 15.4 s |
| `Pr251310_s_bfe_i32_offset_72_width_8` | `s_bfe_i32 s2, s2, 0x80048` → `s_bfe_i32 s2, s2, 0x80008` (kernel, prefetch in flight) | 2 → 2 | PROVED | 22.4 s |
| `Pr251310_s_bfe_u32_offset_72_width_8` | `s_bfe_u32 s2, s2, 0x80048` → `s_bfe_u32 s2, s2, 0x80008` (kernel, prefetch in flight) | 2 → 2 | PROVED | 22.5 s |
| `Pr251310_bfe_i32_offset_72_width_8_gisel` | `v_bfe_i32 v0, v0, 0x48, 8` → `v_bfe_i32 v0, v0, 8, 8` | 3 → 2 | PROVED | 14.3 s |
| `Pr251310_bfe_u32_offset_72_width_8_gisel` | `v_bfe_u32 v0, v0, 0x48, 8` → `v_bfe_u32 v0, v0, 8, 8` | 3 → 2 | PROVED | 14.2 s |
| `Pr251310_v_bfe_i32_offset_72_width_8_gisel` | the same as `bfe_i32_offset_72_width_8_gisel` | 3 → 2 | PROVED | 15.0 s |
| `Pr251310_v_bfe_u32_offset_72_width_8_gisel` | the same as `bfe_u32_offset_72_width_8_gisel` | 3 → 2 | PROVED | 14.1 s |
| `Pr251310_v_bfe_i32_offset_32_width_8_gisel` | `v_bfe_i32 v0, v0, 32, 8` → `v_bfe_i32 v0, v0, 0, 8` | 2 → 2 | PROVED | 15.1 s |
| `Pr251310_v_bfe_u32_offset_32_width_8_gisel` | `v_bfe_u32 v0, v0, 32, 8` → `v_bfe_u32 v0, v0, 0, 8` | 2 → 2 | PROVED | 14.1 s |
| `Pr251310_bfe_i32_arg_imm_arg_gisel` | `s_or_b32 s3, 59, s3; s_bfe_i32 s2, s2, s3` → `27` (kernel, prefetch in flight, `r0.ctx-b0f1`); live-out `s2` | 2 → 2 | PROVED | 18.8 s |
| `Pr251310_bfe_u32_arg_imm_arg_gisel` | `s_or_b32 s3, 59, s3; s_bfe_u32 s2, s2, s3` → `27` (kernel, prefetch in flight, `r0.ctx-b0f1`); live-out `s2` | 2 → 2 | PROVED | 17.7 s |

The closer facts of `Bfe.lean` ("Lane comparison") close the `V_BFE_I32` and `S_BFE` windows.
The unsigned `V_BFE_U32` windows need only `lane_bfe_u32_eq`. `Bfe.lean` also states the PR's
fact for every operand value, in four forms:

* **Lane functions.** `lane_bfe_u32_offset` and `lane_bfe_i32_offset`: offsets `b` and
  `b &&& 31` give the same lane.
* **Entries.** `mirrorT_bfe_u32_offset` and `mirrorT_bfe_i32_offset`: through the mirror lemmas
  of `Lanes`, the lean-rj-arith entry computes the extract at offset `b &&& 31` on each EXEC lane.
* **Writes.** `wTernary_bfe_u32_offset` and `wTernary_bfe_i32_offset`: the writes `instOk_ternary`
  states are the same for a constant offset `k` and for `k &&& 31`.
* **SALU, result and SCC together.**
  * `bfeU_field` and `bfeI_field`: `src1` and `src1 &&& 0x7F001F` give the same result and SCC.
  * The entries: `mirrorS_s_bfe_u32_field` and `mirrorS_s_bfe_i32_field`.
  * The writes: `wSalu_bfeU_field` and `wSalu_bfeI_field`.

These rest on lean-rj-arith's `bitfieldLane` (`b &&& 31`) and `Scalar.extract` (offset `field &&&
31`, width `(field >>> 16) &&& 127`). rocjitsu reads the same bits
(`emulation/rocjitsu/lib/arith/src/integer/bitfield.cpp:23` and
`lib/arith/src/scalar/scalar_field.cpp:21-22` @ e74d2436).

## Negative checks

`oracle/isadiff/cdna5/auto/negative.json` mutates one side of twenty-two pairs, at least one per
family:

| check | mutation | rj_isa_diff | generator |
|---|---|---|---|
| `Neg_or_wrong_sgpr` | `or_sgpr_vop3`, wrong register: `v_or_b32_e64 v0, v0, s1` | LOCAL_MISMATCH (1801 cases) | `FAILED compare v0 lane l`: `... s0 ||| v0 ... = ... s1 ||| v0 ...` |
| `Neg_and_wrong_mask` | `and_commute`, wrong mask: `v_and_b32_e64 v0, v0, 3` | LOCAL_MISMATCH (980 cases) | `FAILED compare v0 lane l`: `... 1#32 &&& v0 ... = ... 3#32 &&& v0 ...` |
| `Neg_permlane_lanes` | `permlane_uniform_sel`, wrong lanes: the uniform move dropped, so the permlane reads the per-lane entry `v0` | LOCAL_MISMATCH (1269 cases) | `FAILED compare v0 lane l`: `exec[l] → s0 = v0[l]` |
| `Neg_permlane_const_swap` | `permlane_const_sel`, wrong lanes: the new side permutes the per-lane entry `v0` with the selectors swapped (`2, 1`) | LOCAL_MISMATCH (1277 cases) | `FAILED compare v0 lane l`: `... permSource ... (selOf 1#32 2#32 l) ... s0 ... = ... v0[permSource ... (selOf 2#32 1#32 l)] ...` |
| `Neg_perm_bc_const_sel` | `perm_bc_const_copy`, wrong lanes: the new side's high selector is `2`, not `1` | LOCAL_MISMATCH (698 cases) | `FAILED compare v0 lane l`: `... v1[permSource ... (selOf 1985229328#32 1#32 l)] ... = ... v1[permSource ... (selOf 1985229328#32 2#32 l)] ...` |
| `Neg_movk_zext` | `movk_sext`, wrong extension: `s_mov_b32 s0, 0x8001` | LOCAL_MISMATCH (1088 cases) | `FAILED compare s0`: `False` (the two literals differ) |
| `Neg_readfirstlane_src` | `readfirstlane_sgpr`, wrong source: `v_readfirstlane_b32 s1, v2` | LOCAL_MISMATCH (1081 cases) | `FAILED compare v0 lane l`: `... v1[firstLane (execOf s)] ... = ... v2[firstLane (execOf s)] ...` |
| `Neg_fi_undef_src` | `Pr247220_fi_vss_f64_gisel`, wrong source: the new side's first FI permlane reads `v1` (EXEC lanes hold `s3`) for `v0` | LOCAL_MISMATCH (2221 cases) | exact goal and `goalU` both fail; `FAILED compare live-out lane` (refill): `if exec[src] then s2 else ... = if exec[src] then s3 else ...` |
| `Neg_not_bfrev` | unary: `v_not_b32 v0, v0` against `v_bfrev_b32 v0, v0` | LOCAL_MISMATCH (1086 cases) | `FAILED compare v0 lane l`: `... ~~~v0 ... = ... lane_bfrev_b32 v0 ...` |
| `Neg_sub_swap` | `sub_subrev`, operands swapped: `v_sub_nc_u32 v0, v0, v1` | LOCAL_MISMATCH (1594 cases) | `FAILED compare v0 lane l`: `... -v0 + v1 ... = ... v0 + -v1 ...` |
| `Neg_lshl_add_order` | `lshl_add_fold` (ternary), shift after the add: `v_add_lshl_u32 v0, v0, v1, 4` | LOCAL_MISMATCH (1350 cases) | `FAILED compare v0 lane l`: `... v0 <<< 4 + v1 ... = ... v0 <<< 4 + v1 <<< 4 ...` |
| `Neg_mbcnt_bcnt` | lane-indexed binary: `v_mbcnt_lo_u32_b32 v0, v0, v1` against `v_bcnt_u32_b32 v0, v0, v1` | LOCAL_MISMATCH (1336 cases) | `FAILED compare v0 lane l`: `... lane_mbcnt_lo_u32_b32 l v0 v1 ... = ... lane_bcnt_u32_b32 v0 v1 ...` |
| `Neg_salu_min_scc` | SALU: `salu_min_commute` with SCC read by `s_cselect_b32 s0, 1, 0` on both sides; `S_MIN_U32`'s SCC (`a < b`) does not commute | LOCAL_MISMATCH (1445 cases) | `FAILED compare SCC`: `... (minU32 s0 s1).snd = 0#32 ... = ... (minU32 s1 s0).snd = 0#32 ...` |
| `Neg_cndmask_swap` | select: `cndmask_not_cond`, the sources swapped without the `S_NOT_B32` | LOCAL_MISMATCH (1773 cases) | `FAILED compare v0 lane l`: `... if s0[l] then v2 else v1 ... = ... if s0[l] then v1 else v2 ...` |
| `Neg_cmp_lt_swap` | compare: `cmp_gt_lt_swap`, the operands swapped without the predicate: `v_cmp_lt_u32 vcc_lo, v1, v0` against `v0, v1` | LOCAL_MISMATCH (1594 cases) | `FAILED compare VCC_LO`: `cmpMask ... fun l => icmp false .less v0 v1 = cmpMask ... fun l => icmp false .less v1 v0` |
| `Neg_carry_sub_swap` | carry: `carry_sub_subrev`, the operands swapped without reversing the subtraction: `v_sub_co_u32 v0, s2, v1, v0` | LOCAL_MISMATCH (1594 cases) | `FAILED compare v0 lane l`: `... (cyLane .sub v0 v1 false).fst ... = ... (cyLane .sub v1 v0 false).fst ...` |
| `Neg_vopd_wrong_src` | VOPD: `vopd_pre_issue_read`, the Y move reads `v2` for `v0`: `v_dual_mov_b32 v9, v2` | LOCAL_MISMATCH (1353 cases) | `FAILED compare v9 lane l`: `if exec[l] then v0[l] else v9[l] = if exec[l] then v2[l] else v9[l]` |
| `Neg_vfp_add_sub` | VFP: `vfp_add_vop3`, the new side subtracts: `v_sub_f32_e64 v0, v0, v1` | LOCAL_MISMATCH (1289 cases) | `FAILED compare v0 lane l`: `... vfpLane rj_arith_v_add_f32_w32_gfx1250 ... = ... vfpLane rj_arith_v_sub_f32_w32_gfx1250 ...` |
| `Neg_mem_store_data` | memory: `mem_store_kernarg`, the new side stores `v2` for `v0` | LOCAL_MISMATCH (1065 cases) | `FAILED compare memory/store1/data`: `exec[l] → v0[l] = v2[l]` |
| `Neg_mem_load_offset` | memory: `mem_load_offsets`, the new side stores `s7` (offset 12) for `s6` (offset 8) | LOCAL_MISMATCH (1082 cases) | `FAILED compare memory/store1/data`: `exec[l] → wordOf M (smemAddr s0 s1 0 + 8) = wordOf M (smemAddr s0 s1 0 + 12)` |
| `Neg_mem_load_b32` | memory: `mem_load_b32`, the new side moves `s5` to `v2` and `s4` to `v3` (the dwords swapped) | LOCAL_MISMATCH (1080 cases) | `FAILED compare v2 lane l`: `exec[l] → wordOf M (smemAddr s0 s1 16) = wordOf M (smemAddr s0 s1 16 + 4)` |
| `Neg_br_cmpx_ne` | branch: `Pr247220_x16_convergent_gisel`, the new side's `v_cmpx_eq_u32 0, v0` is `v_cmpx_ne_u32` | LOCAL_MISMATCH (520 cases) | `FAILED compare memory/branch`: `cmpMask ... icmp .equal 0 (0x3ff &&& v0) = 0 → cmpMask ... icmp .notEqual ... ≠ 0 → False` |

Each is a pair of its own (`corpus/neg_*.json`, through `auto5_corpus.py` like the corpus); each
failing proof elaborates in 9-56 s.

* **How it runs.** `auto5.py negative` checks the rj_isa_diff verdict in each case's
  `results.json`. It then writes the goal and proof that the exporter and generator would write if
  the tester had passed (the same region and contract), as one file under `.lake/auto5-neg/`. The
  proof must fail with `FAILED compare` and a residual.
* **The permlane region.** For the permlane mutation, rj_isa_diff's region is the deleted window
  (`v_mov_b32 v0, s0; s_delay_alu` against nothing). The permlane is common to both sides and
  lies outside it, so the residual is that window's.

## V6 without hand-written kernels

`tools/isadiff/auto5_v6.py` writes `oracle/v6/cdna5/auto/<Module>.hip` for every PROVED entry.
Each kernel:

* loads per-lane values into the region's VGPRs and uniform values into its live-in SGPRs. The
  register sets come from the case's contract (`vgpr_entry_equal`, `vgpr_writes_*`,
  `vgpr_observable`, `entry_equal`);
* ANDs EXEC_LO with a mask: full, every third lane off, one lane, half, ... (never zero);
* runs the old side's words as inline asm `.long`, clobbering every register it sets or may
  write, then restores EXEC_LO;
* reads the written live-out scalars after an `s_wait_alu 0`: SGPRs s0-s29, VCC_LO and VCC_HI
  by `s_mov_b32`, SCC by `s_cselect_b32 ..., 1, 0` (the contract's `observable` and
  `declared_writes_*`);
* does the same for the new side from the same inputs;
* stores every lane of the live-out VGPRs, and each scalar in every lane.

The host checks that the two sides agree on every lane over 24 input rounds; zero and all-ones
SGPRs come first. A kernel exits 0 only when they agree. A region with neither a live-out VGPR
nor a written live-out scalar gets no kernel.

* **Runs.** `scripts/v6_kernels5.sh` builds and runs these kernels with the hand-written ones,
  natively and in shadow mode under the patched rocjitsu CLI (`~/rjisa-builds/p8-ffi5-rocjitsu`).
  This is the kernel route of the plan, not rj_isa_diff under `RJ_EXECUTION_BACKEND_CDNA5=shadow`.
* **Snapshot.** `tools/v6_report.py --arch cdna5 --refresh-auto` keeps the per-kernel class
  counters, and each kernel source's sha256, in `oracle/v6/cdna5/auto/v6_shadow.json`.
* **Registration.** `tools/v6_report.py --arch cdna5` reads the manifest and `status.json`. For
  every PROVED entry it registers `<Module>.equiv` (issue level) and `<Module>.machine` (machine
  level, plus `two-dword` when an instruction is 8 bytes), with the forms the status file
  records.
* **Verdict.** The rule is the gfx950 one. In addition, every form must be shadow-compared by the
  theorem's own kernel.
* **Hand-written theorems.** Their rows read only the campaign and kernel snapshots they read
  before.
* **Checks.** `--check-kernels` checks the generated kernels' counters too.

## Which region is proved

A manifest entry (auto5's, or the cdna5 export's) that names a `region` proves that region.
One without `region` proves the region of rj_isa_diff's consumer rule (rocjitsu
`tools/isa_diff/docs/reference.md`, "Widened regions"), with no choice left to the manifest
(`export_lean.region_to_prove`):

* of the case's `regions` (not the widened ones, not the whole-function region), each region
  whose result is `NO_MISMATCH_FOUND` is proved as it is;
* a `LOCAL_MISMATCH` region with `widened_by` is covered by its widened region: the region
  `test` wrote right after it (id `r<k>.ctx-b<B>f<F>`, `widens` the base id), the first
  expansion variant without a mismatch, fewest added instructions first;
* the rule must give exactly one region; otherwise the entry is refused ("N regions to prove by
  rj_isa_diff's rule ...: the manifest entry must name one").

A widened region is exported like any other; the export also checks that the base's
`widened_by`, the result's `widens` and `widening.test_status` (`NO_MISMATCH_FOUND`) agree, and
the goal's doc says which base region it widens, the base's verdict and first mismatch, and
rj_isa_diff's `choice`. `export_lean.py --arch cdna5 export` without `--region`, and `add`
without `--region`, use the same rule.

## MODE at the entry

`mode_old`/`mode_new` are the MODE at the region entry (rj_isa_diff folds every MODE writer
before it; reference.md "MODE at region entry"). When some bit is unknown (after a call, or a
`s_setreg` of a non-constant), the contract has `mode_unknown_old`/`mode_unknown_new`, and the
export refuses the region with them: `MODE at the region entry not fully known
(mode_unknown_old 0x...; mode_unknown_new 0x...): the goal needs the entry MODE`. This refusal
comes before the region-status one (such a region is also `INCONCLUSIVE_MODE`). A known MODE
goes into `contract.mode`, and the generated proofs need its VGPR-MSB field MODE[19:12] to be 0
(`msb_of_mode`).

## Waits in the region

A gfx1250 wait (`s_wait_loadcnt`, `_storecnt`, `_dscnt`, `_kmcnt`, `_loadcnt_dscnt`,
`_storecnt_dscnt`, `_asynccnt`, `_tensorcnt`, `s_wait_idle`) is a `PlainAlu` class whose body
writes nothing and has one event, `waitFor (waitTarget cls SIMM16)`
(`RjIsa/Glue/Cdna5/ScalarCtrl.lean`, `sWaitSopp`, `waitTarget`). The issue installs the target
(`WaveState.waitTarget`); the wave goes on when the counters satisfy it
(`WaitTarget.satisfied`) and stalls in `.waitcnt` otherwise (`Exec.Event.apply`). So a wait is
not an `InstOk` issue, whose post-state is `issuePost`. `s_wait_alu` and `s_wait_xcnt` have empty
bodies and stay `instOk_empty`, like `s_delay_alu`.

**The wait layer** (`RjIsa/Logic/Cdna5/Auto/Wait.lean`) lifts the program layer and leaves
`InstOk`, the family lemmas, `Prog` and `ProgOk` as they are:

* `InstOkW b code k n W g` is `InstOk` for an issue that installs `g : Option WaitTarget`: from
  every `Ready` wave at word `k` whose counters satisfy `g`, the step is `postW s (W s) n g`
  (`issuePost`, with the target installed when `g` is `some t`). `InstOk.w` lifts a family
  instance with `none`. `instOkW_wait` is the wait instance (writes `wNone`, target
  `some (waitTarget cls SIMM16)`), from `step_wait` / `issue_wait`.
* `ProgOkW b code k P G`: the program `P`, its issues installing the targets `G`. `ProgTF P`:
  no write reads the wait target (`fun _ _ => rfl` per instruction). The run `runWW P G s` is
  then `runW P s` but for the wait target (`readCell_runWW`), so a region's lanes and cells are
  compared as in `equiv_of_progs`.
* `ReadyW T s`: `Ready s` and the counters satisfy every target of `T` (`waitsOk`).
  `regionW T b code` is the region over it. `equiv_of_progsW` is `equiv_of_progs` from
  `ReadyW T`, when `T` holds every target of both programs: an issue leaves the counters as
  they were (`wait_postW`), so every wait of the run goes on.

**The precondition.** Under `Pre` every counter is 0 (`idle`), which satisfies every target
(`readyW_of_pre`): a region that waits needs nothing more than `Pre`, and the goal module notes
it. With memory in flight at the entry the goal is over `PreWait` (below). The goal module lists
the targets of both regions as `waits` (old's, then new's, from the export's `WAIT_FIELDS`); the
proof's `waits_ok` checks by evaluation that the targets the model decodes (`waitTarget cls
SIMM16`) are among them, so the export's table and the model agree on every wait.

**Machine level.** `machine` is `liftW` (`RjIsa/Logic/Cdna5/Auto/MachineWait.lean`):
`MEquivW` is `MEquiv` over `ReadyW waits`, for inputs that release no counter. A release at any
step (`machineRel`, memory in flight) is below.

rj_isa_diff (rocjitsu 043063ea9e97) does not take `s_wait_loadcnt_dscnt` (the region is
UNSUPPORTED: "operand '0' without a register"); the corpus pair `wait_permlane_sel` waits with
`s_wait_loadcnt` and `s_wait_kmcnt`.

## Memory in flight at the entry

rj_isa_diff's contract says `pending_effects` `DISJOINT` when memory operations issued before
the region may still be outstanding at its entry and none writes a location the region reads or
writes before a wait retires it (rocjitsu `tools/isa_diff/region_planner.cpp` `check_pending`).
In the #251310 kernels that operation is the gfx1250 entry prologue's `global_prefetch_b8 v0,
s[64:65]`; in the #247220 functions the prologue's `s_load_b*` of the kernel arguments is in
flight too, and the region waits for it (`s_wait_kmcnt 0`) before it reads the loaded SGPRs.

**When the export takes it.** `export_lean.py --arch cdna5` (and so `auto5.py`) exports such a
region only when:

* the contract carries rj_isa_diff's structured pending state, `pending_old` and `pending_new`
  (one object per wait counter with a nonzero bound: `counter`, `count`, `kinds`, `dests`,
  `vgpr_dests`, `unknown_effects`, `ops_complete`, and `ops`, every operation that may still be
  outstanding on it with its own `pc`, `asm`, `kind`, `dests`, `vgpr_dests`,
  `unknown_effects`), with exactly the schema's fields;
* on both sides every counter object and every operation has `unknown_effects` false and every
  counter object has `ops_complete` true;
* every operation without destinations (`dests` and `vgpr_dests` empty) has a mnemonic in
  `INFLIGHT_OPS` (now `global_prefetch_b8` and `flat_prefetch_b8`, whose abstraction is shown
  below: an operation without destinations can still fault, so `noMemTrap` is justified per
  operation; another one joins only after the same check);
* every operation with destinations is a load (`kind` `load`) of `INFLIGHT_LOADS`
  (`s_load_b32` ... `s_load_b512`, `global_load_b32`/`b64`/`b96`/`b128`/`u8`/`i8`/`u16`/`i16`):
  a load the wave machine completes before the wave issues again (below). A counter's
  destinations must be written by its operations;
* when a load with destinations is in flight, `pending_old` and `pending_new` list the same
  operations in the same order (by counter and asm; the PCs may differ: in #247220 the same
  `s_load` is at 0x1320 on old and 0x131c on new, the prologues' layouts differing by a word).
  That is enough: the region contract maps the two sides identically at a common cutpoint
  (`identity_at_common_cutpoint`), so both enter the region from one state, into which the same
  loads with the same destinations complete; the goal runs both sides from that state;
* the rest of the contract is exportable as for `NONE`. A region with memory reads or writes of
  its own gets the memory goal ("Memory in the region"), which takes what is in flight as
  completed before the region issues.

Otherwise the refusal names the failing field (`pending effects DISJOINT:
pending_old[3].ops[1] is 's_buffer_load_b64' (kind 'load') writing s4,s5: ...`, `...: loads in
flight write registers, but pending_old and pending_new list different operations (old only:
...)`). Older cases have only the analysis' free text. That
text lists the SGPR and special-register destinations but never the VGPR ones
(`describe_pending`, `region_planner.cpp:166-175`, prints `all_dests()`, not `all_vdests()`),
so it cannot show that an operation writes no register: the export refuses them (`pending
effects DISJOINT: no structured pending state; ...`). `CONFLICT` and `UNKNOWN` stay refused, and
so does `NONE` with a structured pending state.

The goal's precondition is `PreInflight contract` when nothing in flight writes a register and
no region instruction waits (the #251310 kernels), else `PreWait contract waits` ("Loads in
flight and waits" below). The goal's doc and the `assume` field of `status.json` list, per side,
the counters, kinds and operations in flight (for the #251310 kernels: every counter `<=1`, kind
`prefetch`, `global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE` at the prologue's PC), and for
`PreWait` the loads and the targets.

**Issue level (the exported goal).** The goal states `PreInflight contract`
(`RjIsa/Logic/Export/Cdna5/Inflight.lean`) in place of `Pre contract`:

```lean
structure PreInflight (k : Contract) (s : WaveState cfg) : Prop where
  mode : s.mode = k.mode
  issuable : RjIsa.Step.issuable s = true
  noMemTrap : s.trap.pendingMemoryTrap = .none
  writeMask : s.vgprWriteMaskView = cfg.laneMask
  exec : k.execNonzero = true → s.execMask ≠ 0
  cons : ∀ c ∈ k.constraints, holds s c
  masks : ∀ p ∈ k.inputMasks, ∀ l < waveLanes, s.readCell (.vgpr p.1 l) &&& ~~~p.2 = 0

theorem pre_iff_inflight (k : Contract) (s : WaveState cfg) :
    Pre k s ↔ PreInflight k s ∧ s.wait = {}
```

What the issue-level state holds of an in-flight operation is the wait counters (`s.wait`) its
tokens occupy; `Pre` pins them to 0 (`idle`), `PreInflight` leaves them arbitrary
(`preInflight_wait`). `Ready`, which the V5 theorem starts from, does not read them, so
`ready_of_preInflight` is `ready_of_pre` and `goal_of_autoI`, `goal_of_autoI'`, `keep_of_autoI`
(`RjIsa/Logic/Export/Cdna5/Auto/Inflight.lean`) are the `Pre` adapters over `PreInflight`. The
goals take the precondition's satisfiability as `preInflight_sat_of`: the contract's constraints
are checked by evaluation (`holdsB`, `by decide`) on `satState`, a dispatched wave with the
contract's MODE, so a contract with constraints (the widened #251310 region has `s3` known-zero
`0x0000ffff` from `common_prefix_analysis`) is taken; input masks are not. The
issue machine (`Logic.Cdna5.machine`) does not model an operation's completion; the goal assumes
of it what the export checked: it writes no register (no destination), no memory the region
reads (none in the region), and so only releases counters, on which no region instruction waits.
`noMemTrap` stays: an in-flight operation raises no memory trap (the prefetch below). The goal
module says so in its doc, and `status.json` records it (`assume`). `inputs` is
`InputsOnlyInflight`; `frame` and `keep` are over `PreInflight` too.

**Machine level (`machineRel`).** On the gfx1250 wave machine an in-flight request of the wave
itself exists only while the wave is retained (`run := .vmRetry`,
`RjIsa/Machine/Cdna5/Mem.lean:55-56`), so a running wave entering the region has none; the
counters its earlier operations still hold are released by `Inputs.releases`
(`RjIsa/Machine/Isa.lean:259`). The existing `machine` theorem takes no releases (`hrel : ∀ k,
inp.releases k = []`). `machineRel` takes any inputs: a release at any step, before, inside or at
the exit of the region. `Logic.Cdna5.Equiv.liftRel` (`RjIsa/Logic/Cdna5/MachineLiftRel.lean`,
the cdna4 `Equiv.liftRel` ported to cdna5) lifts an `aluMachine` equivalence when each side is
`WaitBlind`: its steps do not read the wait counters. `waitBlind_prog`
(`RjIsa/Logic/Cdna5/Auto/MachineRel.lean`) gives that from `ProgOk` and `ProgWF` (every
instruction's family writes are `WaitFree`, `waitFree_<family>`), and `mequiv_of_progs` is the
generated proof's one call. The entry states are those of `MEquiv` (`MPre Ready`): any wait
counters (neither `Ready` nor `Idle` constrains them) and no retained request (`Idle`); the
observation is the wave's cells. Only in-flight entries get `machineRel`; the other modules are
unchanged.

**The operations allowed in flight: `global_prefetch_b8` (the #251310 kernels' prologue) and
`flat_prefetch_b8`.** Each writes no register, occupies no counter and raises no trap, in both
models:

* Lean: `globalPrefetchB8Vglobal : Body := done []`
  (`RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:107-110`, table entry form 1602 at `:132`) and
  `flatPrefetchB8Vflat : Body := done []` (`:97-100`, form 1507 at `:130`): no write, no wait
  event, no memory request; neither form is a memory class (`isMemClass` false, no
  `classMeta`), and both are plain issues (`PlainAlu`), the `wNone` family.
* rocjitsu (e74d2436, `emulation/rocjitsu/lib/rocjitsu/src/rocjitsu`): no destination operand
  (`isa/arch/amdgpu/generated/cdna5/vglobal.cpp:2890` and `vflat.cpp:2689`, `num_dst_ = 0`),
  an empty `execute_impl` (`vglobal_exec.cpp:1849`, `vflat_exec.cpp:1665`), and the compute
  unit treats a memory instruction without memory data as suppressed: no route callback,
  wait-counter update or memory transaction (`vm/amdgpu/compute_unit.cpp:4084-4090`); its debug
  probe needs that data too (`:3879-3881`); `track_memory_wait` (`:3610-3618`) and the other
  `is_memory_wait_producer` uses before the execute (`:3506-3518`) only feed the diagnostic
  scoreboard when wait checks are enabled, and `:3458` acts only on a shader export.

So at the region entry of those kernels nothing the model tracks is outstanding from the
prefetch; rj_isa_diff's static analysis still counts it on every counter (`loadcnt<=1 ...
depctr<=1`), which `PreInflight` allows.

**Loads in flight and waits: `PreWait`.** A region entered with a load in flight, or with memory
in flight and a wait, states `PreWait contract waits` (`RjIsa/Logic/Export/Cdna5/Wait.lean`):

```lean
structure PreWait (k : Contract) (ws : List WaitTarget) (s : WaveState cfg) : Prop where
  inflight : PreInflight k s
  waits : ∀ t ∈ ws, t.satisfied s.wait = true
```

`waits` lists the targets of both regions' waits (`[]` when they do not wait). What it assumes
of the in-flight operations, in the goal's doc and in `assume`: they completed and released their
counters before the wave issues the region. That is what the gfx1250 wave machine does with the
wave's own memory requests: `issueRouted1` (`RjIsa/Machine/Cdna5/Mem.lean:48-76`) completes an
access at its issue and releases its tokens (`:58-64`), or keeps it with the wave in `vmRetry`
(`:54-57`), not issuable, until `retryStep` (`:227-243`) completes it, releases the tokens and
sets the wave running (`:237`). So at the region entry a load's destinations hold the loaded
value, which the goal takes as an input like any other register (equal on both sides where the
contract says `entry_equal`; the same operations are in flight on both sides), and the counters
hold only what the inputs still complete, which `PreWait` takes to satisfy the waits' targets.
`noMemTrap` stays, and no operation in flight writes memory the region reads (none in the
region). `preWait_sat_of` checks the contract's constraints on `satState`, whose counters are 0
and satisfy every target; `readyW_of_preWait` gives `ReadyW waits`; `inputs` is
`InputsOnlyWait`, and `frame` and `keep` are over `PreWait`.

**Machine level with waits (`machineRel`).** `mequiv_of_progsW`
(`RjIsa/Logic/Cdna5/Auto/MachineWait.lean`) is `mequiv_of_progs` for programs that wait:
`Logic.Cdna5.Equiv.liftRelW` (`RjIsa/Logic/Cdna5/MachineLiftWait.lean`) lifts the `ReadyW`
equivalence when the counters satisfy the targets at every step, not only at the entry. A
release lowers one counter, but `WaitCounters.decrement` wraps a zero counter to 255
(`RjIsa/State/Types.lean:139-153`, as upstream's release build does), so "releases only lower the
counters" is not a theorem, and a release at zero would stall a wait that the entry satisfied.
The machine precondition `MPreW` is therefore `MPre (ReadyW waits)` and `RelDec`: from the
state's step count on, no release takes a counter above its value at the entry (`relFold`,
`CntLe`); then every counter state of the run is at most the entry's, and `satisfied_mono`
keeps the targets satisfied. `machineRel` takes `hq : ∃ n w, waitsOk waits w ∧ RelDec inp n w`
(the inputs admit such an entry: inputs that release forever admit none). With no releases
`RelDec` holds of every entry (`relDec_quiet`), and `machine` (`liftW`) needs no `hq`.

**Negative checks of the wait layer** (`negative.json`, `waits` and `refusals`): the goal of
`Corpus_wait_inflight_load` with `{ kmcnt := 0 }` left out of `waits` (its `S_WAIT_KMCNT 0` then
stalls on an entry with `kmcnt` above 0, so the goal is false) must fail as `FAILED waits_ok`;
and the export must refuse that case's contract mutated with an operation of unknown effects, a
counter with unknown effects, `ops_complete` false, a load of kind `other`, another load on the
new side (another offset), and `pending_effects` `CONFLICT` and `UNKNOWN`.

## Memory in the region

A gfx1250 region whose contract has `memory_reads`, `memory_writes` or `memory_dead_at_exit` gets
a goal on the gfx1250 wave machine with memory (`RjIsa/Logic/Export/Cdna5/Mem.lean`) instead of
an issue-level goal. The export (`mem_plan` in `export_lean.py`) takes:

* scalar loads `s_load_b32/b64/b96/b128 sD, s[B:B+1], OFF`: an immediate offset, no SOFFSET, no
  modifier but `nv` (`s_load_b32` takes one KMcnt token, the wider loads two; `LoadOk` takes
  either, `kmTok`);
* global stores `global_store_b32/b64 vV, vR, s[S:S+1] [offset:X]` (SADDR, a VGPR offset) whose
  offset VGPR `vV` a move of the region sets to a constant (`v_mov_b32 vV, C`, either VOPD
  half): the store has one address on every EXEC lane;
* the ALU instructions and waits of the issue-level goals.

It refuses, with the reason: any other memory instruction (`s_buffer_*`, `global_load_*`, flat,
buffer, scratch, LDS, atomics, ...); a load after a store on the same side (it may read the
stored bytes); an address read from an SGPR that an ALU instruction of the region wrote (the
accesses are terms of the entry registers and the loaded bytes); a store whose offset VGPR is not
such a constant; a write of EXEC other than a VOPC CMPX; a branch other than `S_CBRANCH_EXECZ` to
the region's end ("Branches and CMPX in memory programs"); `s_getpc`/`s_setpc`/`s_swappc`. Memory in flight at the entry
is taken by the in-flight rule (`pending_inflight`, "Memory in flight at the entry"), whose
refusals stand.

**The goal.** `MemGoal contract accesses oldBase oldCode newBase newCode`: for every input without
releases (`∀ n, inp.releases n = []`),

```lean
Equiv (Logic.Cdna5.mmachine cfg Exec.Table.forms5 inp) (MemPre k acc b₁ c₁ b₂ c₂) (MemObs k)
  (Logic.Cdna5.mregion b₁ c₁.size (MemPre k acc b₁ c₁ b₂ c₂))
  (Logic.Cdna5.mregion b₂ c₂.size (MemPre k acc b₁ c₁ b₂ c₂))
```

* **Precondition** `MemPre`: `Pre contract` of the wave (MODE, issuable, every wait counter 0, no
  memory trap, the write mask, EXEC nonzero, the constraints); nothing pending
  (`Logic.Cdna5.Idle`); both codes in memory on code lines (`Logic.Cdna5.Loaded`); the address
  space's script completing every access (`Scripted`); and every access of `accesses` in bounds
  below 2^64 on a data page, not a code page, of a run that allows it (`MemLift.AccessOk`).
  `accesses` lists each side's loads (reads at `smemAddr`) and stores (writes at `gAddr`) as
  terms of the entry wave `s` and the entry bytes `M`.
* **Assumed beyond the contract.** Neither side faults: rj_isa_diff's input domain excludes only
  the inputs on which old faults, and `accesses` lists new's accesses too, so the goal says
  nothing about an input on which only new faults. Inputs that release counters are not covered.
  Memory in flight at the entry (`pending_effects` `DISJOINT`) completed before the region
  issues: the entry is idle with every counter 0 and the loaded registers hold their values, as
  the wave machine completes the wave's own request before it issues again
  (`RjIsa/Machine/Cdna5/Mem.lean:48-76`, `:227-243`).
* **Observation** `MemObs`: the contract's live-out cells (`Obs`) and every byte of the data
  memory. This is at least the contract's comparison of the stored bytes (`memory_dead_at_exit`
  `frame` compares fewer). The access log, the access index, the touched pages and the counters
  are not observed.
* **Placement.** The machine holds both codes in one memory. The export keeps the case's PCs
  unless the codes overlap (within 64 bytes); then the new code goes 0x10000 bytes higher
  (`MEM_SHIFT`, stated in the goal module). The regions read no PC, so the placement does not
  change their results.
* The goal module states `goal` only: no `inputs`, `frame` or keep-inactive clause.

The goal module's note and the status file's `assume` repeat these assumptions per entry.

**The machine layer** (`RjIsa/Logic/Cdna5/MemLift/`). `machine_step_sload`: a scalar load writes
`s[D ..]` with the little-endian dwords (`wordOf`) of the backing at its address; the counters
come back (KMcnt acquired, once for `s_load_b32` and twice for the wider loads, and released at
the completion: `kmcnt_roundtrip`). `machine_step_gstore`: under VGPR-MSB
mode 0, with the VGPR offset `C` on every EXEC lane and the bytes in bounds on a data page, a
global store writes each EXEC lane's data bytes at `gAddr5`, lane by lane (`storeMem`, a fold
over the EXEC lanes); `storeMem_congr`: equal EXEC, address and lane bytes give equal memory.
`machine_step_alu`: a plain issue, with or without a wait target, is one machine step.
`mrun_reach`: a machine-level program (`MProg`: `.alu`, `.load`, `.store`) that covers the code
(`MOk`), whose wait targets the counters satisfy (`TargetsOk`), whose stores' offsets are their
constants (`MCond`) and whose accesses complete runs the machine region to its exit, where the
wave and bytes are `mrun`'s. `mrun_frame`: a cell outside the footprint (`MFpOk`) keeps its
value. A wait after a load goes on at once: the load has completed and released its counter.

**The proof** (`auto5.py`, `mem_proof_module`). Per side: `LoadOk` (`loadOk_of`), `StoreAt`
(`storeAt_of`), `InstOkW` (waits) and `InstOk` (ALU) instances closed by evaluation; the program
`oldProg` / `newProg : MProg` with `MOk` and `MFpOk`. Then `goal_holds` by `memGoal_of`
(`Export/Cdna5/Auto/Mem.lean`), case by case:

* `sat`: `memPre_sat_of` on `withSgprs (satState contract) xs` (`xs`: the SGPR values the
  contract's `known_one` constraints need), checked by `decide`;
* `acc₁`, `acc₂`: each run's accesses (`macc`) are among `accesses` (`lane_simp`);
* `c₁`, `c₂`: each store's offset VGPR is its constant on every EXEC lane (`MCond`);
* `cs`: the live-out lanes and cells (`lane_equiv`, `cell_equiv`);
* `mem`: the stores pair in order (equal count and sizes, else `FAILED compare memory`); per pair
  `storeMem_eq'`: equal bytes before, equal EXEC, equal address, and on every EXEC lane equal data
  dwords (`laneByte_eq1`/`laneByte_eq2`). Each fact closes with `mem_equiv` (`lane_simp` with the
  rewrites of `MemLift/Compare.lean` in the context) or fails as `FAILED compare
  memory/store<j>/{exec,address,data}` with the residual goal.

`cs` and `mem` also get `InBounds accesses s M`: every listed access ends below 2^64 (the first
half of `AccessOk`, which `MemPre` assumes). Two scalar loads of one base at different offsets
read the same bytes through different terms (`s_load_b96 ..., 0x8` against the third dword of
`s_load_b128 ..., 0x0`). For each load at an offset `o` inside a load of the same base at a
lower offset `m` (the lowest such), the proof adds `smemAddr_toNat_shift`: the byte index of
`o` is the one of `m` plus `o - m`, since the access at `m` does not wrap (`mem_shifts` in
`auto5.py`). Offsets that no load covers stay apart.

Memory goals have no `equiv`/`machine` theorem and no V6 kernel: `auto5_v6.py` and
`v6_report.py` skip them (status `kind` `mem`).

**In the #247220 run** (the tool-sdag and tool-gisel case dumps of b87bcbc7, exported as if
the tester had passed): 166 regions have memory. 108 are `UNSUPPORTED` (`s_setreg_imm32_b32`),
6 are refused before memory (contract `UNRESOLVED`, `INCONCLUSIVE`, widened regions) and 2 for a
store through a VGPR offset the region does not set. 50 export, all with memory in flight at the
entry (28 of them with the in-flight `s_load` at PCs four bytes apart on the two sides); each
also needs VOPD and the permlane selects, 24 of them `v_readfirstlane_b32`. Generated and
elaborated on this branch (VOPD and the wait layer in, the permlane constant selects and
`v_readfirstlane_b32` not yet): the 16 `vss` regions prove (four of them through
`smemAddr_toNat_shift`: old loads `s[0:2]` at offset 8, new reads the same dword as the
third of a load at 0); 24 stop at `v_readfirstlane_b32`, 4 at `s_movk_i32` and 4 at
`v_permlane16/x16_b32` with constant selectors (no family yet). The 2 gisel `tid_tid` regions
prove too, through `lane_bitop3_b32_c0` (their new side's `v_dual_bitop2_b32 ... bitop3:0x40`
against `v_and_b32`): 18 of the 50.

With the permlane constant selects, `S_MOVK_I32` and `V_READFIRSTLANE_B32` in (`p11-mem`),
`isadiff-bot prove 247220` proves 102 of the 108 functions. The 4 GlobalISel `vss_fi*_f64`
functions fail the exact goal (FI reads `v2` on old, `v0` on new, outside EXEC); they prove
`goalU` ("Undefined inactive lanes"). The 2 `v_permlanex16_convergent` functions were not tested:
rj_isa_diff's region r0 was INCONCLUSIVE (VGPR liveness differs at the region exit, old-only `v1`).

With rj_isa_diff b89bfb4d3b26 (merged regions) and the branch and CMPX items of memory programs
("Branches and CMPX in memory programs"), lean-rj-isa 207e56c, `isadiff-bot prove 247220` proves
all 108 changed functions (2154 s wall). The two `v_permlanex16_convergent` functions prove as
memory goals across `S_CBRANCH_EXECZ` in 51.6 s (SelectionDAG) and 55.8 s (GlobalISel) of Lean.

## Branches and CMPX in memory programs

rj_isa_diff cuts a function at block boundaries. Where a cut has no register mapping
(INCONCLUSIVE_MAPPING: the live registers differ there, and it does not guess a renaming), its
planner merges the region forward with the next one across the branch (on by default,
`--no-merge-unmapped` turns it off; `docs/reference.md`, "Merged regions", in rocjitsu). For
`v_permlanex16_convergent` (#247220) the old side computes the permlane before
`s_cbranch_execz`, the new side drops it and loads its value after the branch: the merged region
runs from the first changed instruction to the store, and the branch's target on each side is
the region's end, its only exit.

A memory program (`MProg`, `RjIsa/Logic/Cdna5/MemLift/Prog.lean`) takes two more items:

* **`MI.xalu n W`**, an issue whose writes `W s` may set EXEC words and that only removes lanes
  from EXEC (`InstOkX`, `XPlainW`, `Shrinks`; `RjIsa/Logic/Cdna5/Auto/Branch.lean`). It keeps
  `Ready` (`ready_postX`: EXEC stays inside the VGPR write mask). A 32-bit integer VOPC CMPX is
  one (`instOkX_cmpx`, `wCmpx`, `RjIsa/Logic/Cdna5/Auto/Cmpx.lean`): its mask is the compare's
  lanes of EXEC, committed to EXEC_LO, EXEC_HI kept. A store after it writes the lanes of the
  EXEC of its own issue (`storeMem` reads `execOf` there).
* **`MI.brz n j`**, `S_CBRANCH_EXECZ` with SIMM16 `j` whose target is the code's end (`BrOk`,
  `brOk_of`, `bodyRun_brz`). Its step (`step_brz`, through `issue_alu_pc`: `issue_alu` with a PC
  write) is `brPost`: when EXEC is zero the PC is the target, otherwise the plain issue of
  nothing. `mrun` ends a run at a taken branch (`if execOf s = 0`), `macc` lists no more
  accesses and `MCond` asks for no more conditions there; `mrun_reach` runs the machine to the
  exit in both cases.

The generated proof (`auto5.py`, `mem_side`, `mem_proof_module`) takes one branch on each side,
no store before it, and no compared live-out register (the convergent region has none; it
compares the bytes):

* the accesses and conditions are those of every instruction, each branch not taken (`maccN`,
  `MCondN`; `macc_sub`, `mcond_of`);
* the bytes split four ways (`ite_snd_eq`): both branches taken keep the entry's bytes; one
  taken without the other contradicts the two EXEC masks at the branches, which `lane_simp`
  shows equal (`branch_equiv`, the `memory/branch` cases; the negative `Neg_br_cmpx_ne`
  fails there); neither taken rewrites the branches away (`brPost_of_ne`) and compares the
  stores as before.

`s_mov_b32 sN, exec_lo` is an SALU move of the source `SrcK.execLo` (`sSrc_execLo`,
`execlo` in `Describe`). The proof also uses `cellAfter_wCmpx`, `execOf_wCmpx` and the
`getElem` forms of the compare mask and of the permlane's written lanes (`getElem_cmpMask`,
`getElem_permWr`): under a bound in context `simp` reads bits as `x[l]`. That is how the
convergent pair's data closes: a no-FI PERMLANEX16 writes lane `l` only when EXEC holds `l` and
its source lane, where `v1` is the loaded value; the store's lanes are inside EXEC.

## Undefined inactive lanes

rj_isa_diff's contract lists in `vgpr_undef_inactive_old` the VGPRs whose lanes outside the entry
EXEC the function did not define (LLVM `undef`). The tester runs old again with those lanes
refilled and accepts any value of new where old's output changes (`differential.cpp`,
`refill_undef`). So the contract claims a refinement, not equality from one entry state.

The export gives such a goal module two more definitions: `undefLanes` (old's undefined VGPRs)
and `goalU := EquivU machine pre (Obs contract) undefLanes rOld rNew`
(`RjIsa/Logic/Export/Cdna5/Undef.lean`). `EquivU` states: `pre` can be met, and from every
entry state `s` that satisfies `pre`, there is a refill `refill U f s` (lane `l` of VGPR
`r ∈ U` set to `f r l` for each lane outside EXEC) that satisfies `pre`, from which old reaches an
exit with the observations that new permits from `s`.

`auto5.py prove` first tries the exact goal. When that fails with a lane-comparison residual and
the region has undefined lanes, it generates a `goalU` proof:

* the witness (`refill_witness`) pairs the FI permlanes (PERMLANE16/X16 with `op_sel[0]`) of the
  two sides in order. Each pair must have one destination, and an old source `a` that differs
  from new's source `b` must be in `undefLanes`. The refill of `a` is `s.readCell (.vgpr b l)`;
* the proof (`refill_module`) runs old from the refill and new from `s` (`RefillRuns`), and closes
  with `goalU_of_autoI` (in flight) or `goalU_of_auto` (`Auto/Undef.lean`). The refill keeps
  `Ready`, `Pre` and `PreInflight` (`ready_refill`, `pre_refill`, `preInflight_refill`);
* the status `kind` is `undef` and the report line `PROVED (refinement over undefined inactive
  lanes)`. The module has `equivAtU`, `goal_holds : goalU` and `keep_holds`, no `equiv` or
  `machine` theorem, and no V6 kernel: `auto5_v6.py` and `v6_report.py` skip it, because a
  native kernel compares the undefined lanes exactly.

`Neg_fi_undef_src` checks that the refill hides no real difference: its mutated source differs
on the EXEC lanes of the permlane's source, which the refill does not touch, and both goals fail.

## CI: `scripts/ci_auto5.sh`

1. cdna4 is unchanged: `export_lean.py --arch cdna4 gen --check` passes, and `v6_report.py --arch
   cdna4` matches `reports/v6.md` byte for byte.
2. Build the automation layer and the memory layer; `auto5_lanes.py --check` and
   `auto5_salu.py --check`:
   `Lanes.lean` and `SaluLanes.lean` are byte-identical to a regeneration.
3. `auto5.py gen --check`, `auto5_v6.py --check` and `auto5_cover.py check` pass: the goals,
   proofs, index, `auto5` block of `RjIsa.lean`, kernels, `coverage.json` (VINT, SALU and VFP
   classes, VOPD slot operations) and `Smoke.lean` are byte-identical to a regeneration.
4. Build the generated proofs and the coverage instances (`RjIsa.Logic.Export.Cdna5.Auto`).
5. `auto5.py prove` over the manifest into a temporary status file gives the committed status,
   report line and forms for every entry, and leaves the
   generated modules unchanged.
6. `auto5.py negative` (the mutated pairs, a memory pair among them, the wait target left out
   of `PreWait`, and the mutated in-flight contracts the export refuses).
7. The axioms of the generated theorems (`machineRel` of the in-flight entries included), the
   coverage instances (`Smoke.c<cls>`, VINT, SALU and VFP; `Smoke.vopd<op>`), the mirror lemmas,
   the closer facts, the theorems of `Salu`, `SaluLanes`, `Cnd`, `Cmp`, `Carry`, `Vfp`,
   `Vopd`, `Bitop2`, `PermFb`, `Perm`, `PermK`, `PermFbK`, `Movk` and `ReadFirstLane`, those of the
   in-flight layer (`MachineLiftRel`, `Auto/MachineRel`, `Export/Cdna5/Inflight`,
   `Export/Cdna5/Auto/Inflight`) and those of the wait layer (`MachineLiftWait`, `Auto/Wait`,
   `Auto/MachineWait`, `Export/Cdna5/Wait`, `Export/Cdna5/Auto/Wait`) and those of the memory
   layer (`MemLift/*`, `Export/Cdna5/Mem`, `Export/Cdna5/Auto/Mem`; a memory goal's module has
   `goal_holds` only) and of the refinement layer (`Export/Cdna5/Auto/Undef`; an `undef` module has
   `equivAtU`, `goal_holds` and `keep_holds`) are only `propext`, `Classical.choice` and
   `Quot.sound`.

The kernels run in `scripts/ci_v5_cdna5.sh` (`v6_kernels5.sh`, `--check-kernels`), and the V6
verdicts are checked by its `v6_report.py --arch cdna5 --check`.

## Limits

* **SALU.** The SALU family takes the 32-bit shapes of `SShape` (one or two 32-bit sources, an
  SGPR destination s0-s101 and/or SCC, the SCC input of `S_ADDC`/`S_SUBB`/`S_CSELECT`). Not
  taken: 64-bit operands, the SCC-guarded moves, the MODE and EXEC forms, the 16-bit-immediate
  (SOPK) forms other than `S_MOVK_I32`, 16-bit sources (`sgprOf?` takes 32-bit operands:
  `S_SEXT_I32_I16`, `S_PACK_LL/LH/HL_B32_B16`), the M0-relative moves,
  `S_DENORM_MODE`/`S_ROUND_MODE`, and a TTMP destination (the locked body restores SCC there,
  `noTtmp`).
* **`S_MOVK_I32` immediates 105, 107, 123, 127.** `runForm` tests every operand's encoding value
  against the crossing 64-bit selector numbers (`scalarPairCrossesRegion`), the SOPK immediate's
  included (`RjIsa/Glue/Cdna5/Scalar.lean:379-380`), so those immediates run `runUb`. Its
  diagnostics are empty for this spec (no 64-bit read or write), but the family takes the
  `run` path only and refuses them, as `instOk_salu` does.
* **16-bit forms.** The lane-wise families read and write whole 32-bit VGPRs. The 12 VINT classes
  of these shapes that select a 16-bit half (byte selections other than 0xF), the `int16`
  shape, the 16-bit compares and `V_CNDMASK_B16` are not covered; neither is any nonzero
  modifier word except `V_BITOP3_B32`'s table (CLAMP, ABS/NEG and OP_SEL change the lane
  function).
* **Compare, select and carry.** The compare family takes the 32-bit integer compares; 16- and
  64-bit sources, `V_CMP_CLASS_*`, the constant predicates and CMPX outside memory programs (its
  commit writes EXEC, which a plain issue may not; a memory program takes it, `MI.xalu`) are
  refused. A VOP3 mask destination must be an SGPR
  s0-s101: VCC_LO as a VOP3 `sdst` is not taken (`sdstOf?`). The carry family takes no CLAMP.
  DPP/SDWA encodings of all three are refused.
* **`V_PERMLANE16_VAR_B32`, `V_PERMLANEX16_VAR_B32`.** Their selectors are per-lane VGPRs;
  the permlane16 families take scalar selectors (SGPRs or constants).
* **FI reads inactive lanes.** Under FI a permlane takes the source lane's value whether or not
  that lane is in EXEC. A pair whose two sides read different registers' inactive lanes is not
  equivalent from one entry state, so the exact goal fails. When those lanes are undefined
  (`vgpr_undef_inactive_old`) the generator proves the refinement goal `goalU` instead
  ("Undefined inactive lanes"); the witness pairs only FI permlanes of one destination, in
  order, and only an old source in the undefined set.
* **`V_READFIRSTLANE_B32`.** The destination must be an SGPR s0-s101 (`sdstOf?`): VCC_LO, M0,
  EXEC, TTMP and NULL destinations are refused. `V_READLANE_B32` (an SGPR lane selector) is
  not taken. The closer has no rewrite for "`firstLane e` is an EXEC lane when EXEC is
  nonzero". A pair such as `v_mov_b32 v1, s0; v_readfirstlane_b32 s1, v1` against
  `s_mov_b32 s1, s0` needs it and holds only for a nonzero EXEC (an empty EXEC reads lane 0,
  which the move did not write), so it is out of reach; the #247220 regions use the read words
  only as permlane selectors of a uniform value, where the selector does not matter. llvm-mc
  (b87bcbc7) assembles no VOP3 spelling (`_e64`: "e64 variant of this instruction is not
  supported", and its disassembler rejects the VOP3 words), so the VOP3 class has no coverage
  sample; the family takes it (`describe` decodes class 620 to the same body).
* **Closer.** `lane_equiv` and `cell_equiv` rewrite; they do not decide bit-vector identities.
  They close a lane or cell when both sides normalize to the same term under the rewrites of
  "Lane comparison": AC of `+`, `*`, `&&&`, `|||`, `^^^`, the closed forms of the lane functions
  and the symmetries of the others. A pair whose equality needs anything else (a shift of a
  sum, `x * 2 = x <<< 1`, a bit-field identity outside the closed forms, two different lane
  functions with no closed form that agree) fails with its residual. Symmetries are used only
  where they are proved here for the whole lean-rj-arith result, flags included: the SALU
  carry-out and SCC (`addCoU32_comm`, `addCoCiU32_comm`, `integerScc_*`), the compare
  predicates (`icmp_*`) and the carry lane with its carry-out (`cyLane_add_comm`).
* **Kernel depth.** `lane_simp` passes `-implicitDefEqProofs`: `simp` writes out the proofs
  of its definitional steps (the `rfl` closed forms, the unfolded writes, its simprocs'
  literal arithmetic). Left implicit, the kernel re-derives them by unfolding, and on two
  corpus pairs it stops with "deep recursion detected" at any `maxRecDepth` or stack size:
  `Corpus_carry_add64_commute` (both halves of a 64-bit add commuted, the low carry feeding
  the high add) and `Corpus_pr247220_vvv_f32_split`. The latter's trigger is
  `v_bfe_u32 v0, v0, 10, 10`: a constant width (the mask a literal) sets it off, a constant
  offset with a register width or register operands do not. Both pairs are proved with the
  explicit proofs.
* **VFP.** The VFP family takes the FP32 binary entries that report no FP exception causes
  under the CU's Compatibility semantics (`MirrorF`); their instructions are plain issues
  (`BodyOk` takes causes = 0), so they need no precondition on the trap enables. The ALU
  exception path of the model, for the record: a cdna5 issue whose body reports causes raises
  them into TRAPSTS and the pending ALU causes, advances the PC, and offers the causes that meet
  the wave's ALU exception trap enables (`finish`,
  `RjIsa/Exec/Families/Cdna5Step.lean:282-296`; the enables are TRAP_CTRL[6:0] on gfx1250,
  `RjIsa/State/Access.lean:332-335`); at the machine
  level the offer is only recorded and the wave goes on (`RjIsa/Machine/Isa.lean:174-189`,
  `RjIsa/Machine/Issue.lean:10-15`), and the machine observation is the wave's
  (`RjIsa/Logic/Cdna5/MachineLift.lean:218`). Two consequences:
  1. The VFP proofs hold for the model's "ALU exception handler declines or is not installed"
     path; a handler that accepts the trap is not modelled, so the theorem says nothing about
     that case.
  2. The offer log (`obs.aluExceptions`: which instruction offered which causes) is not part of
     the compared observation, so two regions that raise the same final TRAPSTS/status but offer
     at different instructions count as equivalent.

  Not taken (each class's reason is in `coverage.json`): `V_MUL_F32` (VOP2, VOP3), whose gfx1250
  entry reports range-only FP causes under Compatibility (`binaryPolicy .mul`), which the plain
  issue step does not take; `V_MUL_DX9_ZERO_F32` and `V_LDEXP_F32`, whose entries return
  `FpMisc.out1` (no mirror lemma here; `mirrorF_of` takes `fpBinaryOut` entries); the ABS, NEG,
  OMOD and CLAMP modifiers and the DPP path (the mirror lemmas are for a zero modifier word);
  and every other VFP call shape (unary, ternary, FMA, conversions, 16- and 64-bit, packed,
  hand-written bodies). FP identities and commutations are not used: lean-rj-arith has no
  lane-level FP commutativity theorem with NaN payloads and status (only `Exact.add_comm` in its
  rounding layer), so a VFP comparison closes only on the same entry with the same inputs.
* **VOPD.** Both slots must be integer or move operations with a 32-bit VGPR destination (the
  slot table of `auto5.VOPD_SLOTS`); refused: the 16 FP slots (F32 `fmac`, `fmaak`, `fmamk`,
  `mul`, `add`, `sub`, `subrev`, `mul_dx9_zero`, `max_num`, `min_num`, `fma`; F64 `fma`, `add`,
  `mul`, `max_num`, `min_num`: their entries take the MODE flags and report FP status),
  `v_dual_cndmask_b32` (reads VCC), 64-bit (`wide`) slots, and a pair that fails the
  decode-time operand check (`invalidOperands`, which reports UB). VOPD3's NEG bits are not read
  by the integer and move slots (`runSlot` passes a zero modifier word), so the generator does
  not look at them.
  The #247220 SDAG regions with constant selectors, `S_MOVK_I32` and `V_READFIRSTLANE_B32` are
  also in the corpus with each VOPD pair written as two `v_mov_b32_e32` (`pr247220_*_split`).
* **SCTRL.** Bodies that are empty and have no destination (`s_delay_alu`, `s_wait_alu`,
  `s_wait_xcnt`), and the waits with a target ("Waits in the region"). Not taken: the other
  SCTRL bodies (sleeps, barriers, branches other than `S_CBRANCH_EXECZ` to the end of a memory
  program, `s_wait_event`, traps). The older corpus functions
  have no wait prologue; `wait_permlane_sel` and `wait_inflight_load` wait.
* **Loads in flight.** Only the loads of `INFLIGHT_LOADS`, with the same operations listed on
  both sides in the same order (by asm; the PCs may differ).
* **Memory.** Scalar loads without SOFFSET and SADDR global stores with a constant VGPR offset
  ("Memory in the region"); no load after a store on the same side; stores pair in order. The
  goal assumes that neither side faults, and states no `inputs`, `frame` or keep-inactive
  clause.
* **Branches, loops.** Only `S_CBRANCH_EXECZ` to the region's end, in a memory program, one on
  each side, with no store before it and no compared live-out register ("Branches and CMPX in
  memory programs"). Loops, backward branches, branches to elsewhere and the issue-level goals'
  regions are not covered.
* **Live-outs.** The VGPR lanes, SGPRs s0-s101, VCC_LO/VCC_HI and SCC that the contract lists as
  live-out and a side writes are compared (`lane_equiv`, `cell_equiv`); the contract's MODE must
  select VGPR-MSB bank 0 (MODE[19:12] = 0). The V6 kernels read written scalar live-outs only
  from s0-s29, VCC and SCC.
* **Second strategy.** The per-encoding evaluation (`decide`/`rfl` on a whole step) is not used:
  `step` on a symbolic state does not reduce by `rfl`. Every proved instruction goes through a
  family lemma.
