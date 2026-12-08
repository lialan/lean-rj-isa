# Lean AMDGPU executor and verifier on rocjitsu: plan

Date: 2026-12-08. Base: rocm-systems `e74d2436` (the lean-rj-arith pin) and lean-rj-arith main `afb4a5b`
(4,064 entries registered, 4,009 passing, 55 partial).

Source review on nod, 2026-12-08. The pins above identify the code under review. The earlier independent arithmetic build and full replay used `808c9fb`, an ancestor of `afb4a5b`. Implementation milestones below require their own evidence at the declared pins. Paths are
abbreviated:
- `RJ` = `~/rj-arith-upstream/rocm-systems/emulation/rocjitsu`
- `S` = `RJ/lib/rocjitsu/src/rocjitsu`
- `G` = `S/isa/arch/amdgpu/generated`
- `SH` = `S/isa/arch/amdgpu/shared`
- `A` = `RJ/lib/python/amdisa`

Instruction census figures marked "≈" are source classification estimates. The per-call timings in §1.6 are the earlier nod probe results.

---

## 0. Summary

**Goal.** Build a Lean 4 library that executes AMDGPU instructions the way rocjitsu does: same
machine state, decoder and per-instruction semantics, using lean-rj-arith for every arithmetic
entry. It can run in three places:

1. **Standalone (pure Lean):** execute a wave, workgroup or kernel on a Lean machine state.
   This is the reference semantics, and the thing we prove theorems about.
2. **Inside rocjitsu:** a Lean execution backend that rocjitsu selects at run time
   (`native | lean | shadow`).
   - Per instruction, rocjitsu hands Lean the operand slice and gets back register effects and,
     for memory instructions, a memory request.
   - In `shadow` mode, native C++ and Lean both run and every difference is reported.
3. **Verification:** theorems about the Lean semantics:
   - decoder round trips;
   - per-instruction frame and inactive-lane lemmas;
   - a program logic for instruction regions;
   - proved equivalence of ISA sequences, such as LLVM peepholes at the ISA level.

**What "done" means.**
- **gfx950 (rocjitsu `cdna4`):** all 1,510 instruction classes are translated, or listed as a
  decided gap with a reason.
- **Oracles:** the per-instruction and kernel-level oracles pass. Reports distinguish allowed NaN payloads, modeled native errors and uncovered call paths (§2.5 and §3).
- **rocjitsu:** `RJ_EXECUTION_BACKEND=shadow` runs rocjitsu's own kernel and SIMD test suites
  with 0 mismatches, and `lean` mode runs them green.
- **Proofs:** every generated form has a write-footprint theorem and the applicable lane and decoder theorems (§2.9).
- **Second target:** gfx1250 (`cdna5`), using the same generator.

**Why this is feasible.** Four facts make it so:
- **Arithmetic is already ported.** On gfx950, 960 of 964 VALU classes (99.6%) and 134 of 148
  SALU classes (90.5%) compute their result through an `rj_arith_*` entry. lean-rj-arith already
  registers these calls. Phase 0 maps reachable calls to their supported modes and comparison contracts.
- **The registry models both calling conventions.** Wave entries take VGPR arrays and EXEC. Scalar entries use their own operand and status layouts. Generate the adapter from each entry's descriptor.
- **Functional memory has a synchronous fast path.** A resident-page access usually completes during issue. The pipeline also retains unavailable requests for retry. The standalone machine needs pending work and per-attempt outcomes (§2.4).
- **Behaviour is generated from regular code.** Each instruction's behaviour is one of about 70
  helper calls, emitted by Python into very regular C++. We can extract it mechanically and do
  not need to translate 1,510 bodies by hand.

**First end-to-end check.** Run one native gfx950 kernel at the arithmetic reference CPU tier. Freeze its code object, launch state and outputs. Reuse it for the Phase 1 pilot, with independent native execution and nonzero per-form comparisons. Add a deliberately wrong result to a test build and verify that shadow identifies the instruction and emits a replay. This gives the family work a tested comparison path.

**What is hard.**
- **Speed.** A Lean `v_add_f32` wave64 call takes ≈23 µs against 66 ns in C, about 350×. The
  arithmetic model dominates at ≈350 ns per lane; frame marshalling is only 2.7 µs.
- **Hand-written C++ semantics.** About 20k lines of wave glue live in hand-written C++: operand
  resolution, DPP/SDWA staging, MODE→flags, address calculation, atomics, buffer formats and the
  issue loop.
- **Mode-dependent results.** Several result shapes depend on the semantics mode. rocjitsu's
  default is Compatibility (7).

---

## 1. How rocjitsu executes an instruction today

### 1.1 Dispatch path

- **Callback table.** `Instruction::ExecuteFn = void(*)(Instruction&, void *ctx)`
  (`S/isa/instruction.h:217`). Each decoded instruction stores its callback (`:333`).
  - The callback comes from a dense per-ISA table, `IsaExecutionBackend {instruction_callbacks,
    count, operand_backend}` (`S/isa/execution_backend.h:20-24`).
  - The backend is selected at decode time (`cdna3/target_provider.cpp:11-13`,
    `make_isa_decoder<Isa>(&execution_backend())`).
  - The cdna4 table has 1,510 entries (`G/cdna4/execution_backend_exec.cpp:58`).
- **Trampoline.** `execute_with_backend<Derived>` (`G/cdna4/execution_backend_exec.cpp:37-53`)
  checks operand delegates and out-of-range memory destinations, then calls
  `Derived::execute_impl(amdgpu::Wavefront&)`.
- **Caller.** `ComputeUnitCore::execute_instruction_locked` (`S/vm/amdgpu/compute_unit.h:1680-1720`,
  call at `:1704`) wraps the body with:
  - the cdna5 setreg VGPR-MSB hazard drop;
  - `discards_valu_result`: on CDNA1/3/4, a VALU op with unallocated destinations is skipped
    (`wavefront.cpp:197-214`);
  - SCC preservation for a SALU write to a protected TTMP destination;
  - `qualify_cdna4_memory_destination` after the body.
- **Issue loop.** `issue_instruction_impl` (`compute_unit.cpp:3151`) has the following control flow:
  1. fetch through the I-cache and the VM;
  2. decode through `DecodedInstructionCache` (256 entries per CU, keyed by the fetched words
     and vmid);
  3. VSKIP (`:3442`);
  4. `s_trap`/code-end handling (`:3664-3731`) and the applicable null-target return (`:3740`) can finish the attempt before the execution callback;
  5. the ordinary execute call (`:3763`) and its failure check;
  6. memory routing when applicable (`:4105`, helper at `:1857`), with distinct completion, retry, fault and memory-trap exits;
  7. ordinary fall-through advances the PC (`:4136`) before delivering enabled ALU causes. Record PC and outcome separately on each earlier exit.
- **Branches.** Taken branches leave `pc = target - size`, and the loop adds `size`
  (`G/cdna4/sopp_exec.cpp:26-75`).
- **Scheduling.** `ComputeUnitCore::step_impl` (`compute_unit.cpp:4206-4345`) walks wave slots
  in index order, one instruction per running wave. `CpuDispatchPool` runs CUs on host worker
  threads (1,024-step quanta). simdojo adds partition threads, and MFMA/WMMA can be handed to
  helper threads.

### 1.2 What the 1,510 cdna4 bodies do

**By encoding:**

| Encoding | Classes | Encoding | Classes |
|---|---|---|---|
| SOP1 | 54 | VOPC | 198 (99 cmp + 99 cmpx) |
| SOP2 | 53 | VOP3 | 510 (≈172 VOP3-only) |
| SOPC | 20 | VOP3P | 106 (68 matrix: 40 MFMA, 28 SMFMAC) |
| SOPK | 21 | DS | 126 |
| SOPP | 32 | MUBUF | 74 |
| SMEM | 84 | MTBUF | 16 |
| VOP1 | 88 | FLAT (flat, global, scratch by `seg`) | 66 |
| VOP2 | 62 | | |

There is no MIMG, VOPD or WMMA on cdna4. 256 classes also have an `execute_modifier_impl`
(the DPP/SDWA path).

**By how the result is computed:**

| Kind | Classes | Mechanism |
|---|---|---|
| rj-arith call through an `amdgpu::arith::` helper | 1,074 + 23 | Whole-wave entry; EXEC passed in; inactive lanes untouched |
| Memory | 350 | `execute_impl` only fills a `VectorMemState`/`ScalarMemState` (addresses, element size, destination base, store data, wait counter); the pipeline performs the access |
| Inline C++ / shared helper / no-op | 63 | Branches, `s_setpc`/`s_swappc`/`s_call`/`s_rfe`, `s_getreg`/`s_setreg`, `s_set_gpr_idx_*`, `s_setvskip`, `s_waitcnt`, `s_barrier`, `s_sleep`, `s_sendmsg`, `s_trap`, `s_memtime`, cache maintenance, `v_nop`, `v_clrexcp` |

**rj-arith use.**
- cdna4 references ≈1,250 distinct `rj_arith_*` symbols, about 722 operations once the wave and
  arch suffixes are removed. Of these, 581 carry `_gfx950`, 14 `_gfx942` and 2 `_gfx12`.
- cdna5 references ≈1,345 symbols.
- FP that bypasses rj-arith:
  - FP atomics (`SH/fp_mode.h:35-120`, host `volatile Float`);
  - buffer-format conversion (`S/vm/amdgpu/buffer_format.cpp:149-152,666`);
  - the F64 MFMA inline-constant widening in Compatibility mode (`G/cdna4/vop3p_exec.cpp:1842,1870`).
- One internal C++ function is called directly: `rocjitsu::arith::mul_f32_compatibility_staged`.

### 1.3 The rj-arith call contract, as the glue uses it

- **Signature:**
  `int rj_arith_<op>_w64(uint64_t flags, uint64_t exec, uint64_t instruction_flags,
  uint32_t *const *d, const uint32_t *const *a, ..., uint32_t *trapsts)`
  (`lib/arith/include/rj_arith/detail/rj_arith_fp.h:928,1029`; contract at
  `rj_arith_common.h:87-121`). All sources are read before any write, and inactive lanes are
  left unchanged.
- **`flags`:**
  - the low bits carry CPU level and feature flags (`RJ_CPU_LEVEL_MASK`, `RJ_CPU_FEATURES_MASK`);
  - bits 16-18 are the semantics mode, from the per-CU `arithmetic_flags()`
    (`S/vm/amdgpu/arithmetic_policy.cpp:58-61`), default Compatibility
    (`config/config_loader.cpp:732`);
  - guest MODE bits are ORed in by the helpers (`SH/rj_arith_float_exec.h:140-213`): round
    (25:24), FLUSH_INPUT/OUTPUT (20/21), IEEE (22), DX10_CLAMP_OFF (23, RDNA3 path), FP16_OVFL (19).
- **Modifiers** (`instruction_flags`): built per body from encoding fields
  (`RJ_ARITH_ALU_{NEG,ABS}_{A,B,C}`, `OMOD`, `CLAMP`, `HIGH_*` (op_sel), `SDWA`, `MIX_*`,
  `RJ_ARITH_PK_*`; `rj_arith_common.h:159-227`).
- **Return code:** non-zero becomes `wf.report_instruction_execution_error(UnsupportedOperandValue)`,
  which is a wave flag, not a trap.
- **FP causes:** go to TRAPSTS through `set_trapsts`/`raise_alu_causes`, delivered after the PC advances.
- **DPP/SDWA:** cdna4 does not use rj-arith's DPP bits. The glue builds a `DppPlan`, stages a
  permuted copy of the source (`StagedOperand`), installs it as an operand delegate and narrows
  `vgpr_write_mask`. Then it makes the ordinary call (`SH/dpp_sdwa_ops.h:327-820`).
- **Note:** cdna4 bodies pass `/*rdna3=*/true` to `execute_float_binary32`, which affects
  DX10_CLAMP handling. The Lean port must copy this exactly.

### 1.4 Machine state (`S/vm/amdgpu/wavefront.h`, `compute_unit.h`)

- **Wave-owned fields:**
  - `pc` (in `ThreadContext`), `exec_` (64-bit), `vcc_`, `m0_`;
  - `status_raw_` (SCC = bit 0), `mode_raw_`, `trapsts_`, `ttmp_[16]`;
  - `scratch_base_`, the LDS window `lds_base_`/`lds_size_`, `vgpr_write_mask_`;
  - wait counters, the run state `WfState` (HALTED, RUNNING, WAITCNT, VM_RETRY, BARRIER, ENDING, …),
    sleep, trap flags;
  - sizes `wf_size_`, `num_sgprs_`, `num_vgprs_`, `accum_vgpr_base_`.
  - `reset()` (`:1360`) lists the complete per-dispatch state.
- **CU-owned register files:**
  - SGPR blocks; VGPRs as `VectorReg<WF_SIZE_MAX, uint32_t>`.
  - cdna4 AGPRs are VGPR index 256+n.
  - On gfx942 only, VCC and FLAT_SCRATCH are aliased into SGPRs. On gfx950 they live in the wave.
- **Computed on read:** HW_ID, IB_STS, TBA/TMA, GPR_ALLOC and LDS_ALLOC (`S/vm/amdgpu/hwreg.cpp:224-423`).
- **Per-arch limits:**

  | Target | Wave size | SGPRs | VGPRs | AGPRs | Wave slots |
  |---|---|---|---|---|---|
  | gfx950 | 64 | 102 | 256 | 256 | 32 |
  | gfx1250 | 32 | 106 | 1,024 (VGPR-MSB banks) | none | 64 |

- **Dispatch:** `CommandProcessor::admit_kernel_dispatch` and `init_wavefront_regs`
  (`command_processor.cpp:645-900, 4514-4830`) set up:
  - user and system SGPRs (AMDHSA), v0-v2 or packed TID, MODE from rsrc1, EXEC for partial waves;
  - LDS, scratch, and ACCUM_OFFSET (`gfx90a_accum_vgpr_base`).
- **Existing schemas to reuse:**
  - the checkpoint format (`schemas/checkpoint.fbs:104-154`, `rj_vm_save/restore_checkpoint`);
  - `MachineState` in your region executor (`tools/kernel_equiv/machine_state.h:26-110` on fork
    branch `users/lialan/rj/isa-diff-executor`, local commit `9734ccdef79`).

### 1.5 Codegen

- **Source data:** amdisa reads the MR-ISA XML (one 8-17 MB file per arch). The XML has encodings,
  operands and opcodes, but **no semantics or pseudocode**.
- **Where semantics are decided:** in Python, from mnemonics and encodings:
  - `A/semantics.py`, `A/isa_profile.py`;
  - `A/codegen/_generator.py` (21.7k lines);
  - `A/codegen/execute/rj_arith_*.py`.
  - These handlers return C++ strings. There is no structured "which helper, which entry"
    record and no backend abstraction.
- **SemaAST:** `A/sema_*.py` exists (≈66 node kinds). Its trees are idealized: no rounding mode,
  modifiers or clamp; memory and MFMA are opaque calls. Production uses it only for the
  `IGNORES_EXEC`/`WRITES_EXEC` flags.
- **Decoder data:** fully derivable from the parsed IR. Load it with `Parser(xml, Cdna4Profile(),
  [additions]).parse()` using `~/venv-amdisa-gen/bin/python3` on nod. There is no JSON dump.
- **Decoder oracle:** rocjitsu exports a C decode API, `rj_code_decoder_create`,
  `rj_code_decoder_decode` and `rj_code_inst_disassemble`
  (`RJ/lib/rocjitsu/include/rocjitsu/code/rj_code.h`).

### 1.6 Embedding Lean (probed on nod, 2026-12-08)

- **Linking works.** A probe `@[export]` wrapper around lean-rj-arith's `v_add_f32_w64` linked into
  a gcc-13 C program and was bit-identical to C in loose, strict and Compatibility modes.
  - Link set: Lean 4.36.0's `libStd`, `libInit`, `libleanrt`, `libcadical`, plus static
    libc++, libc++abi, gmp, uv and unwind.
  - It also worked from a second pthread with `lean_initialize_thread`.
- **Constraints found:**
  - `@[export]` rejects borrowed (`@&`) parameters.
  - `leanc`'s clang has no system headers, so host code must be built with gcc-13.
  - `RjArithLint` forbids `@[extern]` in `RjArith.*`, so the FFI must live in a separate library.
  - `lake build <lib>:shared` against `libleanshared.so` (which depends only on libc) keeps Lean's
    libc++ out of rocjitsu's libstdc++ symbol space.
- **Cost:**

  | `v_add_f32_w64`, per call | C | Lean |
  |---|---|---|
  | loose | 22 ns | ≈32 µs |
  | strict | 66 ns | ≈23 µs |
  | compatibility | 66 ns | ≈24 µs |

  Marshalling the `Frame` costs 2.7 µs of that. lean-rj-arith has no C FFI today.

---

## 2. Design

### 2.1 Repository layout (decision D1)

Recommended: a new private repo, `lialan/lean-rj-isa`, root namespace `RjIsa`. It uses the same
workflow as lean-rj-arith: land on main and push, no PRs. It depends on lean-rj-arith through a
Lake `require` pinned to a commit, starting at `afb4a5b`. lean-rj-arith stays a finished arithmetic
library with its own lint rules; when an executor needs a lean-rj-arith change, we land it there
and bump the pin.

Alternative: a monorepo, with new libraries inside lean-rj-arith. It gives one CI and one pin, but
CI time grows (today ≈15 min), and the arithmetic library's lint and citation rules would need
scoping.

```
lean-rj-isa/
  RjIsa/Arch.lean              -- Arch (gfx950, gfx1250, ...), WaveSize, per-target limits
  RjIsa/State/*.lean           -- WaveState, register files, special regs, hwreg table, run state
  RjIsa/Memory/*.lean          -- Memory interface, sparse global memory, LDS, scratch, requests
  RjIsa/Decode/Core.lean       -- decode/encode framework
  RjIsa/Decode/Gen/<arch>.lean -- GENERATED tables (encodings, fields, opcodes, operand types)
  RjIsa/Operand/*.lean         -- source resolution, inline constants, literals, write-back
  RjIsa/Glue/*.lean            -- ports of SH/rj_arith_*_exec.h, dpp_sdwa_ops.h, addr_calc_*.h, ...
  RjIsa/Exec/Gen/<arch>/*.lean -- GENERATED one def per instruction class (from ExecSpec)
  RjIsa/Exec/Hand/<arch>/*.lean-- hand-written bodies (control/program-state, ~63 on cdna4)
  RjIsa/Step.lean              -- execute_instruction_locked + issue loop for one wave
  RjIsa/Machine/*.lean         -- dispatch (kernel descriptor, init regs), workgroup, barriers
  RjIsa/Verify/*.lean          -- frame lemmas, decoder theorems, program logic, equivalences
  RjIsaFfi/*.lean              -- @[export] C ABI (the only place with FFI)
  RjIsaTest/Main.lean          -- isatest: replays oracle records
  oracle/isarec/               -- C++ recorder linked to pinned rocjitsu (built on nod)
  oracle/region/               -- RegionExecutor port (pinned tree) for region/kernel oracles
  rocjitsu/                    -- downstream patch series + generated C++ adapter for the Lean backend
  tools/execspec/              -- ExecSpec extractor (clang JSON AST) + round-trip checker
  tools/amdisa_lean/           -- amdisa IR -> Lean decoder emitter
  inventory/isa/<arch>/        -- forms.jsonl, execspec.jsonl, isa_status.json
  scripts/ci.sh
```

**Rules carried over from lean-rj-arith:**
- Every hand-written def has an `Upstream: <path>:<lines> @ e74d2436` line, checked by the citation tool.
- For the proof library, reject `sorry`, project axioms and unchecked execution shortcuts. Audit the transitive axioms of exported theorems against a versioned Lean-core allowlist, and report explicit theorem premises. Keep FFI outside the proof import closure.
- Generated files are never hand-edited. A check regenerates them and diffs.
- Commit often on task branches; units work in nod worktrees; only main is pushed.

### 2.2 Spec authority (decision D4)

**The spec is rocjitsu at `e74d2436`.** The Lean model reproduces rocjitsu's behaviour, including
behaviour that differs from hardware.
- Known differences, such as the ≈11 executor bugs from the pcode work, go in the issue log
  (`~/Downloads/lean-rj-isa-issue-log.md`). They are not fixed silently.
- Hardware fidelity is a later, optional layer. The gfx950 pcode hardware results
  (`mi350-bg:~/pcode_hw/all.jsonl`, 870 forms) can feed an optional cross-check report.

### 2.3 Machine state

Spec-level types use `BitVec` and `Vector`, as lean-rj-arith does. Performance work (Phase 6) adds
proven runtime representations through `@[csimp]`, so proofs keep working over the clean types.

```lean
inductive Arch | gfx908 | gfx90a | gfx942 | gfx950 | gfx1250 | gfx1251 | ...  -- start: gfx950
inductive WaveSize | w32 | w64

structure WaveConfig where
  arch        : Arch
  waveSize    : WaveSize
  numSgprs    : Nat          -- allocated (≤ 102 on gfx950)
  numVgprs    : Nat          -- allocated, ordinary + acc (split by accumOffset)
  accumOffset : Nat          -- gfx90a+ ACCUM_OFFSET; AGPR n = VGPR 256+n on cdna4
  semantics   : SemMode      -- arithmetic_flags bits 16-18 (0,1,2,3,7)
  hostFlags   : BitVec 16    -- arithmetic_flags bits 0-15 (kept for bit-exactness of flags)

inductive RunState | running | waitcnt | barrier | ending | halted | vmRetry | sleeping | trapped | memoryTrap  -- excerpt; enumerate native states by target

structure WaveState (c : WaveConfig) where
  pc        : BitVec 64
  exec      : BitVec 64          -- wave32 keeps the upper half as scalar scratch (as rocjitsu)
  vcc       : BitVec 64
  m0        : BitVec 32
  status    : BitVec 32          -- SCC = bit 0
  mode      : BitVec 32          -- FP_ROUND, FP_DENORM, DX10_CLAMP, IEEE, FP16_OVFL, GPR_IDX_EN, ...
  trapsts   : BitVec 32
  ttmp      : Vector (BitVec 32) 16
  sgpr      : Vector (BitVec 32) c.numSgprs
  vgpr      : Vector (Vgpr 64) (physicalVgprSlots c.arch)  -- 512 on gfx950, 1,024 on gfx1250
  scratch   : ScratchState       -- scratch_base / FLAT_SCRATCH, lane size, apertures
  lds       : LdsWindow          -- base, size (the LDS bytes live in the workgroup/CU)
  wait      : WaitCounters       -- vmcnt, lgkmcnt, expcnt, vscnt (+ gfx11+ split counters)
  vgprWriteMask : BitVec 64      -- DPP narrowing (normally all ones)
  run       : RunState
  sleep     : Nat
  execError : Option ExecError   -- report_instruction_execution_error (not a trap)
  trap      : TrapState          -- in_trap_handler, saved status/exec, pending causes
  ident     : WaveIdent          -- wave slot, wg id/coords, dispatch id (feeds HW_ID etc.)

structure Machine where
  waves  : Array WaveSlot        -- one CU first; slots walked in index order like step_impl
  lds    : ByteArray             -- per CU (WGP sharing later)
  mem    : GlobalMemory          -- sparse pages, identity VM first; faults as outcomes
  pending : PendingMemory        -- retained requests, counter obligations, owning wave generation
  env    : Env                   -- replayable clock readings and scheduling / VM responses
```

**State invariants.** Specify valid `WaveConfig` values per target, physical register capacity versus allocated logical ranges, wave-slot ownership and wave32 upper-bit rules. Make illegal state construction explicit. Keep the generation on each slot so reallocation with pending work has a defined result.

**Rules for the model:**
- **Copy rocjitsu exactly.** That includes wave32 EXEC/VCC upper halves, VCC living in the wave on
  gfx950, and AGPRs at 256+n.
- **Computed registers** (HW_ID, IB_STS, GPR_ALLOC, LDS_ALLOC, TBA/TMA) are functions of the state,
  not stored fields, ported from `hwreg.cpp:224-423`.
- **Nondeterminism is an `Env` input.** `s_memtime`, `s_memrealtime` and anything else that reads
  clocks take their values from `Env`, so runs replay exactly.

### 2.4 Instruction semantics and the step function

```lean
abbrev ExecM (c) := StateT (WaveState c) (Except ExecFault)   -- ExecFault: model gaps only
structure Effects where
  mem : Option MemRequest        -- what execute_impl puts into VectorMemState/ScalarMemState
  events : List WaveEvent        -- sendmsg, trap request, barrier arrival, sleep, end

-- one def per instruction class, GENERATED from ExecSpec (or hand-written for control ops)
def ExecFn (c) := DecodedInst → ExecM c Effects

-- mirrors execute_instruction_locked + issue_instruction_impl, in the same order
def issue (m : Machine) (w : WaveId) : IssueResult :=  -- next machine plus outcome, or model gap
  -- fetch words at pc from m.mem; decode; VSKIP; hazard/discards_valu_result rules;
  -- choose the pre-callback exit or run ExecFn once; route any prepared request;
  -- apply the PC, counter and trap transitions for this outcome (§1.1)
def stepCU (m : Machine) : CuStepResult := -- tick pipes, update readiness, visit eligible slots in order
```

**Memory requests are a separate type.** A `MemRequest` holds per-lane addresses, element
size and count, `dst_reg_base`, store data, the atomic op, mtype and the counter. Lean computes the
request (the address calculation); `Memory.complete` performs it. Inside rocjitsu, the C++ memory
pipeline completes the same request instead (§2.8). That split is what lets one Lean semantics
serve both modes.

Track prepared request, routed lane segments and completion as separate observations. A retained request carries issue PC, owner generation and wait-counter tokens. Test resident success, unavailable then success, terminal fault and wave-slot reuse. Check PC, pending ownership, writeback and counter release at each attempt. Use an injected VM response sequence for repeatability. A stalled or unsupported transition must surface in `runRegion` and kernel results.

### 2.5 Calling lean-rj-arith

- **Phase 1: through the registry.** Executors call the registered `Mirror`
  (`Frame → Except RjError MirrorOut`), building the `Frame` from the operand slice. This is
  the public interface for all 4,064 registered entries. Each form still needs evidence for entry selection, flags, register extents, aliases and writeback. The measured example spent 2.7 µs building its frame.
- **Phase 6: typed kernels.** Hot helpers switch to calling the typed kernels directly (`BitVec`,
  `Vgpr n`, explicit flags, mode and exec). For each converted helper, instantiate its mirror theorem and prove the frame-to-typed adapter preserves every output, allowed mask and error. Include old destination data and alias-sensitive write order.
- **NaN freedom.** Each `MirrorOut` gives a representative and an allowance for each output element. Use the mirror's allowance for the actual entry, controls and mode. Modes 2/3 are exact. Modes 1 and 7 can execute loose paths. Preserve exact comparison for status, masks, unaffected elements and untouched state. The deterministic executor writes `observed`. Prove its step belongs to the relational `Step`. Also run exact-NaN diagnostics and report permitted payload differences separately (`lean-rj-arith/docs/SPEC.md` §3 and `RjArith/Core/Output.lean`).
- **CPU reference.** The arithmetic specification pins CPU level 0, host FP environment and the probed glibc FMA path. Rocjitsu initializes each CU from detected CPU flags. Use `ArithmeticExecution::limit_cpu_level(RJ_CPU_BASELINE)` or its configured entry point for both sides of the acceptance run, and record effective flags and the host probe. Qualify the default detected tier in a separately labeled run before claiming parity there.
- **Proof status.** At `afb4a5b`, P96–P98 have input/provenance checks and P59 supplies `--exact-nan`. The Compatibility mixed-BF16 theorem takes the explicit `MixedBf16CompatRoundOdd` premise. Record this premise on dependent equivalences and keep oracle coverage as a separate result. Regenerate the dependency status on each pin bump.
- **Return codes.** `RjError` codes 1/2/3 become `execError := UnsupportedOperandValue`, exactly as
  the C++ glue does. `notTranslated`, which covers the 55 partial libm-dependent entries in the
  modes that use host libm, becomes a model gap. In rocjitsu the backend then falls back to native
  for that call; standalone, it is a reported gap. Treat an unexpected missing translation on a declared supported input as a coverage failure.

### 2.6 ExecSpec: extracting each instruction's routing

We extract, rather than refactor amdisa upstream:

1. **Parse.** Compile `G/<arch>/*_exec.cpp` with clang `-Xclang -ast-dump=json`, using the pinned
   build's `compile_commands.json`.
2. **Classify.** Map each `execute_impl` (and `execute_modifier_impl`) to a known **shape**: about
   70 helper call shapes, plus memory-descriptor shapes and guard prefixes.
3. **Emit one ExecSpec record per class**, for example:
   ```json
   {"arch":"cdna4","id":805,"class":"VAddF32Vop3","mnemonic":"V_ADD_F32","encoding":"VOP3",
    "upstream":"G/cdna4/vop3_exec.cpp:1134-1151",
    "shape":"float_binary32",
    "guards":["exec_nonzero","reject_semantics_3"],
    "modifiers":{"ABS_A":"abs&1","ABS_B":"abs&2","NEG_A":"neg&1","NEG_B":"neg&2","OMOD":"omod","CLAMP":"clamp"},
    "entry":{"w32":"rj_arith_v_add_f32_w32","w64":"rj_arith_v_add_f32_w64"},
    "operands":{"d":"vdst","a":"src0","b":"src1"},
    "args":{"rdna3":true,"compatibility_mul":false},
    "modifier_path":null}
   ```
4. **Round-trip check.** Re-render C++ from each ExecSpec with the same templates and compare it
   token by token with the original body. A class counts as extracted only if this matches
   exactly. Everything else is listed as `hand` with a reason.
5. **Generate Lean.** `tools/execspec/emit_lean.py` emits one Lean def per class, calling the Lean
   glue function for its shape:
   ```lean
   /-- Upstream: G/cdna4/vop3_exec.cpp:1134-1151 @ e74d2436 -/
   def VAddF32Vop3 : ExecFn c := fun i => do
     guardExecNonzero; rejectSemantics3
     Glue.floatBinary32 .v_add_f32 (vop3Mods i) i.vdst i.src0 i.src1 (rdna3 := true) (compatMul := false)
   ```

The same ExecSpec also generates the C++ adapter table for the rocjitsu backend (§2.8). The round trip checks extraction of the C++ tokens. O1 must independently check what the Lean emitter, helper port and adapter actually do. Seed a wrong operand, flag or lane mask in a temporary test build and require a mismatch against the unchanged native oracle.

### 2.7 Decoder

- **Emitter.** `tools/amdisa_lean` loads amdisa's parsed IR on nod (read-only; amdisa is
  imported, not modified) and emits:
  - per-encoding field layouts and identifier masks;
  - opcode tables, operand types and selectors;
  - inline constants (`profile.flt_name_map`) and literal and implied-literal rules
    (`_SIMM32_LITERAL_WIDENING`).
  - The non-XML special cases are ported by hand: VOPD, cdna4 VOP3PX2 MFMA-scale forms, and the
    compatibility injections.
- **Output.** `decode : (words) → Option (DecodedInst × size)` and
  `encode : DecodedInst → words`. The encoder is used for proofs and by the recorder.
- **Oracle.** rocjitsu's `rj_code_decoder_decode` and `rj_code_inst_disassemble`, run on:
  - every (encoding, opcode) with random field values;
  - instruction streams from the built gfx950 kernel code objects, including all continuation words;
  - the rj_isa_diff fixtures.
  Use the public C API for status, mnemonic, size and disassembly. Its instruction handle is opaque. Add a native C++ probe for dispatch identity and decoded operands/fields independently of the Lean emitter. The C decode entry takes a pointer without a length. Use a sufficiently backed word buffer for it and a length-aware fetch harness for truncated streams. Include reserved, overlapping/aliased, literal and variable-length cases from native fixtures as well as encoder-generated cases.

### 2.8 Running inside rocjitsu (decision D5)

Three integration levels, built in this order:

**Level A: arithmetic substitution (early milestone).**
- Generate one linker `--wrap=<symbol>` option per intercepted symbol at the link that resolves the reference. Check the link map and require a wrapper hit in the actual rocjitsu process. Use lean-rj-arith's existing
  `tools/record_tests/gen_wrappers.py` descriptors.
- Each shim marshals into `RjIsaFfi.arith_call(entry_id, frame-bytes)`, falling back to
  `__real_` on `notTranslated`.
- This exercises the Lean runtime inside rocjitsu: thread initialization, shared-library
  packaging, error mapping. It needs almost no ISA work.

**Level B: Lean execution backend (the goal).**
- **Callback table.** A generated C++ table with the same 1,510 entries as
  `execution_backend_exec.cpp`. Each callback:
  1. gathers the operand slice the ExecSpec names, through rocjitsu's `RegisterAccess`, so plugins
     still observe reads (source VGPR lanes, SGPRs, EXEC, VCC, SCC, M0, MODE, …);
  2. calls `rjisa_exec_<arch>(class_id, encoding_words, literal, slice_in)`, a Lean
     `@[export]` taking owned `ByteArray`s;
  3. applies the returned effects through `RegisterAccess`: register writes with masks,
     SCC/VCC/EXEC/M0/TRAPSTS, execError, events;
  4. for memory classes, turns the returned `MemRequest` into `VectorMemState`/`ScalarMemState`
     plus `set_data`, so rocjitsu's pipeline does the access.
  - Classes Lean doesn't cover fall back to the native callback, and so does any call returning a
    model gap. Fallbacks are counted.
- **One execution model.** Define the projection from full state to the operand slice, the returned architectural write set, and the application of that set to the original state. Include old destination words, implicit reads, aliases and pre-write EXEC. Prove equality with full-state execution on supported inputs and preservation outside the write set. Test the serialization boundary independently. Snapshot aliased inputs before applying overlapping writes in native order.
- **Selection.** A small downstream patch (`rocjitsu/patches/*.patch` on `e74d2436`) adds
  `RJ_EXECUTION_BACKEND=native|lean|shadow` (plus a config key) where `target_provider.cpp` picks
  `execution_backend()`.
  - The Lean side is `dlopen`ed from `RJ_LEAN_BACKEND_LIB=.../libRjIsaFfi.so`, built with
    `lake build RjIsaFfi:shared` against `libleanshared.so`. rocjitsu builds and runs without Lean
    when the variable is unset.
  - A `thread_local` guard calls `lean_initialize_thread` on first use in each worker thread
    (CPU dispatch pool, simdojo partitions, matrix helpers) and finalizes it at thread exit.
- **Shadow mode.** Capture side-effect-free pre-state, run Lean, execute the original native callback once, and compare its actual writes, error, events and prepared memory request. Preserve the native delegate/empty-mask guards and saved callback pointer. Pin the backend for the decoder/cache lifetime. Disable Level A interposition in the native reference, including fallback. Use a snapshot or a recording facade for shadow reads so observers receive one native event stream. Exercise a counting plugin, an aliased destination and a store/atomic. Capture unexpected writes outside the predicted slice with an independent state diff or write log. Log the first N replayable mismatches while counting all of them.
- **FFI contract.** Version the C shim and byte format. Include target, lengths, register indices, lane masks and byte order. Specify ownership, lifetime and error tags. Initialize the Lean runtime and imported modules once before worker entry. Validate a complete reply before applying effects. Resolve declared fallback before externally visible reads, writes or events, or buffer and discard those observations so native publishes them only once. A malformed response or ABI mismatch fails the requested backend. Test startup, worker reuse/teardown and a rejected reply with no committed writes.
- **Memory stays with rocjitsu inside rocjitsu.** The C++ pipeline stays authoritative for the
  access itself. The Lean model of atomics, buffer formats and memory ordering is checked by the
  per-instruction and kernel oracles instead (§3).

**Level C: standalone Lean machine.** `RjIsa.Machine` runs whole kernels from a code object and an
initial memory image. It is used by the oracles and the verifier, and can be driven out of process
if ever needed.

### 2.9 Verification layer

- **V1, per-form structure.** Lemmas are proved once per glue shape and instantiated for every
  generated form, by `rfl`/`simp`:
  - declare a per-form write mask and prove lanes outside it remain unchanged. For ordinary predicated VALU, derive it from EXEC and the effective write mask. Give lane-write, scalar-mask, permutation and matrix forms their own rules;
  - the set of locations written ⊆ the ExecSpec definitions;
  - SCC, VCC and EXEC are unchanged unless declared;
  - prove ordinary fall-through at the issue boundary under its success premises. Give early exits, branches, stalls, faults and traps their own PC equations.
- **V2, decoder.** Prove `decode (encode i) = some (i, size i)` for every valid `i`. Define validity on architecture-specific canonical instructions. For the reverse law, compare only the consumed prefix under the encoding's specified care mask and alias normalization. Prove suffix independence for complete encodings, correct consumed length, and short-input failure for a bounded fetch. Use `decide` or `bv_decide` where finite.
- **V3, program logic.**
  - Start with fuel, encoded text, entry PC and a wave. Extend the runner to machine state and an explicit environment/schedule when admitting memory, traps and multiwave regions.
  - Hoare triples with a register frame rule.
  - A `simp` set of per-form step equations for symbolic execution.
  - use per-lane `bv_decide` only after proving lane independence for the shape. DPP, readlane/writelane, masks and MFMA require an explicit mapping between source and destination lanes.
  - Loops (added 2026-12-08, `docs/decisions.md` End state): a loop rule with an invariant and a decreasing measure, so a loop guarantee holds for every trip count, not only up to the fuel bound.
- **V4, region equivalence.** `Equiv pre obs r₁ r₂ := ∀ s, pre s → obs (run r₁ s) = obs (run r₂ s)`,
  for deterministic, terminating regions. Require a satisfiable precondition and a terminating result for both sides. Distinguish fuel exhaustion, stall, fault, modeled error, normal exit and model gap. State PC relocation, live-outs, defined lanes, FP status, observable memory/events and scheduling assumptions. For loose outputs use sets of permitted observations, with equality for equivalence or inclusion in the stated direction for refinement. Include a payload consumed by a later integer operation. Two exhausted runs cannot discharge an equivalence. Export the contract with each rj_isa_diff region.
  - Loops (added 2026-12-08): relate two loops by a relational invariant over their iterations (lockstep or with a stated alignment). Equivalence then holds for every trip count; fuel-bounded unrolling alone does not discharge a loop equivalence.
- **V5, case studies from your own LLVM work, proved at the ISA level:**
  - the DPP zero-mask fold (#248230);
  - the BITOP3 cost-check rewrites (#243098);
  - the bool-ext select folds (#230701, #243196);
  - the uniform permlane fold (#247220);
  - the conditional-increment carry (#241946);
  - the SI f64 trunc clamp sequence.
  Pin each LLVM revision, target/features, input, emitted bytes and contract. First disassemble both sides for gfx950 and check all required forms. Count only applicable pairs; put target-specific cases in their target phase and select another gfx950 pair to meet the five-case gate.
- **V6, trust report.** Like `rjlint`: list the axioms used. Make explicit that every proof is about
  the Lean model, which the oracles in §3 tie to rocjitsu.
  - Per proved region or loop (added 2026-12-08): list the forms it executes with their O1 status and shadow-mode comparison and mismatch counts. Report the proof as applying to rocjitsu only when every form has nonzero comparisons and zero mismatches.

---

## 3. Oracles, testing and status

| Oracle | What it checks | Source | Format |
|---|---|---|---|
| O0 decoder | validity, size, class, fields and disassembly | public C decoder plus the native field/identity probe in §2.7 | JSONL.gz + manifest |
| O1 per-instruction | one instruction on a 1-wave CU: pre-slice → post-slice, effects, execError, memory accesses | new `oracle/isarec` (C++, pinned rocjitsu), built like `tests/simd_correctness` and the RegionExecutor: a callback/execute harness and a separate fresh-state issue harness with `MemoryModel` access recording. Each record identifies the boundary and executes once | JSONL.gz + manifest (provenance, as in lean-rj-arith) |
| O2 region | straight-line and branching regions, multi-step, memory | `oracle/region`: RegionExecutor ported onto `e74d2436` | `MachineState` JSON |
| O3 kernel | whole kernels: final memory plus final wave state | rocjitsu VM on the gfx950 launch manifest and selected `rocjitsu-test-corpus` kernels. Use checkpoints, output dumps and a pre-retirement snapshot for wave live-outs | checkpoint + memory dumps |
| O4 shadow | callback comparisons plus counts of issue paths bypassing the callback | Level B `shadow` mode on `tests/simd_correctness` (≈248 tests), `tests/kernels`, `fuzz/execution` corpus replays, time-boxed HIP corpus | mismatch log → O1 records |
| O5 hardware (optional) | rocjitsu-vs-hardware differences, reported only | gfx950 pcode hardware results (870 forms) | report |

**O1 input generation** follows your fuzzing rule: boundary, NaN, corner and error-prone values are
**always** swept, per operand format, before any random values. On top of that, each form gets:
- EXEC patterns: 0, all ones, alternating, single lane, random;
- semantics modes 0, 1, 2, 3 and 7;
- MODE variants: round modes, denormal flush in and out, IEEE, DX10_CLAMP, FP16_OVFL;
- DPP and SDWA controls, op_sel, neg/abs/omod/clamp;
- inline constants and literals, and M0 GPR indexing on and off.

**Status tooling** mirrors lean-rj-arith's `lean_status`. `inventory/isa/<arch>/isa_status.json`
gives each class's status (`not-started | partial | passing | gap`), its record counts per oracle
and its decided gaps. Key evidence by `(pin, arch, class ID, encoding/modifier path, mode, control case, oracle boundary)`. Keep native outcomes (success or a specific modeled error), coverage, comparison policy and proof status distinct. An expected rejection needs a native witness and matching state. Each applicable path needs witnesses; list unreachable paths with their justification. A family rollup requires all its required rows.

**Replay identity.** Bind the input inventory, extracted metadata, generators, native and Lean binaries, toolchains, target/environment, comparator options and ordered corpus/shard digests to each result. Require the same manifest identity at every consumer. Exercise the checks by changing an input field, replacing a record without changing its count, removing a shard and reusing results after a comparator change. Include seed and encoded words in each replay record. A fixed-pin clean regeneration/replay must reproduce the committed semantic results.

**CI on nod.** Build, lint, check citations, regenerate, replay O0/O1, verify status and check proofs. Include a small native/Lean/shadow integration fixture, an independent O2 region and one launch from code object in the routine suite as they become available. Run full O2–O4 campaigns on milestone and pin changes. Tie their reports to that exact build.

---

## 4. Phases

Units run in parallel as nod worktrees. I integrate each into main the way the lean-rj-arith
batches were integrated. Sizes are rough Lean line counts, excluding generated files.

### Phase 0: bootstrap and inventory (sequential)

1. **Repo skeleton** (after decision D1): Lake package requiring lean-rj-arith at `afb4a5b`, lint,
   citation checker, `ci.sh`, the issue log.
2. **Build the full pinned rocjitsu** at `e74d2436` on nod: g++-13, `-I$HOME/drmshim`, Release, with
   `compile_commands.json`. `build-e74d2436` holds only rj-arith today.
3. **Form inventory** for cdna4, then cdna5: `forms.jsonl` (class id from the dispatch table,
   class, mnemonic, encoding, operands from the amdisa IR, upstream lines).
4. **ExecSpec extractor and round-trip checker**, producing `execspec.jsonl`.
5. **Status tooling and reports.** A direct identifier join of `G/cdna4/*_exec.cpp` with `inventory/lean_status.json` finds 1,246 registered symbols. Twelve are partial, six per width: exp/log F16 and F32 for gfx950, and legacy F32 exp/log for gfx942. The six wave64 references are the first cases to trace. This static count excludes calls reached only through helpers. Join the actual gfx950 routing (including host-FP bypasses) to arithmetic inventory by symbol, wave size and mode. Calculate reachable partial paths and attach evidence. The library-wide 55 partial entries do not determine the gfx950 fallback set.
6. **Native baseline.** Build and run a native-only gfx950 dispatch on nod. Record the toolchain, arithmetic policy, enabled fixtures, launch dimensions, initial state, output digest and exact observation boundary. Use the same baseline for O1–O4. Select one region from `9734ccdef79` and compare the original and ported RegionExecutor on overlapping supported semantics before using the port as an oracle.

**Done when:**
- 1,510 of 1,510 cdna4 classes are inventoried;
- every class is either a round-trip-exact ExecSpec or listed as `hand` with a reason;
- reconcile the §1.2 helper census with the VALU/SALU counts by class ID and explain any overlap or different category boundaries. The shape census and reachable arithmetic matrix are committed. The ≈63 `hand` estimate is a planning number. Every one of the 256 modifier paths has an explicit classification;
- the native control launch completes and the manifest names the executable gfx950 fixtures. Record disabled builds and missing inputs explicitly.

### Phase 1: core state, decoder, operands and a walking skeleton

| Unit | Contents | ≈ LOC |
|---|---|---|
| 1a state | `Arch`, `WaveConfig`, `WaveState`, hwreg read/write table (computed registers), run state, `Env` | 1.5k |
| 1b decoder | amdisa→Lean emitter, `decode`/`encode`, disassembly printer, O0 harness | 1k + generated |
| 1c operands | source resolution (SGPR/VGPR/AGPR selectors, `resolve_src_scalar*`, 16-bit inline floats, literals with widening, 64-bit pairs, M0 GPR indexing, CDNA2 out-of-allocation redirect); write-back with EXEC ∧ `vgprWriteMask`; SCC preservation on TTMP writes; `discards_valu_result` | 1.5k |
| 1d isarec | O1 recorder for ALU classes (1-wave CU), mandatory boundary sweep, manifests; `isatest` replayer | 1.5k C++ + 0.5k Lean |
| 1e skeleton | `issue` for ALU-only, three mnemonics / four forms end to end (`s_add_u32`, `v_mov_b32`, `v_add_f32` VOP2 and VOP3) | 0.5k |
| 1f Level A + B skeleton | `RjIsaFfi:shared`, dlopen, thread init, backend selection patch, generated adapter for the four forms with native fallback, shadow mode | 1k Lean/C++ |

**Done when:**
- O0 has at least one independent valid witness per reachable cdna4 class, witnesses for each special encoding and rejection cases. All recorded public and internal observations agree;
- all four forms pass O1 across modes, including native error and EXEC-zero paths where applicable;
- a fixture or small purpose-built kernel reaches each supported pilot form across the pilot suite. Assert per-form comparison counts, zero unexpected fallback and zero semantic mismatch. Preserve a replay for a deliberately wrong write mask detected by O1/O4.

Before expanding the memory families in Phase 3, add a single resident-page store/load pair through the real adapter and pipeline. Compare the prepared request, event count, returned register and final bytes. This checks the other half of the register-only pilot.

### Phase 2: instruction families (parallel units, cdna4)

| Unit | Classes (cdna4) | Glue to port |
|---|---|---|
| U-SALU | ≈134 SOP1/2/C/K via rj-arith (incl. saveexec, movrel, bitset, getpc, SCC) | `gen_scalar` shapes; `scalar_operand_read.h` |
| U-SCTRL | ≈30 control/program-state (`s_setpc`/`swappc`/`call`/`rfe`, `s_getreg`/`setreg`, `s_set_gpr_idx_*`, `s_setvskip`, `s_waitcnt`, `s_barrier`, `s_sleep`, `s_endpgm`, `s_trap`, `s_sendmsg`, `s_memtime`, `s_nop`, cache ops) | `execute_shared.h`, `hwreg.cpp`, the SOPP inline bodies |
| U-VINT | VALU integer/bit/move/carry/conditional/lane, plus VOPC cmp/cmpx (198) and their VOP3 forms | `rj_arith_vector_exec.h`, `rj_arith_compare_exec.h`, `rj_arith_lane_exec.h` |
| U-VFP | VALU FP16/32/64, packed VOP3P, mixed FMA, dot, division and scaled conversions | `rj_arith_float_exec.h` (MODE→flags, causes→TRAPSTS, `mul_f32_compatibility_staged`), `rj_arith_fma64_variants_exec.h`, `dot_packed16.h` |
| U-DPPSDWA | the 256 `execute_modifier_impl` paths | `dpp_sdwa_ops.h` (`DppPlan`, staging, `ScopedVgprWriteMask`), SDWA `stage_source` |
| U-MFMA | 40 MFMA + 28 SMFMAC, unified AGPR, F64 inline-constant Compatibility widening | `rj_arith_dense_matrix_exec.h`, `cdna4/mma_exec.h` |

**Done when, for each unit:**
- each reachable form/path/mode matches O1, including native rejections, or has a separately identified model gap with a reproducer;
- the generated forms have no hand edits;
- the V1 lemmas are proved for each of its glue shapes;
- the status report shows the family passing or decided.

### Phase 3: memory (parallel units, cdna4)

| Unit | Contents |
|---|---|
| U-ADDR | address calculation: flat/global/scratch (`seg`), MUBUF (V#, offen/idxen, swizzle, bounds), MTBUF, DS (two-address, swizzle/permute), SMEM; port `SH/addr_calc_*.h` and `cdna4/addr_calc.cpp` |
| U-MEMSYS | functional memory: sparse global memory (identity VM first; fault outcomes), LDS window, per-lane scratch, sub-dword/d16, `GlobalLoadLds`/`ScratchLoadLds`, LDS transposes, synchronous completion order as in `memory_pipeline.cpp` |
| U-ATOM | integer atomics (`atomic_op.h:68`) and FP atomics (`fp_mode::atomic_scalar`, host-float NaN/denormal rules, re-expressed on the lean-rj-arith float layer), return-pre-op data |
| U-BUFFMT | buffer-format conversion (`buffer_format.cpp`, `hwfloat`) |

O1 is extended for memory: isarec seeds pages and LDS, records the accesses and final bytes (the
RegionExecutor `MemoryModel` pattern), and compares Lean's `MemRequest` field by field.

**Done when:** account for all 350 memory classes. For successful cases check prepared vector/scalar descriptors, routed access sequence, final bytes, returned values and counters. Cover masked lanes, sub-dword neighbors, aliased store operands, two lanes targeting one atomic address and accesses crossing a page. For native GDS rejections compare the exact error and absence of a request (e.g. gfx950 `DsAddU32Ds`, `G/cdna4/ds_exec.cpp:32-38`). Derive remaining GDS behavior per form. Reserve `gap` for reachable behavior the Lean model cannot execute.

### Phase 4: wave and workgroup machine

1. **Issue loop:**
   - fetch from memory, then decode; the decoded cache is transparent, and self-modifying code
     is out of scope and documented;
   - VSKIP, trap entry (TBA/TTMP setup), TRAPSTS delivery;
   - `s_endpgm` → ENDING/HALTED; waitcnt and sleep transitions, including retained memory requests and pre-issue stalls.
2. **Dispatch:**
   - kernel-descriptor parsing (`read_kernel_descriptor`);
   - `init_wavefront_regs` (user/system SGPRs, workitem IDs, packed TID);
   - MODE from rsrc1, partial-wave EXEC, LDS allocation, scratch setup.
3. **Workgroup on one CU:** slot-order scheduling as in `step_impl`, the `s_barrier` release rule,
   shared LDS.
   - Cross-CU interleaving is a parameter: rocjitsu's host threads make it nondeterministic.
   - The default is the rocjitsu single-CU order.
4. **Loader and launch inputs.** Specify the accepted ELF/code-object and metadata formats, target check, symbol/relocation resolution, descriptor, kernarg bytes/alignment, grid/group sizes and initial memory map. A normalized launch image exported from rocjitsu can bootstrap O3. The standalone milestone also requires loading the declared fixtures from their original code objects plus explicit launch inputs; compare the resulting launch state before the first instruction.
5. **Oracles.** Derive the gfx950 fixture list from `RJ/tests/kernels/CMakeLists.txt`, the configured targets and actual test launches. Its directory has 31 entries including build inputs, other targets and linked multi-file fixtures. Record each eligible launch, a stable fixture ID, binary digest, expected outcome and observation points. A disabled toolchain or skipped launch is visible in the denominator.

**Done when:** every required gfx950 launch executes in standalone Lean and native with the same declared exit/fault, observed output bytes and wave live-outs. Capture wave live-outs immediately before retirement, identified by dispatch/workgroup/wave, and memory after dispatch completion. Check multiwave barrier release with shared LDS. Replay a fixed schedule/clock trace for nondeterministic cases or specify a relational oracle. O2 must cover a branch and a memory effect as well as straight-line ALU.

### Phase 5: complete rocjitsu backend

1. Generate the full 1,510-entry adapter from ExecSpec, including the memory-request handoff and
   error mapping.
2. Run the shadow campaigns: `tests/simd_correctness`, `tests/kernels`, `fuzz/execution` corpus
   replays, rj_isa_diff fixtures, and time-boxed HIP corpus kernels.
3. Publish per-suite counts for issue attempts, pre-callback exits, eligible callbacks, Lean results, native fallback by reason, actual comparisons and mismatches. Report both Lean-served / eligible callbacks and Lean-served / all dynamic instructions with the issue counting rule stated. Classify each eligible callback once. Include static class/modifier-path coverage alongside dynamic counts.

**Done when:**
- `shadow` reports zero semantic mismatches on all compared callbacks. The supported subset has zero fallback and nonzero required per-form comparison counts;
- `lean` passes the same workloads with their native output and event checks. Run the fully supported fixtures with fallback treated as a test failure;
- Lean serves ≥99% of eligible dynamic callbacks across the declared campaign. Report numerator, denominator and pre-callback bypasses per suite, and list every unserved path by form/mode/reason. Check that missing libraries, disabled fixtures and unapproved fallback fail the acceptance run.

### Phase 6: performance (from mid Phase 2)

- **Measure.** Add a per-form cost table to the status report: Lean versus native, per call and
  per lane.
- **Techniques:**
  - call typed kernels directly (via the `_eq` theorems);
  - proven `@[csimp]` fast paths on `UInt32`/`UInt64` for the hot FP and integer kernels, with no
    `Nat`/GMP on hot paths;
  - `ByteArray` slices, `@[specialize]`/`@[inline]` on the glue;
  - avoid per-lane closures by doing whole-wave loops over unboxed arrays.
- **Targets:**
  - each of the top 100 dynamic forms in the kernel fixtures at ≤20× its matched native time in `lean` mode (the ≈350× baseline applies only to the measured strict `v_add_f32_w64` call);
  - `tests/kernels` in `lean` mode at most 10× slower end to end.

### Phase 7: verification (from Phase 1, grows with coverage)

V1 lands with each family; V2 with the decoder. V3 and V4 begin after Phase 2 (ALU-only regions
first) and gain memory after Phase 3. The V5 case studies follow, one theorem per PR pattern.

**Done when:**
- every cdna4 generated form has V1 and V2 coverage for its declared domain, including explicit exceptional footprints;
- at least five V5 equivalences from your LLVM PRs are proved with no `sorry`;
- rj_isa_diff can export a region and contract as a Lean goal.

### Phase 8: gfx1250 (cdna5), then other targets

The generator and glue carry over. New pieces for cdna5:
- wave32 only; 1,024 VGPRs with VGPR-MSB banking; the setreg VGPR-MSB hazard drop;
- VOPD; WMMA and SWMMAC (lean-rj-arith already has `Wmma1250`);
- VIMAGE tensor load/store;
- cluster and named barriers, cluster-LDS multicast (the one `Deferred` memory path);
- the new memory encodings (VGLOBAL, VSCRATCH, VBUFFER, VDS), and hwreg differences. Before broad generation, exercise wave32 upper halves, registers spanning a VGPR bank, back-to-back `setreg`, and one deferred completion against native.

There are 1,623 classes, 658 of them with modifier paths. Phase 8 closes when the gfx1250 inventory accounts for these paths, the same applicable O0–O4 and proof gates pass on gfx1250 inputs, and the new deferred-memory and banking cases have native witnesses. Report gfx1251 separately if later claimed. After cdna5, add other targets as needed,
from the same pipeline.

**Dependencies.** P0 → P1 → (P2 units ∥ P3 units) → P4 → P5. P6 starts mid-P2. P7 runs alongside
from P1. P8 follows P5, or runs beside P2-P5 if you want gfx1250 sooner.

---

## 5. Performance budget (today → target)

| Item | Today | Target |
|---|---|---|
| `v_add_f32` wave64 per call (strict) | ≈23 µs (≈350 ns/lane) | ≤ 1.5 µs microbenchmark budget. If this form is in the top 100, also apply the 20× matched-form gate |
| Frame marshalling | 2.7 µs | gone (typed kernels) |
| FFI crossing + slice gather/scatter | not measured | ≤ 0.5 µs |
| `tests/kernels` fixture, `lean` mode vs native | not measured | ≤ 10× |

For performance acceptance, fix code objects, target, build flags, CPU tier, thread count, affinity and inputs for paired native/Lean runs. Warm up, alternate the order and report repetitions, median and spread per fixture, plus total suite wall time. Record output digests and require zero fallback in each measured supported workload. Measure callback, gather/scatter, arithmetic and loader/startup separately. Derive the top-100 list from the native trace and publish the number of distinct forms if fewer than 100 occur. Use end-to-end runs with tracing disabled for the 10× gate.

---

## 6. Risks and mitigations

| Risk | Mitigation |
|---|---|
| Speed makes in-rocjitsu runs impractical | Phase 6 targets and bounded shadow campaigns. Label any speed-driven fallback in exploratory runs and exclude those runs from acceptance timings |
| Two C++ runtimes in one process (Lean libc++ vs rocjitsu libstdc++) | Ship `libRjIsaFfi.so` against `libleanshared.so` (libc-only dependencies), loaded with dlopen; no exceptions cross the boundary |
| Threads calling into Lean | Lazy per-thread `lean_initialize_thread`; Lean side is pure, with no shared mutable state |
| Hidden C++ behaviour (delegates, `DynamicInstState`, decoded cache, plugin hooks) | Lean recomputes from encoding words plus the slice; the adapter goes through `RegisterAccess` so plugins still fire; ExecSpec round trip flags unknown shapes |
| Mode-dependent and NaN-free results | Use `MirrorOut` per-element allowances in shadow and exact-NaN diagnostics alongside it (§2.5) |
| Host-libm entries (55 partial) | Join actual ISA routes to partial entry/mode pairs before declaring any native fallback or standalone gap |
| Nondeterminism (clocks, cross-CU races) | `Env` inputs; single-CU deterministic order; multi-CU interleaving as a parameter |
| amdisa output changes | Pinned at `e74d2436`; extraction and round trip rerun on any bump |
| Rocjitsu ≠ hardware | Spec is rocjitsu (D4); differences logged; optional hardware report (O5) |

---

## 7. Decisions needed (my recommendation first)

1. **D1 repo:** new private repo `lialan/lean-rj-isa` requiring lean-rj-arith by commit
   (recommended), or new libraries inside lean-rj-arith.
2. **D2 pin:** stay on rocm-systems `e74d2436` (recommended), with the RegionExecutor ported onto
   it for the oracles.
3. **D3 first target:** gfx950 (cdna4, wave64) first, then gfx1250 (recommended), or gfx1250 first.
4. **D4 spec authority:** rocjitsu-faithful, with hardware differences logged only (recommended).
5. **D5 memory inside rocjitsu:** rocjitsu's pipeline does the accesses and Lean produces the
   requests (recommended), or Lean's memory model replaces the pipeline too.
6. **D6 upstreaming:** keep the backend hook and adapter as downstream patches (recommended), or
   propose an execution-backend hook upstream later.
7. **D7 issue log:** a new file `~/Downloads/lean-rj-isa-issue-log.md` on the Mac (recommended),
   same table format as the lean-rj-arith log.

---

## Appendix A: key references (pinned tree)

| Topic | Where |
|---|---|
| ExecuteFn, backend table | `S/isa/instruction.h:217,333`; `S/isa/execution_backend.h:20-62` |
| cdna4 dispatch table | `G/cdna4/execution_backend_exec.cpp:37-58` |
| Execute caller, issue loop | `S/vm/amdgpu/compute_unit.h:1680-1720`; `compute_unit.cpp:3151-3862, 4206-4345` |
| Wave state | `S/vm/amdgpu/wavefront.h:121-1700` (`reset()` 1360) |
| Register files | `S/vm/amdgpu/compute_unit.h:1618,2527-2539`; `compute_unit.cpp:658-747` |
| Register access facade | `S/vm/amdgpu/register_access.h:139,1042-1499` |
| hwreg table | `S/vm/amdgpu/hwreg.cpp:224-423` |
| Arithmetic flags and MODE mapping | `S/vm/amdgpu/arithmetic_policy.{h,cpp}`; `SH/rj_arith_float_exec.h:140-213` |
| Glue helpers | `SH/rj_arith_vector_exec.h`, `rj_arith_float_exec.h`, `rj_arith_compare_exec.h`, `rj_arith_lane_exec.h`, `rj_arith_dense_matrix_exec.h`, `dpp_sdwa_ops.h`, `scalar_operand_resolve.h` |
| Memory | `S/vm/amdgpu/mem_state.h:183-515`; `memory_pipeline.{h,cpp}`; `atomic_op.h`; `buffer_format.cpp`; `SH/addr_calc_*.h` |
| Dispatch | `S/vm/amdgpu/command_processor.cpp:645-900, 2877-2915, 4514-4830` |
| Checkpoint schema | `RJ/schemas/checkpoint.fbs:104-154`; `S/vm/rj_vm.cpp:467,495` |
| Decoder C API | `RJ/lib/rocjitsu/include/rocjitsu/code/rj_code.h` |
| Codegen | `A/semantics.py`, `A/isa_profile.py`, `A/codegen/_generator.py:7183-7480`, `A/codegen/execute/rj_arith_*.py`; `RJ/docs/codegen.md`; `RJ/scripts/generate-amdisa.sh` |
| rj-arith ABI | `RJ/lib/arith/include/rj_arith/detail/rj_arith_common.h:25-227` |
| Region executor (fork) | `nod:~/workspace/rj-region-executor-20261117/emulation/rocjitsu/tools/kernel_equiv/` (`region_executor.{h,cpp}`, `machine_state.h`) |

## Appendix B: per-arch class counts (execute_impl / modifier paths)

| Arch | Target | Classes | Modifier paths | Exec lines |
|---|---|---|---|---|
| cdna1 | gfx908 | 1,483 | 248 | 35,409 |
| cdna2 | gfx90a | 1,397 | 265 | 35,877 |
| cdna3 | gfx942 | 1,415 | 253 | 35,670 |
| cdna4 | gfx950 | 1,510 | 256 | 39,234 |
| cdna5 | gfx1250/1251 | 1,623 | 658 | 56,577 |
| rdna1 | gfx1010 | 1,386 | 224 | 34,540 |
| rdna2 | gfx1030 | 1,391 | 225 | 35,481 |
| rdna3 | gfx1100 | 1,370 | 557 | 44,892 |
| rdna3_5 | gfx1150 | 1,430 | 557 | 47,252 |
| rdna4 | gfx1200/1201 | 1,542 | 548 | 47,577 |
