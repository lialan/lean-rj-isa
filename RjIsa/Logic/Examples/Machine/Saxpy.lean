-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.SaxpyInsts
import RjIsa.Logic.MachineMemAlu
import RjIsa.Verify.MachineMem

/-!
# `kernel_saxpy` on the wave machine

The loop of the O2 region corpus `kernel_saxpy` (`RjIsa.Logic.Examples.V5.Saxpy.code`, sixteen
words at `b`, left at `b + 64`) on the wave machine (`MachineWave.machine`), with its global loads
and stores through the memory path (`RjIsa.Verify.MachineMem`):

    v_lshlrev_b32 v1, 2, v0;  s_mov_b32 s6, 0
    loop: global_load_dword v2, v1, s[0:1];  global_load_dword v3, v1, s[2:3]
          s_waitcnt vmcnt(0);  v_mad_u32_u24 v4, v2, s4, v3;  global_store_dword v1, v4, s[2:3]
          v_add_u32 v1, 0x100, v1;  s_add_u32 s6, s6, 1;  s_cmp_lt_u32 s6, s5;  s_cbranch_scc1 loop

With `X = s[0:1]`, `Y = s[2:3]`, `a = s4` and `T = max 1 s5` (the trip count: the loop body runs
once before the first test), iteration `j < T` reads the dwords at `X + 256 j + 4 l` and
`Y + 256 j + 4 l` on every lane `l` of EXEC and stores

    y[j, l] := (x[j, l] & 0xffffff) * (a & 0xffffff) + y[j, l]   (mod 2^32)

at `Y + 256 j + 4 l` (`yNew`, the lane value of `v_mad_u32_u24` from the lean-rj-arith entry,
`Saxpy.madVal`).

`saxpy_machine`: from every machine state in `SPre b`, for inputs that complete no wait counter,
the machine region `msaxpy b` reaches its exit, and the exit state is in `SPost`:

* memory: every `y` element of the `T` slots on the EXEC lanes holds `yNew` of the entry memory,
  and every other byte is the entry memory's;
* the wave: `s6 = T`, every cell but v1-v4, s6, STATUS and the PC kept, the wave `Ready`, the wait
  counters, the EXEC and active lanes kept; nothing pending, the code still loaded, the page
  layout, the address space's script and the LDS kept.

The proof is `total_loop_path` over the head `b + 8` (`Inv`: after `k` iterations `s6 = k`,
`v1 = 4 l + 256 k` on EXEC, the first `k` slots stored) with the measure `T - s6`; each
iteration is nine machine steps: the ALU issues through `MachineLift.machine_step_alu_region` and
the issue-level step lemmas of `Saxpy`, the loads and the store through `MachineMem`.

The precondition `SPre`: the wave `Ready`, nothing pending, the code loaded at `b`; the counters
satisfy `s_waitcnt vmcnt(0)` (no request in flight); every VGPR write on EXEC lands
(`EXEC & vgpr_write_mask = EXEC`); `v0 = l` on EXEC; `256 T ≤ 2^32` (no `v1` wrap); the ranges
`[X, X + 256 T)` and `[Y, Y + 256 T)` fit below `2^64`, are disjoint, are data pages (not code),
readable, and the `y` range writable; the address space's script completes every data access.
`spre_sat`: `SPre` is satisfiable.
-/

namespace RjIsa.Logic.Examples.Machine.Saxpy

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Logic RjIsa.Logic.MachineLift
open RjIsa.Logic.WaveAlu RjIsa.Logic.WaveSctrl RjIsa.Logic.Examples.V5
open RjIsa.Logic.Examples.V5.Saxpy
open RjIsa.Verify.V5 (cfg)
open RjIsa.Verify.MachineMem (Scripted DataOk)

variable {inp : Inputs}

/-- The wave machine of the loop. -/
abbrev mach (inp : Inputs) : Logic.Machine Unit (State cfg) (BitVec 64) :=
  MachineWave.machine cfg Table.forms inp

/-! ## Machine steps -/

theorem readCell_withClocks (k : EnvCursor) (w : WaveState cfg) (x : Cell) :
    (withClocks inp k w).readCell x = w.readCell x := by
  cases x <;> rfl

/-- A machine step of the loop: the wave as `StepOk` says, nothing pending, the code loaded, and
the page layout, the address space's script and the LDS kept. -/
structure MOk (b : BitVec 64) (st u : State cfg) (W : Cell → Prop) (pc : BitVec 64) : Prop where
  wave : StepOk st.slot.wave u.slot.wave W pc
  idle : Idle u
  loaded : Loaded b code u
  layout : u.cu.mem.vm.layout = st.cu.mem.vm.layout
  script : u.cu.mem.vm.script = st.cu.mem.vm.script
  lds : u.cu.mem.lds = st.cu.mem.lds

theorem MOk.trans {b : BitVec 64} {s t u : State cfg} {W : Cell → Prop} {p p' : BitVec 64}
    (h₁ : MOk b s t W p) (h₂ : MOk b t u W p') : MOk b s u W p' :=
  ⟨h₁.wave.trans h₂.wave, h₂.idle, h₂.loaded, h₂.layout.trans h₁.layout,
    h₂.script.trans h₁.script, h₂.lds.trans h₁.lds⟩

theorem MOk.mono {b : BitVec 64} {s t : State cfg} {W W' : Cell → Prop} {p : BitVec 64}
    (h : MOk b s t W p) (hW : ∀ x, W x → W' x) : MOk b s t W' p :=
  ⟨h.wave.mono hW, h.idle, h.loaded, h.layout, h.script, h.lds⟩

theorem MOk.pc_eq {b : BitVec 64} {s t : State cfg} {W : Cell → Prop} {p p' : BitVec 64}
    (h : MOk b s t W p) (hp : t.slot.wave.pc = p') : MOk b s t W p' :=
  ⟨⟨h.wave.ready, h.wave.act, h.wave.wait, hp, h.wave.keep, h.wave.exec⟩, h.idle, h.loaded,
    h.layout, h.script, h.lds⟩

/-- A step from the state a region run starts in: the PC is the only change. -/
theorem MOk.of_setPc {b p : BitVec 64} {st u : State cfg} {W : Cell → Prop} {pc : BitVec 64}
    (h : MOk b ((mach inp).setPc st p) u W pc) : MOk b st u W pc :=
  ⟨⟨h.wave.ready, h.wave.act, h.wave.wait, h.wave.pc,
    fun x hx e1 e2 => (h.wave.keep x hx e1 e2).trans (by
      cases x <;> first | rfl | exact absurd rfl e1 | exact absurd rfl e2), h.wave.exec⟩,
    h.idle, h.loaded, h.layout, h.script, h.lds⟩

section Alu

variable (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {st : State cfg}
  (hr : Ready st.slot.wave) (hidle : Idle st) (hl : Loaded b code st)
include hrel hr hidle hl

/-- A plain ALU issue of the loop as a machine step, with the memory image kept. -/
theorem alu_step {t : WaveState cfg} {W : Cell → Prop} {pc : BitVec 64}
    (hst : (aluMachine cfg).step b code (withClocks inp st.cu.cursor st.slot.wave) = .next t)
    (hok : StepOk (withClocks inp st.cu.cursor st.slot.wave) t W pc) :
    ∃ u, (mach inp).step b () st = .next u ∧ withClocks inp u.cu.cursor u.slot.wave = t ∧
      MOk b st u W pc ∧ u.cu.mem.vm.mem = st.cu.mem.vm.mem := by
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8⟩ := machine_step_alu_region hrel hst rfl hr.3 hidle hl
  refine ⟨u, h1, h2, ⟨?_, h3, h4, h5, h7, h8⟩, h6⟩
  rw [← h2] at hok
  exact ⟨⟨hok.ready.1, hok.ready.2, hok.ready.3⟩, hok.act, hok.wait, hok.pc,
    fun x hx e1 e2 => by simpa only [readCell_withClocks] using hok.keep x hx e1 e2, hok.exec⟩

theorem m_shl (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (VgprCells 1) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 1)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ ∀ l < 64, u.slot.wave.readCell (.vgpr 1 l) =
        if (act st.slot.wave).getLsbD l then st.slot.wave.readCell (.vgpr 0 l) * 4
        else st.slot.wave.readCell (.vgpr 1 l) := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := alu_step hrel hr hidle hl (step_shl hr' hpc) (shl_ok hr')
  refine ⟨u, h1, h3, h4, fun l hl' => ?_⟩
  rw [← readCell_withClocks (inp := inp) u.cu.cursor, h2, shl_v1 _ hl']
  rfl

theorem m_mov (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 1)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (· = .sgpr 6) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 1)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.slot.wave.readCell (.sgpr 6) = 0 := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := alu_step hrel hr hidle hl (step_mov hr' hpc) (mov_ok hr')
  refine ⟨u, h1, h3, h4, ?_⟩
  rw [← readCell_withClocks (inp := inp) u.cu.cursor, h2, mov_s6]

theorem m_wait (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 6))
    (hsat : tgt.satisfied st.slot.wave.wait = true) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (fun _ => False) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 1)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, -, h3, h4⟩ := alu_step hrel hr hidle hl (step_wait hr' hpc hsat) (wait_ok hr')
  exact ⟨u, h1, h3, h4⟩

theorem m_mad (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 7)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (VgprCells 4) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 2)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ ∀ l < 64, u.slot.wave.readCell (.vgpr 4 l) =
        if (act st.slot.wave).getLsbD l then
          (st.slot.wave.readCell (.vgpr 2 l) &&& 0xffffff) *
            (st.slot.wave.readCell (.sgpr 4) &&& 0xffffff) + st.slot.wave.readCell (.vgpr 3 l)
        else st.slot.wave.readCell (.vgpr 4 l) := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := alu_step hrel hr hidle hl (step_mad hr' hpc) (mad_ok hr')
  refine ⟨u, h1, h3, h4, fun l hl' => ?_⟩
  rw [← readCell_withClocks (inp := inp) u.cu.cursor, h2, mad_v4 _ hl']
  rfl

theorem m_addV (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 11)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (VgprCells 1) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 2)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ ∀ l < 64, u.slot.wave.readCell (.vgpr 1 l) =
        if (act st.slot.wave).getLsbD l then 0x100 + st.slot.wave.readCell (.vgpr 1 l)
        else st.slot.wave.readCell (.vgpr 1 l) := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := alu_step hrel hr hidle hl (step_addV hr' hpc) (addV_ok hr')
  refine ⟨u, h1, h3, h4, fun l hl' => ?_⟩
  rw [← readCell_withClocks (inp := inp) u.cu.cursor, h2, addV_v1 _ hl']
  rfl

theorem m_addS (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 13)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (fun x => x = .sgpr 6 ∨ x = .status)
        (st.slot.wave.pc + BitVec.ofNat 64 (4 * 1)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.slot.wave.readCell (.sgpr 6) = st.slot.wave.readCell (.sgpr 6) + 1 := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := alu_step hrel hr hidle hl (step_addS hr' hpc) (addS_ok hr')
  refine ⟨u, h1, h3, h4, ?_⟩
  rw [← readCell_withClocks (inp := inp) u.cu.cursor, h2, addS_s6]
  rfl

theorem m_cmp (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 14)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (· = .status) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 1)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.slot.wave.readScc =
        decide (st.slot.wave.readCell (.sgpr 6) < st.slot.wave.readCell (.sgpr 5)) := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := alu_step hrel hr hidle hl (step_cmp hr' hpc) (cmp_ok hr')
  refine ⟨u, h1, h3, h4, ?_⟩
  have e : u.slot.wave.readScc = (withClocks inp u.cu.cursor u.slot.wave).readScc := rfl
  rw [e, h2, cmp_scc]
  rfl

theorem m_br (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 15)) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (fun _ => False)
        (if st.slot.wave.readScc then b + BitVec.ofNat 64 (4 * 2) else b + BitVec.ofNat 64 (4 * 16)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem := by
  have hr' : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨u, h1, -, h3, h4⟩ := alu_step hrel hr hidle hl (step_br hr' hpc) (br_ok hr' hpc)
  exact ⟨u, h1, h3, h4⟩

end Alu

/-! ## Memory steps -/

/-- The 64-bit scalar pair `s[i+1:i]`. -/
def sPair (s : WaveState cfg) (i : Nat) : Nat :=
  (s.readCell (.sgpr (i + 1))).toNat * 2 ^ 32 + (s.readCell (.sgpr i)).toNat

theorem toNat_pack (h l : BitVec 32) : (pack h l).toNat = h.toNat * 2 ^ 32 + l.toNat := by
  have hh := h.isLt
  have hl := l.isLt
  simp only [pack, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := h.toNat) (by omega), Nat.mod_eq_of_lt (a := l.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := h.toNat * 2 ^ 32) (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]

/-- The GLOBAL address with SADDR `s[sa:sa+1]`, lane offset `o` and instruction offset 0. -/
theorem addr_eq {s : WaveState cfg} {sa o : Nat} {off : BitVec 64} (hoff : off = 0)
    (hA : sPair s sa + o + 256 ≤ 2 ^ 64) :
    (pack (s.readCell (.sgpr (sa + 1))) (s.readCell (.sgpr sa)) + BitVec.ofNat 64 o + off).toNat =
      sPair s sa + o := by
  have e : ∀ x : BitVec 64, x + 0 = x := fun x => BitVec.add_zero x
  rw [hoff, e, BitVec.toNat_add, toNat_pack, BitVec.toNat_ofNat]
  unfold sPair at hA ⊢
  rw [Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem execMask_cfg (s : WaveState cfg) : s.execMask = s.exec := by
  show s.exec &&& cfg.laneMask = s.exec
  rw [RjIsa.Verify.MachineMem.laneMask_cfg, BitVec.and_allOnes]

/-- `s_waitcnt vmcnt(0)` satisfied: nothing in flight. -/
theorem vmcnt_lt {w : WaitCounters} (h : tgt.satisfied w = true) : w.vmcnt.toNat < 63 := by
  have h0 : w.vmcnt ≤ 0 := by
    rw [tgt_eq] at h
    simp only [WaitTarget.satisfied, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1
  rw [BitVec.le_def] at h0
  have : (0 : BitVec 8).toNat = 0 := rfl
  omega

theorem pc_toNat {b : BitVec 64} {st : State cfg} {k : Nat} (hl : Loaded b code st) (hk : k < 16)
    (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * k)) :
    st.slot.wave.pc.toNat = b.toNat + 4 * k := by
  have hf := hl.fit
  have hs : code.size = 16 := rfl
  rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * k) (by omega),
    Nat.mod_eq_of_lt (by omega)]

section Fields
open RjIsa.Exec.Hand.Cdna4.Mem (flatFields)
open RjIsa.Glue.Mem (flatOffset)
set_option maxRecDepth 100000

/-- The fields of `global_load_dword v2, v1, s[0:1]`. -/
theorem fields_ldX : (flatFields iLoadX).seg = 2 ∧ (flatFields iLoadX).acc = 0 ∧
    (flatFields iLoadX).vdst = 2 ∧ (flatFields iLoadX).addr = 1 ∧
    (flatFields iLoadX).saddr = 0 ∧ flatOffset (flatFields iLoadX) = 0 := by decide

/-- The fields of `global_load_dword v3, v1, s[2:3]`. -/
theorem fields_ldY : (flatFields iLoadY).seg = 2 ∧ (flatFields iLoadY).acc = 0 ∧
    (flatFields iLoadY).vdst = 3 ∧ (flatFields iLoadY).addr = 1 ∧
    (flatFields iLoadY).saddr = 2 ∧ flatOffset (flatFields iLoadY) = 0 := by decide

/-- The fields of `global_store_dword v1, v4, s[2:3]`. -/
theorem fields_st : (flatFields iStore).seg = 2 ∧ (flatFields iStore).acc = 0 ∧
    (flatFields iStore).data = 4 ∧ (flatFields iStore).addr = 1 ∧
    (flatFields iStore).saddr = 2 ∧ flatOffset (flatFields iStore) = 0 := by decide

theorem owns_facts : RjIsa.Glue.Mem.ownsMemoryResultVgprs cfg 2 1 = true ∧
    RjIsa.Glue.Mem.ownsMemoryResultVgprs cfg 3 1 = true ∧ ownsVgpr cfg 1 1 = true ∧
    ownsVgpr cfg 4 1 = true ∧ ownsSgpr cfg 0 2 = true ∧ ownsSgpr cfg 2 2 = true := by decide

theorem res_s0 : RjIsa.Glue.Mem.resolveScalarStorageRange cfg 0 2 = some ⟨.sgpr, 0, 2⟩ := rfl

theorem res_s2 : RjIsa.Glue.Mem.resolveScalarStorageRange cfg 2 2 = some ⟨.sgpr, 2, 2⟩ := rfl

end Fields

/-- A memory step's wave and machine facts as an `MOk`. -/
theorem mok_of_mem {b : BitVec 64} {st u : State cfg} {W : Cell → Prop}
    (hsc : Scripted st.cu.mem.vm) (hidle : Idle u) (hl : Loaded b code u)
    (hlay : u.cu.mem.vm.layout = st.cu.mem.vm.layout) (hscr : Scripted u.cu.mem.vm)
    (hlds : u.cu.mem.lds = st.cu.mem.lds) (hpc : u.slot.wave.pc = st.slot.wave.pc + 8)
    (hwait : u.slot.wave.wait = st.slot.wave.wait) (hexec : u.slot.wave.exec = st.slot.wave.exec)
    (hvwm : u.slot.wave.vgprWriteMask = st.slot.wave.vgprWriteMask)
    (hvs : u.slot.wave.mode.getLsbD Step.vskipBit = false) (hgi : u.slot.wave.gprIdxEn = false)
    (hiss : Step.issuable u.slot.wave = true)
    (hkeep : ∀ x, ¬ W x → x ≠ .pcLo → x ≠ .pcHi →
      u.slot.wave.readCell x = st.slot.wave.readCell x) :
    MOk b st u W (st.slot.wave.pc + BitVec.ofNat 64 (4 * 2)) := by
  refine ⟨⟨⟨hvs, hgi, hiss⟩, ?_, hwait, hpc, hkeep, ?_⟩, hidle, hl, hlay,
    funext fun j => (hscr j).trans (hsc j).symm, hlds⟩
  · show u.slot.wave.execMask &&& u.slot.wave.vgprWriteMaskView =
      st.slot.wave.execMask &&& st.slot.wave.vgprWriteMaskView
    rw [execMask_cfg, execMask_cfg, hexec]
    show _ &&& (u.slot.wave.vgprWriteMask &&& cfg.laneMask) =
      _ &&& (st.slot.wave.vgprWriteMask &&& cfg.laneMask)
    rw [hvwm]
  · rw [execMask_cfg, execMask_cfg, hexec]

section Mem

variable (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {st : State cfg}
  (hr : Ready st.slot.wave) (hidle : Idle st) (hl : Loaded b code st)
  (hsc : Scripted st.cu.mem.vm) (hsat : tgt.satisfied st.slot.wave.wait = true)
include hrel hr hidle hl hsc hsat

/-- `global_load_dword vd, v1, s[sa:sa+1]` at word `k` of the loop, with `v1 = o + 4 l` on EXEC:
`vd := y[A + 4 l]` on EXEC, `A = s[sa:sa+1] + o`. -/
theorem m_load {k d sa : Nat} (hk : (k = 2 ∧ d = 2 ∧ sa = 0) ∨ (k = 4 ∧ d = 3 ∧ sa = 2))
    (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * k)) {o : Nat}
    (hv : ∀ l < 64, st.slot.wave.execMask.getLsbD l →
      (st.slot.wave.readCell (.vgpr 1 l)).toNat = o + 4 * l)
    (hA : sPair st.slot.wave sa + o + 256 ≤ 2 ^ 64)
    (hd : ∀ x, sPair st.slot.wave sa + o ≤ x → x < sPair st.slot.wave sa + o + 256 →
      DataOk st.cu.mem.vm.layout .read x) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (VgprCells d) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 2)) ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ ∀ l < 64, st.slot.wave.execMask.getLsbD l →
        u.slot.wave.readCell (.vgpr d l) =
          wordAt st.cu.mem.vm.mem (sPair st.slot.wave sa + o + 4 * l) := by
  have hk16 : k < 16 := by rcases hk with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide
  have hpcN := pc_toNat hl hk16 hpc
  obtain ⟨ic, vm, hf, -, -⟩ := fetch_loaded hl (k := k) hk16
  rw [← hpcN] at hf
  have haff : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true →
      (st.slot.wave.readCell (.vgpr 1 l)).toNat = o + 4 * l := fun l hl' he =>
    hv l hl' (by rw [execMask_cfg]; exact he)
  have hdata : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true → ∀ j, j < 4 →
      DataOk st.cu.mem.vm.layout .read (sPair st.slot.wave sa + o + 4 * l + j) :=
    fun l hl' _ j hj => hd _ (by omega) (by omega)
  have hwt := window_take (vm := st.cu.mem.vm) rfl hl.words (n := 2) (k := k) (by decide)
    (by rcases hk with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide)
  rw [← hpcN] at hwt
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨u, hstep, hidle', hl', -, hlay, hmem, hscr, hlds, hpc', hwait, hexec, hvwm, hvs, hgi,
      hiss, hval, hkeep⟩ := RjIsa.Verify.MachineMem.machine_step_global_load_dword (d := 2)
        (va := 1) (sa := 0) (hrel st.cu.steps) hidle hl (by decide) hpcN hr.1 hr.2 hr.3 hf
        (Decode.decodeWindow_congr dec2 hwt) rfl fields_ldX.1 fields_ldX.2.1 fields_ldX.2.2.1
        fields_ldX.2.2.2.1 fields_ldX.2.2.2.2.1 (by decide) owns_facts.1 owns_facts.2.2.1
        res_s0 owns_facts.2.2.2.2.1 haff (addr_eq fields_ldX.2.2.2.2.2 hA) (by omega) hdata hsc
        (vmcnt_lt hsat)
    refine ⟨u, hstep, mok_of_mem hsc hidle' hl' hlay hscr hlds hpc' hwait hexec hvwm hvs hgi hiss
      fun x hx e1 e2 => hkeep x e1 e2 fun l _ _ he => hx ⟨l, he⟩, hmem, fun l hl' he => ?_⟩
    exact hval l hl' (by rw [← execMask_cfg]; exact he)
  · obtain ⟨u, hstep, hidle', hl', -, hlay, hmem, hscr, hlds, hpc', hwait, hexec, hvwm, hvs, hgi,
      hiss, hval, hkeep⟩ := RjIsa.Verify.MachineMem.machine_step_global_load_dword (d := 3)
        (va := 1) (sa := 2) (hrel st.cu.steps) hidle hl (by decide) hpcN hr.1 hr.2 hr.3 hf
        (Decode.decodeWindow_congr dec4 hwt) rfl fields_ldY.1 fields_ldY.2.1 fields_ldY.2.2.1
        fields_ldY.2.2.2.1 fields_ldY.2.2.2.2.1 (by decide) owns_facts.2.1 owns_facts.2.2.1
        res_s2 owns_facts.2.2.2.2.2 haff (addr_eq fields_ldY.2.2.2.2.2 hA) (by omega) hdata hsc
        (vmcnt_lt hsat)
    refine ⟨u, hstep, mok_of_mem hsc hidle' hl' hlay hscr hlds hpc' hwait hexec hvwm hvs hgi hiss
      fun x hx e1 e2 => hkeep x e1 e2 fun l _ _ he => hx ⟨l, he⟩, hmem, fun l hl' he => ?_⟩
    exact hval l hl' (by rw [← execMask_cfg]; exact he)

/-- `global_store_dword v1, v4, s[2:3]` at `b + 36`, with `v1 = o + 4 l` on EXEC:
`y[A + 4 l] := v4` on EXEC, `A = s[2:3] + o`; every other byte kept. -/
theorem m_store (hpc : st.slot.wave.pc = b + BitVec.ofNat 64 (4 * 9)) {o : Nat}
    (hv : ∀ l < 64, st.slot.wave.execMask.getLsbD l →
      (st.slot.wave.readCell (.vgpr 1 l)).toNat = o + 4 * l)
    (hA : sPair st.slot.wave 2 + o + 256 ≤ 2 ^ 64)
    (hd : ∀ x, sPair st.slot.wave 2 + o ≤ x → x < sPair st.slot.wave 2 + o + 256 →
      DataOk st.cu.mem.vm.layout .read x ∧ DataOk st.cu.mem.vm.layout .write x) :
    ∃ u, (mach inp).step b () st = .next u ∧
      MOk b st u (fun _ => False) (st.slot.wave.pc + BitVec.ofNat 64 (4 * 2)) ∧
      (∀ x, (¬ ∃ l < 64, st.slot.wave.execMask.getLsbD l ∧
          sPair st.slot.wave 2 + o + 4 * l ≤ x ∧ x < sPair st.slot.wave 2 + o + 4 * l + 4) →
        u.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x) ∧
      ∀ l < 64, st.slot.wave.execMask.getLsbD l →
        wordAt u.cu.mem.vm.mem (sPair st.slot.wave 2 + o + 4 * l) =
          st.slot.wave.readCell (.vgpr 4 l) := by
  have hpcN := pc_toNat hl (k := 9) (by decide) hpc
  obtain ⟨ic, vm, hf, -, -⟩ := fetch_loaded hl (k := 9) (by decide)
  rw [← hpcN] at hf
  have haff : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true →
      (st.slot.wave.readCell (.vgpr 1 l)).toNat = o + 4 * l := fun l hl' he =>
    hv l hl' (by rw [execMask_cfg]; exact he)
  have hdata : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true → ∀ j, j < 4 →
      DataOk st.cu.mem.vm.layout .write (sPair st.slot.wave 2 + o + 4 * l + j) :=
    fun l hl' _ j hj => (hd _ (by omega) (by omega)).2
  have hwt := window_take (vm := st.cu.mem.vm) rfl hl.words (n := 2) (k := 9) (by decide)
    (by decide)
  rw [← hpcN] at hwt
  obtain ⟨u, hstep, hidle', hl', -, hlay, hscr, hlds, hpc', hwait, hexec, hvwm, hvs, hgi, hiss,
    hkeep, hbytes, hval⟩ := RjIsa.Verify.MachineMem.machine_step_global_store_dword (dt := 4)
      (va := 1) (sa := 2) (hrel st.cu.steps) hidle hl (by decide) hpcN hr.1 hr.2 hr.3 hf
      (Decode.decodeWindow_congr dec9 hwt) rfl fields_st.1 fields_st.2.1 fields_st.2.2.1
      fields_st.2.2.2.1 fields_st.2.2.2.2.1 (by decide) owns_facts.2.2.2.1 owns_facts.2.2.1 res_s2
      owns_facts.2.2.2.2.2 haff (addr_eq fields_st.2.2.2.2.2 hA) (by omega) hdata hsc
      (vmcnt_lt hsat)
  refine ⟨u, hstep, mok_of_mem hsc hidle' hl' hlay hscr hlds hpc' hwait hexec hvwm hvs hgi hiss
    fun x _ e1 e2 => hkeep x e1 e2, fun x hx => ?_, fun l hl' he => ?_⟩
  · rw [hbytes x]
    refine ite_eq_right_iff.2 fun ⟨h1, h2, h3⟩ => absurd ⟨(x - (sPair st.slot.wave 2 + o)) / 4,
      by omega, by rw [execMask_cfg]; exact h3, by omega, by omega⟩ hx
  · exact hval l hl' (by rw [← execMask_cfg]; exact he)

end Mem

/-! ## The loop -/

/-- The trip count: the body runs once before the first test. -/
def trips (s : WaveState cfg) : Nat := max 1 (s.readCell (.sgpr 5)).toNat

/-- The value the loop stores in slot `j`, lane `l`, from the entry wave `s` and memory `m`. -/
def yNew (s : WaveState cfg) (m : Backing) (j l : Nat) : BitVec 32 :=
  (wordAt m (sPair s 0 + 256 * j + 4 * l) &&& 0xffffff) * (s.readCell (.sgpr 4) &&& 0xffffff) +
    wordAt m (sPair s 2 + 256 * j + 4 * l)

/-- Byte `x` is in a `y` element of the first `k` slots on an EXEC lane of `s`. -/
def Written (s : WaveState cfg) (k x : Nat) : Prop :=
  ∃ j < k, ∃ l < 64, s.execMask.getLsbD l ∧ sPair s 2 + 256 * j + 4 * l ≤ x ∧
    x < sPair s 2 + 256 * j + 4 * l + 4

/-- The cells the loop writes: v1-v4, s6, STATUS (SCC). -/
def Mod (x : Cell) : Prop :=
  VgprCells 1 x ∨ VgprCells 2 x ∨ VgprCells 3 x ∨ VgprCells 4 x ∨ x = .sgpr 6 ∨ x = .status

/-- The machine precondition. -/
structure SPre (b : BitVec 64) (st : State cfg) : Prop where
  ready : Ready st.slot.wave
  idle : Idle st
  loaded : Loaded b code st
  script : Scripted st.cu.mem.vm
  wait : tgt.satisfied st.slot.wave.wait = true
  act : act st.slot.wave = st.slot.wave.execMask
  v0 : ∀ l < 64, st.slot.wave.execMask.getLsbD l →
    st.slot.wave.readCell (.vgpr 0 l) = BitVec.ofNat 32 l
  tripFit : 256 * trips st.slot.wave ≤ 2 ^ 32
  xfit : sPair st.slot.wave 0 + 256 * trips st.slot.wave ≤ 2 ^ 64
  yfit : sPair st.slot.wave 2 + 256 * trips st.slot.wave ≤ 2 ^ 64
  disj : sPair st.slot.wave 0 + 256 * trips st.slot.wave ≤ sPair st.slot.wave 2 ∨
    sPair st.slot.wave 2 + 256 * trips st.slot.wave ≤ sPair st.slot.wave 0
  xok : ∀ x, sPair st.slot.wave 0 ≤ x → x < sPair st.slot.wave 0 + 256 * trips st.slot.wave →
    DataOk st.cu.mem.vm.layout .read x
  yok : ∀ x, sPair st.slot.wave 2 ≤ x → x < sPair st.slot.wave 2 + 256 * trips st.slot.wave →
    DataOk st.cu.mem.vm.layout .read x ∧ DataOk st.cu.mem.vm.layout .write x

/-- The machine region of the loop at `b`: entered at `b`, left at `b + 64`. -/
abbrev msaxpy (b : BitVec 64) : Region Unit (State cfg) (BitVec 64) := mregion b 16 (SPre b)

/-- The exit state: the stores done, the frame kept. -/
structure SPost (b : BitVec 64) (st u : State cfg) : Prop where
  ok : MOk b st u Mod (b + BitVec.ofNat 64 (4 * 16))
  s6 : u.slot.wave.readCell (.sgpr 6) = BitVec.ofNat 32 (trips st.slot.wave)
  stored : ∀ j < trips st.slot.wave, ∀ l < 64, st.slot.wave.execMask.getLsbD l →
    wordAt u.cu.mem.vm.mem (sPair st.slot.wave 2 + 256 * j + 4 * l) =
      yNew st.slot.wave st.cu.mem.vm.mem j l
  rest : ∀ x, ¬ Written st.slot.wave (trips st.slot.wave) x →
    u.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x

/-- The invariant at the loop head after `k` iterations. -/
structure Inv (b : BitVec 64) (st : State cfg) (k : Nat) (u : State cfg) : Prop where
  lt : k < trips st.slot.wave
  ok : MOk b st u Mod (b + BitVec.ofNat 64 (4 * 2))
  s6 : u.slot.wave.readCell (.sgpr 6) = BitVec.ofNat 32 k
  v1 : ∀ l < 64, st.slot.wave.execMask.getLsbD l →
    u.slot.wave.readCell (.vgpr 1 l) = BitVec.ofNat 32 (4 * l + 256 * k)
  stored : ∀ j < k, ∀ l < 64, st.slot.wave.execMask.getLsbD l →
    wordAt u.cu.mem.vm.mem (sPair st.slot.wave 2 + 256 * j + 4 * l) =
      yNew st.slot.wave st.cu.mem.vm.mem j l
  rest : ∀ x, ¬ Written st.slot.wave k x → u.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x

theorem wordAt_congr {m m' : Backing} {a : Nat} (h : ∀ i < 4, m.get (a + i) = m'.get (a + i)) :
    wordAt m a = wordAt m' a := by
  rw [wordAt, wordAt, getN_four, getN_four, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide)]

/-- A PC of the loop body is not its exit. -/
theorem ex_body {b : BitVec 64} {u : State cfg} {k : Nat} (hk : k < 16)
    (hpc : u.slot.wave.pc = b + BitVec.ofNat 64 (4 * k)) :
    (msaxpy b).exitTest (mach inp) u = false := by
  simp only [Region.exitTest, mregion, MachineWave.machine, hpc, List.mem_singleton,
    decide_eq_false_iff_not]
  intro h
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h'
  omega

theorem ex_exit {b : BitVec 64} {u : State cfg}
    (hpc : u.slot.wave.pc = b + BitVec.ofNat 64 (4 * 16)) :
    (msaxpy b).exitTest (mach inp) u = true := by
  simp [Region.exitTest, mregion, MachineWave.machine, hpc]

theorem keep_mod {s t : WaveState cfg} {p : BitVec 64} (h : StepOk s t Mod p) {x : Cell}
    (hx : ¬ Mod x) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) : t.readCell x = s.readCell x :=
  h.keep x hx h1 h2

theorem not_mod_sgpr {i : Nat} (hi : i ≠ 6) : ¬ Mod (.sgpr i) := by
  rintro (⟨l, h⟩ | ⟨l, h⟩ | ⟨l, h⟩ | ⟨l, h⟩ | h | h) <;> simp_all

theorem not_vgpr_sgpr {r i : Nat} : ¬ VgprCells r (.sgpr i) := by
  rintro ⟨l, h⟩
  cases h

theorem not_vgpr {r r' l : Nat} (h : r ≠ r') : ¬ VgprCells r (.vgpr r' l) := by
  rintro ⟨l', h'⟩
  simp only [Cell.vgpr.injEq] at h'
  exact h h'.1.symm

theorem sPair_keep {s t : WaveState cfg} {W : Cell → Prop} {p : BitVec 64} (h : StepOk s t W p)
    {i : Nat} (h0 : ¬ W (.sgpr i)) (h1 : ¬ W (.sgpr (i + 1))) : sPair t i = sPair s i := by
  simp only [sPair, h.keep _ h0 (by simp) (by simp), h.keep _ h1 (by simp) (by simp)]

/-- One iteration from the head: nine machine steps to the head with `k + 1` iterations done, or
to the exit. -/
theorem iter (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {st : State cfg}
    (hp : SPre b st) {k : Nat} {u₀ : State cfg} (hI : Inv b st k u₀) :
    ∃ t, Path ((msaxpy b).sys (mach inp)) ((msaxpy b).exitTest (mach inp)) u₀ t ∧
      (Inv b st (k + 1) t ∨ ((msaxpy b).exitTest (mach inp) t = true ∧ SPost b st t)) := by
  obtain ⟨hk, hok, hs6, hv1, hst, hrest⟩ := hI
  have hfit := hp.loaded.fit
  have hT := hp.tripFit
  have hxf := hp.xfit
  have hyf := hp.yfit
  have hdj := hp.disj
  -- the head
  have e0 : u₀.slot.wave.execMask = st.slot.wave.execMask := hok.wave.exec
  have x0 : sPair u₀.slot.wave 0 = sPair st.slot.wave 0 :=
    sPair_keep hok.wave (not_mod_sgpr (by decide)) (not_mod_sgpr (by decide))
  have y0 : sPair u₀.slot.wave 2 = sPair st.slot.wave 2 :=
    sPair_keep hok.wave (not_mod_sgpr (by decide)) (not_mod_sgpr (by decide))
  have sc0 : Scripted u₀.cu.mem.vm := fun j => by rw [hok.script]; exact hp.script j
  have w0 : tgt.satisfied u₀.slot.wave.wait = true := by rw [hok.wave.wait]; exact hp.wait
  have a0 : ∀ l < 64, u₀.slot.wave.execMask.getLsbD l →
      (u₀.slot.wave.readCell (.vgpr 1 l)).toNat = 256 * k + 4 * l := by
    intro l hl he
    rw [e0] at he
    rw [hv1 l hl he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  -- b+8: global_load_dword v2, v1, s[0:1]
  obtain ⟨u₁, h1, ok1, mem1, v2₁⟩ := m_load hrel hok.wave.ready hok.idle hok.loaded sc0 w0
    (.inl ⟨rfl, rfl, rfl⟩) hok.wave.pc a0 (by rw [x0]; omega)
    (fun x h1 h2 => by
      rw [hok.layout]; exact hp.xok x (by rw [x0] at h1; omega) (by rw [x0] at h2; omega))
  have p1 : u₁.slot.wave.pc = b + BitVec.ofNat 64 (4 * 4) := by
    rw [ok1.wave.pc, hok.wave.pc, pc_add]
  have e1 : u₁.slot.wave.execMask = st.slot.wave.execMask := ok1.wave.exec.trans e0
  have y1 : sPair u₁.slot.wave 2 = sPair st.slot.wave 2 :=
    (sPair_keep ok1.wave not_vgpr_sgpr not_vgpr_sgpr).trans y0
  have k1 : ∀ l, u₁.slot.wave.readCell (.vgpr 1 l) = u₀.slot.wave.readCell (.vgpr 1 l) :=
    fun l => ok1.wave.keep _ (not_vgpr (by decide)) (by simp) (by simp)
  have sc1 : Scripted u₁.cu.mem.vm := fun j => by rw [ok1.script]; exact sc0 j
  -- b+16: global_load_dword v3, v1, s[2:3]
  obtain ⟨u₂, h2, ok2, mem2, v3₂⟩ := m_load hrel ok1.wave.ready ok1.idle ok1.loaded sc1
    (by rw [ok1.wave.wait]; exact w0) (.inr ⟨rfl, rfl, rfl⟩) p1
    (fun l hl he => by rw [k1]; exact a0 l hl (by rw [e0, ← e1]; exact he)) (by rw [y1]; omega)
    (fun x h1 h2 => by
      rw [ok1.layout, hok.layout]
      exact (hp.yok x (by rw [y1] at h1; omega) (by rw [y1] at h2; omega)).1)
  have p2 : u₂.slot.wave.pc = b + BitVec.ofNat 64 (4 * 6) := by rw [ok2.wave.pc, p1, pc_add]
  -- b+24: s_waitcnt vmcnt(0)
  obtain ⟨u₃, h3, ok3, mem3⟩ := m_wait hrel ok2.wave.ready ok2.idle ok2.loaded p2
    (by rw [ok2.wave.wait, ok1.wave.wait]; exact w0)
  have p3 : u₃.slot.wave.pc = b + BitVec.ofNat 64 (4 * 7) := by rw [ok3.wave.pc, p2, pc_add]
  -- b+28: v_mad_u32_u24 v4, v2, s4, v3
  obtain ⟨u₄, h4, ok4, mem4, v4₄⟩ := m_mad hrel ok3.wave.ready ok3.idle ok3.loaded p3
  have p4 : u₄.slot.wave.pc = b + BitVec.ofNat 64 (4 * 9) := by rw [ok4.wave.pc, p3, pc_add]
  have e4 : u₄.slot.wave.execMask = st.slot.wave.execMask :=
    ok4.wave.exec.trans (ok3.wave.exec.trans (ok2.wave.exec.trans e1))
  have y4 : sPair u₄.slot.wave 2 = sPair st.slot.wave 2 :=
    ((sPair_keep ok4.wave not_vgpr_sgpr not_vgpr_sgpr).trans ((sPair_keep ok3.wave id id).trans
      (sPair_keep ok2.wave not_vgpr_sgpr not_vgpr_sgpr))).trans y1
  have k4 : ∀ l, u₄.slot.wave.readCell (.vgpr 1 l) = u₀.slot.wave.readCell (.vgpr 1 l) := by
    intro l
    rw [ok4.wave.keep _ (not_vgpr (by decide)) (by simp) (by simp),
      ok3.wave.keep _ id (by simp) (by simp),
      ok2.wave.keep _ (not_vgpr (by decide)) (by simp) (by simp), k1]
  have ly4 : u₄.cu.mem.vm.layout = st.cu.mem.vm.layout := by
    rw [ok4.layout, ok3.layout, ok2.layout, ok1.layout, hok.layout]
  have sc4 : Scripted u₄.cu.mem.vm := fun j => by
    rw [ok4.script, ok3.script, ok2.script]; exact sc1 j
  have w4 : tgt.satisfied u₄.slot.wave.wait = true := by
    rw [ok4.wave.wait, ok3.wave.wait, ok2.wave.wait, ok1.wave.wait]; exact w0
  -- b+36: global_store_dword v1, v4, s[2:3]
  obtain ⟨u₅, h5, ok5, rest5, st5⟩ := m_store hrel ok4.wave.ready ok4.idle ok4.loaded sc4 w4 p4
    (fun l hl he => by rw [k4]; exact a0 l hl (by rw [e0, ← e4]; exact he)) (by rw [y4]; omega)
    (fun x h1 h2 => by
      rw [ly4]; exact hp.yok x (by rw [y4] at h1; omega) (by rw [y4] at h2; omega))
  have p5 : u₅.slot.wave.pc = b + BitVec.ofNat 64 (4 * 11) := by rw [ok5.wave.pc, p4, pc_add]
  -- b+44: v_add_u32 v1, 0x100, v1
  obtain ⟨u₆, h6, ok6, mem6, v1₆⟩ := m_addV hrel ok5.wave.ready ok5.idle ok5.loaded p5
  have p6 : u₆.slot.wave.pc = b + BitVec.ofNat 64 (4 * 13) := by rw [ok6.wave.pc, p5, pc_add]
  -- b+52: s_add_u32 s6, s6, 1
  obtain ⟨u₇, h7, ok7, mem7, s6₇⟩ := m_addS hrel ok6.wave.ready ok6.idle ok6.loaded p6
  have p7 : u₇.slot.wave.pc = b + BitVec.ofNat 64 (4 * 14) := by rw [ok7.wave.pc, p6, pc_add]
  -- b+56: s_cmp_lt_u32 s6, s5
  obtain ⟨u₈, h8, ok8, mem8, scc₈⟩ := m_cmp hrel ok7.wave.ready ok7.idle ok7.loaded p7
  have p8 : u₈.slot.wave.pc = b + BitVec.ofNat 64 (4 * 15) := by rw [ok8.wave.pc, p7, pc_add]
  -- b+60: s_cbranch_scc1 loop
  obtain ⟨u₉, h9, ok9, mem9⟩ := m_br hrel ok8.wave.ready ok8.idle ok8.loaded p8
  have path : Path ((msaxpy b).sys (mach inp)) ((msaxpy b).exitTest (mach inp)) u₀ u₉ :=
    .cons h1 (ex_body (by decide) p1) <| .cons h2 (ex_body (by decide) p2) <|
    .cons h3 (ex_body (by decide) p3) <| .cons h4 (ex_body (by decide) p4) <|
    .cons h5 (ex_body (by decide) p5) <| .cons h6 (ex_body (by decide) p6) <|
    .cons h7 (ex_body (by decide) p7) <| .cons h8 (ex_body (by decide) p8) <| .one h9
  -- the frame
  have okAll : MOk b st u₉ Mod (if u₈.slot.wave.readScc then b + BitVec.ofNat 64 (4 * 2)
      else b + BitVec.ofNat 64 (4 * 16)) :=
    hok.trans <| (ok1.mono fun _ h => .inr (.inl h)).trans <|
      (ok2.mono fun _ h => .inr (.inr (.inl h))).trans <| (ok3.mono fun _ h => h.elim).trans <|
      (ok4.mono fun _ h => .inr (.inr (.inr (.inl h)))).trans <|
      (ok5.mono fun _ h => h.elim).trans <| (ok6.mono fun _ h => .inl h).trans <|
      (ok7.mono fun _ h => .inr (.inr (.inr (.inr h)))).trans <|
      (ok8.mono fun _ h => .inr (.inr (.inr (.inr (.inr h))))).trans <|
      ok9.mono fun _ h => h.elim
  have act₃ : act u₃.slot.wave = st.slot.wave.execMask := by
    rw [ok3.wave.act, ok2.wave.act, ok1.wave.act, hok.wave.act, hp.act]
  have act₅ : act u₅.slot.wave = st.slot.wave.execMask := by
    rw [ok5.wave.act, ok4.wave.act, act₃]
  -- the counter and v1
  have s6₆ : u₆.slot.wave.readCell (.sgpr 6) = u₀.slot.wave.readCell (.sgpr 6) := by
    rw [ok6.wave.keep _ not_vgpr_sgpr (by simp) (by simp), ok5.wave.keep _ id (by simp) (by simp),
      ok4.wave.keep _ not_vgpr_sgpr (by simp) (by simp), ok3.wave.keep _ id (by simp) (by simp),
      ok2.wave.keep _ not_vgpr_sgpr (by simp) (by simp),
      ok1.wave.keep _ not_vgpr_sgpr (by simp) (by simp)]
  have s6₇' : u₇.slot.wave.readCell (.sgpr 6) = BitVec.ofNat 32 (k + 1) := by
    rw [s6₇, s6₆, hs6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  have s6₉ : u₉.slot.wave.readCell (.sgpr 6) = BitVec.ofNat 32 (k + 1) := by
    rw [ok9.wave.keep _ id (by simp) (by simp), ok8.wave.keep _ (by simp) (by simp) (by simp), s6₇']
  have s5₇ : u₇.slot.wave.readCell (.sgpr 5) = st.slot.wave.readCell (.sgpr 5) := by
    rw [ok7.wave.keep _ (by simp) (by simp) (by simp),
      ok6.wave.keep _ not_vgpr_sgpr (by simp) (by simp), ok5.wave.keep _ id (by simp) (by simp),
      ok4.wave.keep _ not_vgpr_sgpr (by simp) (by simp), ok3.wave.keep _ id (by simp) (by simp),
      ok2.wave.keep _ not_vgpr_sgpr (by simp) (by simp),
      ok1.wave.keep _ not_vgpr_sgpr (by simp) (by simp),
      hok.wave.keep _ (not_mod_sgpr (by decide)) (by simp) (by simp)]
  have scc : u₈.slot.wave.readScc =
      decide ((k + 1) < (st.slot.wave.readCell (.sgpr 5)).toNat) := by
    have hlt : BitVec.ofNat 32 (k + 1) < st.slot.wave.readCell (.sgpr 5) ↔
        k + 1 < (st.slot.wave.readCell (.sgpr 5)).toNat := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [scc₈, s6₇', s5₇]
    simp only [hlt]
  have v1₉ : ∀ l < 64, st.slot.wave.execMask.getLsbD l →
      u₉.slot.wave.readCell (.vgpr 1 l) = BitVec.ofNat 32 (4 * l + 256 * (k + 1)) := by
    intro l hl he
    rw [ok9.wave.keep _ id (by simp) (by simp), ok8.wave.keep _ (by simp) (by simp) (by simp),
      ok7.wave.keep _ (by simp) (by simp) (by simp), v1₆ l hl, act₅, ite_eq_left he,
      ok5.wave.keep _ id (by simp) (by simp), k4, hv1 l hl he]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  -- the memory
  have m4 : u₄.cu.mem.vm.mem = u₀.cu.mem.vm.mem := mem4.trans (mem3.trans (mem2.trans mem1))
  have m9 : u₉.cu.mem.vm.mem = u₅.cu.mem.vm.mem := mem9.trans (mem8.trans (mem7.trans mem6))
  have v2₃ : ∀ l < 64, st.slot.wave.execMask.getLsbD l → u₃.slot.wave.readCell (.vgpr 2 l) =
      wordAt st.cu.mem.vm.mem (sPair st.slot.wave 0 + 256 * k + 4 * l) := by
    intro l hl he
    rw [ok3.wave.keep _ id (by simp) (by simp),
      ok2.wave.keep _ (not_vgpr (by decide)) (by simp) (by simp), v2₁ l hl (by rw [e0]; exact he),
      x0]
    apply wordAt_congr
    intro i hi
    apply hrest
    rintro ⟨j, hj, l', hl', -, h1, h2⟩
    omega
  have v3₃ : ∀ l < 64, st.slot.wave.execMask.getLsbD l → u₃.slot.wave.readCell (.vgpr 3 l) =
      wordAt st.cu.mem.vm.mem (sPair st.slot.wave 2 + 256 * k + 4 * l) := by
    intro l hl he
    rw [ok3.wave.keep _ id (by simp) (by simp), v3₂ l hl (by rw [e1]; exact he), y1, mem1]
    apply wordAt_congr
    intro i hi
    apply hrest
    rintro ⟨j, hj, l', hl', -, h1, h2⟩
    omega
  have s4₃ : u₃.slot.wave.readCell (.sgpr 4) = st.slot.wave.readCell (.sgpr 4) := by
    rw [ok3.wave.keep _ id (by simp) (by simp), ok2.wave.keep _ not_vgpr_sgpr (by simp) (by simp),
      ok1.wave.keep _ not_vgpr_sgpr (by simp) (by simp),
      hok.wave.keep _ (not_mod_sgpr (by decide)) (by simp) (by simp)]
  have stored : ∀ j < k + 1, ∀ l < 64, st.slot.wave.execMask.getLsbD l →
      wordAt u₉.cu.mem.vm.mem (sPair st.slot.wave 2 + 256 * j + 4 * l) =
        yNew st.slot.wave st.cu.mem.vm.mem j l := by
    intro j hj l hl he
    rw [m9]
    by_cases hjk : j < k
    · rw [wordAt_congr (m' := u₄.cu.mem.vm.mem) (fun i hi => rest5 _ ?_), m4]
      · exact hst j hjk l hl he
      · rintro ⟨l', hl', -, h1, h2⟩
        rw [y4] at h1 h2
        omega
    · have hj' : j = k := by omega
      have h5 := st5 l hl (by rw [e4]; exact he)
      rw [y4] at h5
      rw [hj', h5, v4₄ l hl, act₃, ite_eq_left he, v2₃ l hl he, v3₃ l hl he, s4₃]
      rfl
  have rest : ∀ x, ¬ Written st.slot.wave (k + 1) x →
      u₉.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x := by
    intro x hx
    rw [m9, rest5 x ?_, m4]
    · exact hrest x fun ⟨j, hj, l, hl, he, h1, h2⟩ => hx ⟨j, by omega, l, hl, he, h1, h2⟩
    · rintro ⟨l, hl, he, h1, h2⟩
      rw [y4] at h1 h2
      exact hx ⟨k, by omega, l, hl, by rw [e4] at he; exact he, h1, h2⟩
  -- the branch
  have hpc9 := okAll.wave.pc
  cases hc : u₈.slot.wave.readScc
  · rw [hc] at scc
    have hn : ¬ (k + 1 < (st.slot.wave.readCell (.sgpr 5)).toNat) := by simpa using scc.symm
    have htr : trips st.slot.wave = k + 1 := by simp only [trips] at hk ⊢; omega
    refine ⟨u₉, path, .inr ⟨ex_exit (by rw [hpc9, hc]; rfl), ?_⟩⟩
    refine ⟨okAll.pc_eq (by rw [hpc9, hc]; rfl), by rw [htr]; exact s6₉, ?_, ?_⟩
    · rw [htr]; exact stored
    · rw [htr]; exact rest
  · rw [hc] at scc
    have hn : k + 1 < (st.slot.wave.readCell (.sgpr 5)).toNat := by simpa using scc.symm
    refine ⟨u₉, path, .inl ⟨by simp only [trips]; omega, okAll.pc_eq (by rw [hpc9, hc]; rfl),
      s6₉, v1₉, stored, rest⟩⟩

/-- The prologue: two steps from the entry to the head, no iteration done. -/
theorem prologue (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {st : State cfg}
    (hp : SPre b st) :
    ∃ u₁ u₂, (msaxpy b).sys (mach inp) ((msaxpy b).init (mach inp) st) = .next u₁ ∧
      (msaxpy b).exitTest (mach inp) u₁ = false ∧ (msaxpy b).sys (mach inp) u₁ = .next u₂ ∧
      Inv b st 0 u₂ := by
  have hpc : ((msaxpy b).init (mach inp) st).slot.wave.pc = b + BitVec.ofNat 64 (4 * 0) := by
    simp [Region.init, mregion, MachineWave.machine]
  obtain ⟨u₁, h1, ok1, mem1, v1₁⟩ := m_shl (inp := inp) hrel
    (st := (msaxpy b).init (mach inp) st) ⟨hp.ready.1, hp.ready.2, hp.ready.3⟩
    ⟨hp.idle.1, hp.idle.2⟩ ⟨hp.loaded.1, hp.loaded.2, hp.loaded.3⟩ hpc
  have p1 : u₁.slot.wave.pc = b + BitVec.ofNat 64 (4 * 1) := by rw [ok1.wave.pc, hpc, pc_add]
  obtain ⟨u₂, h2, ok2, mem2, s6₂⟩ := m_mov hrel ok1.wave.ready ok1.idle ok1.loaded p1
  have ok : MOk b st u₂ Mod (u₁.slot.wave.pc + BitVec.ofNat 64 (4 * 1)) :=
    MOk.of_setPc <| (ok1.mono fun _ h => .inl h).trans
      (ok2.mono fun _ h => .inr (.inr (.inr (.inr (.inl h)))))
  refine ⟨u₁, u₂, h1, ex_body (by decide) p1, h2, ⟨?_, ok.pc_eq ?_, ?_, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩⟩
  · simp only [trips]; omega
  · rw [ok.wave.pc, p1, pc_add]
  · rw [s6₂]; rfl
  · intro l hl he
    rw [ok2.wave.keep _ (by simp) (by simp) (by simp), v1₁ l hl]
    have ha : (act ((msaxpy b).init (mach inp) st).slot.wave).getLsbD l = true := by
      have : act ((msaxpy b).init (mach inp) st).slot.wave = act st.slot.wave := rfl
      rw [this, hp.act]; exact he
    have hv : ((msaxpy b).init (mach inp) st).slot.wave.readCell (.vgpr 0 l) =
        BitVec.ofNat 32 l := hp.v0 l hl he
    rw [ite_eq_left ha, hv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  · intro x _
    rw [mem2, mem1]
    rfl

/-- **`kernel_saxpy` on the wave machine.** From every machine state in `SPre b`, for inputs that
complete no wait counter, the machine region `msaxpy b` reaches its exit `b + 64` in `SPost`: the
`T = max 1 s5` slots of `y` hold `yNew` on the EXEC lanes, every other byte is the entry
memory's, `s6 = T`, and the frame is kept. -/
theorem saxpy_machine (hrel : ∀ k, inp.releases k = []) (b : BitVec 64) (st : State cfg)
    (hp : SPre b st) :
    ∃ u, (msaxpy b).Reach (mach inp) st (.exit u) ∧ SPost b st u := by
  obtain ⟨u₁, u₂, h1, e1, h2, hI⟩ := prologue hrel hp
  obtain ⟨u, hu, hq⟩ := total_loop_path (Q := SPost b st) (fun u => ∃ k, Inv b st k u)
    (fun u => trips st.slot.wave - (u.slot.wave.readCell (.sgpr 6)).toNat)
    (fun u ⟨_, hI⟩ => ex_body (by decide) hI.ok.wave.pc)
    (fun u ⟨k, hI⟩ => by
      obtain ⟨t, hpath, hpost⟩ := iter hrel hp hI
      refine ⟨t, hpath, ?_⟩
      rcases hpost with hI' | hx
      · refine .inl ⟨⟨k + 1, hI'⟩, ?_⟩
        have h1 := hI'.lt
        have h2 := hp.tripFit
        rw [hI.s6, hI'.s6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      · exact .inr hx)
    u₂ ⟨0, hI⟩
  have e0 : (msaxpy b).exitTest (mach inp) ((msaxpy b).init (mach inp) st) = false :=
    ex_body (k := 0) (by decide) (by simp [Region.init, mregion, MachineWave.machine])
  exact ⟨u, Reach.next e0 h1 (Reach.next e1 h2 hu), hq⟩

/-! ## Satisfiability -/

/-- Two data pages of `2^32` bytes at 0 (readable, writable) and one executable code page at
`2^33`. -/
def satLayout : Layout :=
  { runs := [{ base := 0, pages := 2, perm := {} },
      { base := 2 ^ 33, pages := 1, perm := { executable := true } }],
    pageBytes := 2 ^ 32, codePages := [2 ^ 33] }

/-- A dispatched wave with EXEC = lane 0 and `s3 = 1`: `x` at 0, `y` at `2^32`, one trip. -/
def satWave : WaveState cfg :=
  { (WaveState.dispatchRaw cfg default 0).writeCell (.sgpr 3) 1 with exec := 1 }

theorem satWave_sgpr (i : Nat) (hi : i < 6) :
    satWave.readCell (.sgpr i) = if i = 3 then 1 else 0 := by
  have h3 : (Cell.sgpr 3).InBounds cfg := by decide
  by_cases h : i = 3
  · subst h
    show ((WaveState.dispatchRaw cfg default 0).writeCell (.sgpr 3) 1).readCell (.sgpr 3) = _
    rw [WaveState.readCell_writeCell_self _ h3]
    rfl
  · show ((WaveState.dispatchRaw cfg default 0).writeCell (.sgpr 3) 1).readCell (.sgpr i) = _
    rw [WaveState.readCell_writeCell_ne _ (by simpa using Ne.symm h)]
    simp only [h, ↓reduceIte]
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 := by omega
    all_goals rfl

theorem satWave_ready : Ready satWave := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem satWave_exec : satWave.execMask = 1 := by decide

theorem satLayout_lines : CodeLines satLayout (2 ^ 33) 16 := by
  refine ⟨by decide, fun x hx hx' => ?_⟩
  simp only [lineOf] at hx hx'
  refine ⟨⟨{ base := 2 ^ 33, pages := 1, perm := { executable := true } }, ?_, rfl⟩, ?_⟩
  · have h1 : ¬ x < 2 * 2 ^ 32 := by omega
    have h2 : 2 ^ 33 ≤ x ∧ x < 2 ^ 33 + 2 ^ 32 := by omega
    simp [Layout.runOf?, satLayout, h1, h2]
  · have : x - x % 2 ^ 32 = 2 ^ 33 := by omega
    simp [Layout.isCode, Layout.pageOf, satLayout, this]

theorem satLayout_data {x : Nat} (hx : x < 2 * 2 ^ 32) (k : AccessKind) (hk : k ≠ .execute) :
    DataOk satLayout k x := by
  refine ⟨⟨{ base := 0, pages := 2, perm := {} }, by simp [Layout.runOf?, satLayout, hx], ?_⟩, ?_⟩
  · cases k <;> simp_all [Perm.allows]
  · have : x - x % 2 ^ 32 ≠ 2 ^ 33 := by omega
    simp [Layout.isCode, Layout.pageOf, satLayout, this]

/-- `SPre` is satisfiable: the code at `2^33` on an executable code page, `x` at 0 and `y` at
`2^32` on two readable and writable data pages, one trip, EXEC = lane 0. -/
theorem spre_sat : ∃ b st, SPre b st := by
  obtain ⟨st, hw, hidle, hl, -⟩ := mpre_sat (pre := fun w => w = satWave) (c₂ := #[])
    (b₁ := BitVec.ofNat 64 (2 ^ 33)) (b₂ := BitVec.ofNat 64 (2 ^ 33)) (c₁ := code) rfl rfl
    (by decide) (by decide) (.inr (by decide))
  refine ⟨BitVec.ofNat 64 (2 ^ 33), { st with cu := { st.cu with mem := { st.cu.mem with
    vm := { st.cu.mem.vm with layout := satLayout, script := fun _ => .complete } } } }, ?_⟩
  have hw' : st.slot.wave = satWave := hw
  have s0 := satWave_sgpr 0 (by decide)
  have s1 := satWave_sgpr 1 (by decide)
  have s2 := satWave_sgpr 2 (by decide)
  have s3 := satWave_sgpr 3 (by decide)
  have s5 := satWave_sgpr 5 (by decide)
  simp only [ite_true, ite_false, Nat.reduceEqDiff] at s0 s1 s2 s3 s5
  have hT : trips satWave = 1 := by simp [trips, s5]
  have hX : sPair satWave 0 = 0 := by simp [sPair, s0, s1]
  have hY : sPair satWave 2 = 2 ^ 32 := by simp [sPair, s2, s3]
  refine ⟨?_, ⟨hidle.1, hidle.2⟩, ⟨hl.fit, hl.words, satLayout_lines⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> simp only [hw']
  · exact satWave_ready
  · decide
  · decide
  · intro l hl' h
    rw [satWave_exec] at h
    have : l = 0 := by
      by_cases hne : l = 0
      · exact hne
      · simp [BitVec.getLsbD_one, hne] at h
    subst this
    rfl
  · rw [hT]; decide
  · rw [hT, hX]; decide
  · rw [hT, hY]; decide
  · rw [hT, hX, hY]; left; decide
  · intro x _ h
    rw [hT, hX] at h
    exact satLayout_data (by omega) .read (by decide)
  · intro x h₁ h₂
    rw [hT, hY] at h₂
    exact ⟨satLayout_data (by omega) .read (by decide), satLayout_data (by omega) .write (by decide)⟩

end RjIsa.Logic.Examples.Machine.Saxpy
