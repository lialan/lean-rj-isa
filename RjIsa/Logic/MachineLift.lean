-- SPDX-License-Identifier: MIT
import RjIsa.Logic.MachineWave
import RjIsa.Logic.WaveAlu

/-!
# Lifting straight-line ALU regions to the wave machine

An equivalence of two regions over the restricted issue machine
(`RjIsa.Logic.WaveAlu.aluMachine`: the issue step of plan §2.4 on plain ALU issues) gives one
over the wave machine of `RjIsa.Machine` (`RjIsa.Logic.MachineWave.machine`), where the code is
bytes in the memory image, fetched through the instruction cache and the address space
(`Equiv.lift`).

The machine side of a region (`mregion b n`): entered at `b`, left at `b + 4n`, the code argument
`()` (the code is the memory image). Its precondition (`MPre`):

* the issue-level precondition holds of the wave;
* `Idle`: no retained memory request and no sleep;
* `Loaded b code`: the code's words are the backing's little-endian bytes at `b` (`wordAt`), every
  byte of the 64-byte lines its fetch windows meet is in an executable page run and on a code page
  (`CodeLines`: a code-page read is an instruction fetch, which always completes), and the code
  with a 16-byte window margin fits below `2^64`.

The inputs complete no wait counter (`inp.releases k = []`), so no step of the region is spent on
anything but the issue. Nothing is assumed about the instruction cache: a fetch is served or
filled alike (`fetch_code`). `Equiv.liftRel` ("Wait-counter releases") drops the condition on the
inputs for regions whose steps do not depend on the wait counters (`WaitBlind`).

Each issue-level step `aluStep … = .next t` is one machine step (`machine_step_alu`): the machine
fetches the window at the PC (its first instruction is the issue-level window's,
`window_take`), issues it through `Step.issue` with the clocks the inputs stream
(`withClocks`), and leaves the wave `t`; the clocks do not move because a plain issue reads none.
`lift_run` carries a whole issue-level region run over (the relation: the issue-level state is
the machine's wave with the inputs' clocks, `withClocks inp st.cu.cursor st.slot.wave`), and
`Equiv.lift` the equivalence, for regions at two bases `b₁`, `b₂` (both codes in one memory
image, entered from the same machine state). `lift_run_mem` is `lift_run` with the memory
system: the machine run keeps the memory image, the page layout and the LDS (each step is
`step()`'s ALU path, which only installs the fetch's address space, `step_alu_mem`).
`mpre_sat` builds a machine state with both codes in
memory (`imageState`: one executable code page over the address space) from an issue-level state
that is not sleeping, so `MPre` is satisfiable when the two placements fit below `2^64` and do not
overlap.
-/

namespace RjIsa.Logic.MachineLift

open RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Logic.WavePilot RjIsa.Logic.WaveAlu

variable {c : WaveConfig}

/-! ## Code in memory -/

/-- The 64-byte instruction-cache line of an address. -/
def lineOf (a : Nat) : Nat := a - a % 64

/-- Every byte of the lines that the fetch windows of `n` words at `b` meet is in an executable
page run and on a code page; pages are not empty. -/
def CodeLines (L : Layout) (b n : Nat) : Prop :=
  0 < L.pageBytes ∧ ∀ x, lineOf b ≤ x → x < lineOf (b + 4 * n + 11) + 64 →
    (∃ r, L.runOf? x = some r ∧ r.perm.executable = true) ∧ L.isCode x = true

/-- The little-endian word at `a`. -/
def wordAt (m : Backing) (a : Nat) : BitVec 32 := BitVec.ofNat 32 (leValue (m.getN a 4))

/-- `code` is in the memory image at `b`, on code lines, with a 16-byte margin below `2^64`. -/
structure Loaded (b : BitVec 64) (code : Array (BitVec 32)) (st : State c) : Prop where
  fit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64
  words : ∀ k (h : k < code.size), wordAt st.cu.mem.vm.mem (b.toNat + 4 * k) = code[k]
  lines : CodeLines st.cu.mem.vm.layout b.toNat code.size

/-- Nothing but the issue is pending: no retained memory request, no sleep. -/
structure Idle (st : State c) : Prop where
  ret : st.slot.retained = none
  sleep : st.slot.wave.sleep.cycles = 0

/-! ## Fetch -/

theorem window_eq (vm : Vm) (pc : Nat) :
    window vm pc = (Array.range 4).map fun i => wordAt vm.mem (pc + 4 * i) := rfl

/-- A read of code pages is a fetch: it completes and changes only the fetch count. -/
theorem read_code (v : Vm) {a n : Nat} (k : AccessKind) (hn : n ≠ 0)
    (h1 : v.layout.isCode a = true) (h2 : v.layout.isCode (a + n - 1) = true) :
    v.read a n k = (.complete, v.mem.getN a n, { v with fetches := v.fetches + 1 }) := by
  have hn' : (n != 0) = true := by simpa using hn
  simp [Vm.read, hn', h1, h2]

/-- An executable run translates for execute up to the page end. -/
theorem translate_exec {L : Layout} {x : Nat} {r : PageRun} (hr : L.runOf? x = some r)
    (he : r.perm.executable = true) :
    L.translate x .execute = some (L.pageBytes - x % L.pageBytes) := by
  simp [Layout.translate, hr, Perm.allows, he]

/-- An execute transfer over code pages completes and keeps the layout. -/
theorem transferLoop_exec {L : Layout} (hp : 0 < L.pageBytes) (addr total off : Nat) :
    ∀ (fuel done : Nat) (v : Vm) (buf : Array (BitVec 8)), v.layout = L → total - done < fuel →
      (∀ x, addr + done ≤ x → x < addr + total →
        (∃ r, L.runOf? x = some r ∧ r.perm.executable = true) ∧ L.isCode x = true) →
      (Vm.transferLoop fuel v .execute addr total off done buf).1 = .complete ∧
        (Vm.transferLoop fuel v .execute addr total off done buf).2.2.2.layout = L
  | 0, _, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, done, v, buf, hl, hf, hx => by
    unfold Vm.transferLoop
    by_cases hd : total ≤ done
    · simp [hd, hl]
    · obtain ⟨⟨r, hr, he⟩, hc⟩ := hx (addr + done) (Nat.le_refl _) (by omega)
      have hmod : (addr + done) % L.pageBytes < L.pageBytes := Nat.mod_lt _ hp
      have htr : v.layout.translate (addr + done) .execute =
          some (L.pageBytes - (addr + done) % L.pageBytes) := by
        rw [hl]; exact translate_exec hr he
      have hch : min (total - done) (L.pageBytes - (addr + done) % L.pageBytes) ≠ 0 := by omega
      have hc1 : v.layout.isCode (addr + done) = true := by rw [hl]; exact hc
      have hc2 : v.layout.isCode (addr + done +
          min (total - done) (L.pageBytes - (addr + done) % L.pageBytes) - 1) = true := by
        rw [hl]; exact (hx _ (by omega) (by omega)).2
      have hrd := read_code v .execute hch hc1 hc2
      simp only [hd, ↓reduceIte, htr, hrd]
      have hw : (AccessKind.execute == AccessKind.write) = false := rfl
      have hcmp : (VmOutcome.complete != VmOutcome.complete) = false := rfl
      simp only [hw, hcmp, Bool.false_eq_true, ↓reduceIte]
      refine transferLoop_exec hp addr total off fuel _ _ _ hl ?_ ?_
      · omega
      · exact fun x h1 h2 => hx x (by omega) h2

/-- One chunk of a fetch on code lines: served or filled, the layout kept. -/
theorem fetchChunk_code {ic : ICache} {vm : Vm} (a n : Nat) (hp : 0 < vm.layout.pageBytes)
    (hfit : lineOf a + 64 ≤ 2 ^ 64)
    (hx : ∀ x, lineOf a ≤ x → x < lineOf a + 64 →
      (∃ r, vm.layout.runOf? x = some r ∧ r.perm.executable = true) ∧ vm.layout.isCode x = true) :
    ∃ ic' vm', fetchChunk ic vm a n = .ok (ic', vm') ∧ vm'.layout = vm.layout := by
  unfold fetchChunk
  have hl : a - a % ICache.lineBytes = lineOf a := rfl
  simp only [hl]
  by_cases hres : ic.resident (lineOf a) = true
  · exact ⟨ic, vm, by simp [hres], rfl⟩
  · obtain ⟨⟨r, hr, he⟩, -⟩ := hx (lineOf a) (Nat.le_refl _) (by omega)
    have htr := translate_exec hr he
    have hnm : ¬ ((ICache.lineBytes != 0) = true ∧ lineOf a + ICache.lineBytes > 2 ^ 64) := by
      simp only [ICache.lineBytes]
      omega
    obtain ⟨h1, h2⟩ := transferLoop_exec hp (lineOf a) ICache.lineBytes 0 (ICache.lineBytes + 1) 0
      vm (zeros ICache.lineBytes) rfl (by simp [ICache.lineBytes])
      (fun x h1 h2 => hx x (by omega) (by simpa [ICache.lineBytes] using h2))
    have htf : vm.transfer .execute (lineOf a) ICache.lineBytes 0 0 (zeros ICache.lineBytes) =
        Vm.transferLoop (ICache.lineBytes + 1) vm .execute (lineOf a) ICache.lineBytes 0 0
          (zeros ICache.lineBytes) := by
      unfold Vm.transfer
      split
      · rename_i h; exact absurd h (by simpa using hnm)
      · rfl
    refine ⟨ic.fill (lineOf a), _, ?_, h2⟩
    simp only [hres, Bool.false_eq_true, ↓reduceIte, htr, htf, h1]
    rfl

theorem chunks_lines (pc : Nat) :
    ∀ ch ∈ chunks pc, lineOf pc ≤ lineOf ch.1 ∧ lineOf ch.1 ≤ lineOf (pc + 15) := by
  intro ch hch
  unfold chunks at hch
  simp only [ICache.lineBytes] at hch
  by_cases h : pc % 64 + 16 ≤ 64
  · simp only [h, ↓reduceIte, List.mem_singleton] at hch
    subst hch
    simp only [lineOf]
    omega
  · simp only [h, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> simp only [lineOf] <;> omega

/-- A fetch whose lines are code lines succeeds, keeps the layout and the bytes, and reads the
window at the PC. -/
theorem fetch_code {ic : ICache} {vm : Vm} {pc lo hi : Nat} (hp : 0 < vm.layout.pageBytes)
    (hhi : hi ≤ 2 ^ 64)
    (hx : ∀ x, lo ≤ x → x < hi →
      (∃ r, vm.layout.runOf? x = some r ∧ r.perm.executable = true) ∧ vm.layout.isCode x = true)
    (hlo : lo ≤ lineOf pc) (hup : lineOf (pc + 15) + 64 ≤ hi) :
    ∃ ic' vm', fetch ic vm pc = .ok (window vm pc, ic', vm') ∧ vm'.layout = vm.layout ∧
      vm'.mem = vm.mem := by
  have hch : ∀ ch ∈ chunks pc, ∀ (ic : ICache) (v : Vm), v.layout = vm.layout →
      ∃ ic' v', fetchChunk ic v ch.1 ch.2 = .ok (ic', v') ∧ v'.layout = vm.layout := by
    intro ch hc ic v hv
    obtain ⟨h1, h2⟩ := chunks_lines pc ch hc
    obtain ⟨ic', v', hf, hl⟩ := fetchChunk_code (ic := ic) (vm := v) ch.1 ch.2
      (by rw [hv]; exact hp) (by omega)
      (fun x hx1 hx2 => by rw [hv]; exact hx x (by omega) (by omega))
    exact ⟨ic', v', hf, hl.trans hv⟩
  have hfold : ∀ (L : List (Nat × Nat)), (∀ ch ∈ L, ∀ (ic : ICache) (v : Vm),
      v.layout = vm.layout → ∃ ic' v', fetchChunk ic v ch.1 ch.2 = .ok (ic', v') ∧
        v'.layout = vm.layout) → ∀ (ic : ICache) (v : Vm), v.layout = vm.layout →
      ∃ ic' v', L.foldlM (fun (acc : ICache × Vm) (ch : Nat × Nat) =>
        fetchChunk acc.1 acc.2 ch.1 ch.2) (ic, v) = .ok (ic', v') ∧ v'.layout = vm.layout := by
    intro L
    induction L with
    | nil => intro _ ic v hv; exact ⟨ic, v, rfl, hv⟩
    | cons ch L ih =>
      intro hL ic v hv
      obtain ⟨ic1, v1, h1, hl1⟩ := hL ch (List.mem_cons_self ..) ic v hv
      obtain ⟨ic2, v2, h2, hl2⟩ :=
        ih (fun ch' hc' => hL ch' (List.mem_cons_of_mem _ hc')) ic1 v1 hl1
      refine ⟨ic2, v2, ?_, hl2⟩
      simp only [List.foldlM_cons, h1]
      exact h2
  obtain ⟨ic', vm', hf, hl⟩ := hfold (chunks pc) hch ic vm rfl
  have hfe : fetch ic vm pc = .ok (window vm' pc, ic', vm') := by
    unfold fetch
    rw [hf]
  obtain ⟨hm, hw⟩ := fetch_mem hfe
  exact ⟨ic', vm', by rw [hfe, ← hw], hl, hm⟩

/-- The first `n ≤ 4` words of the window at `b + 4k` are the code's from word `k`. -/
theorem window_take {m : Backing} {vm : Vm} (hm : vm.mem = m) {b k n : Nat}
    {code : Array (BitVec 32)}
    (hw : ∀ j (h : j < code.size), wordAt m (b + 4 * j) = code[j])
    (hn : n ≤ 4) (hk : n ≤ code.size - k) :
    (window vm (b + 4 * k)).toList.take n = (code.extract k code.size).toList.take n := by
  apply List.ext_getElem
  · simp [window_eq]; omega
  · intro j h1 h2
    simp only [List.length_take, Array.length_toList, window_eq, Array.size_map,
      Array.size_range] at h1
    simp only [List.getElem_take, Array.getElem_toList, window_eq, Array.getElem_map,
      Array.getElem_range, Array.getElem_extract, hm]
    rw [show b + 4 * k + 4 * j = b + 4 * (k + j) by omega]
    exact hw (k + j) (by omega)

/-! ## One machine step -/

variable {table : Nat → Option Cdna4.Form} {inp : Inputs}

theorem withClocks_pc (k : EnvCursor) (w : WaveState c) : (withClocks inp k w).pc = w.pc := rfl

theorem issuable_withClocks (k : EnvCursor) (w : WaveState c) :
    RjIsa.Step.issuable (withClocks inp k w) = RjIsa.Step.issuable w := rfl

/-- A wave whose clocks are already the inputs' at the cursor. -/
theorem withClocks_self {k : EnvCursor} {t : WaveState c}
    (h1 : t.cu.shaderCycles = inp.env.shaderCycles k.shaderCycles)
    (h2 : t.cu.realtime = inp.env.realtime k.realtime) : withClocks inp k t = t := by
  simp only [withClocks, ← h1, ← h2]

/-- The ALU path of `step()` moves the clock cursor by the reads and installs the fetch's address
space. -/
theorem step_alu_cu {st : State c} {w : Array (BitVec 32)} {ic : ICache} {vm : Vm}
    {i : Decode.DecodedInst} {n : Nat} {t : WaveState c} {fx : Effects} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = false)
    (ha : aluIssue c w (withClocks inp st.cu.cursor st.slot.wave) table = .done t fx al)
    (hcr : RjIsa.Step.clockReads fx.events = (0, 0)) :
    (step table inp st).1.cu.cursor = st.cu.cursor ∧ (step table inp st).1.cu.mem.vm = vm := by
  rw [step_issue hh hrel hret hrun hp hsl]
  simp only [issue, hf, hd, hm, Bool.false_eq_true, ↓reduceIte, ha, hcr, Nat.add_zero]
  refine ⟨?_, ?_⟩ <;> first | trivial | rfl

/-- A plain ALU issue at the fetched window is one machine step. -/
theorem machine_step_alu (b : BitVec 64) {st : State c} {s t : WaveState c}
    {w w' : Array (BitVec 32)} {ic : ICache} {vm : Vm} {i : Decode.DecodedInst} {n : Nat}
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w', ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hw : w'.toList.take n = w.toList.take n)
    (ha : aluStep c table w s = .next t) :
    ∃ u, (MachineWave.machine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧ u.cu.mem.vm = vm := by
  obtain ⟨hn, hpl⟩ := aluStep_next ha
  obtain ⟨⟨i', n', hd', hm⟩, hcr, hsl, hsc, hrt⟩ := plainIssue_iff hpl
  rw [hd] at hd'
  cases hd'
  have hd'' : Decode.decodeWindow w' = .ok (i, n) := Decode.decodeWindow_congr hd hw
  have hiw : RjIsa.Step.issue c w' s table = RjIsa.Step.issue c w s table := by
    simp only [RjIsa.Step.issue, hd'', hd]
  have hn' : issueStep c table w' s = .next t := by
    unfold issueStep at hn ⊢
    rw [hiw]
    exact hn
  obtain ⟨fx, al, hi, hc, hhalt, htr, hiss'⟩ := MachineWave.issueStep_done hn'
  have hcr' := hcr t fx al (hiw ▸ hi)
  have hiss0 : RjIsa.Step.issuable st.slot.wave = true := by
    rw [← issuable_withClocks (inp := inp) st.cu.cursor, hs]; exact hiss
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss0; exact hiss0.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss0
    exact hiss0.2
  have hh : st.slot.wave.isHalted = false := isHalted_of_issuable hiss0
  have ha' : aluIssue c w' (withClocks inp st.cu.cursor st.slot.wave) table = .done t fx al := by
    rw [hs]; exact aluIssue_of_done hi
  obtain ⟨h1, h2, h3, h4⟩ :=
    step_alu hh hrel hidle.ret hrun hp hidle.sleep hf hd'' hm ha' hc hhalt
  obtain ⟨h5, h6⟩ := step_alu_cu hh hrel hidle.ret hrun hp hidle.sleep hf hd'' hm ha' hcr'
  refine ⟨(step table inp st).1, ?_, ?_, ⟨h3, ?_⟩, h6⟩
  · rw [MachineWave.machine_step, MachineWave.toLogic_of_snd h2]
    rw [htr, Nat.add_zero] at h4
    exact MachineWave.toLogic_live h4 (by rw [h1]; exact MachineWave.runnable_of_issuable hiss')
  · rw [h1, h5]
    refine withClocks_self ?_ ?_
    · rw [hsc, ← hs]; rfl
    · rw [hrt, ← hs]; rfl
  · rw [h1, hsl, ← hs]; exact hidle.sleep

/-! ## Region runs -/

/-- The machine region of `n` code words at `b`: entered at `b`, left at `b + 4n`; the code is
the memory image. -/
def mregion (b : BitVec 64) (n : Nat) (pre : State c → Prop) : Region Unit (State c) (BitVec 64) :=
  { code := (), base := b, entry := b, exits := [b + BitVec.ofNat 64 (4 * n)], pre }

/-- The issue-level region's PC arithmetic: a fetched word is at `b + 4k` below the code's end. -/
theorem fetch_pc {b pc : BitVec 64} {code w : Array (BitVec 32)}
    (hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64) (h : Wave.fetch b code pc = some w) :
    ∃ k, k < code.size ∧ pc.toNat = b.toNat + 4 * k ∧ w = code.extract k code.size := by
  unfold Wave.fetch at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    refine ⟨(pc - b).toNat / 4, hc.2, ?_, rfl⟩
    have h1 := hc.1
    have h2 : (pc - b).toNat = (2 ^ 64 - b.toNat + pc.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
    have h3 := pc.isLt
    have h4 := b.isLt
    have h5 := hc.2
    omega
  · cases h

theorem lineOf_mono {a b : Nat} (h : a ≤ b) : lineOf a ≤ lineOf b := by
  simp only [lineOf]; omega

/-- The machine fetch at a word of loaded code. -/
theorem fetch_loaded {b : BitVec 64} {code : Array (BitVec 32)} {st : State c}
    (hl : Loaded b code st) {k : Nat} (hk : k < code.size) :
    ∃ ic' vm', fetch st.cu.icache st.cu.mem.vm (b.toNat + 4 * k) =
        .ok (window st.cu.mem.vm (b.toNat + 4 * k), ic', vm') ∧
      vm'.layout = st.cu.mem.vm.layout ∧ vm'.mem = st.cu.mem.vm.mem := by
  have hf := hl.fit
  refine fetch_code hl.lines.1 (lo := lineOf b.toNat)
    (hi := lineOf (b.toNat + 4 * code.size + 11) + 64) ?_ hl.lines.2 (lineOf_mono (by omega)) ?_
  · simp only [lineOf]; omega
  · have := lineOf_mono (a := b.toNat + 4 * k + 15) (b := b.toNat + 4 * code.size + 11) (by omega)
    omega

/-- Loaded code stays loaded when the layout and the bytes stay. -/
theorem Loaded.of_vm {b : BitVec 64} {code : Array (BitVec 32)} {st u : State c}
    (h : Loaded b code st) (hl : u.cu.mem.vm.layout = st.cu.mem.vm.layout)
    (hm : u.cu.mem.vm.mem = st.cu.mem.vm.mem) : Loaded b code u :=
  ⟨h.fit, fun k hk => by rw [hm]; exact h.words k hk, by rw [hl]; exact h.lines⟩

/-- One issue-level step of a loaded region is one machine step. -/
theorem machine_step_region (hrel : ∀ k, inp.releases k = [])
    {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c} {st : State c}
    (hst : (aluMachine c table).step b code s = .next t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (MachineWave.machine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧ Loaded b code u ∧
      RjIsa.Step.issuable t = true ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem := by
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at hst
  split at hst
  · rename_i w hw
    obtain ⟨k, hk, hpc, rfl⟩ := fetch_pc hl.fit hw
    obtain ⟨hn, hpl⟩ := aluStep_next hst
    obtain ⟨⟨i, n, hd, -⟩, -⟩ := plainIssue_iff hpl
    obtain ⟨-, -, -, -, -, -, hiss'⟩ := MachineWave.issueStep_done hn
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← withClocks_pc (inp := inp) st.cu.cursor, hs]; exact hpc
    obtain ⟨ic', vm', hf, hly, hmm⟩ := fetch_loaded hl hk
    rw [← hpc'] at hf
    have hdc := Decode.decode_consumed (Decode.decode_eq_some.mpr hd)
    have hsz : (code.extract k code.size).size = code.size - k := by simp
    have hw' := window_take (b := b.toNat) (k := k) (n := n) rfl hl.words
      (by have := hdc.2.1; simp only [Decode.maxWords] at this; omega) (by omega)
    rw [← hpc'] at hw'
    obtain ⟨u, h1, h2, h3, h4⟩ := machine_step_alu b hs hiss (hrel _) hidle hf hd hw' hst
    exact ⟨u, h1, h2, h3, hl.of_vm (by rw [h4]; exact hly) (by rw [h4]; exact hmm), hiss',
      by rw [h4]; exact hly, by rw [h4]; exact hmm⟩
  · cases hst

/-- **Lifting a region run.** An issue-level run of a loaded region of plain ALU issues to its
exit is a machine run of the region to an exit whose wave, with the inputs' clocks, is the
issue-level exit state. -/
theorem lift_run (hrel : ∀ k, inp.releases k = []) {pre : WaveState c → Prop}
    {P : State c → Prop} {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (fuel : Nat) {s t : WaveState c} {st : State c},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine c table))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine c table)) fuel s = .exit t →
      withClocks inp st.cu.cursor st.slot.wave = s → RjIsa.Step.issuable s = true →
      Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (MachineWave.machine c table inp))
          ((mregion b code.size P).exitTest (MachineWave.machine c table inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h hs _ _ _
    have hex : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · simp [run, he] at h
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩
  | succ fuel ih =>
    intro s t st h hs hiss hidle hl
    have hex : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · rw [run_of_not_ex he, runPlus_succ] at h
      obtain ⟨s', hst, hr⟩ := Logic.Step.then_exit h
      obtain ⟨u, h1, h2, h3, h4, h5, -, -⟩ := machine_step_region hrel hst hs hiss hidle hl
      obtain ⟨v, hv, hvt⟩ := ih hr h2 h5 h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩

/-! ## The memory system across a lifted run -/

/-- A `next` of the machine is the state `step()` left. -/
theorem toLogic_next {st u : State c} {r : State c × Status}
    (h : MachineWave.toLogic st r = .next u) : u = r.1 := by
  obtain ⟨v, s⟩ := r
  cases s with
  | live =>
    simp only [MachineWave.toLogic] at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h
  | halted => cases h
  | cancelled f => cases f <;> cases h
  | gap g => cases h

/-- The ALU path of `step()` keeps the memory system but the address space, which is the
fetch's. -/
theorem step_alu_mem {st : State c} {w : Array (BitVec 32)} {ic : ICache} {vm : Vm}
    {i : Decode.DecodedInst} {n : Nat} {t : WaveState c} {fx : Effects} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = false)
    (ha : aluIssue c w (withClocks inp st.cu.cursor st.slot.wave) table = .done t fx al) :
    (step table inp st).1.cu.mem = { st.cu.mem with vm } := by
  rw [step_issue hh hrel hret hrun hp hsl]
  simp only [issue, hf, hd, hm, Bool.false_eq_true, ↓reduceIte, ha]

/-- The machine step of `machine_step_alu` keeps the memory system but the address space, which
is the fetch's. -/
theorem machine_step_alu_mem (b : BitVec 64) {st : State c} {s t : WaveState c}
    {w w' : Array (BitVec 32)} {ic : ICache} {vm : Vm} {i : Decode.DecodedInst} {n : Nat}
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w', ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hw : w'.toList.take n = w.toList.take n)
    (ha : aluStep c table w s = .next t) {u : State c}
    (hu : (MachineWave.machine c table inp).step b () st = .next u) :
    u.cu.mem = { st.cu.mem with vm } := by
  obtain ⟨hn, hpl⟩ := aluStep_next ha
  obtain ⟨⟨i', n', hd', hm⟩, -⟩ := plainIssue_iff hpl
  rw [hd] at hd'
  cases hd'
  have hd'' : Decode.decodeWindow w' = .ok (i, n) := Decode.decodeWindow_congr hd hw
  have hiw : RjIsa.Step.issue c w' s table = RjIsa.Step.issue c w s table := by
    simp only [RjIsa.Step.issue, hd'', hd]
  have hn' : issueStep c table w' s = .next t := by
    unfold issueStep at hn ⊢
    rw [hiw]
    exact hn
  obtain ⟨fx, al, hi, -⟩ := MachineWave.issueStep_done hn'
  have hiss0 : RjIsa.Step.issuable st.slot.wave = true := by
    rw [← issuable_withClocks (inp := inp) st.cu.cursor, hs]; exact hiss
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss0; exact hiss0.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss0
    exact hiss0.2
  have hh : st.slot.wave.isHalted = false := isHalted_of_issuable hiss0
  have ha' : aluIssue c w' (withClocks inp st.cu.cursor st.slot.wave) table = .done t fx al := by
    rw [hs]; exact aluIssue_of_done hi
  rw [MachineWave.machine_step] at hu
  rw [toLogic_next hu]
  exact step_alu_mem hh hrel hidle.ret hrun hp hidle.sleep hf hd'' hm ha'

/-- The machine step of `machine_step_region` keeps the LDS. -/
theorem machine_step_region_lds (hrel : ∀ k, inp.releases k = [])
    {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c} {st : State c}
    (hst : (aluMachine c table).step b code s = .next t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) {u : State c}
    (hu : (MachineWave.machine c table inp).step b () st = .next u) :
    u.cu.mem.lds = st.cu.mem.lds := by
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at hst
  split at hst
  · rename_i w hw
    obtain ⟨k, hk, hpc, rfl⟩ := fetch_pc hl.fit hw
    obtain ⟨-, hpl⟩ := aluStep_next hst
    obtain ⟨⟨i, n, hd, -⟩, -⟩ := plainIssue_iff hpl
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← withClocks_pc (inp := inp) st.cu.cursor, hs]; exact hpc
    obtain ⟨ic', vm', hf, -, -⟩ := fetch_loaded hl hk
    rw [← hpc'] at hf
    have hdc := Decode.decode_consumed (Decode.decode_eq_some.mpr hd)
    have hsz : (code.extract k code.size).size = code.size - k := by simp
    have hw' := window_take (b := b.toNat) (k := k) (n := n) rfl hl.words
      (by have := hdc.2.1; simp only [Decode.maxWords] at this; omega) (by omega)
    rw [← hpc'] at hw'
    rw [machine_step_alu_mem b hs hiss (hrel _) hidle hf hd hw' hst hu]
  · cases hst

/-- **Lifting a region run, with the memory system.** `lift_run`, and the machine run keeps the
memory image, the layout and the LDS: a plain ALU issue writes no memory, and its fetches change
only the instruction cache and the address space's fetch count. -/
theorem lift_run_mem (hrel : ∀ k, inp.releases k = []) {pre : WaveState c → Prop}
    {P : State c → Prop} {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (fuel : Nat) {s t : WaveState c} {st : State c},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine c table))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine c table)) fuel s = .exit t →
      withClocks inp st.cu.cursor st.slot.wave = s → RjIsa.Step.issuable s = true →
      Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (MachineWave.machine c table inp))
          ((mregion b code.size P).exitTest (MachineWave.machine c table inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = t ∧ u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
        u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ u.cu.mem.lds = st.cu.mem.lds := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h hs _ _ _
    have hex : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · simp [run, he] at h
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs, rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro s t st h hs hiss hidle hl
    have hex : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      rw [← hs]; rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · rw [run_of_not_ex he, runPlus_succ] at h
      obtain ⟨s', hst, hr⟩ := Logic.Step.then_exit h
      obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := machine_step_region hrel hst hs hiss hidle hl
      have h8 := machine_step_region_lds hrel hst hs hiss hidle hl h1
      obtain ⟨v, hv, hvt, hm, hly, hlds⟩ := ih hr h2 h5 h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt, hm.trans h7, hly.trans h6,
        hlds.trans h8⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs, rfl, rfl, rfl⟩

/-! ## Equivalence -/

/-- The machine precondition of two lifted regions: the issue-level precondition of the wave,
nothing pending, and both codes loaded. -/
def MPre (pre : WaveState c → Prop) (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64)
    (c₂ : Array (BitVec 32)) (st : State c) : Prop :=
  pre st.slot.wave ∧ Idle st ∧ Loaded b₁ c₁ st ∧ Loaded b₂ c₂ st

/-- The machine observation: the issue-level observation of the wave. -/
def mobs {Ω : Type} (obs : WaveState c → Ω → Prop) (st : State c) (ω : Ω) : Prop :=
  obs st.slot.wave ω

/-- Entering a machine region only sets the wave's PC. -/
theorem init_withClocks (b : BitVec 64) (n : Nat) (P : State c → Prop) (st : State c) :
    withClocks inp ((mregion b n P).init (MachineWave.machine c table inp) st).cu.cursor
        ((mregion b n P).init (MachineWave.machine c table inp) st).slot.wave =
      { withClocks inp st.cu.cursor st.slot.wave with pc := b } := rfl

/-- **Lifting an equivalence.** An equivalence of two regions of plain ALU issues over the
restricted issue machine, at bases `b₁` and `b₂`, is an equivalence of the two regions over the
wave machine with both codes in memory, under `MPre`, for inputs that complete no wait counter.
The issue-level precondition and observation must not depend on the CU clock view the inputs
set (`withClocks`). -/
theorem Equiv.lift {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    (hrel : ∀ k, inp.releases k = [])
    (hpre : ∀ k w, pre w → pre (withClocks inp k w))
    (hiss : ∀ w, pre w → RjIsa.Step.issuable w = true)
    (hobs : ∀ k w ω, obs (withClocks inp k w) ω ↔ obs w ω)
    (hsat : ∃ st, MPre pre b₁ c₁ b₂ c₂ st)
    (h : Equiv (aluMachine c table) pre obs (Wave.Region.ofRange b₁ c₁ pre)
      (Wave.Region.ofRange b₂ c₂ pre)) :
    Equiv (MachineWave.machine c table inp) (MPre pre b₁ c₁ b₂ c₂) (mobs obs)
      (mregion b₁ c₁.size (MPre pre b₁ c₁ b₂ c₂)) (mregion b₂ c₂.size (MPre pre b₁ c₁ b₂ c₂)) := by
  refine ⟨hsat, fun st hst => ?_⟩
  obtain ⟨hp, hidle, hl₁, hl₂⟩ := hst
  have hw := hpre st.cu.cursor _ hp
  obtain ⟨t₁, t₂, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ho⟩ := h.2 _ hw
  obtain ⟨u₁, r₁, e₁⟩ := lift_run hrel (P := MPre pre b₁ c₁ b₂ c₂) n₁ h₁
    (init_withClocks b₁ c₁.size _ st) (by have h := hiss _ hw; exact h) ⟨hidle.1, hidle.2⟩
    (hl₁.of_vm rfl rfl)
  obtain ⟨u₂, r₂, e₂⟩ := lift_run hrel (P := MPre pre b₁ c₁ b₂ c₂) n₂ h₂
    (init_withClocks b₂ c₂.size _ st) (by have h := hiss _ hw; exact h) ⟨hidle.1, hidle.2⟩
    (hl₂.of_vm rfl rfl)
  refine ⟨u₁, u₂, r₁, r₂, fun ω => ?_⟩
  simp only [mobs]
  rw [← hobs u₁.cu.cursor u₁.slot.wave ω, e₁, ← hobs u₂.cu.cursor u₂.slot.wave ω, e₂]
  exact ho ω

/-! ## Wait-counter releases

Inputs that complete wait counters (`inp.releases k ≠ []`: memory operations outside the machine
finishing) are allowed by `Equiv.liftRel`, the variant of `Equiv.lift` for any inputs (issue log
P112). `step()` folds the step's completions over the wave first (`releaseCounter`). A RUNNING
wave does not stall on them: a completion only decrements a counter (`releaseCounter_running`;
at zero the byte wraps to 255, `WaitCounters.decrement`), and the wave issues in the same step
(`step_issue_rel`). The step is then the step without completions from the wave with the
decremented counters (`machine_step_rel`). The machine stutters (steps without an issue) only
when the wave waits: in WAITCNT, `vmRetry` with a retained request, or asleep. A region of plain
ALU issues entered `Idle` with a RUNNING wave never reaches any of these. So the lift needs only
that the region's issue-level steps do not depend on the wait counters (`WaitBlind`): on the
states of an invariant `I`, closed under the steps and under a change of the counters, a step
from the state with other counters is the step with those counters. The relation of a lifted
run is the issue-level state up to the wait counters (`lift_run_rel`). The observation and the
precondition must not read the counters either.

Each step of a lifted region run is still exactly one machine step, so the machine run has as
many steps as the issue-level run whatever the inputs complete. -/

/-- The inputs without wait-counter completions. -/
def quiet (inp : Inputs) : Inputs := { inp with releases := fun _ => [] }

/-- The wave after the inputs' completions of `st`'s step. -/
def relWave (inp : Inputs) (st : State c) : WaveState c :=
  (inp.releases st.cu.steps).foldl releaseCounter st.slot.wave

/-- `st` with the wave after the completions of its step. -/
def relState (inp : Inputs) (st : State c) : State c :=
  { st with slot := { st.slot with wave := relWave inp st } }

/-- A completion on a RUNNING wave only decrements its counter. -/
theorem releaseCounter_running {s : WaveState c} (h : s.run = .running) (t : WaitCounterType) :
    releaseCounter s t = { s with wait := s.wait.decrement t } := by
  have h1 : (s.run == RunState.waitcnt) = false := by rw [h]; rfl
  have h2 : (s.run == RunState.ending) = false := by rw [h]; rfl
  simp only [releaseCounter, h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem foldl_releaseCounter {s : WaveState c} (h : s.run = .running) (L : List WaitCounterType) :
    L.foldl releaseCounter s = { s with wait := L.foldl WaitCounters.decrement s.wait } := by
  induction L generalizing s with
  | nil => rfl
  | cons t L ih =>
    rw [List.foldl_cons, releaseCounter_running h, ih (s := { s with wait := s.wait.decrement t }) h]
    rfl

theorem relWave_eq {st : State c} (h : st.slot.wave.run = .running) :
    relWave inp st = { st.slot.wave with
      wait := (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait } :=
  foldl_releaseCounter h _

/-- The step of a wave that can issue, whatever the inputs complete: the issue on the wave after
the completions. -/
theorem step_issue_rel {st : State c} (hh : st.slot.wave.isHalted = false)
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0) :
    step table inp st =
      match issue table inp st.cu.steps (relState inp st).slot
          { st.cu with steps := st.cu.steps + 1, cycle := st.cu.cycle + 1 } with
      | .error g => (st, .gap g)
      | .ok (sl, cu, s) => ({ slot := sl, cu }, s) := by
  have e := relWave_eq (inp := inp) hrun
  obtain ⟨⟨w, r, can, obs⟩, cu⟩ := st
  dsimp only at hh hret hrun hp hsl e
  subst hret
  generalize (inp.releases cu.steps).foldl WaitCounters.decrement w.wait = x at e
  have hh' : ({ w with wait := x } : WaveState c).isHalted = false := hh
  have hp' : ({ w with wait := x } : WaveState c).debugPaused = false := hp
  have hsl' : ({ w with wait := x } : WaveState c).sleep.cycles = 0 := hsl
  have hrun' : ({ w with wait := x } : WaveState c).run = .running := hrun
  have hu : updateWave (inp.barrier cu.steps) { w with wait := x } = { w with wait := x } := by
    simp [updateWave, hrun]
  have hf : (inp.releases cu.steps).foldl releaseCounter w = { w with wait := x } := e
  generalize ({ w with wait := x } : WaveState c) = W at hh' hp' hsl' hrun' hu hf
  simp only [step, relState, relWave, hh, hf, hh', Bool.false_eq_true, ↓reduceIte, tick,
    Status.isLive, Bool.not_true, hu, hrun', hp', hsl', beq_self_eq_true,
    Bool.not_false, Bool.and_self, bne_self_eq_false]
  rfl

/-- The issue reads the inputs' clock streams only. -/
theorem issue_quiet (n : Nat) (sl : Slot c) (cu : Cu) :
    issue table (quiet inp) n sl cu = issue table inp n sl cu := rfl

/-- `toLogic` reads the state a step started from only for a gap and the trap-entry count. -/
theorem toLogic_next_congr {st st' u : State c} (ho : st'.slot.obs = st.slot.obs)
    {r : State c × Status} (h : MachineWave.toLogic st' r = .next u) :
    MachineWave.toLogic st r = .next u := by
  obtain ⟨v, s⟩ := r
  rcases s with _ | _ | f | g
  · simp only [MachineWave.toLogic, ho] at h ⊢
    exact h
  · cases h
  · cases f <;> cases h
  · cases h

/-- A machine step of a wave that can issue, with completions: the step without completions from
the wave with the decremented counters. -/
theorem machine_step_rel {st u : State c} {b : BitVec 64} (hh : st.slot.wave.isHalted = false)
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (h : (MachineWave.machine c table (quiet inp)).step b () (relState inp st) = .next u) :
    (MachineWave.machine c table inp).step b () st = .next u := by
  have e := relWave_eq (inp := inp) hrun
  have hh' : (relState inp st).slot.wave.isHalted = false := by
    show (relWave inp st).isHalted = false; rw [e]; exact hh
  have hrun' : (relState inp st).slot.wave.run = .running := by
    show (relWave inp st).run = .running; rw [e]; exact hrun
  have hp' : (relState inp st).slot.wave.debugPaused = false := by
    show (relWave inp st).debugPaused = false; rw [e]; exact hp
  have hsl' : (relState inp st).slot.wave.sleep.cycles = 0 := by
    show (relWave inp st).sleep.cycles = 0; rw [e]; exact hsl
  rw [MachineWave.machine_step] at h ⊢
  rw [step_issue_rel hh hret hrun hp hsl]
  rw [step_issue (inp := quiet inp) (st := relState inp st) hh' rfl hret hrun' hp' hsl',
    issue_quiet] at h
  split at h
  · cases h
  · rename_i sl cu s heq
    have heq' : issue table inp st.cu.steps (relState inp st).slot
        { st.cu with steps := st.cu.steps + 1, cycle := st.cu.cycle + 1 } = .ok (sl, cu, s) := heq
    rw [heq']
    show MachineWave.toLogic st ({ slot := sl, cu := cu }, s) = _
    exact toLogic_next_congr (st := st) (st' := relState inp st) rfl h

/-- The issue-level steps of the region `code` at `b` do not depend on the wait counters on the
states of `I`: `I` is closed under a change of the counters and under the steps, and a step from
a state of `I` with other counters is the step with those counters. -/
structure WaitBlind (table : Nat → Option Cdna4.Form) (b : BitVec 64) (code : Array (BitVec 32))
    (I : WaveState c → Prop) : Prop where
  wait : ∀ s x, I s → I { s with wait := x }
  step : ∀ s t, I s → (aluMachine c table).step b code s = .next t → I t
  comm : ∀ s t x, I s → (aluMachine c table).step b code s = .next t →
    (aluMachine c table).step b code { s with wait := x } = .next { t with wait := x }

theorem applyWrite_wait (s : WaveState c) (x : WaitCounters) (w : Write) :
    applyWrite { s with wait := x } w = { applyWrite s w with wait := x } := by
  cases w with
  | bits y m v => cases y <;> rfl
  | error e => rfl
  | clearError => rfl

theorem applyWrites_wait (s : WaveState c) (x : WaitCounters) (ws : List Write) :
    applyWrites { s with wait := x } ws = { applyWrites s ws with wait := x } := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    show applyWrites (applyWrite { s with wait := x } w) ws =
      { applyWrites (applyWrite s w) ws with wait := x }
    rw [applyWrite_wait]
    exact ih _

/-- A plain ALU issue's post-state does not read the wait counters. -/
theorem issuePost_wait (s : WaveState c) (x : WaitCounters) (ws : List Write) (n : Nat) :
    issuePost { s with wait := x } ws n = { issuePost s ws n with wait := x } := by
  have h : issuePre { s with wait := x } = { issuePre s with wait := x } := rfl
  unfold issuePost
  rw [h, applyWrites_wait]
  rfl

/-- The issue-level fetch of a region returns a suffix of its code. -/
theorem fetch_extract {b pc : BitVec 64} {code w : Array (BitVec 32)}
    (h : Wave.fetch b code pc = some w) : ∃ k, k < code.size ∧ w = code.extract k code.size := by
  unfold Wave.fetch at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    exact ⟨_, hc.2, rfl⟩
  · cases h

/-- The issue-level step of a region at a state whose fetch fails is a gap. -/
theorem aluStep_fetch {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c}
    (h : (aluMachine c table).step b code s = .next t) :
    ∃ w, Wave.fetch b code s.pc = some w ∧ aluStep c table w s = .next t := by
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at h
  split at h
  · rename_i w hw
    exact ⟨w, hw, h⟩
  · cases h

/-- One issue-level step of a loaded region is one machine step whatever the inputs complete, up
to the wait counters. -/
theorem machine_step_region_rel {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c}
    {st : State c} (hst : ∀ x, (aluMachine c table).step b code { s with wait := x } =
      .next { t with wait := x })
    (hs : withClocks inp st.cu.cursor st.slot.wave = { s with wait := st.slot.wave.wait })
    (hiss : RjIsa.Step.issuable s = true) (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (MachineWave.machine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = { t with wait := u.slot.wave.wait } ∧ Idle u ∧
      Loaded b code u ∧ RjIsa.Step.issuable t = true := by
  have hiss0 : RjIsa.Step.issuable st.slot.wave = true := by
    rw [← issuable_withClocks (inp := inp) st.cu.cursor, hs]; exact hiss
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss0; exact hiss0.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss0
    exact hiss0.2
  have hh : st.slot.wave.isHalted = false := isHalted_of_issuable hiss0
  have e := relWave_eq (inp := inp) hrun
  generalize hx : (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait = x
    at e
  have hs' : withClocks (quiet inp) (relState inp st).cu.cursor (relState inp st).slot.wave =
      { s with wait := x } := by
    show withClocks inp st.cu.cursor (relWave inp st) = _
    rw [e]
    exact congrArg (fun w : WaveState c => { w with wait := x }) hs
  have hidle' : Idle (relState inp st) :=
    ⟨hidle.1, by show (relWave inp st).sleep.cycles = 0; rw [e]; exact hidle.2⟩
  obtain ⟨u, h1, h2, h3, h4, h5, -, -⟩ :=
    machine_step_region (inp := quiet inp) (fun _ => rfl) (hst x) hs' hiss hidle'
      ⟨hl.fit, hl.words, hl.lines⟩
  refine ⟨u, machine_step_rel hh hidle.1 hrun hp hidle.2 h1, ?_, h3, h4, h5⟩
  have hw : u.slot.wave.wait = x := congrArg WaveState.wait h2
  rw [hw]
  exact h2

/-- **Lifting a region run, with completions.** `lift_run` for any inputs: an issue-level run of
a loaded `WaitBlind` region to its exit is a machine run of the region to an exit whose wave,
with the inputs' clocks, is the issue-level exit state up to the wait counters. -/
theorem lift_run_rel {pre : WaveState c → Prop} {P : State c → Prop} {b : BitVec 64}
    {code : Array (BitVec 32)} {I : WaveState c → Prop} (hI : WaitBlind table b code I) :
    ∀ (fuel : Nat) {s t : WaveState c} {st : State c},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine c table))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine c table)) fuel s = .exit t →
      I s → withClocks inp st.cu.cursor st.slot.wave = { s with wait := st.slot.wave.wait } →
      RjIsa.Step.issuable s = true → Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (MachineWave.machine c table inp))
          ((mregion b code.size P).exitTest (MachineWave.machine c table inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = { t with wait := u.slot.wave.wait } := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h _ hs _ _ _
    have hex : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      have h0 : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
          (Wave.Region.ofRange b code pre).exitTest (aluMachine c table)
            (withClocks inp st.cu.cursor st.slot.wave) := rfl
      rw [h0, hs]
      rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · simp [run, he] at h
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩
  | succ fuel ih =>
    intro s t st h hIs hs hiss hidle hl
    have hex : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      have h0 : (mregion b code.size P).exitTest (MachineWave.machine c table inp) st =
          (Wave.Region.ofRange b code pre).exitTest (aluMachine c table)
            (withClocks inp st.cu.cursor st.slot.wave) := rfl
      rw [h0, hs]
      rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · rw [run_of_not_ex he, runPlus_succ] at h
      obtain ⟨s', hst, hr⟩ := Logic.Step.then_exit h
      obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
        machine_step_region_rel (fun x => hI.comm s s' x hIs hst) hs hiss hidle hl
      obtain ⟨v, hv, hvt⟩ := ih hr (hI.step s s' hIs hst) h2 h5 h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩

/-- **Lifting an equivalence, with completions.** `Equiv.lift` for any inputs: the inputs may
complete wait counters at any step. The two regions must be `WaitBlind` on invariants that hold
at their entries, and the issue-level precondition and observation must read neither the CU
clock view the inputs set nor the wait counters. -/
theorem Equiv.liftRel {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {I₁ I₂ : WaveState c → Prop}
    (hw₁ : WaitBlind table b₁ c₁ I₁) (hw₂ : WaitBlind table b₂ c₂ I₂)
    (hI₁ : ∀ w, pre w → I₁ { w with pc := b₁ }) (hI₂ : ∀ w, pre w → I₂ { w with pc := b₂ })
    (hpre : ∀ k w, pre w → pre (withClocks inp k w))
    (hiss : ∀ w, pre w → RjIsa.Step.issuable w = true)
    (hobs : ∀ k w ω, obs (withClocks inp k w) ω ↔ obs w ω)
    (hobsw : ∀ w x ω, obs { w with wait := x } ω ↔ obs w ω)
    (hsat : ∃ st, MPre pre b₁ c₁ b₂ c₂ st)
    (h : Equiv (aluMachine c table) pre obs (Wave.Region.ofRange b₁ c₁ pre)
      (Wave.Region.ofRange b₂ c₂ pre)) :
    Equiv (MachineWave.machine c table inp) (MPre pre b₁ c₁ b₂ c₂) (mobs obs)
      (mregion b₁ c₁.size (MPre pre b₁ c₁ b₂ c₂)) (mregion b₂ c₂.size (MPre pre b₁ c₁ b₂ c₂)) := by
  refine ⟨hsat, fun st hst => ?_⟩
  obtain ⟨hp, hidle, hl₁, hl₂⟩ := hst
  have hw := hpre st.cu.cursor _ hp
  obtain ⟨t₁, t₂, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ho⟩ := h.2 _ hw
  obtain ⟨u₁, r₁, e₁⟩ := lift_run_rel (P := MPre pre b₁ c₁ b₂ c₂) hw₁ n₁ h₁ (hI₁ _ hw)
    (init_withClocks b₁ c₁.size _ st) (by have h := hiss _ hw; exact h) ⟨hidle.1, hidle.2⟩
    (hl₁.of_vm rfl rfl)
  obtain ⟨u₂, r₂, e₂⟩ := lift_run_rel (P := MPre pre b₁ c₁ b₂ c₂) hw₂ n₂ h₂ (hI₂ _ hw)
    (init_withClocks b₂ c₂.size _ st) (by have h := hiss _ hw; exact h) ⟨hidle.1, hidle.2⟩
    (hl₂.of_vm rfl rfl)
  refine ⟨u₁, u₂, r₁, r₂, fun ω => ?_⟩
  have k₁ : obs u₁.slot.wave ω ↔ obs t₁ ω := by
    rw [← hobs u₁.cu.cursor u₁.slot.wave ω, e₁]; exact hobsw t₁ _ ω
  have k₂ : obs u₂.slot.wave ω ↔ obs t₂ ω := by
    rw [← hobs u₂.cu.cursor u₂.slot.wave ω, e₂]; exact hobsw t₂ _ ω
  exact k₁.trans ((ho ω).trans k₂.symm)

/-! ## Satisfiability: a memory image with both codes -/

/-- Byte `o` of a code image (little-endian words). -/
def codeByte (code : Array (BitVec 32)) (o : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((code.getD (o / 4) 0).toNat >>> (8 * (o % 4)))

/-- The codes `c₁` at `b₁` and `c₂` at `b₂`, zero elsewhere. -/
def image (b₁ : Nat) (c₁ : Array (BitVec 32)) (b₂ : Nat) (c₂ : Array (BitVec 32)) (a : Nat) :
    BitVec 8 :=
  if b₁ ≤ a ∧ a < b₁ + 4 * c₁.size then codeByte c₁ (a - b₁)
  else if b₂ ≤ a ∧ a < b₂ + 4 * c₂.size then codeByte c₂ (a - b₂) else 0

/-- One executable code page over the whole address space. -/
def flatLayout : Layout :=
  { runs := [{ base := 0, pages := 1, perm := { executable := true } }], pageBytes := 2 ^ 64,
    codePages := [0] }

theorem flatLayout_lines {b n : Nat} (h : b + 4 * n + 16 ≤ 2 ^ 64) : CodeLines flatLayout b n := by
  refine ⟨by decide, fun x _ hx => ?_⟩
  have hx' : x < 2 ^ 64 := by simp only [lineOf] at hx; omega
  refine ⟨⟨{ base := 0, pages := 1, perm := { executable := true } }, ?_, rfl⟩, ?_⟩
  · simp [Layout.runOf?, flatLayout, hx']
  · simp [Layout.isCode, Layout.pageOf, flatLayout, Nat.mod_eq_of_lt hx']

theorem getN_four (m : Backing) (a : Nat) :
    m.getN a 4 = #[m.get (a + 0), m.get (a + 1), m.get (a + 2), m.get (a + 3)] := by
  simp [Backing.getN, Array.range, Array.ofFn, Array.ofFn.go]

theorem leValue_four (a b c d : BitVec 8) :
    leValue #[a, b, c, d] = ((d.toNat * 256 + c.toNat) * 256 + b.toNat) * 256 + a.toNat := by
  simp [leValue]

theorem wordAt_of_bytes {m : Backing} {a : Nat} {x : BitVec 32}
    (h : ∀ i < 4, m.get (a + i) = BitVec.ofNat 8 (x.toNat >>> (8 * i))) : wordAt m a = x := by
  rw [wordAt, getN_four, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [leValue_four]
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow]
  omega

theorem image_get (b₁ : Nat) (c₁ : Array (BitVec 32)) (b₂ : Nat) (c₂ : Array (BitVec 32))
    (a : Nat) : ({ init := image b₁ c₁ b₂ c₂ } : Backing).get a = image b₁ c₁ b₂ c₂ a := by
  simp [Backing.get]

theorem codeByte_at (code : Array (BitVec 32)) {k i : Nat} (hk : k < code.size) (hi : i < 4) :
    codeByte code (4 * k + i) = BitVec.ofNat 8 (code[k].toNat >>> (8 * i)) := by
  have h1 : (4 * k + i) / 4 = k := by omega
  have h2 : (4 * k + i) % 4 = i := by omega
  simp [codeByte, h1, h2, hk]

/-- The machine state with the wave `w`, idle, and the two codes in a flat executable memory. -/
def imageState (w : WaveState c) (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64)
    (c₂ : Array (BitVec 32)) : State c :=
  { slot := { wave := w },
    cu := { mem := { vm := { layout := flatLayout,
                             mem := { init := image b₁.toNat c₁ b₂.toNat c₂ } },
                     lds := #[] } } }

/-- `MPre` is satisfiable when the issue-level precondition holds of a wave that is not
sleeping and the two codes fit in the address space without overlapping. -/
theorem mpre_sat {pre : WaveState c → Prop} {w : WaveState c} (hw : pre w)
    (hsl : w.sleep.cycles = 0) {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    (hf₁ : b₁.toNat + 4 * c₁.size + 16 ≤ 2 ^ 64) (hf₂ : b₂.toNat + 4 * c₂.size + 16 ≤ 2 ^ 64)
    (hd : b₁.toNat + 4 * c₁.size ≤ b₂.toNat ∨ b₂.toNat + 4 * c₂.size ≤ b₁.toNat) :
    ∃ st, MPre pre b₁ c₁ b₂ c₂ st := by
  refine ⟨imageState w b₁ c₁ b₂ c₂, hw, ⟨rfl, hsl⟩, ⟨hf₁, fun k hk => ?_, flatLayout_lines hf₁⟩,
    ⟨hf₂, fun k hk => ?_, flatLayout_lines hf₂⟩⟩
  · refine wordAt_of_bytes fun i hi => ?_
    show ({ init := image b₁.toNat c₁ b₂.toNat c₂ } : Backing).get _ = _
    have hc : b₁.toNat ≤ b₁.toNat + 4 * k + i ∧ b₁.toNat + 4 * k + i < b₁.toNat + 4 * c₁.size := by
      omega
    rw [image_get, image, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have : b₁.toNat + 4 * k + i - b₁.toNat = 4 * k + i := by omega
    rw [this, codeByte_at c₁ hk hi]
  · refine wordAt_of_bytes fun i hi => ?_
    show ({ init := image b₁.toNat c₁ b₂.toNat c₂ } : Backing).get _ = _
    have hn : ¬ (b₁.toNat ≤ b₂.toNat + 4 * k + i ∧
        b₂.toNat + 4 * k + i < b₁.toNat + 4 * c₁.size) := by omega
    have hc : b₂.toNat ≤ b₂.toNat + 4 * k + i ∧ b₂.toNat + 4 * k + i < b₂.toNat + 4 * c₂.size := by
      omega
    rw [image_get, image, ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have : b₂.toNat + 4 * k + i - b₂.toNat = 4 * k + i := by omega
    rw [this, codeByte_at c₂ hk hi]

end RjIsa.Logic.MachineLift
