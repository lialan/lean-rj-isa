-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.ClusterDispatch
import RjIsa.Verify.MachineCdna5
import RjIsaTest.O1.Cdna5State

/-!
# gfx1250 barrier witnesses: Lean replay (`isatest_barrier5`)

Each record of `tools/barrier5/gen.py` (recorder `oracle/barrier5`) is one dispatch on a whole
gfx1250 device: the workgroups as the command processor dispatched them (CU, wave count), every
wave's state at dispatch (its seed) and at its end. The replay:

* builds one wave configuration from the record (the waves' SGPR and VGPR counts, wave32,
  Compatibility semantics, the CUs' arithmetic flags, which must agree);
* numbers the CUs the record uses in (XCD, SE, CU) order, each with as many slots as the highest
  slot used and the CU's LDS size (zero-filled);
* builds the address space from the code and the record's data words (zero elsewhere);
* dispatches every workgroup (`WgPlan`: the descriptor's named-barrier count, `min(4 blocks, 16)`;
  in a clustered dispatch the cluster of `cluster` consecutive workgroups), places every wave in
  its slot with its recorded state, and runs the dispatch (`runDispatchB`, default order);
* compares every wave's end (halted, cancelled, still resident), execution error and end state
  (PC, EXEC, VCC, FLAT_SCRATCH, M0, STATUS, MODE, TRAPSTS, TTMPs, the gfx1250 frame words and
  latch, its SGPRs and VGPRs), and the memory ranges the record observed after the dispatch.

It then counts, per class of the BARRIER family (`inventory/isa/cdna5/families.json`), the
passing records in which the machine executed it (the instructions that reached execution,
decoded at their PC); a class no passing record executes is a failure.

Usage: `isatest_barrier5 DIR` (`DIR/manifest.json` and the records). Exit status 1 on a failure.
-/

namespace RjIsaTest.Barrier5

open Lean RjIsa RjIsa.Exec RjIsa.Mem RjIsa.Machine RjIsa.Machine.Cdna5.Barrier RjIsaTest.O1

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def nat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def hexOf (n : Nat) (j : Json) (k : String) : Except String (BitVec n) := do hexBV n (← str j k)
def strs (j : Json) (k : String) : Except String (Array String) := j.getObjValAs? (Array String) k

/-- A CU as the record names it: (XCD, SE, CU). -/
def cuKey (j : Json) : Except String (Nat × Nat × Nat) := do
  let a ← j.getObjValAs? (Array Nat) "cu"
  match a.toList with
  | [x, s, k] => pure (x, s, k)
  | _ => throw "cu is not [xcd, se, cu]"

/-- The dispatch's wave configuration. -/
def configOf (numS numV : Nat) (flags : BitVec 64) : Except String WaveConfig := do
  let c : WaveConfig := {
    arch := .gfx1250, waveSize := .w32, numSgprs := numS, numVgprs := numV, accumOffset := 0,
    semantics := .compatibility, hostFlags := flags.setWidth 16 }
  let _ ← c.validate
  unless c.arithmeticFlags == flags do
    throw s!"arithmetic flags {hex64 c.arithmeticFlags} != recorded {hex64 flags}"
  pure c

variable {c : WaveConfig}

/-- A recorded state over a dispatched wave with identity `ident`. -/
def stateOf (c : WaveConfig) (ident : WaveIdent) (gen : BitVec 64) (lds : LdsWindow) (j : Json) :
    Except String (WaveState c) := do
  let base := WaveState.dispatchRaw c ident (← hexOf 64 j "pc")
  let sg ← (← strs j "sgpr").mapM (hexBV 32)
  let tt ← (← strs j "ttmp").mapM (hexBV 32)
  let vg ← (← strs j "vgpr").mapM Cdna5.parseLanes
  let sgpr : Vector (BitVec 32) c.sgprBlock := Vector.ofFn fun i => sg.getD i.val 0
  let ttmp : Vector (BitVec 32) 16 := Vector.ofFn fun i => tt.getD i.val 0
  let vgpr : Vector (RjArith.Vgpr c.vgprLanes) c.vgprBlock := Vector.ofFn fun r =>
    match vg[r.val]? with
    | some ls => Vector.ofFn fun l => ls.getD l.val 0
    | none => Vector.ofFn fun _ => 0
  let ext : ArchExtState := { base.ext with
    waveSchedMode := ← hexOf 32 j "sched_mode",
    gfx12ExcpFlagUserExtra := ← hexOf 32 j "excp_flag_user_extra",
    gfx12TrapCtrl := ← hexOf 32 j "trap_ctrl",
    gfx1250XnackStatePriv := ← hexOf 32 j "xnack_state_priv",
    gfx1250XnackMask := ← hexOf 32 j "xnack_mask",
    setregVgprMsbHazard := ← j.getObjValAs? Bool "setreg_msb_hazard" }
  pure { base with
    exec := ← hexOf 64 j "exec", vcc := ← hexOf 64 j "vcc", m0 := ← hexOf 32 j "m0",
    status := ← hexOf 32 j "status", mode := ← hexOf 32 j "mode",
    trapsts := ← hexOf 32 j "trapsts", ttmp, sgpr, vgpr, lds, ext,
    scratch := { base.scratch with flatScratch := ← hexOf 64 j "flat_scratch" },
    ident := { base.ident with generation := gen } }

/-- A state in the record's form, over `numS` SGPRs and `numV` VGPRs. -/
def render (numS numV : Nat) (s : WaveState c) : List (String × Json) :=
  [("pc", .str (hex64 s.pc)), ("exec", .str (hex64 s.exec)), ("vcc", .str (hex64 s.vcc)),
   ("flat_scratch", .str (hex64 s.scratch.flatScratch)), ("m0", .str (hex32 s.m0)),
   ("status", .str (hex32 s.status)), ("mode", .str (hex32 s.mode)),
   ("trapsts", .str (hex32 s.trapsts)),
   ("ttmp", toJson ((List.range 16).map fun i => hex32 (s.readCell (.ttmp i)))),
   ("sched_mode", .str (hex32 s.ext.waveSchedMode)),
   ("excp_flag_user_extra", .str (hex32 s.ext.gfx12ExcpFlagUserExtra)),
   ("trap_ctrl", .str (hex32 s.ext.gfx12TrapCtrl)),
   ("xnack_state_priv", .str (hex32 s.ext.gfx1250XnackStatePriv)),
   ("xnack_mask", .str (hex32 s.ext.gfx1250XnackMask)),
   ("setreg_msb_hazard", .bool s.ext.setregVgprMsbHazard),
   ("sgpr", toJson ((List.range numS).map fun i => hex32 (s.readCell (.sgpr i)))),
   ("vgpr", toJson ((List.range numV).map fun r => renderLanes (vgprLanesOf s r)))]

/-- The keys whose rendered value differs from the record's (array keys with the first index). -/
def diffs (want : Json) (got : List (String × Json)) : List String :=
  got.filterMap fun (k, v) =>
    match want.getObjVal? k with
    | .error _ => some s!"{k} missing"
    | .ok w =>
      if w.compress == v.compress then none
      else
        match w, v with
        | .arr a, .arr b =>
          let i := ((List.range (max a.size b.size)).find? fun i =>
            (a[i]?.map Json.compress) != (b[i]?.map Json.compress)).getD 0
          some s!"{k}[{i}] {(a[i]?.map Json.compress).getD "-"} != {(b[i]?.map Json.compress).getD "-"}"
        | _, _ => some s!"{k} {w.compress} != {v.compress}"

/-- The end of a retired wave as the record names it. -/
def endName : Status → String
  | .halted => "halted"
  | .cancelled _ => "cancelled"
  | _ => "other"

/-- Byte `o` of little-endian words. -/
def wordByte (ws : Array (BitVec 32)) (o : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((ws.getD (o / 4) 0).toNat >>> (8 * (o % 4)))

/-- The address space of a record: the code at `base` and the data words, zero elsewhere, in one
readable, writable, executable page (`Verify.MachineCdna5.image` with the data). -/
def imageOf (base : Nat) (code : Array (BitVec 32)) (data : Array (Nat × Array (BitVec 32))) :
    Vm :=
  let img := Verify.MachineCdna5.image base code
  let byte (a : Nat) : BitVec 8 :=
    match data.find? (fun (d, ws) => d ≤ a && a < d + 4 * ws.size) with
    | some (d, ws) => wordByte ws (a - d)
    | none => img.vm.mem.init a
  { img.vm with mem := { init := byte } }

/-- Bytes as lower-case hex. -/
def renderBytes (bs : Array (BitVec 8)) : String :=
  bs.foldl (fun acc b => acc ++ hexDigits 2 b.toNat) ""

/-- The BARRIER family of gfx1250 (`inventory/isa/cdna5/families.json`). -/
def barrierClasses : List Nat := [68, 69, 70, 71, 72, 74, 149, 150, 1333, 1354]

/-- The class of the instruction at `pc` in the code at `base` (`none`: outside the code or not
decoded). -/
def classAt (base : Nat) (code : Array (BitVec 32)) (pc : Nat) : Option Nat :=
  if pc < base || (pc - base) % 4 != 0 then none
  else
    let k := (pc - base) / 4
    match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
        (code.extract k (k + 4) ++ Array.replicate 4 0) with
    | .ok (d, _) => some d.cls
    | .error _ => none

/-- Rounds of the default order: plenty for the corpus (every case ends in a few hundred steps). -/
def rounds : Nat := 64

/-- Replay one record: the number of waves, the failures and the classes the machine executed. -/
def replay (j : Json) : Except String (Nat × List String × List Nat) := do
  let launch ← j.getObjVal? "launch"
  let codeAddr ← hexOf 64 launch "code_addr"
  let code ← (← strs launch "code").mapM (hexBV 32)
  let cluster ← nat launch "cluster"
  let named := min (4 * (← nat launch "named_blocks")) maxNamed
  let waves ← j.getObjValAs? (Array Json) "waves"
  let wgs ← j.getObjValAs? (Array Json) "workgroups"
  let flags ← (← strs j "cu_arithmetic_flags").mapM (hexBV 64)
  let some flag := flags[0]? | throw "no CU flags"
  unless flags.all (· == flag) do throw "the CUs' arithmetic flags differ"
  let some w0 := waves[0]? | throw "no waves"
  let numS ← nat w0 "num_sgprs"
  let numV ← nat w0 "num_vgprs"
  for w in waves do
    unless (← nat w "num_sgprs") == numS && (← nat w "num_vgprs") == numV do
      throw "the waves' register counts differ"
  let c ← configOf numS numV flag
  -- The CUs in (XCD, SE, CU) order.
  let keys ← (waves ++ wgs).mapM cuKey
  let lex (a b : Nat × Nat × Nat) : Bool :=
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let cus := keys.toList.eraseDups.toArray.qsort lex
  let cuIdx (k : Nat × Nat × Nat) : Nat := (cus.findIdx? (· == k)).getD 0
  let slots := (← waves.mapM (nat · "slot")).foldl max 0 + 1
  let seeds ← waves.mapM fun w => do
    let ident : WaveIdent := {
      slot := ← nat w "slot", wgId := BitVec.ofNat 32 (← nat w "wg"),
      dispatchId := BitVec.ofNat 32 (← nat w "dispatch_id"),
      waveInGroup := BitVec.ofNat 32 (← nat w "wave"),
      processId := BitVec.ofNat 32 (← nat w "process_id"),
      queueId := BitVec.ofNat 32 (← nat w "queue_id"),
      clusterRank := BitVec.ofNat 32 (← nat w "cluster_rank"),
      clusterSize := BitVec.ofNat 32 (← nat w "cluster_size"),
      sgprBase := ← nat w "sgpr_base", vgprBase := ← nat w "vgpr_base" }
    let lds : LdsWindow := { base := BitVec.ofNat 32 (← nat w "lds_base"),
                             size := BitVec.ofNat 32 (← nat w "lds_size") }
    let s ← stateOf c ident (BitVec.ofNat 64 (← nat w "generation")) lds (← w.getObjVal? "init")
    pure ({ cu := cuIdx (← cuKey w), slot := ident.slot, wave := s } : Seed c)
  let plans ← wgs.toList.mapM fun g => do
    let wg ← nat g "wg"
    let base := wg - wg % (max cluster 1)
    -- The workgroup's LDS base: its waves'.
    let mut ldsBase := 0
    for w in waves do
      if (← nat w "wg") == wg then ldsBase ← nat w "lds_base"
    pure ({ cu := cuIdx (← cuKey g), did := BitVec.ofNat 32 (← nat g "dispatch_id"),
            wg := BitVec.ofNat 32 wg, waves := ← nat g "waves", named, ldsBase,
            cluster := if cluster == 0 then none
              else some (BitVec.ofNat 32 base,
                         (List.range cluster).map fun r => BitVec.ofNat 32 (base + r)) } : WgPlan)
  let data ← ((launch.getObjValD "data").getArr?.toOption.getD #[]).mapM fun d => do
    pure ((← hexOf 64 d "addr").toNat, ← (← strs d "words").mapM (hexBV 32))
  let ldsSize ← cus.mapM fun k => do
    let rows := (j.getObjValD "cus").getArr?.toOption.getD #[]
    for r in rows do
      if (← cuKey r) == k then return ← nat r "lds_bytes"
    pure 0
  let ds : Isa.cdna5.DState c :=
    DStateOf.init cus.size slots (fun k => Array.replicate (ldsSize.getD k 0) 0)
      (imageOf codeAddr.toNat code data)
  let (b, e) := runDispatchB Isa.cdna5.table {} plans seeds (Sched.placeAll seeds.size)
    functionalQuantum rounds ds
  let mut fails : List String := []
  for o in (j.getObjValD "observed").getArr?.toOption.getD #[] do
    let a := (← hexOf 64 o "addr").toNat
    let want ← str o "bytes"
    let got := renderBytes (b.ds.vm.mem.getN a (want.length / 2))
    if got != want then fails := fails ++ [s!"memory at {hex64 (BitVec.ofNat 64 a)} differs"]
  for h : i in [0:waves.size] do
    let w := waves[i]
    let tag := s!"wg {← nat w "wg"} wave {← nat w "wave"}"
    let wantEnd ← str w "end"
    match b.ds.retired.find? (·.seed == i) with
    | none =>
      if wantEnd != "resident" then fails := fails ++ [s!"{tag}: not retired ({e.describe})"]
    | some r =>
      let s := r.final.wave
      if endName r.status != wantEnd then
        fails := fails ++ [s!"{tag}: end {endName r.status} != {wantEnd}"]
      else if execErrorName s.execError != (← str w "exec_error") then
        fails := fails ++ [s!"{tag}: exec_error {execErrorName s.execError}"]
      else
        match diffs (← w.getObjVal? "final") (render numS numV s) with
        | [] => pure ()
        | d => fails := fails ++ [s!"{tag}: {d}"]
  let classes := b.ds.retired.toList.flatMap fun r =>
    r.final.obs.executed.toList.filterMap fun (_, pc, _) => classAt codeAddr.toNat code pc.toNat
  pure (waves.size, fails, classes.eraseDups)

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: isatest_barrier5 DIR"; return 64
  let man ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir ++ "/manifest.json")))
  let cases ← IO.ofExcept (man.getObjValAs? (Array Json) "cases")
  let mut nWaves := 0
  let mut nFail := 0
  let mut nCases := 0
  let mut covered : List (Nat × Nat) := barrierClasses.map (·, 0)
  for e in cases do
    let name ← IO.ofExcept (str e "case")
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/{name}.json"))
    nCases := nCases + 1
    match replay j with
    | .error why =>
      nFail := nFail + 1
      IO.println s!"FAIL {name}: {why}"
    | .ok (n, [], cls) =>
      nWaves := nWaves + n
      covered := covered.map fun (k, m) => (k, if cls.contains k then m + 1 else m)
      IO.println s!"pass {name}: {n} waves"
    | .ok (n, fs, _) =>
      nWaves := nWaves + n
      nFail := nFail + 1
      IO.println s!"FAIL {name}: {n} waves"
      for f in fs do IO.println s!"  {f}"
  IO.println s!"{nCases} cases, {nWaves} waves, {nFail} failing"
  for (k, m) in covered do
    IO.println s!"BARRIER class {k}: executed in {m} passing cases"
  let missing := covered.filter (·.2 == 0)
  unless missing.isEmpty do
    IO.println s!"FAIL BARRIER classes not executed: {missing.map (·.1)}"
  return if nFail == 0 && missing.isEmpty then 0 else 1

end RjIsaTest.Barrier5

def main (args : List String) : IO UInt32 := RjIsaTest.Barrier5.main args
