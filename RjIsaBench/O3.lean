-- SPDX-License-Identifier: MIT
import RjIsaBench.Capture
import RjIsaTest.O3.Compare
import RjIsaTest.O3.Run

/-!
# O3 wall time per fixture (`rjisa_bench o3`)

    rjisa_bench o3 COMPARATOR OUT.json RECORDING.json...

Runs the dispatch machine (`RjIsaTest.O3.runO3`, the `isatest_o3` machine) on each decompressed
recording, one after the other on the calling thread, and times the run alone (the recording is
parsed before the clock starts; the comparison runs after it stops). Each row: the fixture, the
verdict against the recording (`machine` comparator rules), the wall time, the waves and the
instructions the retired waves issued. `isatest_o3` stays the checker (identity, round trips,
injections); this only times the machine.
-/

namespace RjIsaBench

open Lean RjIsaTest.O3

/-- Run the machine on `i` and time it. -/
@[noinline] def timeRun (i : Input) : IO (Run × Nat) := do
  let ref : IO.Ref (Option Run) ← IO.mkRef none
  let t0 ← IO.monoNanosNow
  let r := runO3 (pick t0 i i)
  ref.set (some r)
  let t1 ← IO.monoNanosNow
  let some r ← ref.get | return (.notRunnable "lost", t1 - t0)
  return (r, t1 - t0)

def o3Main (cmpPath out : String) (files : List String) : IO UInt32 := do
  let readJson (p : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile p))
  let cmp ← IO.ofExcept (Comparator.parse (← readJson cmpPath))
  let mut rows : Array Json := #[]
  let mut bad := 0
  for f in files do
    let rec_ ← IO.ofExcept (Recording.parse (← readJson f))
    let (run, ns) ← timeRun rec_.input
    let (verdict, waves, insts, why) := match run with
      | .notRunnable why => ("not-runnable", 0, 0, why)
      | .ran r =>
        let d := compareMachine cmp rec_ r
        let insts := r.waves.foldl (fun n (w : WaveRec) => n + w.insts) 0
        (if d.count == 0 then "pass" else "fail", r.waves.size, insts,
          String.intercalate "; " d.shown.toList)
    if verdict == "fail" then bad := bad + 1
    IO.println s!"{rec_.fixture}: {verdict} {ns / 1000000} ms, {waves} waves, {insts} insts {why}"
    rows := rows.push (Json.mkObj [("fixture", .str rec_.fixture), ("verdict", .str verdict),
      ("ns", toJson ns), ("waves", toJson waves), ("insts", toJson insts)])
  IO.FS.writeFile out ((Json.mkObj [("schema", .str "lean-rj-isa/bench-o3/v1"),
    ("rows", Json.arr rows)]).pretty ++ "\n")
  return if bad == 0 then 0 else 1

end RjIsaBench
