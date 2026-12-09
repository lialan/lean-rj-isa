-- SPDX-License-Identifier: MIT
import RjIsaBench.Capture
import RjIsaBench.Vadd
import RjIsaBench.Probe
import RjIsaBench.O3

/-!
# `rjisa_bench`: Lean-side cost harness (tools/perf/README.md)

    rjisa_bench replay CAPTURE OUT.json [--reps N] [--max-records M]
    rjisa_bench vadd OUT.json [--reps N]
    rjisa_bench probe CAPTURE OUT.json [--reps N] [--max-records M]
    rjisa_bench o3 COMPARATOR OUT.json RECORDING.json...

`replay` runs every request of a capture file (`RJISA_FFI_CAPTURE`, tools/perf/README.md
"Capture format") through `RjIsaFfi.Cdna4.exec`, the function the C ABI calls, and through its
stages (request parse, Lean decode check, body execution, reply encoding), and writes per-class
timings and reply digests. `vadd` is the `v_add_f32_w64` microbenchmark. `probe` splits the body
stage of each class into tree walking and request lookups (`RjIsaBench.Probe`). `o3` times the
O3 dispatch machine per fixture (`RjIsaBench.O3`).
-/

open RjIsaBench

def argNat (args : List String) (flag : String) (dflt : Nat) : Nat :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => v.toNat?.getD dflt
  | _ => dflt

def main (args : List String) : IO UInt32 := do
  match args with
  | "replay" :: cap :: out :: rest =>
    replayMain cap out (argNat rest "--reps" 20) (argNat rest "--max-records" 32)
    return 0
  | "probe" :: cap :: out :: rest =>
    probeMain cap out (argNat rest "--reps" 20) (argNat rest "--max-records" 8)
    return 0
  | "o3" :: cmp :: out :: files => o3Main cmp out files
  | "vadd" :: out :: rest =>
    vaddMain out (argNat rest "--reps" 2000)
    return 0
  | _ =>
    IO.eprintln "usage: rjisa_bench replay CAPTURE OUT.json [--reps N] [--max-records M] | vadd OUT.json [--reps N] | o3 COMPARATOR OUT.json RECORDING.json..."
    return 2
