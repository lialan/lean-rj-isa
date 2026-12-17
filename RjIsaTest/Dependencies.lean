-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Dependencies

open RjIsa.Machine.Dependencies

example : exactXWait [⟨[4, 5], [4], false⟩, ⟨[], [5], true⟩] = true := by decide
example : exactXWait [⟨[4, 5], [4], false⟩, ⟨[], [5], false⟩] = false := by decide

private def window (op : Valu) (n : Nat) : Access :=
  ⟨[⟨.mov32, [2], [1]⟩, ⟨op, [], List.range 8 |>.map (· + 8)⟩], 2, n, [1], []⟩

example : (window .wmmaFp8 1).safe false = true := by decide
example : (window .swmmacBf16F32 1).safe false = false := by decide
example : (window .wmmaF16 1).safe false = false := by decide
example : (window .wmmaScale 2).safe false = false := by decide
example : (window .wmmaScale 2).safe true = true := by decide
example : ({window .wmmaFp8 1 with waited := 1}).safe false = false := by decide

example : exactVmemWait [0, 1] [2] 1 [] [.xcnt, .vmVsrc] [] = true := by decide
example : exactVmemWait [0, 1] [2] 2 [] [.xcnt, .vmVsrc] [] = false := by decide
example : exactVmemWait [0] [] 0 [0] [.xcnt] [.vaVdst] = false := by decide
example : exactVmemWait [0] [] 0 [0] [.vmVsrc] [.vaVdst] = false := by decide
example : exactVmemWait [0] [] 0 [0] [.xcnt, .vmVsrc] [] = false := by decide
example : exactVmemWait [] [] 0 [0] [] [.vaVdst] = true := by decide
example : exactAsmWait true [] [0] [0] [] false = false := by decide
example : exactAsmWait false [] [0] [0] [] false = true := by decide

-- Captures and result completion are distinct. A partial vector wait
-- releases only the older source, even across different result counters.
example : safeXWait [.issue .load [4], .issue .store [5], .wait 1, .write [4]] = true := by decide
example : safeXWait [.issue .load [4], .issue .store [5], .wait 1, .write [5]] = false := by decide
example : safeXWait [.issue .km [4], .issue .km [5], .wait 1, .write [4]] = false := by decide
example : safeXWait [.issue .km [4], .issue .load [5], .write [4]] = true := by decide
example : safeXWait [.issue .load [4], .issue .km [5], .write [4]] = true := by decide
example : safeXWait [.issue .km [4], .complete .km, .write [4]] = true := by decide
example : safeXWait [.issue .load [4], .complete .km, .write [4]] = false := by decide
example : safeXWait [.issue .xcntOnly [4], .complete .load, .complete .store,
    .complete .asyncDma, .complete .km, .write [4]] = false := by decide
example : safeXWait [.issue .xcntOnly [4], .complete .xcntOnly] = false := by decide
example : safeXWait [.issue .xcntOnly [4], .wait 0, .write [4]] = true := by decide
example : safeXWait [.issue .xcntOnly [4], .issue .km [5], .write [4]] = true := by decide
example : safeXWait [.issue .xcntOnly [4], .issue .load [5], .wait 1, .write [4]] = true := by decide
example : safeXWait [.issue .load [5], .issue .xcntOnly [4], .wait 1, .write [4]] = false := by decide
example : safeXWait [.issue .asyncDma [4], .complete .load, .write [4]] = false := by decide
example : safeXWait [.issue .asyncDma [4], .complete .store, .write [4]] = false := by decide
example : safeXWait [.issue .asyncDma [4], .complete .asyncDma, .write [4]] = true := by decide
example : safeXWait [.issue .load [4], .complete .asyncDma, .write [4]] = false := by decide
example : safeXWait [.issue .load [4], .issue .asyncDma [5], .write [4]] = false := by decide
example : safeXWait [.issue .km [4], .wait 0, .write [5], .write [4]] = true := by decide
example : safeXWait [.issue .km [4], .write [4], .wait 0] = false := by decide
example : safeXWait [.access none ⟨[4], [], false⟩] = false := by decide
