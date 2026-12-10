-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemCompare

/-!
# cdna5 O1 memory replay: the handed-over request in the record schema

The hook through which a cdna5 memory form's request is compared at the callback boundary
(`isatest_o1_mem_cdna5`, `RjIsaTest.O1.Cdna5.Mem.verdictCallback`): the request tag and every
`exact` field of `RjIsaTest.O1.Mem.vectorFields` / `scalarFields` (the schema is unchanged from
cdna4, `oracle/isarec/comparator_mem_cdna5.json`; per-lane arrays keep 64 entries, the upper
32 lanes of a wave32 request are zero).

Today a cdna5 form hands over the cdna4 `RjIsa.Mem.MemRequest` in `Exec.Effects.mem`, rendered
by the cdna4 renderer (`RjIsaTest.O1.Mem.renderRequest`): the fields it does not model are at
their C++ member initializers. The unit that owns the cdna5 request shape
(`RjIsa/Mem/Cdna5/Request.lean`, p8-mem1) replaces `replayRequest` here when its request carries
fields the cdna4 renderer fixes (cluster multicast, ASYNCCNT/TENSORCNT wait counters, LDS
sources, ...).
-/

namespace RjIsaTest.O1.Cdna5.Mem

open RjIsa RjIsaTest.O1.Mem

/-- The request tag and `exact` fields of the request a cdna5 replay hands over (`vgprBase`: the
wave's VGPR base, record VGPR numbers are absolute). -/
def replayRequest (vgprBase : Nat) (fx : Exec.Effects) : String × Fields :=
  RjIsaTest.O1.Mem.renderRequest vgprBase fx.mem

end RjIsaTest.O1.Cdna5.Mem
