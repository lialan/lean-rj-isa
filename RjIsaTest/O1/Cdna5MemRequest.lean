-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemCompare
import RjIsaTest.O1.MemImage
import RjIsa.Mem.Cdna5.FlatSpec
import RjIsa.Mem.Cdna5.Tensor
import RjIsa.Mem.Cdna5.Form

/-!
# cdna5 O1 memory replay: the handed-over request in the record schema

The hook through which a cdna5 memory form's request is compared at the callback boundary
(`isatest_o1_mem_cdna5`, `RjIsaTest.O1.Cdna5.Mem.verdictCallback`): the request tag and every
`exact` field of `RjIsaTest.O1.Mem.vectorFields` / `scalarFields` (the schema is unchanged from
cdna4, `oracle/isarec/comparator_mem_cdna5.json`; per-lane arrays keep 64 entries, the upper
32 lanes of a wave32 request are zero).

* A VGLOBAL, VFLAT or VSCRATCH class (`RjIsa.Mem.Cdna5.Flat`) is replayed from its descriptor:
  its body runs on the locked pre-state (`RjIsa.Mem.Cdna5.lockedPre`) with the outside state it
  reads (`Flat.Env`): the pre-state's scratch lane size and the record's initial LDS image
  (`ldsInitial`, absolute LDS addresses; the async stores' payload). The request is the cdna5
  request (`RjIsa.Mem.Cdna5.MemRequest`), rendered with its gfx1250 fields (`cdna5FieldVals`).
* A tensor DMA class (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`) is replayed from its body
  (`RjIsa.Mem.Cdna5.Tensor.body`): the field-less `other` request, or `none` when the body fails.
* Any other class keeps the cdna4 rendering of the request its kernel hands over
  (`fx.mem`, `RjIsaTest.O1.Mem.renderRequest`), the gfx1250 fields at their initializers.
-/

namespace RjIsaTest.O1.Cdna5.Mem

open RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

/-- The `exact` fields of a gfx1250 vector request: cdna4's (`vectorFieldVals`) with the
gfx1250-only fields of `RjIsa.Mem.Cdna5.VectorReq` in place of their initializers. -/
def cdna5FieldVals (vgprBase : Nat) (r : RjIsa.Mem.Cdna5.VectorReq) : List (String × FieldVal) :=
  let num (n : Nat) : FieldVal := .scalar (.num n)
  let flag (b : Bool) : FieldVal := .scalar (.bool b)
  let ext : List (String × FieldVal) :=
    [("block_dword_mask", num r.blockDwordMask.toNat), ("is_block_transfer", flag r.isBlockTransfer),
     ("request_force_l1_bypass", flag r.requestForceL1Bypass), ("lds_src", flag r.ldsSrc),
     ("cluster_multicast", flag r.clusterMulticast),
     ("cluster_mcast_mask", num r.clusterMcastMask.toNat),
     ("per_lane_lds_src_bytes", .scalar (.nats (r.perLaneLdsSrcBytes.toArray.map (·.toNat))))]
  (vectorFieldVals vgprBase r.toVectorReq).map fun (k, v) => (k, (ext.lookup k).getD v)

/-- The request tag and `exact` fields of a cdna5 request (`none`: tag `none`, no fields; the
tensor DMA: tag `other`, no fields). -/
def renderCdna5 (vgprBase : Nat) : Option RjIsa.Mem.Cdna5.MemRequest → String × Fields
  | none => ("none", #[])
  | some (.scalar r) => renderRequest vgprBase (some (.scalar r))
  | some (.global r) => ("global", (cdna5FieldVals vgprBase r).toArray)
  | some (.local r) => ("local", (cdna5FieldVals vgprBase r).toArray)
  | some (.tensor _) => ("other", #[])

-- The gfx1250 fields replace schema fields; the rendering keeps the schema's order.
#guard ((cdna5FieldVals 0 (RjIsa.Mem.Cdna5.VectorReq.init .global)).map (·.1)) ==
  ((vectorFields.filter (·.rule == .exact)).map (·.key))
#guard cdna5FieldVals 0 (RjIsa.Mem.Cdna5.VectorReq.init .global) ==
  vectorFieldVals 0 (RjIsa.Mem.VectorReq.init .global)

/-- The descriptor of a VGLOBAL, VFLAT or VSCRATCH class. -/
def flatSpec? (cls : Nat) : Option RjIsa.Mem.Cdna5.Flat.Spec :=
  RjIsa.Mem.Cdna5.Flat.vglobal cls <|> RjIsa.Mem.Cdna5.Flat.vflat cls <|>
    RjIsa.Mem.Cdna5.Flat.vscratch cls

/-- The tensor DMA classes (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`). -/
def tensorDmaClasses : List Nat := [1447, 1448]

/-- The outside state a VGLOBAL/VFLAT/VSCRATCH body reads, for a record: the pre-state's scratch
lane size and the record's initial LDS (`ldsInitial`; bytes past the image read 0). -/
def flatEnv {c : WaveConfig} (cb : Rec) (pre : WaveState c) : RjIsa.Mem.Cdna5.Flat.Env :=
  let lds : ByteArray := match (cb.json.getObjVal? "mem" >>= MemSetup.parse) with
    | .ok m => ldsInitial cb.seed m.layout.ldsBytes m.ldsInit
    | .error _ => ByteArray.empty
  { scratchLaneSize := pre.scratch.laneSize,
    ldsByte := fun a => if a < lds.size then BitVec.ofNat 8 (lds.get! a).toNat else 0 }

/-- The request tag and `exact` fields of the request a cdna5 replay hands over: `c` the wave
configuration, `f` the class's form, `i` the instruction, `cb` the callback view of the record
(its JSON carries the memory setup), `pre` the state with the case's memory setup, `fx` the
callback effects with the form's register-level request in `fx.mem` (`handedOver`). Record VGPR
numbers are absolute (`pre.ident.vgprBase`). -/
def replayRequest (c : WaveConfig) (_f : Exec.Cdna5.Form) (i : Exec.Cdna5.Inst) (cb : Rec)
    (pre : WaveState c) (fx : Exec.Effects) : String × Fields :=
  let base := pre.ident.vgprBase
  let st := RjIsa.Mem.Cdna5.lockedPre pre
  let run (b : RjIsa.Mem.Cdna5.Body) : String × Fields :=
    match (ExceptT.run b).run (Operand.readLoc st) with
    | .ok r => renderCdna5 base r.req
    | .error _ => ("none", #[])
  match flatSpec? i.cls with
  | some s => run (s.body (flatEnv cb pre) c i)
  | none =>
    if tensorDmaClasses.contains i.cls then run (RjIsa.Mem.Cdna5.Tensor.body (i.cls == 1448) c i)
    else RjIsaTest.O1.Mem.renderRequest base fx.mem

end RjIsaTest.O1.Cdna5.Mem
