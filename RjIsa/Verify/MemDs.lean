-- SPDX-License-Identifier: MIT
import RjIsa.Verify.MemPilot

/-!
# Lemmas about the DS forms (U-ADDR DS, `docs/memory.md`)

* Register writes: every DS class body writes no register at the callback (`*_noRegWrites`, one
  per class). All bodies but the `dsStore` ones are `dsBody` (`dsBody_noRegWrites`); the shape
  lemmas are `dsStoreBytes_noRegWrites`, `dsDataReq_noRegWrites`, `dsLoad_noRegWrites`,
  `dsWrite2_noRegWrites`, `dsWrxchg2_noRegWrites`, `dsRead2_noRegWrites`,
  `dsAppendConsume_noRegWrites`. `dsStore_noRegWrites`, `dsWriteB32_noRegWrites` and
  `memForm_of_memDs` are in `RjIsa.Verify.MemPilot` (which `memFamilies_memForm` needs, so they
  cannot move here).
* Request lane masks (`ReqMasks`): `lane_mask` within `exec_mask`, which is the wave's EXEC or 0.
  `dsBody_masks` reduces a body to its read program; per shape: `dsStoreBytes_masks`,
  `dsDataReq_masks`, `dsLoad_masks`, `dsWrite2_masks`, `dsWrxchg2_masks`, `dsRead2_masks`,
  `dsAppendConsume_masks`, `dsWriteAddtidB32_masks`, `dsReadAddtidB32_masks`,
  `dsCondxchg32RtnB64_masks` (`dsStore_masks` is in `RjIsa.Verify.MemPilot`).
* Per-lane addresses of the new addressing modes: the two-address forms (`ds2Addresses_lane`,
  `ds2Addresses_lane2`, `ds2Addresses_single`), the M0 window of `*_addtid_b32`
  (`dsAddtidAddresses_lane`), `ds_append` / `ds_consume` (`dsAppendAddresses_lane`), and the
  `ds_condxchg32_rtn_b64` slot (`dsCondxchgAddresses_lane`, `dsCondxchgAddresses_slot`).
-/

namespace RjIsa.Verify.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem RjIsa.Exec.Hand.Cdna4.Mem

variable {c : WaveConfig}

/-! ## Register writes: shapes -/

theorem dsBody_noRegWrites (dsts : List (Nat × Nat)) (i : DsFields) (req : Rd VectorReq) :
    NoRegWrites (dsBody c dsts i req) := by
  unfold dsBody; no_reg_writes

theorem dsStoreBytes_noRegWrites (esz shift : Nat) (i : DsFields) :
    NoRegWrites (dsStoreBytes c esz shift i) := by
  unfold dsStoreBytes; exact dsBody_noRegWrites _ _ _

theorem dsDataReq_noRegWrites (ret : Bool) (esz : Nat) (op : AtomicOp)
    (fp : BitVec 32 → VectorReq → VectorReq) (regs : List Nat) (i : DsFields) :
    NoRegWrites (dsDataReq c ret esz op fp regs i) := by
  unfold dsDataReq; exact dsBody_noRegWrites _ _ _

theorem dsLoad_noRegWrites (esz n : Nat) (flags : VectorReq → VectorReq) (i : DsFields) :
    NoRegWrites (dsLoad c esz n flags i) := by
  unfold dsLoad; exact dsBody_noRegWrites _ _ _

theorem dsWrite2_noRegWrites (esz scale : Nat) (i : DsFields) :
    NoRegWrites (dsWrite2 c esz scale i) := by
  unfold dsWrite2; exact dsBody_noRegWrites _ _ _

theorem dsWrxchg2_noRegWrites (esz scale : Nat) (i : DsFields) :
    NoRegWrites (dsWrxchg2 c esz scale i) := by
  unfold dsWrxchg2; exact dsBody_noRegWrites _ _ _

theorem dsRead2_noRegWrites (esz scale : Nat) (i : DsFields) :
    NoRegWrites (dsRead2 c esz scale i) := by
  unfold dsRead2; exact dsBody_noRegWrites _ _ _

theorem dsAppendConsume_noRegWrites (op : AtomicOp) (i : DsFields) :
    NoRegWrites (dsAppendConsume c op i) := by
  unfold dsAppendConsume; exact dsBody_noRegWrites _ _ _

/-! ## Register writes: classes -/

theorem dsAddU32_noRegWrites (i : DsFields) : NoRegWrites (dsAddU32 c i) := by
  unfold dsAddU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsSubU32_noRegWrites (i : DsFields) : NoRegWrites (dsSubU32 c i) := by
  unfold dsSubU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsRsubU32_noRegWrites (i : DsFields) : NoRegWrites (dsRsubU32 c i) := by
  unfold dsRsubU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsIncU32_noRegWrites (i : DsFields) : NoRegWrites (dsIncU32 c i) := by
  unfold dsIncU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsDecU32_noRegWrites (i : DsFields) : NoRegWrites (dsDecU32 c i) := by
  unfold dsDecU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinI32_noRegWrites (i : DsFields) : NoRegWrites (dsMinI32 c i) := by
  unfold dsMinI32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxI32_noRegWrites (i : DsFields) : NoRegWrites (dsMaxI32 c i) := by
  unfold dsMaxI32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinU32_noRegWrites (i : DsFields) : NoRegWrites (dsMinU32 c i) := by
  unfold dsMinU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxU32_noRegWrites (i : DsFields) : NoRegWrites (dsMaxU32 c i) := by
  unfold dsMaxU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAndB32_noRegWrites (i : DsFields) : NoRegWrites (dsAndB32 c i) := by
  unfold dsAndB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsOrB32_noRegWrites (i : DsFields) : NoRegWrites (dsOrB32 c i) := by
  unfold dsOrB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsXorB32_noRegWrites (i : DsFields) : NoRegWrites (dsXorB32 c i) := by
  unfold dsXorB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMskorB32_noRegWrites (i : DsFields) : NoRegWrites (dsMskorB32 c i) := by
  unfold dsMskorB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrite2B32_noRegWrites (i : DsFields) : NoRegWrites (dsWrite2B32 c i) := by
  unfold dsWrite2B32; exact dsWrite2_noRegWrites _ _ _

theorem dsWrite2st64B32_noRegWrites (i : DsFields) : NoRegWrites (dsWrite2st64B32 c i) := by
  unfold dsWrite2st64B32; exact dsWrite2_noRegWrites _ _ _

theorem dsCmpstB32_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstB32 c i) := by
  unfold dsCmpstB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsCmpstF32_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstF32 c i) := by
  unfold dsCmpstF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinF32_noRegWrites (i : DsFields) : NoRegWrites (dsMinF32 c i) := by
  unfold dsMinF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxF32_noRegWrites (i : DsFields) : NoRegWrites (dsMaxF32 c i) := by
  unfold dsMaxF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAddF32_noRegWrites (i : DsFields) : NoRegWrites (dsAddF32 c i) := by
  unfold dsAddF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsPkAddF16_noRegWrites (i : DsFields) : NoRegWrites (dsPkAddF16 c i) := by
  unfold dsPkAddF16; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsPkAddBf16_noRegWrites (i : DsFields) : NoRegWrites (dsPkAddBf16 c i) := by
  unfold dsPkAddBf16; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWriteAddtidB32_noRegWrites (i : DsFields) : NoRegWrites (dsWriteAddtidB32 c i) := by
  unfold dsWriteAddtidB32; exact dsBody_noRegWrites _ _ _

theorem dsWriteB8_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB8 c i) := by
  unfold dsWriteB8; exact dsStoreBytes_noRegWrites _ _ _

theorem dsWriteB16_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB16 c i) := by
  unfold dsWriteB16; exact dsStoreBytes_noRegWrites _ _ _

theorem dsAddRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsAddRtnU32 c i) := by
  unfold dsAddRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsSubRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsSubRtnU32 c i) := by
  unfold dsSubRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsRsubRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsRsubRtnU32 c i) := by
  unfold dsRsubRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsIncRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsIncRtnU32 c i) := by
  unfold dsIncRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsDecRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsDecRtnU32 c i) := by
  unfold dsDecRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinRtnI32_noRegWrites (i : DsFields) : NoRegWrites (dsMinRtnI32 c i) := by
  unfold dsMinRtnI32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxRtnI32_noRegWrites (i : DsFields) : NoRegWrites (dsMaxRtnI32 c i) := by
  unfold dsMaxRtnI32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsMinRtnU32 c i) := by
  unfold dsMinRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxRtnU32_noRegWrites (i : DsFields) : NoRegWrites (dsMaxRtnU32 c i) := by
  unfold dsMaxRtnU32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAndRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsAndRtnB32 c i) := by
  unfold dsAndRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsOrRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsOrRtnB32 c i) := by
  unfold dsOrRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsXorRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsXorRtnB32 c i) := by
  unfold dsXorRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMskorRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsMskorRtnB32 c i) := by
  unfold dsMskorRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrxchgRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsWrxchgRtnB32 c i) := by
  unfold dsWrxchgRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrxchg2RtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsWrxchg2RtnB32 c i) := by
  unfold dsWrxchg2RtnB32; exact dsWrxchg2_noRegWrites _ _ _

theorem dsWrxchg2st64RtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsWrxchg2st64RtnB32 c i) := by
  unfold dsWrxchg2st64RtnB32; exact dsWrxchg2_noRegWrites _ _ _

theorem dsCmpstRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstRtnB32 c i) := by
  unfold dsCmpstRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsCmpstRtnF32_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstRtnF32 c i) := by
  unfold dsCmpstRtnF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinRtnF32_noRegWrites (i : DsFields) : NoRegWrites (dsMinRtnF32 c i) := by
  unfold dsMinRtnF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxRtnF32_noRegWrites (i : DsFields) : NoRegWrites (dsMaxRtnF32 c i) := by
  unfold dsMaxRtnF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrapRtnB32_noRegWrites (i : DsFields) : NoRegWrites (dsWrapRtnB32 c i) := by
  unfold dsWrapRtnB32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAddRtnF32_noRegWrites (i : DsFields) : NoRegWrites (dsAddRtnF32 c i) := by
  unfold dsAddRtnF32; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsReadB32_noRegWrites (i : DsFields) : NoRegWrites (dsReadB32 c i) := by
  unfold dsReadB32; exact dsLoad_noRegWrites _ _ _ _

theorem dsRead2B32_noRegWrites (i : DsFields) : NoRegWrites (dsRead2B32 c i) := by
  unfold dsRead2B32; exact dsRead2_noRegWrites _ _ _

theorem dsRead2st64B32_noRegWrites (i : DsFields) : NoRegWrites (dsRead2st64B32 c i) := by
  unfold dsRead2st64B32; exact dsRead2_noRegWrites _ _ _

theorem dsReadI8_noRegWrites (i : DsFields) : NoRegWrites (dsReadI8 c i) := by
  unfold dsReadI8; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadU8_noRegWrites (i : DsFields) : NoRegWrites (dsReadU8 c i) := by
  unfold dsReadU8; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadI16_noRegWrites (i : DsFields) : NoRegWrites (dsReadI16 c i) := by
  unfold dsReadI16; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadU16_noRegWrites (i : DsFields) : NoRegWrites (dsReadU16 c i) := by
  unfold dsReadU16; exact dsLoad_noRegWrites _ _ _ _

theorem dsAddU64_noRegWrites (i : DsFields) : NoRegWrites (dsAddU64 c i) := by
  unfold dsAddU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsSubU64_noRegWrites (i : DsFields) : NoRegWrites (dsSubU64 c i) := by
  unfold dsSubU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsRsubU64_noRegWrites (i : DsFields) : NoRegWrites (dsRsubU64 c i) := by
  unfold dsRsubU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsIncU64_noRegWrites (i : DsFields) : NoRegWrites (dsIncU64 c i) := by
  unfold dsIncU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsDecU64_noRegWrites (i : DsFields) : NoRegWrites (dsDecU64 c i) := by
  unfold dsDecU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinI64_noRegWrites (i : DsFields) : NoRegWrites (dsMinI64 c i) := by
  unfold dsMinI64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxI64_noRegWrites (i : DsFields) : NoRegWrites (dsMaxI64 c i) := by
  unfold dsMaxI64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinU64_noRegWrites (i : DsFields) : NoRegWrites (dsMinU64 c i) := by
  unfold dsMinU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxU64_noRegWrites (i : DsFields) : NoRegWrites (dsMaxU64 c i) := by
  unfold dsMaxU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAndB64_noRegWrites (i : DsFields) : NoRegWrites (dsAndB64 c i) := by
  unfold dsAndB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsOrB64_noRegWrites (i : DsFields) : NoRegWrites (dsOrB64 c i) := by
  unfold dsOrB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsXorB64_noRegWrites (i : DsFields) : NoRegWrites (dsXorB64 c i) := by
  unfold dsXorB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMskorB64_noRegWrites (i : DsFields) : NoRegWrites (dsMskorB64 c i) := by
  unfold dsMskorB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWriteB64_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB64 c i) := by
  unfold dsWriteB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrite2B64_noRegWrites (i : DsFields) : NoRegWrites (dsWrite2B64 c i) := by
  unfold dsWrite2B64; exact dsWrite2_noRegWrites _ _ _

theorem dsWrite2st64B64_noRegWrites (i : DsFields) : NoRegWrites (dsWrite2st64B64 c i) := by
  unfold dsWrite2st64B64; exact dsWrite2_noRegWrites _ _ _

theorem dsCmpstB64_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstB64 c i) := by
  unfold dsCmpstB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsCmpstF64_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstF64 c i) := by
  unfold dsCmpstF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinF64_noRegWrites (i : DsFields) : NoRegWrites (dsMinF64 c i) := by
  unfold dsMinF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxF64_noRegWrites (i : DsFields) : NoRegWrites (dsMaxF64 c i) := by
  unfold dsMaxF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWriteB8D16Hi_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB8D16Hi c i) := by
  unfold dsWriteB8D16Hi; exact dsStoreBytes_noRegWrites _ _ _

theorem dsWriteB16D16Hi_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB16D16Hi c i) := by
  unfold dsWriteB16D16Hi; exact dsStoreBytes_noRegWrites _ _ _

theorem dsReadU8D16_noRegWrites (i : DsFields) : NoRegWrites (dsReadU8D16 c i) := by
  unfold dsReadU8D16; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadU8D16Hi_noRegWrites (i : DsFields) : NoRegWrites (dsReadU8D16Hi c i) := by
  unfold dsReadU8D16Hi; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadI8D16_noRegWrites (i : DsFields) : NoRegWrites (dsReadI8D16 c i) := by
  unfold dsReadI8D16; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadI8D16Hi_noRegWrites (i : DsFields) : NoRegWrites (dsReadI8D16Hi c i) := by
  unfold dsReadI8D16Hi; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadU16D16_noRegWrites (i : DsFields) : NoRegWrites (dsReadU16D16 c i) := by
  unfold dsReadU16D16; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadU16D16Hi_noRegWrites (i : DsFields) : NoRegWrites (dsReadU16D16Hi c i) := by
  unfold dsReadU16D16Hi; exact dsLoad_noRegWrites _ _ _ _

theorem dsAddF64_noRegWrites (i : DsFields) : NoRegWrites (dsAddF64 c i) := by
  unfold dsAddF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAddRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsAddRtnU64 c i) := by
  unfold dsAddRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsSubRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsSubRtnU64 c i) := by
  unfold dsSubRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsRsubRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsRsubRtnU64 c i) := by
  unfold dsRsubRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsIncRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsIncRtnU64 c i) := by
  unfold dsIncRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsDecRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsDecRtnU64 c i) := by
  unfold dsDecRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinRtnI64_noRegWrites (i : DsFields) : NoRegWrites (dsMinRtnI64 c i) := by
  unfold dsMinRtnI64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxRtnI64_noRegWrites (i : DsFields) : NoRegWrites (dsMaxRtnI64 c i) := by
  unfold dsMaxRtnI64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsMinRtnU64 c i) := by
  unfold dsMinRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxRtnU64_noRegWrites (i : DsFields) : NoRegWrites (dsMaxRtnU64 c i) := by
  unfold dsMaxRtnU64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsAndRtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsAndRtnB64 c i) := by
  unfold dsAndRtnB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsOrRtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsOrRtnB64 c i) := by
  unfold dsOrRtnB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsXorRtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsXorRtnB64 c i) := by
  unfold dsXorRtnB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMskorRtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsMskorRtnB64 c i) := by
  unfold dsMskorRtnB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrxchgRtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsWrxchgRtnB64 c i) := by
  unfold dsWrxchgRtnB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsWrxchg2RtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsWrxchg2RtnB64 c i) := by
  unfold dsWrxchg2RtnB64; exact dsWrxchg2_noRegWrites _ _ _

theorem dsWrxchg2st64RtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsWrxchg2st64RtnB64 c i) := by
  unfold dsWrxchg2st64RtnB64; exact dsWrxchg2_noRegWrites _ _ _

theorem dsCmpstRtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstRtnB64 c i) := by
  unfold dsCmpstRtnB64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsCmpstRtnF64_noRegWrites (i : DsFields) : NoRegWrites (dsCmpstRtnF64 c i) := by
  unfold dsCmpstRtnF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMinRtnF64_noRegWrites (i : DsFields) : NoRegWrites (dsMinRtnF64 c i) := by
  unfold dsMinRtnF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsMaxRtnF64_noRegWrites (i : DsFields) : NoRegWrites (dsMaxRtnF64 c i) := by
  unfold dsMaxRtnF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsReadB64_noRegWrites (i : DsFields) : NoRegWrites (dsReadB64 c i) := by
  unfold dsReadB64; exact dsLoad_noRegWrites _ _ _ _

theorem dsRead2B64_noRegWrites (i : DsFields) : NoRegWrites (dsRead2B64 c i) := by
  unfold dsRead2B64; exact dsRead2_noRegWrites _ _ _

theorem dsRead2st64B64_noRegWrites (i : DsFields) : NoRegWrites (dsRead2st64B64 c i) := by
  unfold dsRead2st64B64; exact dsRead2_noRegWrites _ _ _

theorem dsAddRtnF64_noRegWrites (i : DsFields) : NoRegWrites (dsAddRtnF64 c i) := by
  unfold dsAddRtnF64; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsCondxchg32RtnB64_noRegWrites (i : DsFields) : NoRegWrites (dsCondxchg32RtnB64 c i) := by
  unfold dsCondxchg32RtnB64; exact dsBody_noRegWrites _ _ _

theorem dsReadAddtidB32_noRegWrites (i : DsFields) : NoRegWrites (dsReadAddtidB32 c i) := by
  unfold dsReadAddtidB32; exact dsBody_noRegWrites _ _ _

theorem dsPkAddRtnF16_noRegWrites (i : DsFields) : NoRegWrites (dsPkAddRtnF16 c i) := by
  unfold dsPkAddRtnF16; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsPkAddRtnBf16_noRegWrites (i : DsFields) : NoRegWrites (dsPkAddRtnBf16 c i) := by
  unfold dsPkAddRtnBf16; exact dsDataReq_noRegWrites _ _ _ _ _ _

theorem dsConsume_noRegWrites (i : DsFields) : NoRegWrites (dsConsume c i) := by
  unfold dsConsume; exact dsAppendConsume_noRegWrites _ _

theorem dsAppend_noRegWrites (i : DsFields) : NoRegWrites (dsAppend c i) := by
  unfold dsAppend; exact dsAppendConsume_noRegWrites _ _

theorem dsWriteB96_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB96 c i) := by
  unfold dsWriteB96; exact dsStore_noRegWrites _ _

theorem dsWriteB128_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB128 c i) := by
  unfold dsWriteB128; exact dsStore_noRegWrites _ _

theorem dsReadB64TrB4_noRegWrites (i : DsFields) : NoRegWrites (dsReadB64TrB4 c i) := by
  unfold dsReadB64TrB4; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadB96TrB6_noRegWrites (i : DsFields) : NoRegWrites (dsReadB96TrB6 c i) := by
  unfold dsReadB96TrB6; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadB64TrB8_noRegWrites (i : DsFields) : NoRegWrites (dsReadB64TrB8 c i) := by
  unfold dsReadB64TrB8; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadB64TrB16_noRegWrites (i : DsFields) : NoRegWrites (dsReadB64TrB16 c i) := by
  unfold dsReadB64TrB16; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadB96_noRegWrites (i : DsFields) : NoRegWrites (dsReadB96 c i) := by
  unfold dsReadB96; exact dsLoad_noRegWrites _ _ _ _

theorem dsReadB128_noRegWrites (i : DsFields) : NoRegWrites (dsReadB128 c i) := by
  unfold dsReadB128; exact dsLoad_noRegWrites _ _ _ _

/-! ## Request lane masks -/

theorem ds2InputsP_exec (i : DsFields) (g : Loc → BitVec 64) :
    ((ds2InputsP c i).run g).exec = (execMaskP c).run g := by
  simp [ds2InputsP, Rd.run_bind]

theorem dsM0InputsP_exec (g : Loc → BitVec 64) :
    ((dsM0InputsP c).run g).exec = (execMaskP c).run g := by
  simp [dsM0InputsP, Rd.run_bind]

theorem ds2Addresses_masks (i : DsFields) (scale : Nat) (second : Bool) (inp : DsInputs)
    (d : VectorReq) : MasksOk inp.exec (ds2Addresses i scale second inp d) :=
  ⟨fun _ h => h, .inl rfl⟩

theorem dsAddtidAddresses_masks (i : DsFields) (m0 : BitVec 32) (inp : DsInputs) (d : VectorReq) :
    MasksOk inp.exec (dsAddtidAddresses i m0 inp d) :=
  ⟨fun _ h => h, .inl rfl⟩

theorem dsAppendAddresses_masks (i : DsFields) (m0 : BitVec 32) (inp : DsInputs) (d : VectorReq) :
    MasksOk inp.exec (dsAppendAddresses i m0 inp d) :=
  ⟨fun _ h => h, .inl rfl⟩

theorem MasksOk.condxchg {e : BitVec 64} {d : VectorReq} (h : MasksOk e d) (lanes : Nat)
    (base : BitVec 32) : MasksOk e (dsCondxchgAddresses lanes base d) := by
  unfold dsCondxchgAddresses; exact h.perLaneAddr _

/-- A `dsBody` hands over requests with good masks when its read program returns one. -/
theorem dsBody_masks (dsts : List (Nat × Nat)) (i : DsFields) (req : Rd VectorReq)
    (h : ∀ g, MasksOk ((execMaskP c).run g) (req.run g)) : ReqMasks c (dsBody c dsts i req) := by
  unfold dsBody
  apply ReqMasks.emptyMask
  intro g r hr m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX, runX_ite] at hr
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hm
  · simp only [Except.ok.injEq] at hr
    subst hr
    exact vectorResult_masks (h g) hm hv

theorem dsStoreBytes_masks (esz shift : Nat) (i : DsFields) :
    ReqMasks c (dsStoreBytes c esz shift i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    exact (dsCalculateAddressesP_masks i _ g).storeData _

theorem dsDataReq_masks (ret : Bool) (esz : Nat) (op : AtomicOp)
    (fp : BitVec 32 → VectorReq → VectorReq) (regs : List Nat) (i : DsFields) :
    ReqMasks c (dsDataReq c ret esz op fp regs i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    exact (dsCalculateAddressesP_masks i _ g).storeData _

theorem dsLoad_masks (esz n : Nat) (flags : VectorReq → VectorReq) (i : DsFields) :
    ReqMasks c (dsLoad c esz n flags i) :=
  dsBody_masks _ _ _ fun g => dsCalculateAddressesP_masks i _ g

theorem dsWrite2_masks (esz scale : Nat) (i : DsFields) : ReqMasks c (dsWrite2 c esz scale i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    rw [← ds2InputsP_exec i g]
    exact ds2Addresses_masks _ _ _ _ _

theorem dsWrxchg2_masks (esz scale : Nat) (i : DsFields) :
    ReqMasks c (dsWrxchg2 c esz scale i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    rw [← ds2InputsP_exec i g]
    exact ds2Addresses_masks _ _ _ _ _

theorem dsRead2_masks (esz scale : Nat) (i : DsFields) : ReqMasks c (dsRead2 c esz scale i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    rw [← ds2InputsP_exec i g]
    exact ds2Addresses_masks _ _ _ _ _

theorem dsAppendConsume_masks (op : AtomicOp) (i : DsFields) :
    ReqMasks c (dsAppendConsume c op i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    rw [← dsM0InputsP_exec g]
    exact dsAppendAddresses_masks _ _ _ _

theorem dsWriteAddtidB32_masks (i : DsFields) : ReqMasks c (dsWriteAddtidB32 c i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    rw [← dsM0InputsP_exec g]
    exact dsAddtidAddresses_masks _ _ _ _

theorem dsReadAddtidB32_masks (i : DsFields) : ReqMasks c (dsReadAddtidB32 c i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    rw [← dsM0InputsP_exec g]
    exact dsAddtidAddresses_masks _ _ _ _

theorem dsCondxchg32RtnB64_masks (i : DsFields) : ReqMasks c (dsCondxchg32RtnB64 c i) :=
  dsBody_masks _ _ _ fun g => by
    simp only [Rd.run_bind, Rd.run_pure']
    exact ((dsCalculateAddressesP_masks i _ g).condxchg _ _).storeData _

/-! ## Per-lane addresses -/

/-- Two-address forms: an EXEC lane's first address is `lds_base + u32(addr + offset0 * scale)`. -/
theorem ds2Addresses_lane (i : DsFields) (scale : Nat) (second : Bool) (inp : DsInputs)
    (d : VectorReq) (l : Fin 64) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (ds2Addresses i scale second inp d).perLaneAddr[l] = inp.ldsBase.setWidth 64 +
      (inp.addr l + BitVec.ofNat 32 (i.offset0 % 256 * scale)).setWidth 64 := by
  simp [ds2Addresses, dsAddress, hl, he]

/-- Two-address forms with the second address: an EXEC lane's second address is
`lds_base + u32(addr + offset1 * scale)`. -/
theorem ds2Addresses_lane2 (i : DsFields) (scale : Nat) (inp : DsInputs) (d : VectorReq)
    (l : Fin 64) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (ds2Addresses i scale true inp d).ds2PerLaneAddr[l] = inp.ldsBase.setWidth 64 +
      (inp.addr l + BitVec.ofNat 32 (i.offset1 % 256 * scale)).setWidth 64 := by
  simp [ds2Addresses, dsAddress, hl, he]

/-- Without the second address (`write2` with equal offsets) `ds2_per_lane_addr` is untouched. -/
theorem ds2Addresses_single (i : DsFields) (scale : Nat) (inp : DsInputs) (d : VectorReq)
    (l : Fin 64) : (ds2Addresses i scale false inp d).ds2PerLaneAddr[l] = d.ds2PerLaneAddr[l] := by
  simp [ds2Addresses]

/-- `*_addtid_b32`: an EXEC lane's address is the zero-extended 32-bit sum of the 64 KiB window
offset `(M0 + offset) & 0xffff`, `4 * lane` and the LDS base. -/
theorem dsAddtidAddresses_lane (i : DsFields) (m0 : BitVec 32) (inp : DsInputs) (d : VectorReq)
    (l : Fin 64) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (dsAddtidAddresses i m0 inp d).perLaneAddr[l] =
      (((m0 + BitVec.ofNat 32 ((i.offset1 % 256) * 256 + i.offset0 % 256)) &&& 0xffff) +
        BitVec.ofNat 32 (l.val * 4) + inp.ldsBase).setWidth 64 := by
  simp [dsAddtidAddresses, hl, he]

/-- `ds_append` / `ds_consume`: every EXEC lane has the one 64-bit address
`lds_base + M0 + offset`. -/
theorem dsAppendAddresses_lane (i : DsFields) (m0 : BitVec 32) (inp : DsInputs) (d : VectorReq)
    (l : Fin 64) (hl : l.val < inp.lanes) (he : inp.exec.getLsbD l = true) :
    (dsAppendAddresses i m0 inp d).perLaneAddr[l] = inp.ldsBase.setWidth 64 + m0.setWidth 64 +
      BitVec.ofNat 64 ((i.offset1 % 256) * 256 + i.offset0 % 256) := by
  simp [dsAppendAddresses, hl, he]

/-- `ds_condxchg32_rtn_b64`: every lane of the wave keeps bits 3-15 of its offset from the LDS
base. -/
theorem dsCondxchgAddresses_lane (lanes : Nat) (base : BitVec 32) (d : VectorReq) (l : Fin 64)
    (hl : l.val < lanes) :
    (dsCondxchgAddresses lanes base d).perLaneAddr[l] - base.setWidth 64 =
      (d.perLaneAddr[l] - base.setWidth 64) &&& 0xfff8 := by
  simp [dsCondxchgAddresses, hl]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- `ds_condxchg32_rtn_b64`: the offset from the LDS base is 8-byte aligned and below 64 KiB. -/
theorem dsCondxchgAddresses_slot (lanes : Nat) (base : BitVec 32) (d : VectorReq) (l : Fin 64)
    (hl : l.val < lanes) :
    ((dsCondxchgAddresses lanes base d).perLaneAddr[l] - base.setWidth 64) &&& 7 = 0 ∧
      ((dsCondxchgAddresses lanes base d).perLaneAddr[l] - base.setWidth 64).toNat < 65536 := by
  rw [dsCondxchgAddresses_lane lanes base d l hl]
  constructor
  · rw [BitVec.and_assoc, show (0xfff8 : BitVec 64) &&& 7 = 0 by decide]
    simp
  · rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end RjIsa.Verify.Mem
