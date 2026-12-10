-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Meta

/-!
# Issue metadata of a cdna5 memory instruction

The cdna5 (gfx1250) counterpart of `RjIsa.Mem.ClassMeta`: a class's issue metadata
(`RjIsa.Mem.Variant`: operation, addressing family, counter obligations, EXEC policy, unchanged
from cdna4) per value of the bit its generated constructor selects by. gfx1250 has no FLAT `seg`
or DS `gds` selector; its returning and non-returning atomics share a class and select their
counter by TH[0] (`gfx12_atomic_returns`: `LOADCNT` when it returns, else `STORECNT`).
`RjIsa.Mem.Cdna5.Gen.Meta` holds the metadata per cdna5 class (`tools/mem/gen_mem_meta_cdna5.py`).
-/

namespace RjIsa.Mem.Cdna5

open RjIsa.Mem

/-- The bit a cdna5 class's metadata selects by. -/
inductive Selector where
  | none
  /-- `amdgpu::gfx12_atomic_returns(inst_.th)`: TH bit 0.

  Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx12_cache_flags.h:136-139 @ e74d2436 -/
  | atomicReturns
  deriving DecidableEq, Repr

/-- A cdna5 memory class's metadata: the variant at each value of its selector. -/
structure ClassMeta where
  sel : Selector
  variants : Array Variant
  deriving Repr

/-- The variant of an instruction whose TH field is `th`. -/
def ClassMeta.variant (m : ClassMeta) (th : Nat) : Variant :=
  match m.sel with
  | .none => m.variants[0]!
  | .atomicReturns => m.variants[th % 2]!

end RjIsa.Mem.Cdna5
