-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Transpose

/-!
# gfx1250 transpose loads

The three `TransposeKind`s gfx1250 adds to cdna4's (`RjIsa.Mem.Transpose`): 4 `TR16_B128`
(`DS_LOAD_TR16_B128`, `GLOBAL_LOAD_TR16_B128`), 6 `WMMA_TR_B8` (`GLOBAL_LOAD_TR8_B64`) and 7
`CDNA5_DS_TR_B8` (`DS_LOAD_TR8_B64`), on a wave32 response. `response` extends
`RjIsa.Mem.Transpose.response` with them (`none`: a kind not modeled, such as the wave64 compact
forms gfx1250 never issues).
-/

namespace RjIsa.Mem.Cdna5.Transpose

open RjIsa.Mem.Transpose

/-- `transpose_tr16_b128` (not compact): in each group of `2 * numElems` lanes of a 32-lane half,
destination lane `g + h` halfword `k` is source lane `g + k` halfword `h`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:147-211 @ e74d2436 -/
def tr16B128 (r : Array (BitVec 8)) (numElems wf : Nat) : Array (BitVec 8) :=
  let bpl := numElems * 4
  let group := bpl / 2
  let halves := if wf > 32 then 2 else 1
  let out := Array.replicate (wf * bpl) (0 : BitVec 8)
  if group == 0 then out else
  (List.range halves).foldl (fun out half =>
    (List.range ((32 + group - 1) / group)).foldl (fun out gi =>
      let g := half * 32 + gi * group
      (List.range group).foldl (fun out h =>
        (List.range group).foldl (fun out k =>
          copyIn out r ((g + k) * bpl + h * 2) ((g + h) * bpl + k * 2) 2) out) out) out) out

/-- `transpose_cdna5_ds_tr_b8`: destination lane `l` byte `n` is source lane
`((l & ~0xf) | (((l >> 3) & 1) * 4)) + (n & 3) + 8 * (n >> 2)`, byte `l & 7` (eight bytes a lane).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:104-128 @ e74d2436 -/
def dsTrB8 (r : Array (BitVec 8)) (numElems wf : Nat) : Array (BitVec 8) :=
  let bpl := numElems * 4
  let out := Array.replicate r.size (0 : BitVec 8)
  (List.range wf).foldl (fun out l =>
    let base := (l - l % 16) + ((l >>> 3) % 2) * 4
    (List.range bpl).foldl (fun out n =>
      let src := base + n % 4 + 8 * (n / 4)
      out.setIfInBounds (l * bpl + n) (r.getD (src * bpl + l % 8) 0)) out) out

/-- `transpose_wmma_tr_b8` on a wave32 response of two dwords a lane: source lane `s` (0..31)
byte `b` goes to destination lane `8 * ((s >> 3) & 1) + b + 16 * (s >> 4)`, byte `s & 7`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:62-102 @ e74d2436 -/
def wmmaTrB8 (r : Array (BitVec 8)) : Array (BitVec 8) :=
  (List.range 32).foldl (fun out s =>
    (List.range 8).foldl (fun out b =>
      let l := 8 * ((s >>> 3) % 2) + b + 16 * (s >>> 4)
      out.setIfInBounds (l * 8 + s % 8) (r.getD (s * 8 + b) 0)) out)
    (Array.replicate (32 * 8) (0 : BitVec 8))

/-- `transpose_response` on gfx1250: cdna4's kinds and `TR16_B128`, `WMMA_TR_B8` (wave32, two
dwords a lane, so the element count stays), `CDNA5_DS_TR_B8`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:373-407 @ e74d2436 -/
def response (kind numElems wf : Nat) (r : Array (BitVec 8)) : Option (Array (BitVec 8)) :=
  match kind with
  | 4 => some (tr16B128 r numElems wf)
  | 6 => if numElems == 2 && wf == 32 then some (wmmaTrB8 r) else none
  | 7 => if numElems == 2 then some (dsTrB8 r numElems wf) else none
  | k => RjIsa.Mem.Transpose.response k numElems wf r

end RjIsa.Mem.Cdna5.Transpose
