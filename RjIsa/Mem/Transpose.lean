-- SPDX-License-Identifier: MIT
import RjIsa.Basic

/-!
# CU-level LDS transposes

The cdna4 transposing DS loads (`ds_read_b64_tr_b4`, `ds_read_b96_tr_b6`, `ds_read_b64_tr_b8`,
`ds_read_b64_tr_b16`) read each lane's bytes and then permute the wave's response across lanes
before the register writeback (`transpose_response`). The permutations are on the response bytes
(`num_elems * 4` per lane); a byte with no source stays 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:20-58 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/ds_transpose.h:215-372 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:282-293 @ e74d2436
-/

namespace RjIsa.Mem.Transpose

/-- Copy `n` bytes from `src[so]` to `out[dof]` when both ranges are inside. -/
def copyIn (out src : Array (BitVec 8)) (so dof n : Nat) : Array (BitVec 8) :=
  if so + n ≤ src.size && dof + n ≤ out.size then
    (List.range n).foldl (fun o i => o.set! (dof + i) (src.getD (so + i) 0)) out
  else out

/-- The little-endian dword at `o`. -/
def dwordAt (b : Array (BitVec 8)) (o : Nat) : Nat :=
  (List.range 4).foldl (fun acc i => acc ||| ((b.getD (o + i) 0).toNat <<< (8 * i))) 0

/-- Store the little-endian dword `v` at `o` when inside. -/
def setDword (b : Array (BitVec 8)) (o v : Nat) : Array (BitVec 8) :=
  if o + 4 ≤ b.size then
    (List.range 4).foldl (fun b i => b.set! (o + i) (BitVec.ofNat 8 (v >>> (8 * i)))) b
  else b

/-- `transpose_b64_tr_b8`. -/
def b64TrB8 (r : Array (BitVec 8)) (numElems wf : Nat) : Array (BitVec 8) :=
  let total := numElems * 4
  (List.range wf).foldl (fun out dl =>
    let sb := dl % 8
    let base := (dl - dl % 16) ||| ((dl / 8) % 2)
    (List.range total).foldl (fun out db =>
      copyIn out r ((base + 2 * db) * total + sb) (dl * total + db) 1) out)
    (Array.replicate r.size 0)

/-- `transpose_b64_tr_b16`. -/
def b64TrB16 (r : Array (BitVec 8)) (numElems wf : Nat) : Array (BitVec 8) :=
  let total := numElems * 4
  (List.range wf).foldl (fun out dl =>
    let sh := dl % 4
    let base := (dl - dl % 16) ||| ((dl / 4) % 4)
    (List.range (total / 2)).foldl (fun out h =>
      copyIn out r ((base + 4 * h) * total + sh * 2) (dl * total + h * 2) 2) out)
    (Array.replicate r.size 0)

/-- `transpose_b4` (`cdna4`: the CDNA4 lane and register placement). -/
def b4 (r : Array (BitVec 8)) (numElems wf : Nat) (cdna4 : Bool) : Array (BitVec 8) :=
  let total := numElems * 4
  let halves := if wf > 32 then 2 else 1
  (List.range halves).foldl (fun out half =>
    let laneBase := half * 32
    (List.range 4).foldl (fun out g =>
      let groupStart := g * 8
      let src (lig byte : Nat) : Nat :=
        let so := (laneBase + groupStart + lig) * total
        if so + byte < r.size then (r.getD (so + byte) 0).toNat else 0
      (List.range 16).foldl (fun out ni =>
        let shift := (ni % 2) * 4
        let packed := (List.range 8).foldl (fun acc lig =>
          acc ||| (((src lig (ni / 2) >>> shift) &&& 0xf) <<< (lig * 4))) 0
        let reg := if cdna4 then (groupStart / 8) % 2 else (groupStart / 16) % 2
        let dl := laneBase + (if cdna4 then groupStart &&& 16 else (groupStart &&& 8) * 2) + ni
        setDword out (dl * total + reg * 4) packed) out) out)
    (Array.replicate r.size 0)

/-- `transpose_b6` (`cdna4`: the CDNA4 source lanes). -/
def b6 (r : Array (BitVec 8)) (numElems wf : Nat) (cdna4 : Bool) : Array (BitVec 8) :=
  let total := numElems * 4
  let halves := if wf > 32 then 2 else 1
  (List.range halves).foldl (fun out half =>
    let laneBase := half * 32
    (List.range 2).foldl (fun out pass =>
      let srcDw (ii dw : Nat) : Nat :=
        let sl := if cdna4 then pass * 16 + ii else 8 * (ii / 4) + ii % 4 + pass * 4
        let so := (laneBase + sl) * total
        if so + dw * 4 + 4 ≤ r.size then dwordAt r (so + dw * 4) else 0
      (List.range 16).foldl (fun out ol =>
        let inBit := ol * 6
        let outDw := (List.range 16).foldl (fun (od : Array Nat) il =>
          let outBit := il * 6
          let di := inBit / 32
          let bo := inBit % 32
          let e0 := srcDw il di >>> bo
          let e := (if bo > 26 then e0 ||| (srcDw il (di + 1) <<< (32 - bo)) else e0) &&& 0x3f
          let odi := outBit / 32
          let obo := outBit % 32
          let od := od.modify odi fun x => (x ||| (e <<< obo)) % 2 ^ 32
          if obo > 26 then od.modify (odi + 1) fun x => (x ||| (e >>> (32 - obo))) % 2 ^ 32
          else od) #[0, 0, 0, 0]
        let dl := laneBase + ol + pass * 16
        (List.range 3).foldl (fun out dw => setDword out (dl * total + dw * 4) (outDw.getD dw 0))
          out) out) out)
    (Array.replicate r.size 0)

/-- `transpose_response` for the cdna4 DS transposes (`TransposeKind`: 3 `B64_TR_B8`,
5 `B64_TR_B16`, 1/8 `TR_B4`/`CDNA4_TR_B4`, 2/9 `TR_B6`/`CDNA4_TR_B6`); other kinds are not
cdna4's and leave the response (`none`: not modeled). -/
def response (kind numElems wf : Nat) (r : Array (BitVec 8)) : Option (Array (BitVec 8)) :=
  match kind with
  | 0 => some r
  | 3 => some (b64TrB8 r numElems wf)
  | 5 => some (b64TrB16 r numElems wf)
  | 1 => some (b4 r numElems wf false)
  | 8 => some (b4 r numElems wf true)
  | 2 => some (b6 r numElems wf false)
  | 9 => some (b6 r numElems wf true)
  | _ => none

end RjIsa.Mem.Transpose
