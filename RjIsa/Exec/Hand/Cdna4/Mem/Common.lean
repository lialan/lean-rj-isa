-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsa.Glue.MemSmem
import RjIsa.Glue.MemFlat
import RjIsa.Glue.MemDs
import RjIsa.Glue.MemBuf

/-!
# Memory bodies (cdna4): encoding fields

The memory class bodies read the encoding's fields (`inst_.sbase`, `inst_.seg`, ...), not the
decoded operands; these read them from a decoded instruction by the encoding struct's field
names (`DecodedInst.fields`, 0 for a field the encoding lacks).
-/

namespace RjIsa.Exec.Hand.Cdna4.Mem

open RjIsa.Glue.Mem RjIsa.Mem

/-- An encoding field of a decoded instruction (0 when absent): `inst_.<name>`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:54-119 @ e74d2436 -/
def fld (i : Decode.DecodedInst) (name : String) : Nat := (i.fields.lookup name).getD 0

/-- `SmemMachineInst` of a decoded SMEM instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/machine_insts_cdna.h:36-49 @ e74d2436 -/
def smemFields (i : Decode.DecodedInst) : SmemFields :=
  { sbase := fld i "sbase", sdata := fld i "sdata", soffsetEn := fld i "soffset_en",
    glc := fld i "glc", imm := fld i "imm", op := fld i "op", offset := fld i "offset",
    soffset := fld i "soffset" }

/-- `FlatMachineInst` of a decoded FLAT instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:104-119 @ e74d2436 -/
def flatFields (i : Decode.DecodedInst) : FlatFields :=
  { offset := fld i "offset", pad12 := fld i "pad_12", lds := fld i "lds", seg := fld i "seg",
    sc0 := fld i "sc0", nt := fld i "nt", op := fld i "op", sc1 := fld i "sc1",
    addr := fld i "addr", data := fld i "data", saddr := fld i "saddr", acc := fld i "acc",
    vdst := fld i "vdst" }

/-- `DsMachineInst` of a decoded DS instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:54-65 @ e74d2436 -/
def dsFields (i : Decode.DecodedInst) : DsFields :=
  { offset0 := fld i "offset0", offset1 := fld i "offset1", gds := fld i "gds", op := fld i "op",
    acc := fld i "acc", addr := fld i "addr", data0 := fld i "data0", data1 := fld i "data1",
    vdst := fld i "vdst" }

/-- `MubufMachineInst` of a decoded MUBUF instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/machine_insts.h:67-84 @ e74d2436 -/
def mubufFields (i : Decode.DecodedInst) : MubufFields :=
  { offset := fld i "offset", offen := fld i "offen", idxen := fld i "idxen", sc0 := fld i "sc0",
    sc1 := fld i "sc1", lds := fld i "lds", nt := fld i "nt", op := fld i "op",
    vaddr := fld i "vaddr", vdata := fld i "vdata", srsrc := fld i "srsrc", acc := fld i "acc",
    soffset := fld i "soffset" }

/-- A VGPR or AccVGPR operand field: AccVGPR `n` is unified VGPR `256 + n` (the bodies'
`(inst_.acc ? 256u : 0u) + inst_.vdst`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat_exec.cpp:91 @ e74d2436 -/
def unifiedVgpr (acc reg : Nat) : Nat := (if acc != 0 then 256 else 0) + reg

end RjIsa.Exec.Hand.Cdna4.Mem
