-- SPDX-License-Identifier: MIT
import RjIsa.Arch
import RjIsa.Launch.Bytes

/-!
# ELF64 records and AMDGPU code objects

The loader rocjitsu's standalone launch path uses (`rocjitsu::Executable` and
`AmdGpuCodeObject`), on the bytes of the file:

* `Ehdr`, `Phdr`, `Shdr`, `Sym`, `Rela`: the ELF64 little-endian records (`amdgpu_elf.h`), read
  at an offset the caller has bounds-checked;
* `readTable`: `read_elf_table` (count, stride and range checks);
* `loadProgramHeaders`: `CodeObject::load_program_headers` (PT_LOAD sanity);
* `CodeObject.parse`: the `AmdGpuCodeObject` constructors and `load_sections` (section-table
  checks, the `.kd` symbol map from SYMTAB and DYNSYM, the target from `EF_AMDGPU_MACH` and the
  offload-bundle id);
* `Arch.ofElfMachine?`, `Arch.ofCodeObjectId?`: the target registry lookups.

Relocations are validated (record sizes) and listed (`CodeObject.relas`) but never applied:
rocjitsu's `load_to_memory` copies PT_LOAD file bytes only (`RjIsa.Launch.Image`).
-/

namespace RjIsa.Launch

/-- `Elf64_Ehdr` (the fields the loader reads).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:287-302 @ e74d2436 -/
structure Ehdr where
  ident : ByteArray
  type : Nat
  machine : Nat
  phoff : Nat
  shoff : Nat
  flags : Nat
  phentsize : Nat
  phnum : Nat
  shentsize : Nat
  shnum : Nat
  shstrndx : Nat

def Ehdr.size : Nat := 64

def Ehdr.read (b : ByteArray) (o : Nat := 0) : Ehdr where
  ident := slice b o 16
  type := u16 b (o + 16)
  machine := u16 b (o + 18)
  phoff := u64 b (o + 32)
  shoff := u64 b (o + 40)
  flags := u32 b (o + 48)
  phentsize := u16 b (o + 54)
  phnum := u16 b (o + 56)
  shentsize := u16 b (o + 58)
  shnum := u16 b (o + 60)
  shstrndx := u16 b (o + 62)

/-- `e_ident[EI_ABIVERSION]`: 1..4 are code object V3..V6 (`ELFABIVERSION_AMDGPU_HSA_V*`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:46-50 @ e74d2436 -/
def Ehdr.abiVersion (e : Ehdr) : Nat := byteAt e.ident 8
def Ehdr.osabi (e : Ehdr) : Nat := byteAt e.ident 7
def Ehdr.elfClass (e : Ehdr) : Nat := byteAt e.ident 4

/-- `is_elf`: the four magic bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:59 @ e74d2436 -/
def Ehdr.isElf (e : Ehdr) : Bool :=
  byteAt e.ident 0 == 0x7f && byteAt e.ident 1 == 0x45 && byteAt e.ident 2 == 0x4c &&
    byteAt e.ident 3 == 0x46

/-- ELF constants of `amdgpu_elf.h`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:38-61 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:182-200 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:252-260 @ e74d2436 -/
def ELFCLASS64 : Nat := 2
def ELFOSABI_NONE : Nat := 0
def ELFOSABI_AMDGPU_HSA : Nat := 64
def ET_REL : Nat := 1
def ET_DYN : Nat := 3
def SHT_NULL : Nat := 0
def SHT_SYMTAB : Nat := 2
def SHT_RELA : Nat := 4
def SHT_NOTE : Nat := 7
def SHT_NOBITS : Nat := 8
def SHT_REL : Nat := 9
def SHT_DYNSYM : Nat := 11
def SHF_ALLOC : Nat := 2
def SHF_EXECINSTR : Nat := 4
def NT_AMDGPU_METADATA : Nat := 32
def PT_LOAD : Nat := 1
def EF_AMDGPU_MACH : Nat := 0xff

/-- `Elf64_Phdr`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:307-316 @ e74d2436 -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  deriving Repr, Inhabited, DecidableEq

def Phdr.size : Nat := 56

def Phdr.read (b : ByteArray) (o : Nat) : Phdr where
  type := u32 b o
  flags := u32 b (o + 4)
  offset := u64 b (o + 8)
  vaddr := u64 b (o + 16)
  filesz := u64 b (o + 32)
  memsz := u64 b (o + 40)

/-- `Elf64_Shdr`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:362-373 @ e74d2436 -/
structure Shdr where
  name : Nat
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  entsize : Nat
  deriving Repr, Inhabited, DecidableEq

def Shdr.size' : Nat := 64

def Shdr.read (b : ByteArray) (o : Nat) : Shdr where
  name := u32 b o
  type := u32 b (o + 4)
  flags := u64 b (o + 8)
  addr := u64 b (o + 16)
  offset := u64 b (o + 24)
  size := u64 b (o + 32)
  link := u32 b (o + 40)
  info := u32 b (o + 44)
  entsize := u64 b (o + 56)

/-- `Elf64_Sym` (name offset and value).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:384-391 @ e74d2436 -/
structure Sym where
  name : Nat
  value : Nat
  deriving Repr, Inhabited

def Sym.size : Nat := 24

def Sym.read (b : ByteArray) (o : Nat) : Sym := { name := u32 b o, value := u64 b (o + 8) }

/-- `Elf64_Rela`: offset, type (`r_info` low word), symbol (`r_info` high word), addend.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:404-408 @ e74d2436 -/
structure Rela where
  offset : Nat
  type : Nat
  sym : Nat
  addend : Int
  deriving Repr, Inhabited, DecidableEq

def Rela.read (b : ByteArray) (o : Nat) : Rela :=
  let info := u64 b (o + 8)
  let a := u64 b (o + 16)
  { offset := u64 b o, type := info % 2 ^ 32, sym := info / 2 ^ 32,
    addend := if a < 2 ^ 63 then (a : Int) else (a : Int) - 2 ^ 64 }

/-- `read_elf_table`: `count` records of `recSize` bytes every `stride` bytes from `offset`; none
when the stride is shorter than a record, `count * stride` overflows 64 bits, or the table does
not fit in the image.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:433-452 @ e74d2436 -/
def readTable {α : Type} (b : ByteArray) (offset count stride recSize : Nat)
    (rd : ByteArray → Nat → α) : Option (Array α) :=
  if count == 0 then some #[]
  else if stride < recSize || stride > (2 ^ 64 - 1) / count then none
  else
    let tableSize := count * stride
    if offset > b.size || tableSize > b.size - offset then none
    else some ((Array.range count).map fun i => rd b (offset + i * stride))

/-- `CodeObject::load_program_headers`: the program-header table must use 56-byte entries when
non-empty and fit in the image; every PT_LOAD's file range must lie in the image, `p_filesz ≤
p_memsz`, and `p_vaddr + p_memsz` must not overflow 64 bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/code_object.h:206-230 @ e74d2436 -/
def loadProgramHeaders (b : ByteArray) (e : Ehdr) : Option (Array Phdr) :=
  if e.phnum != 0 && e.phentsize != Phdr.size then none
  else match readTable b e.phoff e.phnum e.phentsize Phdr.size Phdr.read with
    | none => none
    | some ph =>
      let bad := ph.any fun p =>
        p.type == PT_LOAD &&
          ((p.filesz != 0 && (p.offset > b.size || p.filesz > b.size - p.offset)) ||
            p.filesz > p.memsz || p.memsz > 2 ^ 64 - 1 - p.vaddr)
      if bad then none else some ph

/-- `EF_AMDGPU_MACH_AMDGCN_*` of each registered target.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_elf.h:63-76 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/target_descriptor.h:16 @ e74d2436 -/
def _root_.RjIsa.Arch.elfMachine : Arch → Nat
  | .gfx908 => 0x30 | .gfx90a => 0x3f | .gfx942 => 0x4c | .gfx950 => 0x4f
  | .gfx1010 => 0x33 | .gfx1030 => 0x36 | .gfx1100 => 0x41 | .gfx1150 => 0x43
  | .gfx1200 => 0x48 | .gfx1201 => 0x4e | .gfx1250 => 0x49 | .gfx1251 => 0x5a

/-- Every registered target, in registry order. -/
def allArchs : List Arch :=
  [.gfx908, .gfx90a, .gfx942, .gfx950, .gfx1010, .gfx1030, .gfx1100, .gfx1150, .gfx1200,
   .gfx1201, .gfx1250, .gfx1251]

/-- `IsaTargetRegistry::find_target_by_elf_machine` (`target_from_machine_flags` passes
`e_flags & EF_AMDGPU_MACH`); 0 and unregistered machines (gfx940, gfx941, ...) are invalid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/target_registry.cpp:220-232 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_code_object.cpp:65-69 @ e74d2436 -/
def _root_.RjIsa.Arch.ofElfMachine? (m : Nat) : Option Arch :=
  if m == 0 then none else allArchs.find? (·.elfMachine == m)

/-- `IsaTargetRegistry::find_target_by_code_object_id`: an exact match of the binding id
(`gfx950`); a target-id with features (`gfx950:xnack-`) does not match.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/target_registry.cpp:234-247 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_code_object.cpp:71-75 @ e74d2436 -/
def _root_.RjIsa.Arch.ofCodeObjectId? (id : String) : Option Arch :=
  allArchs.find? (·.name == id)

/-- A section `load_sections` keeps: its index, name and header. -/
structure Section where
  index : Nat
  name : String
  hdr : Shdr

/-- A parsed AMDGPU code object (`AmdGpuCodeObject`): the image, its header, program headers and
kept sections, the `.kd` symbols in table order (a later symbol of the same kernel replaces an
earlier one, as `kd_offsets_[name] = value` does), the relocation records of its RELA sections
(not applied), the offload kind and triple when it came from a bundle, and the target (`none`
for `ROCJITSU_CODE_TARGET_INVALID`). -/
structure CodeObject where
  image : ByteArray
  ehdr : Ehdr
  phdrs : Array Phdr
  sections : Array Section
  kdSymbols : Array (String × Nat)
  relas : Array (String × Rela)
  offloadKind : String := ""
  triple : String := ""
  target : Option Arch

/-- `AmdGpuCodeObject::kernel_descriptor_offset`: the `.kd` symbol value of the kernel, 0 when
there is none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_code_object.cpp:360-363 @ e74d2436 -/
def CodeObject.kdOffset (co : CodeObject) (kernel : String) : Nat :=
  co.kdSymbols.foldl (fun acc (n, v) => if n == kernel then v else acc) 0

/-- The PT_LOAD program headers. -/
def CodeObject.loads (co : CodeObject) : Array Phdr := co.phdrs.filter (·.type == PT_LOAD)

/-- The `.kd` symbols of one SYMTAB/DYNSYM section (`load_sections`' second loop body): a table
or string table outside the image, or a link out of range, skips the section; a name offset past
the string table skips the symbol; a name longer than 3 bytes ending in `.kd` maps the kernel name
to the symbol value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_code_object.cpp:322-356 @ e74d2436 -/
def kdSymbolsOf (b : ByteArray) (hdrs : Array Shdr) (st : Shdr) : Array (String × Nat) :=
  if !fitsInBounds st.offset st.size b.size || st.link ≥ hdrs.size then #[]
  else
    let str := hdrs[st.link]!
    if !fitsInBounds str.offset str.size b.size || st.entsize == 0 then #[]
    else
      let n := st.size / st.entsize
      (Array.range n).foldl (fun acc i =>
        let sym := Sym.read b (st.offset + i * st.entsize)
        if sym.name ≥ str.size then acc
        else
          let name := cstr b (str.offset + sym.name) (str.size - sym.name)
          if name.length > 3 && name.endsWith ".kd" then
            acc.push (String.ofList (name.toList.take (name.length - 3)), sym.value)
          else acc) #[]

/-- Why `load_sections` rejects an image. -/
inductive SectionError where
  | entsize | table | shstrndx | shstrtab | symEntsize (i : Nat) | relEntsize (i : Nat)
  | execName (i : Nat) | range (i : Nat)
  deriving Repr, DecidableEq

/-- `AmdGpuCodeObject::load_sections`: 64-byte section headers in the image, a valid string
table; per non-NULL section: SYMTAB/DYNSYM entries of 24 bytes, REL/RELA entries of 16/24 bytes
unless the section targets a non-allocated section, a NOBITS section kept only when allocated and
executable, an unnamed (name offset past the string table) section skipped unless it is allocated
and executable (then the image is invalid), and the file range of every other kept section in
the image. Then the `.kd` symbols of every SYMTAB and DYNSYM section, in section order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_code_object.cpp:203-358 @ e74d2436 -/
def loadSections (b : ByteArray) (e : Ehdr) :
    Except SectionError (Array Section × Array (String × Nat) × Array (String × Rela)) := do
  if e.shentsize != Shdr.size' then throw .entsize
  let some hdrs := readTable b e.shoff e.shnum e.shentsize Shdr.size' Shdr.read
    | throw .table
  if e.shstrndx ≥ hdrs.size then throw .shstrndx
  let strtab := hdrs[e.shstrndx]!
  if !fitsInBounds strtab.offset strtab.size b.size then throw .shstrtab
  let mut secs : Array Section := #[]
  let mut relas : Array (String × Rela) := #[]
  for i in [0:hdrs.size] do
    let s := hdrs[i]!
    if s.type == SHT_NULL then continue
    if (s.type == SHT_SYMTAB || s.type == SHT_DYNSYM) && s.entsize != Sym.size then
      throw (.symEntsize i)
    let relSize := if s.type == SHT_RELA then 24 else if s.type == SHT_REL then 16 else 0
    let nonallocTarget := s.info != 0 && s.info < hdrs.size &&
      hdrs[s.info]!.type != SHT_NULL && hdrs[s.info]!.flags &&& SHF_ALLOC == 0
    if relSize != 0 && s.entsize != relSize && !nonallocTarget then throw (.relEntsize i)
    let allocExec := s.flags &&& (SHF_ALLOC ||| SHF_EXECINSTR) == SHF_ALLOC ||| SHF_EXECINSTR
    if s.type == SHT_NOBITS && !allocExec then continue
    if s.name ≥ strtab.size then
      if allocExec then throw (.execName i)
      continue
    if s.type != SHT_NOBITS && !fitsInBounds s.offset s.size b.size then throw (.range i)
    let name := cstr b (strtab.offset + s.name) (strtab.size - s.name)
    secs := secs.push { index := i, name, hdr := s }
    if s.type == SHT_RELA && s.entsize == 24 then
      relas := relas ++ (Array.range (s.size / 24)).map fun k =>
        (name, Rela.read b (s.offset + k * 24))
  let kds := hdrs.foldl (fun acc s =>
    if s.type == SHT_SYMTAB || s.type == SHT_DYNSYM then acc ++ kdSymbolsOf b hdrs s else acc) #[]
  return (secs, kds, relas)

/-- Why a code object or an executable is invalid. -/
inductive LoadError where
  | short
  | notElf
  | notElf64
  | osabi (v : Nat)
  | programHeaders
  | sections (e : SectionError)
  | bundleTargetMismatch (bundle elf : String)
  | fatbin (why : String)
  deriving Repr, DecidableEq

def LoadError.describe : LoadError → String
  | .short => "image shorter than an ELF64 header"
  | .notElf => "not an ELF image"
  | .notElf64 => "not ELFCLASS64"
  | .osabi v => s!"unsupported EI_OSABI {v}"
  | .programHeaders => "invalid program headers"
  | .sections e => s!"invalid sections: {repr e}"
  | .bundleTargetMismatch b e => s!"bundle target {b} disagrees with ELF target {e}"
  | .fatbin why => s!"invalid .hip_fatbin: {why}"

/-- The `AmdGpuCodeObject` constructors on an in-memory image: an ELF64 AMDGPU-HSA image whose
program headers and sections load. A code object from an offload bundle (`bundle = some (kind,
triple)`) takes the bundle's target when the triple names one, and is invalid when that disagrees
with the ELF machine; otherwise the target is the ELF machine's.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/amdgpu_code_object.cpp:127-197 @ e74d2436 -/
def CodeObject.parse (b : ByteArray) (bundle : Option (String × String) := none) :
    Except LoadError CodeObject := do
  if b.size < Ehdr.size then throw .short
  let e := Ehdr.read b
  if !e.isElf || e.elfClass != ELFCLASS64 || e.osabi != ELFOSABI_AMDGPU_HSA then throw .notElf
  let some ph := loadProgramHeaders b e | throw .programHeaders
  let (secs, kds, relas) ← (loadSections b e).mapError LoadError.sections
  let elfTarget := Arch.ofElfMachine? (e.flags &&& EF_AMDGPU_MACH)
  let (kind, triple, target) ← match bundle with
    | none => pure ("", "", elfTarget)
    | some (kind, triple) =>
      let bt := Arch.ofCodeObjectId? triple
      match bt, elfTarget with
      | some x, some y =>
        if x != y then throw (.bundleTargetMismatch x.name y.name) else pure (kind, triple, some x)
      | some x, none => pure (kind, triple, some x)
      | none, t => pure (kind, triple, t)
  return { image := b, ehdr := e, phdrs := ph, sections := secs, kdSymbols := kds, relas,
           offloadKind := kind, triple, target }

/-- `CLANG_OFFLOAD_MAGIC_STR`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.h:68-71 @ e74d2436 -/
def clangOffloadMagic : String := "__CLANG_OFFLOAD_BUNDLE__"

/-- One bundle entry of a `.hip_fatbin` section (`Executable::load_hip_fatbin` loop body): its
offset, size and id read with bounds checks; an id of at most five `-`-separated parts is invalid;
a `hip`/`hipv4` entry is a code object for `parts[5]`, a `host` entry is skipped, any other kind
is invalid. Returns the cursor after the entry and the code object, if any.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:255-308 @ e74d2436 -/
def fatbinEntry (f : ByteArray) (cursor : Nat) :
    Except LoadError (Nat × Option CodeObject) := do
  if !fitsInBounds cursor 24 f.size then throw (.fatbin "truncated entry")
  let off := u64 f cursor
  let size := u64 f (cursor + 8)
  let idSize := u64 f (cursor + 16)
  let cursor := cursor + 24
  if !fitsInBounds cursor idSize f.size then throw (.fatbin "truncated entry id")
  let id := latin1 (slice f cursor idSize)
  let cursor := cursor + idSize
  let parts := if id.isEmpty then [] else id.splitOn "-"
  if parts.length ≤ 5 then throw (.fatbin s!"entry id {id}")
  let kind := parts[0]!
  if kind == "hip" || kind == "hipv4" then
    if !fitsInBounds off size f.size then throw (.fatbin "entry outside the bundle")
    let co ← CodeObject.parse (slice f off size) (some (kind, parts[5]!))
    return (cursor, some co)
  else if kind == "host" then return (cursor, none)
  else throw (.fatbin s!"entry kind {kind}")

/-- `Executable::load_hip_fatbin`: the 24-byte magic, the entry count (at most the remaining bytes
over 24), then every entry in order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:221-310 @ e74d2436 -/
def loadHipFatbin (f : ByteArray) : Except LoadError (Array CodeObject) := do
  if !fitsInBounds 0 24 f.size then throw (.fatbin "no magic")
  if latin1 (slice f 0 24) != clangOffloadMagic then throw (.fatbin "bad magic")
  if !fitsInBounds 24 8 f.size then throw (.fatbin "no entry count")
  let n := u64 f 24
  if n > (f.size - 32) / 24 then throw (.fatbin "entry count exceeds the bundle")
  let mut cursor := 32
  let mut out := #[]
  for _ in [0:n] do
    let (c, co) ← fatbinEntry f cursor
    cursor := c
    if let some co := co then out := out.push co
  return out

/-- `Executable::load_fat_binary`: the host ELF's section table (stride at least 64 bytes) and
string table must load; every named, non-NULL section must lie in the image; each `.hip_fatbin`
section is a bundle. A host ELF without one is a valid executable with no code objects.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:159-219 @ e74d2436 -/
def loadFatBinary (b : ByteArray) (e : Ehdr) : Except LoadError (Array CodeObject) := do
  let some hdrs := readTable b e.shoff e.shnum e.shentsize Shdr.size' Shdr.read
    | throw (.fatbin "host section table")
  if e.shstrndx ≥ hdrs.size then throw (.fatbin "host shstrndx")
  let strtab := hdrs[e.shstrndx]!
  if !fitsInBounds strtab.offset strtab.size b.size then throw (.fatbin "host shstrtab")
  let mut out := #[]
  for s in hdrs do
    if s.type == SHT_NULL || s.name ≥ strtab.size then continue
    if !fitsInBounds s.offset s.size b.size then throw (.fatbin "host section outside the image")
    if cstr b (strtab.offset + s.name) (strtab.size - s.name) == ".hip_fatbin" then
      out := out ++ (← loadHipFatbin (slice b s.offset s.size))
  return out

/-- `Executable::parse_image`: an ELF64 image is either an AMDGPU-HSA device code object (its
program headers checked, then one `AmdGpuCodeObject`) or, with EI_OSABI NONE, a host object
whose `.hip_fatbin` sections carry Clang offload bundles. The result lists the registered code
objects in registration order; any failure makes the whole executable invalid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:83-121 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:149-157 @ e74d2436 -/
def parseExecutable (b : ByteArray) : Except LoadError (Array CodeObject) := do
  if b.size < Ehdr.size then throw .short
  let e := Ehdr.read b
  if !e.isElf then throw .notElf
  if e.elfClass != ELFCLASS64 then throw .notElf64
  if e.osabi == ELFOSABI_AMDGPU_HSA then
    if (loadProgramHeaders b e).isNone then throw .programHeaders
    return #[← CodeObject.parse b]
  else if e.osabi == ELFOSABI_NONE then loadFatBinary b e
  else throw (.osabi e.osabi)

/-- `Executable::code_object(target, index)` over the registered code objects.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/executable.cpp:125-139 @ e74d2436 -/
def codeObjectsFor (cos : Array CodeObject) (a : Arch) : Array CodeObject :=
  cos.filter (·.target == some a)

end RjIsa.Launch
