# Buffer formats (U-BUFFMT)

`RjIsa/Mem/BufFmt.lean` is the pure Lean semantics of the typed buffer formats of MTBUF and
MUBUF `*_FORMAT_*` instructions, as rocjitsu implements them at the pinned commit
(`vm/amdgpu/buffer_format.{h,cpp}`, `buffer_format_detail.h`, the `hwfloat` UNORM helper and the
`util` FP16 helpers). Every ported definition has an `Upstream:` line. The laws are in
`RjIsa/Verify/BufFmt.lean`; the differential checks are `isatest_buffmt` (`RjIsaTest/BufFmt/`)
against a direct C++ oracle (`oracle/buffmt/`) and against the O1 memory corpus.

## Format table

cdna4 (gfx950) uses the GFX9 numbering: the format id is `dfmt | nfmt << 4` (MTBUF: the
instruction's `dfmt`/`nfmt`; MUBUF: the V#'s DATA_FORMAT `word3[18:15]` and NUM_FORMAT
`word3[14:12]`). `ok` decodes, `-` is rejected (`decode` = `none`, the instruction reports
`unsupportedOperandValue`). Channel R is the low bits.

| dfmt | widths (R,G,B,A) | bytes | UNORM (0) | SNORM (1) | USCALED (2) | SSCALED (3) | UINT (4) | SINT (5) | (6) | FLOAT (7) |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | empty | 0 | ok | ok | ok | ok | ok | ok | ok | ok |
| 1 | 8 | 1 | ok | ok | ok | ok | ok | ok | - | - |
| 2 | 16 | 2 | ok | ok | ok | ok | ok | ok | - | ok |
| 3 | 8,8 | 2 | ok | ok | ok | ok | ok | ok | - | - |
| 4 | 32 | 4 | ok | ok | ok | ok | ok | ok | - | ok |
| 5 | 16,16 | 4 | ok | ok | ok | ok | ok | ok | - | ok |
| 6 | 11,11,10 | 4 | ok | ok | ok | ok | ok | ok | - | ok |
| 7 | 10,11,11 | 4 | ok | ok | ok | ok | ok | ok | - | ok |
| 8 | 2,10,10,10 | 4 | ok | ok | ok | ok | ok | ok | - | - |
| 9 | 10,10,10,2 | 4 | ok | ok | ok | ok | ok | ok | - | - |
| 10 | 8,8,8,8 | 4 | ok | ok | ok | ok | ok | ok | - | - |
| 11 | 32,32 | 8 | ok | ok | ok | ok | ok | ok | - | ok |
| 12 | 16,16,16,16 | 8 | ok | ok | ok | ok | ok | ok | - | ok |
| 13 | 32,32,32 | 12 | ok | ok | ok | ok | ok | ok | - | ok |
| 14 | 32,32,32,32 | 16 | ok | ok | ok | ok | ok | ok | - | ok |
| 15 | - | - | - | - | - | - | - | - | - | - |

`dfmt = 0` is the empty UINT format for every `nfmt` (also 6 and above 7); `nfmt > 7` is
rejected otherwise. The other numberings are ported because the conversion functions take the
numbering as a parameter: GFX11 (unified, ids 0-63), RDNA1 (0-77) and RDNA2 (0-77 without 30-35,
37-42, 46, 47). `rejected` in `RjIsa/Verify/BufFmt.lean` is the closed form of every rejected set.

## Semantics

Decoding (`decode`, `decodeGfx9`, `decodeRdna`, `decodeUnified`): a `Format` is four channel
widths and a `Number` (UNORM, SNORM, USCALED, SSCALED, UINT, SINT, FLOAT).

Loads (`unpackComponent`, `unpackFormat`): each channel's bits, then

* UINT: the bits; SINT: sign-extended; FLOAT32: the bits; FLOAT16: exact widening
  (`util::f16_to_f32`); 10/11-bit floats: exact (`ldexp`), NaN keeps its payload;
* UNORM `float(v) / float(mask(w))`, SNORM `max(-1, float(s) / float(mask(w-1)))`, USCALED
  `float(v)`, SSCALED `float(s)`: host FP32, nearest even (`RjArith.Float.Host`);
* the destination selectors (`(sel >> 3i) & 7`): 4-7 read channel 0-3, 1 reads integer 1 or
  `1.0f`, others 0. Typed accesses use XYZW; untyped loads use the V#'s DST_SEL; a lane without
  data (not in `lane_mask`) reads every channel as 0, so its selector-1 components are 1.

Stores (`pack`, `packFormat`): per channel, the shader component the selectors route to it
(`qualifiedStoreComponent`; GFX11: `gfx11StoreComponent`), then

* UINT, SINT, FLOAT32: the low `w` bits (GFX11 saturates narrower integers);
* UNORM of width 2, 8, 10, 16: `hwfloat::unorm_from_f32` (integer quantization, nearest even);
* FLOAT16: `util::f32_to_f16` (GFX11: truncating); 10/11-bit floats: NaN is the quiet NaN, values
  at or below 0 are 0, `+inf` is infinity, values at or above the largest finite value saturate,
  others round to nearest even;
* otherwise `double` arithmetic on the FP32 input (NaN as 0): UNORM
  `round_even(clamp(x, 0, 1) * mask(w))`, SNORM `round_even(clamp(x, -1, 1) * mask(w-1))`,
  USCALED `trunc(clamp(x, 0, mask(w)))`, SSCALED `trunc(clamp(x, -2^(w-1), mask(w-1)))`; the
  products are rounded to 53 bits (`dmul`), exactly as the host does.

Untyped stores resolve the descriptor's selectors first (`resolveStoreSelectors`, a measured
allowlist outside GFX11); a refused view is a failure. cdna4 zero-fills a selected channel the
shader did not supply (`cdna4Missing`).

D16: loads write two halves per register (`d16LoadHalf`: integers keep the low half, FLOAT32
formats truncate to FP16, others round to nearest even; D16_HI writes the high half). cdna4 has
SRAM ECC (`cdna4SramEcc`), so the other half of a partially written register is 0. Stores widen
each half (SINT sign-extends, UINT zero-extends, others `f16_to_f32`).

Modes: no conversion reads MODE, the semantics mode or `packed_denorm_mode`. The code is integer
arithmetic, the `util` FP16 helpers and host `float`/`double` operations in the default
environment (nearest even, denormals kept). rocjitsu never changes the host rounding mode around
these calls, and `packed_denorm_mode` is read only by DS (`memory_pipeline.cpp:1889`).

## Interface for U-ADDR and U-MEMSYS

U-ADDR (the MTBUF/MUBUF bodies, `cdna4/{mtbuf,mubuf}_exec.cpp`):

1. `prepare : PrepIn → Prep` is `prepare_buffer_format`. Inputs: `backed`
   (`buffer_resource_range_is_backed` for `srsrc * 4`), `word3` (V# word 3), `format`
   (`some (dfmt ||| nfmt <<< 4)` for MTBUF, `none` for MUBUF), `components` (1-4, from the
   opcode), `isLoad`, `exec`, `wfSize`; `enc` defaults to cdna4's GFX9.
2. `Prep.result`: `failure` means the body reports `unsupportedOperandValue` and publishes no
   request; `skipped` means no address calculation (`lane_mask` stays 0, no access);
   `ready` means calculate addresses with `elem_size = elemSize` (the texel size) and
   `num_elems = 1`.
3. The request fields: `buffer_format = bufferFormat`, `buffer_format_encoding = encoding`,
   `buffer_components = components`, `decoded_buffer_format = decoded`,
   `buffer_selectors = selectors`, `elem_size`, `num_elems`, `wf_size`, `exec_mask`. The body
   sets `buffer_d16`/`d16_hi` from the opcode, and for loads `dst_reg_base = vdata + 256 * acc`.
4. Stores, after the address calculation: `captureStore r cdna4Missing laneMask word` is
   `store_data` (`wf_size * elem_size` bytes, 0 for lanes outside `lane_mask`). `word lane g` is
   data VGPR `vdata + 256 * acc + g`; a tuple that crosses the wave's VGPR block reads as 0.

U-MEMSYS (completion):

1. cdna4 qualifies the destination before routing: a load whose destination tuple is not inside
   the wave's VGPR block and its VGPR or AccVGPR bank gets `exec_mask = lane_mask = 0`
   (`compute_unit.cpp:1805-1823`, `qualify_cdna4_memory_destination`).
2. The response: lane `i` of `lane_mask` reads its `elem_size` texel bytes at its byte addresses
   (`per_lane_addr + k`, or, for swizzled lanes, units of `scratch_swizzle_unit` bytes
   `scratch_addr_stride` apart; `texel_byte_range.h`); other lanes have no data.
3. `completeLoad r cdna4SramEcc owned execMask laneMask response old` is
   `complete_buffer_format_load`: the words `(lane, words)` to write to `dst_reg_base + g` for
   every lane of the final `exec_mask` (also lanes without data); nothing when the wave does not
   own the destination range (`owned`). `old` is needed only without SRAM ECC.
4. Stores write each `lane_mask` lane's `store_data` slice to its byte addresses, in lane order.

`isatest_buffmt --mem` (`RjIsaTest/BufFmt/Mem.lean`) uses exactly this sequence; the byte layout
(2) is `RjIsa.Mem.Lanes.texelByteAddr`, the qualification (1) is modelled in the test itself (the
Lean model's is `Glue.Mem.qualifyCdna4MemoryDestination`). The O1 issue boundary
(`docs/memory.md`, "Completion") checks the whole sequence through the Lean pipelines.

## Oracle and regeneration

The direct oracle (`oracle/buffmt/src/main.cpp`) calls the pinned rocjitsu functions on
generated inputs, one kind per run:

| kind | what | records |
|---|---|---|
| `decode` | ids 0-511 (GFX9) or 0-255 (others), extreme and random 32-bit ids, every numbering | ids, decoded format, bytes |
| `f16`, `f32to16`, `unorm` | the FP16 widening (exhaustive), FP32 → FP16 (RNE and RTZ) and UNORM quantization at the boundaries and random inputs | input, output |
| `ucomp` | `unpack_buffer_component` for every width and number kind (exhaustive up to 16 bits) | value, register word |
| `load`, `store` | `unpack_buffer_format`/`pack_buffer_format` for every format id of every numbering (valid and invalid), boundary texels and values (0, max, min, ±1 ulp around clamps, ties, NaN, ±inf, denormals), selectors and component counts, random values | texel/components, result |
| `prep` | `prepare_buffer_format` on a gfx950 wave: descriptors, explicit formats, D16 flags, EXEC, unbacked resources | inputs, request fields |
| `cload`, `cstore` | `complete_buffer_format_load`/`capture_buffer_format_store` on a gfx950 wave (and a gfx908 CU without SRAM ECC) | registers, response, `store_data` |

Build and regenerate on nod (the full corpus is gitignored; fixtures and manifests are
committed):

```
oracle/buffmt/build.sh                         # $BUFFMT_BUILD/buffmt, build.json
python3 -I tools/buffmt/gen.py run             # oracle/buffmt/records + inventory/isa/cdna4/buffmt_manifest.json
python3 -I tools/buffmt/gen.py fixtures        # oracle/buffmt/fixtures (+ manifest.json)
scripts/buffmt_full.sh [--update]              # build, regenerate, compare, replay all, --mem
```

The corpus identity hashes the generator, the oracle sources, the seed, the kinds, the rocjitsu
build id and the compiler; every record carries it and `isatest_buffmt` refuses records of
another identity. The fixtures are the boundary records (`"set": "b"`): the GFX9 numbering's
`load`/`store` records, the numbering-independent kinds (with the FP16 boundary chunks), and the
completion records without a numbering override (gfx950, and the gfx908 CU's D16 loads).
`scripts/ci_buffmt.sh` checks both manifests against the tree, regenerates the fixtures when the
oracle is built, replays them, checks the identity refusal, and runs `--mem` over the committed
O1 memory fixtures.

Results at the pinned commit: the full direct corpus is 132498 records, 1548376 compared items
over 1024 format keys, 0 mismatches; the O1 memory corpus has 1530 MTBUF/MUBUF format records
(3604 items: 1530 request, 735 `store_data`, 650 final-byte and 689 load-register checks),
0 mismatches.

## Lemmas (`RjIsa/Verify/BufFmt.lean`)

* `pack_unpack_uint`, `pack_unpack_sint`, `pack_unpack_float32`: storing what a channel loads
  gives back its memory bits (UINT in every numbering; SINT outside GFX11);
* `unpack_pack_uint`, `unpack_pack_sint`, `unpack_pack_float32`: loading what a store wrote is the
  register's low `w` bits zero- or sign-extended (outside GFX11), or the register itself (FLOAT32);
* `decode_bits`, `prepareState_elemSize`: decoded widths sum to whole bytes, at most 16, and a
  ready request's `elem_size` is the texel size;
* `decode_eq_none_iff`: `decode` fails exactly on `rejected`; `prepare_typed_failure_iff`,
  `prepare_untyped_load_failure_iff`, `prepare_untyped_store_failure_iff`: on cdna4, with a backed
  V# whose DATA_FORMAT is not INVALID, `prepare` fails exactly on rejected formats (and untyped
  stores also on refused selector views).

## Decided gaps

* Image paths (`image_store` selectors, sRGB, block compression, sampling, image status): cdna4
  has no image instructions.
* MUBUF format loads with the LDS bit (`lds_dst`): `completeLoad` writes VGPRs only; the LDS
  write mask and addresses are U-MEMSYS's. The O1 corpus has no such record and `--mem` refuses
  one.
* TFE status (`buffer_missing_lanes`), the CDNA4 destination qualification and the swizzled
  byte layout are memory-system and address behaviour, outside the format functions; `--mem`
  models the last two itself.
* A V# outside four ordinary SGPRs (VCC, TTMP, special selectors): `backed` and `word3` are the
  caller's inputs; `--mem` refuses such a record (none in the corpus).
* The non-GFX9 inputs of `prepare` (`rdnaFormat`, `typeRejects`, the GFX11 load selector wrap)
  are ported but only the GFX9 path is checked by `prep` records; the other numberings'
  conversions are checked through `load`, `store`, `decode` and `cload` (`ovr`) records.
* Channel widths below 5 bits for 10/11-bit floats and above 32 bits do not occur in any table;
  the C++ has undefined shifts there and the Lean is total but unchecked.
* The integer round-trip laws exclude GFX11, whose stores saturate.
