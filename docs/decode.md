# Decoder

The Lean decoder turns instruction words into a `DecodedInst` (class id plus consumed words) and
back, and derives everything else from the class and the words: operands with their
construction-time state, encoding fields, mnemonic and disassembly. Both decoders are generated
from the amdisa IR and rocjitsu's generated C++ by `tools/amdisa_lean`; the hand-written Lean
interprets the generated tables.

| Arch | Family | Entry point | Tables | Emitter |
| --- | --- | --- | --- | --- |
| gfx950 | cdna4 | `RjIsa.Decode.decodeWindow` | `RjIsa/Decode/Gen/Cdna4*.lean` | `tools/amdisa_lean/emit.py` |
| gfx1250, gfx1251 | cdna5 | `RjIsa.Decode.Cdna5.decodeWindow feats` | `RjIsa/Decode/Gen/Cdna5*.lean` | `tools/amdisa_lean/emit_cdna5.py` |

`RjIsa/Decode/Arch.lean` is the arch-generic entry: `decodeWindowFor a` selects the decoder of
target `a` (`AnyInst` is either family's instruction). `decodeWindowFor .gfx950` is the cdna4
decoder (`decodeWindowFor_gfx950`), gfx1250/gfx1251 the cdna5 decoder with the target's
instruction-feature mask (16 and 15, `isa_features.h`). Other targets are rejected.

Checks (`scripts/ci_decode.sh`, both arches): the generated tables equal fresh emitter runs; each
O0 corpus manifest matches the tree; the replay agrees with every native record; seeded
tamperings are rejected; the native probe, rebuilt, reproduces the shards byte for byte.

## cdna5 (gfx1250)

### Files

| File | Contents |
| --- | --- |
| `RjIsa/Decode/Cdna5/Types.lean` | table types: families, expressions, operand constructors (packed 16-bit halves, 64-bit literals, 16-bit display values), constructor actions (wave mask, feature bits, true16 byte masks), checks, classes, decode entries |
| `RjIsa/Decode/Cdna5/Eval.lean` | expression evaluation, operand objects (`Opnd`: decoded VGPR, byte mask, role, lane format, wave mask, 64-bit literal), constructor programs (`runProg`), `validate_encoding`, decode factories, `Operand::name()` |
| `RjIsa/Decode/Cdna5/Vopd.lean` | hand port of `vopd.cpp`: VOPD/VOPD3 fields, size, validation, operands, text |
| `RjIsa/Decode/Cdna5/Wmma.lean` | hand port of the 4-word WMMA-scale pair (`decodeVWmmaScaleF32Vop3px2`, `VWmmaScaleF32Vop3px2`) |
| `RjIsa/Decode/Cdna5/Core.lean` | `classify`, `clsWords`, `build`, `decodeWindow`, `decode`, `encode`, the `DecodedInst` views (fields, encoding id, opcode, mnemonic, features, literal words, operands, DPP controls) |
| `RjIsa/Decode/Cdna5/Disasm.lean` | `DecodedInst.disasm` |
| `RjIsa/Decode/Gen/Cdna5*.lean` | generated: operand types and selectors, family facts, layouts, primary and sub decode tables, 398 constructor programs, 1083 check lists, 1623 classes |
| `RjIsa/Verify/DecodeCdna5.lean` | V2 laws |
| `RjIsaTest/DecodeReplayCdna5.lean` | `decode_replay_cdna5` |
| `oracle/o0/cdna5/`, `oracle/o0/corpus/cdna5/` | native probe, input generator, corpus and manifest |

### Decoding

`decodeWindow feats ws` follows `Decoder::decode_window` and `IsaDecoder::decode`:

1. **Class.** Word 0's top nine bits index the primary table; families with a sub table index it
   by their opcode field (in word 0). The VOPD slots (`0x32`, `0xCF`) go to the VOPD hand port
   (class 0). VOP3P opcodes 0x35/0x3A are the WMMA-scale prefix: the pair check reads words 1-3
   (inside the pair's own 16 bytes) and yields `cls_wmma` or the invalid-opcode error.
2. **Size.** VOPD: 2 words, 3 with a literal or for VOPD3. The pair: 4. Otherwise the encoding
   struct plus what its constructor adds (literal word, two 64-bit literal words, DPP word),
   computed from the struct's own words only (`baseWords ≤ clsWords`).
3. **Factory, constructor, features, operands.** On the instruction's own words (later words read
   as zero): the decode factory (`validate_encoding` with the class's `LiteralSupport` and source
   count, then the per-class rejections; `Vopd::validate_encoding`), the constructor program, the
   target-feature check (`required & ~feats`, message with the missing mask), the selector
   validation of the sources then the destinations.
4. **Window.** A window shorter than the instruction fails with `truncated instruction encoding`
   after the padded decode succeeded (so a padded decode error wins, as in rocjitsu).

Operands carry the cdna5 constructor state: packed 16-bit VGPR halves (`v5.l`/`v5.h`, byte mask
0x3/0xC, index masked to 7 bits), 64-bit literals (encoding value = low 32 bits, printed in
hex), 16-bit literal display values, true16 byte masks from `op_sel`, VGPR-MSB roles, lane
inline-float formats, byte preservation, the SGPR wave-mask flag, and the decoded VGPR.

### Disassembly

`Instruction::disassemble` with the cdna5 overrides: `_e32` to `_dpp` (VOP1/VOP2) or dropped
(VOPC), `_e64_dpp` appended (VOP3/VOP3P/VOP3-SDST) under DPP16/DPP8; VOP3 `-`, `|...|` and
true16 `.l`/`.h` on sources and destinations; DPP16 in the GFX10+ dialect (`row_share`,
`row_xmask`, `fi:1`), DPP8 lane lists; VOP3 `op_sel` with the destination bit, VOP3P bit arrays
with the per-opcode packed default and `op_sel_hi` display; GFX12 `th:`/`scope:` cache policy by
load/store/atomic opcode; SMEM `offset:` unless `soffset` is null; the VOP3P per-class overrides
(WMMA F8F6F4 matrix formats, SWMMAC index key and reuse flags, F64 WMMA, the WMMA-scale pair's
scale rows and formats); the one class whose destination 0 prints another member
(`VSwmmacBf16f3216x16x64Bf16Vop3p`); VOPD as `X :: Y`. The emitter fails on any class-level
printing override it does not model.

### Emitter

`emit_cdna5.py` reads the cdna5 IR (`amdgpu_isa_cdna5.xml` with the gfx1251 delta) and rocjitsu's
generated cdna5 sources at the pin. It checks the IR layouts against the C++ structs, every
decode-table slot against `decode_tables.inc`, the operand types and selector rules against
`operand.cpp`, the counted setter calls (4909, the WMMA-scale pair's four included), the DPP and
literal constants, the class rows against `inventory/isa/cdna5/forms.jsonl`, and the hand-ported
regions (`vopd.cpp`, the WMMA-scale helpers, class, decoder and factory, `encodings.h` helpers) by
the hash of their normalised text. A source change in any of these fails the run.

### O0 (gfx1250)

`oracle/o0/cdna5/make_corpus.sh` builds the probe against the pinned rocjitsu, generates 72,627
cases and records three native observations per case: the public C decoder
(`ROCJITSU_CODE_TARGET_GFX1250`) on a zero-padded 4-word buffer, the length-aware
`decode_window`, and the internal view of `cdna5::create_target_decoder()` (class, encoding id,
opcode, raw words, operands with construction state, aliasing, fields, DPP/DPP8 members,
required features). `decode_replay_cdna5` compares every observation.

| Category | Records | Valid |
| --- | ---: | ---: |
| cls (per-class witnesses) | 11347 | 9517 |
| dpp16 / dpp8 | 4268 / 2748 | 2128 / 1978 |
| lit / lit64 | 6439 / 3665 | 5099 / 2029 |
| vopd | 3276 | 1504 |
| wmmascale | 316 | 130 |
| vimage / vmem | 48 / 1552 | 5 / 1324 |
| feat (gfx1251-only forms) | 408 | 0 |
| prim, opsweep, rfield, rand, impl, kernel | 26312 | 15024 |
| trunc (short windows) | 12248 | 9145 |
| total | 72627 | 47883 |

Every class reachable on gfx1250 (1614 of 1623) has at least 4 valid witnesses (median 25). The
other 9 need gfx1251 features (`v_pk_*_f64`, `v_pk_*_u64`, `v_wmma_f64_16x16x4_f64`) and are
witnessed as feature rejections. Rejections cover invalid opcodes, selector validation,
literal-support and DPP rules, VOPD/VOPD3 opcode, literal and destination-overlap checks, the
WMMA-scale pair checks, feature masks and truncation. All 72,627 records agree.

### V2

`RjIsa/Verify/DecodeCdna5.lean`, for every feature mask: `decode_consumed` (consumed length and
reverse law), `decode_size`, `decode_congr`/`decode_append` (suffix independence),
`decode_encode`/`decode_encode_append` (round trip of valid instructions), `encode_injective`,
`decode_short`/`decode_take` (short-input failure). The table facts are `classify_size` (only the
WMMA-scale prefix reads past word 0, and its class is 4 words) and `baseWords_le_clsWords`.

### Not modelled

* gfx1251: the decoder takes its feature mask, but the O0 corpus observes gfx1250 only.
* `Vopd`'s `INVALID_VOPD_OPERANDS` bank-conflict flag (an instruction flag, not a decode result).
