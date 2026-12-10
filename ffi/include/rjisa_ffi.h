/* SPDX-License-Identifier: MIT */
/*
 * The C ABI of libRjIsaFfi.so (docs/ffi.md).
 *
 * libRjIsaFfi.so is `lake build RjIsaFfi:shared`: the RjIsaFfi Lean library, the RjArith and RjIsa
 * objects it imports, and the C glue ffi/glue/rjisa_ffi_glue.c, linked against libleanshared.so.
 * Callers never see Lean objects: every function below takes and returns plain bytes.
 *
 * Ownership. Input byte strings stay owned by the caller and are copied. A reply is a malloc'd
 * buffer owned by the caller, released with rjisa_ffi_buf_free (or free).
 *
 * Threading. rjisa_ffi_init runs the Lean runtime and module initializers once;
 * call it before any worker thread enters. Every other thread calls rjisa_ffi_thread_enter
 * before its first call into the library and rjisa_ffi_thread_exit when it is done (the
 * runtime's thread guard does both). The library holds no mutable shared state.
 *
 * Results: 0 on success, a negative RJISA_FFI_E* code on failure.
 */
#ifndef RJISA_FFI_H_
#define RJISA_FFI_H_

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ABI of the functions below and of the Lean exports behind them (RjIsaFfi.abiVersion). */
#define RJISA_FFI_ABI_VERSION 1u
/* Level A frame/reply format (RjIsaFfi.arithWireVersion). */
#define RJISA_ARITH_WIRE_VERSION 1u
/* Level B request/reply format (RjIsaFfi.execWireVersion). Version 2: apertures, LDS window and
 * wave identity in the request; pending ALU causes, NaN allowances, event and memory request
 * records in the reply. Version 3: run state, wait counters, trap fields, register block bases
 * and the CU view (HWREG view, clocks) in the request; the event kinds defined. Version 4: the
 * register batch (the values of every register the instruction names) replaces the operand
 * records, `sgprs_per_wf` is a required field, the reply's flags byte marks a batch miss. */
#define RJISA_EXEC_WIRE_VERSION 4u
/* Level B request/reply format of the cdna5 (gfx1250, gfx1251) backend
 * (RjIsaFfi.Cdna5Wire.execWireVersion5; docs/ffi.md, "Wire version 5"): version 4's layout with a
 * cdna5 target, wave32, no AccVGPRs, vector keys the physical VGPR (field + 256 x VGPR-MSB bank,
 * below 1024) and a literal argument of 0. The cdna4 functions keep version 4. */
#define RJISA_EXEC_WIRE_VERSION_CDNA5 5u

#define RJISA_ARITH_FRAME_MAGIC 0x46414A52u /* "RJAF" */
#define RJISA_ARITH_REPLY_MAGIC 0x52414A52u /* "RJAR" */
#define RJISA_SLICE_MAGIC 0x4C534A52u       /* "RJSL" */
#define RJISA_REPLY_MAGIC 0x50524A52u       /* "RJRP" */

#define RJISA_TARGET_GFX950 2u /* rj_code_target_id_t */
#define RJISA_TARGET_GFX1250 5u
#define RJISA_TARGET_GFX1251 6u

/* Level B literal argument: bit 32 marks a present literal in bits 31:0. */
#define RJISA_LITERAL_PRESENT (1ull << 32)

#define RJISA_FFI_OK 0
#define RJISA_FFI_EINIT (-1)   /* runtime or module initialization failed */
#define RJISA_FFI_ENOMEM (-2)  /* reply allocation failed */
#define RJISA_FFI_ENOINIT (-3) /* rjisa_ffi_init has not succeeded */
#define RJISA_FFI_EARG (-4)    /* null pointer or oversized argument */

typedef struct rjisa_ffi_buf {
  uint8_t *data;
  size_t size;
} rjisa_ffi_buf;

uint32_t rjisa_ffi_abi_version(void);
int rjisa_ffi_init(void);
int rjisa_ffi_thread_enter(void);
void rjisa_ffi_thread_exit(void);
uint32_t rjisa_ffi_lean_abi_version(void);

/* Level A: the descriptor table (count, FNV-1a digest of the names, entries with a mirror). */
int rjisa_ffi_arith_table(uint32_t *count, uint64_t *digest, uint32_t *registered);
/* Level A: run entry `entry` on a frame; *reply receives the reply bytes. */
int rjisa_ffi_arith_call(uint32_t entry, const uint8_t *frame, size_t size, rjisa_ffi_buf *reply);

/* Level B, cdna4: the class table (count, FNV-1a digest of the class names). */
int rjisa_ffi_cdna4_table(uint32_t *count, uint64_t *digest);
/* Level B, cdna4: one byte per class, 1 when Lean answers the class. */
int rjisa_ffi_cdna4_coverage(rjisa_ffi_buf *out);
/* Level B, cdna4: execute class `class_id` on a request; *reply receives the reply bytes. */
int rjisa_ffi_exec_cdna4(uint32_t class_id, const uint32_t *words, uint32_t nwords, uint64_t literal,
                         const uint8_t *slice, size_t size, rjisa_ffi_buf *reply);

/* Level B, cdna5 (gfx1250, wire version RJISA_EXEC_WIRE_VERSION_CDNA5). ABI version 1 gained these
 * three functions without changing the others: a host that does not use them loads the library as
 * before; the cdna5 adapter resolves them itself (rjisa::ffi::load_cdna5) and fails without them. */
int rjisa_ffi_cdna5_table(uint32_t *count, uint64_t *digest);
int rjisa_ffi_cdna5_coverage(rjisa_ffi_buf *out);
/* `literal` must be 0: cdna5 literals are encoding words. */
int rjisa_ffi_exec_cdna5(uint32_t class_id, const uint32_t *words, uint32_t nwords, uint64_t literal,
                         const uint8_t *slice, size_t size, rjisa_ffi_buf *reply);

void rjisa_ffi_buf_free(rjisa_ffi_buf *buf);

#ifdef __cplusplus
}
#endif

#endif /* RJISA_FFI_H_ */
