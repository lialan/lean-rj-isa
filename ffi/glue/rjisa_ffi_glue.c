/* SPDX-License-Identifier: MIT */
/*
 * C glue of libRjIsaFfi.so: the plain-bytes ABI of ffi/include/rjisa_ffi.h over the Lean
 * exports of RjIsaFfi/Export.lean. Lake compiles and links this file into the shared library
 * (lakefile.toml: input_file `rjisa_ffi_glue`, a moreLinkObjs entry of lean_lib RjIsaFfi).
 *
 * Only this file touches Lean objects, so rocjitsu and the Level A shims need neither lean.h nor
 * Lean's link set.
 *
 * The test library libRjIsaFfiTest.so (lean_lib RjIsaFfiTest) links the same file built with
 * RJISA_FFI_TEST_LIB: it initializes the RjIsaFfiTest module and routes the Level B exec and
 * coverage calls to the test exports (RjIsaFfiTest/Export.lean), which add the RJISA_STUB_INJECT
 * hook. The production build has no reference to them.
 *
 * Lake compiles it with the Lean toolchain's clang, which ships only freestanding headers
 * (lakefile.toml moreLinkArgs: -nostdinc -isystem=/include/clang -I=/include); the two libc
 * functions it needs are declared below.
 */
#include <lean/lean.h>
#include <stdatomic.h>

#include "../include/rjisa_ffi.h"

extern void *malloc(size_t);
extern void free(void *);

/* Module initializer of RjIsaFfi (RjIsaFfiTest in the test library): Lean 4.37 mangles the
 * package name into it and passes no world. It initializes every imported module (RjIsa, RjArith,
 * Init) first. */
#ifdef RJISA_FFI_TEST_LIB
#define RJISA_LEAN_INITIALIZE initialize_lean_x2drj_x2disa_RjIsaFfiTest
#define RJISA_LEAN_CDNA4_COVERAGE rjisa_lean_test_cdna4_coverage
#define RJISA_LEAN_EXEC_CDNA4 rjisa_lean_test_exec_cdna4
#else
#define RJISA_LEAN_INITIALIZE initialize_lean_x2drj_x2disa_RjIsaFfi
#define RJISA_LEAN_CDNA4_COVERAGE rjisa_lean_cdna4_coverage
#define RJISA_LEAN_EXEC_CDNA4 rjisa_lean_exec_cdna4
#endif
extern lean_object *RJISA_LEAN_INITIALIZE(uint8_t builtin);
extern void lean_initialize_runtime_module(void);
extern lean_object *l_Lean_getGithash___boxed(lean_object *);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern void lean_io_mark_end_initialization(void);

extern uint32_t rjisa_lean_abi_version(uint32_t);
extern uint32_t rjisa_lean_arith_count(uint32_t);
extern uint64_t rjisa_lean_arith_digest(uint32_t);
extern uint32_t rjisa_lean_arith_registered(uint32_t);
extern lean_object *rjisa_lean_arith_call(uint32_t, lean_object *);
extern uint32_t rjisa_lean_cdna4_count(uint32_t);
extern uint64_t rjisa_lean_cdna4_digest(uint32_t);
extern lean_object *RJISA_LEAN_CDNA4_COVERAGE(uint32_t);
extern lean_object *RJISA_LEAN_EXEC_CDNA4(uint32_t, lean_object *, uint64_t, lean_object *);
/* cdna5 (wire version 5): the production exports in both libraries. */
extern uint32_t rjisa_lean_cdna5_count(uint32_t);
extern uint64_t rjisa_lean_cdna5_digest(uint32_t);
extern lean_object *rjisa_lean_cdna5_coverage(uint32_t);
extern lean_object *rjisa_lean_exec_cdna5(uint32_t, lean_object *, uint64_t, lean_object *);

/* 0: not started, 1: running, 2: done (init_status is final). */
static atomic_int init_state;
static int init_status = RJISA_FFI_ENOINIT;
/* 1: this thread may call Lean; 2: this thread called lean_initialize_thread and must finalize. */
static _Thread_local int thread_state;

static void init_runtime(void) {
  lean_initialize_runtime_module();
  /* Check the loaded libleanshared, including when the host preloaded a different build.
   * Lean.getGithash takes Unit and returns an owned String. Check before loading modules. */
  lean_object *hash = l_Lean_getGithash___boxed(lean_box(0));
  int matches = __builtin_strcmp(lean_string_cstr(hash), "8ace68f13a4e75a6379035dc8cb6366221ca8c1d") == 0;
  lean_dec_ref(hash);
  if (!matches) {
    init_status = RJISA_FFI_EINIT;
    return;
  }
  lean_set_panic_messages(0);
  lean_object *res = RJISA_LEAN_INITIALIZE(1);
  lean_set_panic_messages(1);
  if (!lean_io_result_is_ok(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    init_status = RJISA_FFI_EINIT;
    return;
  }
  lean_dec_ref(res);
  lean_io_mark_end_initialization();
  thread_state = 1; /* the runtime initialized this thread */
  init_status = RJISA_FFI_OK;
}

static int initialized(void) {
  return atomic_load(&init_state) == 2 && init_status == RJISA_FFI_OK;
}

uint32_t rjisa_ffi_abi_version(void) { return RJISA_FFI_ABI_VERSION; }

int rjisa_ffi_init(void) {
  int expected = 0;
  if (atomic_compare_exchange_strong(&init_state, &expected, 1)) {
    init_runtime();
    atomic_store(&init_state, 2);
  } else {
    while (atomic_load(&init_state) != 2) {
      /* another thread is initializing; start-up happens before workers exist */
    }
  }
  return init_status;
}

int rjisa_ffi_thread_enter(void) {
  if (!initialized()) {
    return RJISA_FFI_ENOINIT;
  }
  if (thread_state == 0) {
    lean_initialize_thread();
    thread_state = 2;
  }
  return RJISA_FFI_OK;
}

void rjisa_ffi_thread_exit(void) {
  if (thread_state == 2) {
    lean_finalize_thread();
  }
  thread_state = 0;
}

uint32_t rjisa_ffi_lean_abi_version(void) {
  return rjisa_ffi_thread_enter() == RJISA_FFI_OK ? rjisa_lean_abi_version(0) : 0;
}

static lean_object *bytes_in(const uint8_t *p, size_t n) {
  lean_object *o = lean_alloc_sarray(1, n, n);
  if (n) {
    __builtin_memcpy(lean_sarray_cptr(o), p, n);
  }
  return o;
}

/* Copy a ByteArray result into a malloc'd buffer and release it. */
static int bytes_out(lean_object *o, rjisa_ffi_buf *out) {
  size_t n = lean_sarray_size(o);
  uint8_t *p = (uint8_t *)malloc(n ? n : 1);
  if (!p) {
    lean_dec_ref(o);
    return RJISA_FFI_ENOMEM;
  }
  if (n) {
    __builtin_memcpy(p, lean_sarray_cptr(o), n);
  }
  lean_dec_ref(o);
  out->data = p;
  out->size = n;
  return RJISA_FFI_OK;
}

int rjisa_ffi_arith_table(uint32_t *count, uint64_t *digest, uint32_t *registered) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if (!count || !digest || !registered) {
    return RJISA_FFI_EARG;
  }
  *count = rjisa_lean_arith_count(0);
  *digest = rjisa_lean_arith_digest(0);
  *registered = rjisa_lean_arith_registered(0);
  return RJISA_FFI_OK;
}

int rjisa_ffi_arith_call(uint32_t entry, const uint8_t *frame, size_t size, rjisa_ffi_buf *reply) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if ((!frame && size) || !reply) {
    return RJISA_FFI_EARG;
  }
  return bytes_out(rjisa_lean_arith_call(entry, bytes_in(frame, size)), reply);
}

int rjisa_ffi_cdna4_table(uint32_t *count, uint64_t *digest) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if (!count || !digest) {
    return RJISA_FFI_EARG;
  }
  *count = rjisa_lean_cdna4_count(0);
  *digest = rjisa_lean_cdna4_digest(0);
  return RJISA_FFI_OK;
}

int rjisa_ffi_cdna4_coverage(rjisa_ffi_buf *out) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if (!out) {
    return RJISA_FFI_EARG;
  }
  return bytes_out(RJISA_LEAN_CDNA4_COVERAGE(0), out);
}

int rjisa_ffi_exec_cdna4(uint32_t class_id, const uint32_t *words, uint32_t nwords, uint64_t literal,
                         const uint8_t *slice, size_t size, rjisa_ffi_buf *reply) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if ((!words && nwords) || (!slice && size) || !reply || nwords > 64) {
    return RJISA_FFI_EARG;
  }
  lean_object *w = bytes_in((const uint8_t *)words, (size_t)nwords * 4);
  return bytes_out(RJISA_LEAN_EXEC_CDNA4(class_id, w, literal, bytes_in(slice, size)), reply);
}

int rjisa_ffi_cdna5_table(uint32_t *count, uint64_t *digest) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if (!count || !digest) {
    return RJISA_FFI_EARG;
  }
  *count = rjisa_lean_cdna5_count(0);
  *digest = rjisa_lean_cdna5_digest(0);
  return RJISA_FFI_OK;
}

int rjisa_ffi_cdna5_coverage(rjisa_ffi_buf *out) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if (!out) {
    return RJISA_FFI_EARG;
  }
  return bytes_out(rjisa_lean_cdna5_coverage(0), out);
}

int rjisa_ffi_exec_cdna5(uint32_t class_id, const uint32_t *words, uint32_t nwords, uint64_t literal,
                         const uint8_t *slice, size_t size, rjisa_ffi_buf *reply) {
  int rc = rjisa_ffi_thread_enter();
  if (rc) {
    return rc;
  }
  if ((!words && nwords) || (!slice && size) || !reply || nwords > 64) {
    return RJISA_FFI_EARG;
  }
  lean_object *w = bytes_in((const uint8_t *)words, (size_t)nwords * 4);
  return bytes_out(rjisa_lean_exec_cdna5(class_id, w, literal, bytes_in(slice, size)), reply);
}

void rjisa_ffi_buf_free(rjisa_ffi_buf *buf) {
  if (buf) {
    free(buf->data);
    buf->data = 0;
    buf->size = 0;
  }
}
