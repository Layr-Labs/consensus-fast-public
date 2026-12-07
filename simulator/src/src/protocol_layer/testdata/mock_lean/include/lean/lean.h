/* A stand-in for <lean/lean.h>, used only by src/protocol_layer/test_protocol_layer.c.
 *
 * It declares the part of the Lean runtime interface that the glue (driver/lean_glue.c) and the probe
 * package (testdata/mock_package) use, with the same names, argument orders and ownership rules as
 * the real header. The implementation (runtime.c, built as libleanshared.so of a mock toolchain
 * directory) counts every object and checks every access, which the real runtime cannot do: after a
 * test, "no object is alive and no error was counted" is an exact audit of the reference counting
 * across the interface.
 *
 * Values, as in Lean: a `lean_object *` is either a scalar (a tagged pointer, lowest bit 1) or a
 * pointer to a counted object (constructor, array of objects, array of bytes, boxed 64-bit number). */
#ifndef MOCK_LEAN_LEAN_H
#define MOCK_LEAN_LEAN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct lean_object lean_object;

static inline bool lean_is_scalar(lean_object *o) { return ((size_t)o & 1) == 1; }
static inline lean_object *lean_box(size_t n) { return (lean_object *)((n << 1) | 1); }
static inline size_t lean_unbox(lean_object *o) { return (size_t)o >> 1; }

/* reference counts; a scalar is ignored */
void lean_inc(lean_object *o);
void lean_dec(lean_object *o);
void lean_inc_ref(lean_object *o);
void lean_dec_ref(lean_object *o);

/* constructor objects: `num_objs` fields, each owned by the object once set */
lean_object *lean_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);
void lean_ctor_set(lean_object *o, unsigned i, lean_object *v);
lean_object *lean_ctor_get(lean_object *o, unsigned i); /* borrowed */
unsigned lean_obj_tag(lean_object *o);

/* arrays of bytes */
lean_object *lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity);
uint8_t *lean_sarray_cptr(lean_object *o);
size_t lean_sarray_size(lean_object *o);

/* arrays of objects */
lean_object *lean_alloc_array(size_t size, size_t capacity);
size_t lean_array_size(lean_object *o);
lean_object *lean_array_get_core(lean_object *o, size_t i); /* borrowed */
void lean_array_set_core(lean_object *o, size_t i, lean_object *v);

/* a UInt64 does not fit a scalar: it is boxed into an object */
lean_object *lean_box_uint64(uint64_t v);
uint64_t lean_unbox_uint64(lean_object *o);

/* results of initializers */
lean_object *lean_io_result_mk_ok(lean_object *v);
lean_object *lean_io_result_mk_error(lean_object *e);
bool lean_io_result_is_ok(lean_object *r);
void lean_io_result_show_error(lean_object *r);

/* start-up */
char **lean_setup_args(int argc, char **argv);
void lean_set_exit_on_panic(bool flag);
void lean_io_mark_end_initialization(void);
void lean_init_task_manager(void);

/* ---- the audit interface of the mock (not part of Lean) ---- */
int64_t mock_lean_live(void);    /* objects allocated and not yet released */
int64_t mock_lean_allocs(void);  /* objects ever allocated */
int64_t mock_lean_errors(void);  /* use or release of a released object, wrong shape, index out of range */
const char *mock_lean_log(void); /* the start-up calls so far, in order, separated by commas */
void mock_lean_note(const char *what);

#endif
