/* The mock Lean runtime (see include/lean/lean.h): every object is counted and every access checked.
 *
 * A released object keeps its header, marked dead and linked into a list, so that a later use or a
 * second release is detected and counted instead of being undefined behaviour. Errors are counted and
 * printed; they never abort, so that a test can report them. */
#include <lean/lean.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum kind { K_CTOR, K_ARRAY, K_SARRAY, K_BOX64 };

#define ALIVE 0x4c45414eu /* "LEAN" */
#define DEAD 0xdeadbeefu

struct lean_object {
  uint32_t magic;
  int32_t rc;
  uint8_t kind, tag;
  size_t n; /* fields, elements or bytes */
  uint64_t num;
  lean_object **objs;
  uint8_t *bytes;
  lean_object *next_dead;
};

static int64_t live, allocs, errors;
static lean_object *graveyard;
static char log_text[256];

int64_t mock_lean_live(void) { return live; }
int64_t mock_lean_allocs(void) { return allocs; }
int64_t mock_lean_errors(void) { return errors; }
const char *mock_lean_log(void) { return log_text; }

void mock_lean_note(const char *what) {
  size_t len = strlen(log_text);
  snprintf(log_text + len, sizeof log_text - len, "%s%s", len ? "," : "", what);
}

static void error(const char *what) {
  errors++;
  fprintf(stderr, "mock lean runtime: %s\n", what);
}

/* A usable object of the given kind, or NULL after counting an error. */
static lean_object *check(lean_object *o, int kind, const char *what) {
  if (!o || lean_is_scalar(o)) {
    error(what);
    return NULL;
  }
  if (o->magic != ALIVE) {
    error("use of a released object");
    return NULL;
  }
  if (kind >= 0 && o->kind != kind) {
    error(what);
    return NULL;
  }
  return o;
}

static lean_object *alloc(int kind, size_t n) {
  lean_object *o = calloc(1, sizeof *o);
  if (!o) abort();
  o->magic = ALIVE;
  o->rc = 1;
  o->kind = (uint8_t)kind;
  o->n = n;
  live++;
  allocs++;
  return o;
}

void lean_inc(lean_object *o) {
  if (lean_is_scalar(o)) return;
  if (!check(o, -1, "lean_inc of a null pointer")) return;
  o->rc++;
}

void lean_dec(lean_object *o) {
  if (lean_is_scalar(o)) return;
  if (!o) {
    error("lean_dec of a null pointer");
    return;
  }
  if (o->magic != ALIVE) {
    error("release of a released object");
    return;
  }
  if (--o->rc > 0) return;
  if (o->kind == K_CTOR || o->kind == K_ARRAY)
    for (size_t i = 0; i < o->n; i++)
      if (o->objs[i]) lean_dec(o->objs[i]);
  free(o->objs);
  free(o->bytes);
  o->objs = NULL;
  o->bytes = NULL;
  o->magic = DEAD;
  o->next_dead = graveyard;
  graveyard = o;
  live--;
}

void lean_inc_ref(lean_object *o) { lean_inc(o); }
void lean_dec_ref(lean_object *o) { lean_dec(o); }

lean_object *lean_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz) {
  (void)scalar_sz;
  lean_object *o = alloc(K_CTOR, num_objs);
  o->tag = (uint8_t)tag;
  o->objs = calloc(num_objs ? num_objs : 1, sizeof *o->objs);
  return o;
}

void lean_ctor_set(lean_object *o, unsigned i, lean_object *v) {
  if (!check(o, K_CTOR, "lean_ctor_set on something that is not a constructor")) return;
  if (i >= o->n) {
    error("lean_ctor_set: field out of range");
    return;
  }
  o->objs[i] = v;
}

lean_object *lean_ctor_get(lean_object *o, unsigned i) {
  if (!check(o, K_CTOR, "lean_ctor_get on something that is not a constructor")) return lean_box(0);
  if (i >= o->n) {
    error("lean_ctor_get: field out of range");
    return lean_box(0);
  }
  return o->objs[i];
}

unsigned lean_obj_tag(lean_object *o) {
  if (lean_is_scalar(o)) return (unsigned)lean_unbox(o);
  if (!check(o, K_CTOR, "lean_obj_tag on something that is not a constructor")) return 0;
  return o->tag;
}

lean_object *lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity) {
  if (elem_size != 1 || capacity < size) error("lean_alloc_sarray: only byte arrays with capacity >= size");
  lean_object *o = alloc(K_SARRAY, size);
  o->bytes = calloc(capacity ? capacity : 1, 1);
  return o;
}

uint8_t *lean_sarray_cptr(lean_object *o) {
  static uint8_t nothing[1];
  if (!check(o, K_SARRAY, "lean_sarray_cptr on something that is not a byte array")) return nothing;
  return o->bytes;
}

size_t lean_sarray_size(lean_object *o) {
  if (!check(o, K_SARRAY, "lean_sarray_size on something that is not a byte array")) return 0;
  return o->n;
}

lean_object *lean_alloc_array(size_t size, size_t capacity) {
  if (capacity < size) error("lean_alloc_array: capacity below size");
  lean_object *o = alloc(K_ARRAY, size);
  o->objs = calloc(capacity ? capacity : 1, sizeof *o->objs);
  return o;
}

size_t lean_array_size(lean_object *o) {
  if (!check(o, K_ARRAY, "lean_array_size on something that is not an array")) return 0;
  return o->n;
}

lean_object *lean_array_get_core(lean_object *o, size_t i) {
  if (!check(o, K_ARRAY, "lean_array_get_core on something that is not an array")) return lean_box(0);
  if (i >= o->n) {
    error("lean_array_get_core: index out of range");
    return lean_box(0);
  }
  return o->objs[i];
}

void lean_array_set_core(lean_object *o, size_t i, lean_object *v) {
  if (!check(o, K_ARRAY, "lean_array_set_core on something that is not an array")) return;
  if (i >= o->n) {
    error("lean_array_set_core: index out of range");
    return;
  }
  o->objs[i] = v;
}

lean_object *lean_box_uint64(uint64_t v) {
  lean_object *o = alloc(K_BOX64, 0);
  o->num = v;
  return o;
}

uint64_t lean_unbox_uint64(lean_object *o) {
  if (!check(o, K_BOX64, "lean_unbox_uint64 on something that is not a boxed number")) return 0;
  return o->num;
}

lean_object *lean_io_result_mk_ok(lean_object *v) {
  lean_object *o = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(o, 0, v);
  return o;
}

lean_object *lean_io_result_mk_error(lean_object *e) {
  lean_object *o = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(o, 0, e);
  return o;
}

bool lean_io_result_is_ok(lean_object *r) { return lean_obj_tag(r) == 0; }

void lean_io_result_show_error(lean_object *r) {
  (void)r;
  fprintf(stderr, "mock lean runtime: uncaught error of an initializer\n");
}

char **lean_setup_args(int argc, char **argv) {
  (void)argc;
  mock_lean_note("setup_args");
  return argv;
}

/* The start of the runtime. Lean's header does not declare it: the C files the compiler emits, and
 * the glue, declare it themselves. */
void lean_initialize(void);
void lean_initialize(void) { mock_lean_note("initialize"); }

void lean_set_exit_on_panic(bool flag) { mock_lean_note(flag ? "exit_on_panic" : "continue_on_panic"); }
void lean_io_mark_end_initialization(void) { mock_lean_note("end_initialization"); }
void lean_init_task_manager(void) { mock_lean_note("task_manager"); }
