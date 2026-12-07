/* The glue of an extracted C package: glue.h implemented on the `sim_*` functions of sim_abi.h.
 *
 * This file is not part of the simulator binary. The package builder (src/protocol_layer/package)
 * compiles it together with the C files of a package and links the result with the Lean runtime into
 * one protocol library. It is the only file of the simulator that includes lean/lean.h, and it only
 * moves values across the interface: it never looks inside a node state or a payload.
 *
 * Compile with -DSIM_ROOT_INIT=<root_initializer of the package's MANIFEST.json>. */
#include <stdio.h>
#include <string.h>

#include <lean/version.h>

#include "glue.h"
#include "sim_abi.h"

#ifndef SIM_ROOT_INIT
#error "SIM_ROOT_INIT must name the package's root initializer"
#endif

#define STR2(x) #x
#define STR(x) STR2(x)

extern lean_object *SIM_ROOT_INIT(uint8_t builtin);
extern void lean_initialize(void);
extern void lean_io_mark_end_initialization(void);
extern char **lean_setup_args(int argc, char **argv);

static int64_t live; /* state handles the caller holds */

int glue_abi(void) { return SIM_GLUE_ABI; }

const char *glue_describe(void) { return "lean package, root initializer " STR(SIM_ROOT_INIT) ", Lean " LEAN_VERSION_STRING; }

int64_t glue_live_states(void) { return live; }

/* The start-up sequence the Lean compiler emits for an executable (docs/architecture.md 3.2.2), with
 * the runtime started first and by itself. Every module initializer begins with the same call to
 * lean_initialize, which then has nothing left to do: after `before_protocol` the only code that runs
 * for the first time is the package's own. */
int glue_init(void (*before_protocol)(void), char *err, size_t errlen) {
  static int done;
  if (done) return 0;
  static char arg0[] = "sim";
  static char *argv[] = {arg0, NULL};
  lean_setup_args(1, argv);
  lean_initialize();
  if (before_protocol) before_protocol();
  /* a panic in a handler must end the execution, not continue with a default value */
  lean_set_exit_on_panic(true);
  lean_object *res = SIM_ROOT_INIT(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (!lean_io_result_is_ok(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    if (err && errlen) snprintf(err, errlen, "the root initializer " STR(SIM_ROOT_INIT) " failed");
    return -1;
  }
  lean_dec_ref(res);
  lean_init_task_manager();
  done = 1;
  return 0;
}

static lean_object *mk_bytes(struct glue_bytes b) {
  lean_object *o = lean_alloc_sarray(1, b.len, b.len);
  if (b.len) memcpy(lean_sarray_cptr(o), b.ptr, b.len);
  return o;
}

static struct glue_bytes view(lean_object *bytes) {
  struct glue_bytes b = {lean_sarray_cptr(bytes), lean_sarray_size(bytes)};
  return b;
}

/* The session is consumed by every call: hand out a fresh reference each time. */
static inline lean_object *S(void *session) {
  lean_inc((lean_object *)session);
  return (lean_object *)session;
}

void *glue_session_new(uint64_t n, uint64_t q, uint64_t w, uint64_t asks_int_max, uint64_t samples, uint64_t seed) { return sim_session_new(n, q, w, asks_int_max, samples, seed); }

void glue_session_free(void *session) {
  if (session) lean_dec((lean_object *)session);
}

void *glue_node_init(void *session, uint64_t nid) {
  live++;
  return sim_node_init(S(session), nid);
}

void glue_state_free(void *state) {
  if (!state) return;
  live--;
  lean_dec((lean_object *)state);
}

void *glue_add_valid_vote(void *session, uint64_t nid, struct glue_bytes value, void *state) {
  return sim_add_valid_vote(S(session), nid, mk_bytes(value), state);
}

void *glue_propose(void *session, uint64_t nid, struct glue_bytes value, void *state) {
  return sim_propose(S(session), nid, mk_bytes(value), state);
}

void *glue_handle_msg(void *session, uint64_t nid, uint64_t sender, struct glue_bytes payload, void *state) {
  return sim_handle_msg(S(session), nid, sender, mk_bytes(payload), state);
}

void *glue_local_step(void *session, uint64_t nid, void *state, uint64_t rand) {
  return sim_local_step(S(session), nid, state, rand);
}

void *glue_asks_deliv_deal(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, void *state) {
  return sim_asks_deliv_deal(S(session), nid, dealer, mk_bytes(tag), state);
}

void *glue_asks_deliv_eval(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, struct glue_bytes data,
                           uint64_t value, void *state) {
  return sim_asks_deliv_eval(S(session), nid, dealer, mk_bytes(tag), mk_bytes(data), value, state);
}

void *glue_crh_deliv_eval(void *session, uint64_t nid, struct glue_bytes str, struct glue_bytes digest, void *state) {
  return sim_crh_deliv_eval(S(session), nid, mk_bytes(str), mk_bytes(digest), state);
}

void *glue_mark_returned(void *session, uint64_t nid, void *state) { return sim_mark_returned(S(session), nid, state); }

void *glue_request(int which, void *session, uint64_t nid, void *state, struct glue_list *out) {
  lean_object *r;
  switch (which) {
    case GLUE_SEND: r = sim_send(S(session), nid, state); break;
    case GLUE_ASKS_ACTIVATE: r = sim_asks_activate(S(session), nid, state); break;
    case GLUE_ASKS_DEAL: r = sim_asks_deal(S(session), nid, state); break;
    case GLUE_ASKS_RECONSTRUCT: r = sim_asks_reconstruct(S(session), nid, state); break;
    case GLUE_ASKS_CALL_EVAL: r = sim_asks_call_eval(S(session), nid, state); break;
    case GLUE_CRH_CALL_EVAL: r = sim_crh_call_eval(S(session), nid, state); break;
    default:
      out->obj = NULL, out->count = 0;
      return state;
  }
  /* r is the pair (state, array): keep both, drop the pair */
  lean_object *st = lean_ctor_get(r, 0), *arr = lean_ctor_get(r, 1);
  lean_inc(st);
  lean_inc(arr);
  lean_dec(r);
  out->obj = arr;
  out->count = lean_array_size(arr);
  return st;
}

struct glue_bytes glue_list_bytes(const struct glue_list *l, size_t i) { return view(lean_array_get_core((lean_object *)l->obj, i)); }

void glue_list_deal(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag) {
  lean_object *d = lean_array_get_core((lean_object *)l->obj, i);
  *dealer = lean_unbox_uint64(lean_ctor_get(d, 0));
  *tag = view(lean_ctor_get(d, 1));
}

void glue_list_eval(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag, struct glue_bytes *data) {
  lean_object *e = lean_array_get_core((lean_object *)l->obj, i);
  lean_object *d = lean_ctor_get(e, 0);
  *dealer = lean_unbox_uint64(lean_ctor_get(d, 0));
  *tag = view(lean_ctor_get(d, 1));
  *data = view(lean_ctor_get(e, 1));
}

void glue_list_free(struct glue_list *l) {
  if (l->obj) lean_dec((lean_object *)l->obj);
  l->obj = NULL;
  l->count = 0;
}

int glue_try_return(void *session, uint64_t nid, void *state, struct glue_bytes *value, void **keep) {
  lean_inc((lean_object *)state); /* the call consumes one reference; the caller keeps its own */
  lean_object *o = sim_try_return(S(session), nid, (lean_object *)state);
  if (lean_is_scalar(o)) return 0; /* none */
  *value = view(lean_ctor_get(o, 0));
  *keep = o;
  return 1;
}

void glue_value_free(void *keep) {
  if (keep) lean_dec((lean_object *)keep);
}
