#include "protocol_layer/driver/driver.h"

#include <dlfcn.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <unistd.h>

#include "common/util.h"
#include "protocol_layer/driver/glue_vtable.h"

struct protocol_lib {
  void *dl; /* NULL for the built-in toy protocol */
  struct glue_vtable g;
  char describe[200];
};

struct protocol_session {
  struct protocol_lib *lib;
  void *handle;
  int n;
};

struct driver {
  struct protocol_session *s;
  struct driver_opts o;
  int n;
  void **states;   /* one per node; NULL before node_init and after node_drop */
  bool *committed; /* tryReturn gave a value; it is not asked again */
};

/* ---- watchdog ----
 * `call_started` is the host time at which the call in progress entered the library, 0 between calls.
 * A periodic timer signal compares it with the budget. Only async-signal-safe functions are used in
 * the handler. */

static volatile int64_t call_started;
static const char *volatile call_name = "";
static volatile int64_t watchdog_limit_ns;

static void watchdog_tick(int sig) {
  (void)sig;
  int64_t started = call_started;
  if (!started || !watchdog_limit_ns) return;
  if (wall_ns() - started <= watchdog_limit_ns) return;
  static const char msg1[] = "protocol failure: a call into the protocol library did not return within the call budget (";
  static const char msg2[] = ")\n";
  const char *name = call_name;
  ssize_t ignored = write(2, msg1, sizeof msg1 - 1);
  ignored = write(2, name, strlen(name));
  ignored = write(2, msg2, sizeof msg2 - 1);
  (void)ignored;
  _exit(DRIVER_EXIT_BUDGET);
}

void driver_watchdog_install(int64_t call_budget_ns) {
  if (call_budget_ns <= 0) return;
  watchdog_limit_ns = 4 * call_budget_ns;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = watchdog_tick;
  sa.sa_flags = SA_RESTART;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGALRM, &sa, NULL);
  /* check twice per budget, but not more often than every 5 ms */
  int64_t period = call_budget_ns / 2;
  if (period < 5000000) period = 5000000;
  struct itimerval it;
  it.it_interval.tv_sec = it.it_value.tv_sec = (time_t)(period / 1000000000);
  it.it_interval.tv_usec = it.it_value.tv_usec = (suseconds_t)((period % 1000000000) / 1000);
  setitimer(ITIMER_REAL, &it, NULL);
}

/* Runs `stmt`, one call into the library on behalf of node i, and accounts for it in result r. */
#define ABI(r, name, stmt)                                                                               \
  do {                                                                                                   \
    int64_t t0_ = wall_ns();                                                                             \
    call_name = (name);                                                                                  \
    call_started = t0_;                                                                                  \
    stmt;                                                                                                \
    call_started = 0;                                                                                    \
    int64_t dt_ = wall_ns() - t0_;                                                                       \
    (r)->abi_calls++;                                                                                    \
    (r)->measured_ns += dt_;                                                                             \
    if (d->o.call_budget_ns > 0 && dt_ > d->o.call_budget_ns)                                            \
      step_result_fail((r), "call_budget: %s of node %d took %.3f s of host time (limit %.3f s)", (name), (int)i, \
                       (double)dt_ / 1e9, (double)d->o.call_budget_ns / 1e9);                            \
  } while (0)

/* ---- library ---- */

static int resolve(struct protocol_lib *lib, char *err, size_t errlen) {
#define SYM(field)                                                                    \
  do {                                                                                \
    void *p_ = dlsym(lib->dl, "glue_" #field);                                        \
    if (!p_) {                                                                        \
      snprintf(err, errlen, "the library does not export glue_" #field);              \
      return -1;                                                                      \
    }                                                                                 \
    memcpy(&lib->g.field, &p_, sizeof p_);                                            \
  } while (0)
  SYM(abi);
  SYM(init);
  SYM(describe);
  SYM(live_states);
  SYM(session_new);
  SYM(session_free);
  SYM(node_init);
  SYM(state_free);
  SYM(add_valid_vote);
  SYM(propose);
  SYM(handle_msg);
  SYM(local_step);
  SYM(asks_deliv_deal);
  SYM(asks_deliv_eval);
  SYM(crh_deliv_eval);
  SYM(mark_returned);
  SYM(request);
  SYM(list_bytes);
  SYM(list_deal);
  SYM(list_eval);
  SYM(list_free);
  SYM(try_return);
  SYM(value_free);
#undef SYM
  return 0;
}

struct protocol_lib *protocol_lib_open(const char *path, char *err, size_t errlen) {
  return protocol_lib_open_hooked(path, NULL, err, errlen);
}

struct protocol_lib *protocol_lib_open_hooked(const char *path, void (*before_protocol)(void), char *err, size_t errlen) {
  char scratch[8];
  if (!err || !errlen) err = scratch, errlen = sizeof scratch;
  err[0] = 0;
  struct protocol_lib *lib = xcalloc(1, sizeof *lib);
  if (str_eq(path, "toy")) {
    lib->g = toy_builtin_vtable;
  } else {
    lib->dl = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!lib->dl) {
      snprintf(err, errlen, "cannot load %s: %s", path, dlerror());
      free(lib);
      return NULL;
    }
    if (resolve(lib, err, errlen) < 0) {
      dlclose(lib->dl);
      free(lib);
      return NULL;
    }
  }
  if (lib->g.abi() != SIM_GLUE_ABI) {
    snprintf(err, errlen, "%s has glue interface version %d, the simulator needs %d", path, lib->g.abi(), SIM_GLUE_ABI);
    if (lib->dl) dlclose(lib->dl);
    free(lib);
    return NULL;
  }
  char init_err[160] = "";
  if (lib->g.init(before_protocol, init_err, sizeof init_err) != 0) {
    snprintf(err, errlen, "start-up of %s failed: %s", path, init_err);
    free(lib); /* the runtime may be half-initialised: the object stays mapped */
    return NULL;
  }
  snprintf(lib->describe, sizeof lib->describe, "%s", lib->g.describe());
  return lib;
}

void protocol_lib_close(struct protocol_lib *lib) {
  /* A library with a Lean runtime cannot be unloaded safely (the runtime owns threads and global
   * state), so the shared object stays mapped until the process ends. */
  free(lib);
}

const char *protocol_lib_describe(const struct protocol_lib *lib) { return lib->describe; }

int64_t protocol_lib_live_states(const struct protocol_lib *lib) { return lib->g.live_states(); }

struct protocol_session *protocol_session_new(struct protocol_lib *lib, int n, int q, int w, uint64_t asks_int_max) {
  return protocol_session_new_sampled(lib, n, q, w, asks_int_max, 0, 0);
}

struct protocol_session *protocol_session_new_sampled(struct protocol_lib *lib, int n, int q, int w, uint64_t asks_int_max, int samples,
                                                      uint64_t seed) {
  struct protocol_session *s = xcalloc(1, sizeof *s);
  s->lib = lib;
  s->n = n;
  int64_t t0 = wall_ns();
  call_name = "sim_session_new";
  call_started = t0;
  s->handle = lib->g.session_new((uint64_t)n, (uint64_t)q, (uint64_t)w, asks_int_max, (uint64_t)samples, seed);
  call_started = 0;
  return s;
}

void protocol_session_free(struct protocol_session *s) {
  if (!s) return;
  s->lib->g.session_free(s->handle);
  free(s);
}

/* ---- the PROTOCOL signature ---- */

static inline struct glue_bytes gb(struct bytes b) {
  struct glue_bytes g = {b.ptr, b.len};
  return g;
}

static void d_node_init(void *self, sim_node i) {
  struct driver *d = self;
  if (i < 0 || i >= d->n || d->states[i]) return;
  struct step_result scratch;
  step_result_init(&scratch);
  ABI(&scratch, "nodeInit", d->states[i] = d->s->lib->g.node_init(d->s->handle, (uint64_t)i));
  step_result_free(&scratch);
}

/* A handler that only transforms the state. */
#define HANDLER(name, call)                              \
  struct driver *d = self;                               \
  struct step_result r;                                  \
  step_result_init(&r);                                  \
  if (i < 0 || i >= d->n || !d->states[i]) return r;     \
  const struct glue_vtable *g = &d->s->lib->g;           \
  void *S = d->s->handle, *st = d->states[i];            \
  ABI(&r, name, st = call);                              \
  d->states[i] = st;                                     \
  return r

static struct step_result d_propose(void *self, sim_node i, struct bytes value) {
  HANDLER("propose", g->propose(S, (uint64_t)i, gb(value), st));
}

static struct step_result d_add_valid_vote(void *self, sim_node i, struct bytes value) {
  HANDLER("addValidVote", g->add_valid_vote(S, (uint64_t)i, gb(value), st));
}

static struct step_result d_deliver(void *self, sim_node i, sim_node sender, struct bytes payload) {
  HANDLER("handleMsg", g->handle_msg(S, (uint64_t)i, (uint64_t)sender, gb(payload), st));
}

static struct step_result d_asks_deliv_deal(void *self, sim_node i, struct deal_id dl) {
  HANDLER("asksHandleDelivDeal", g->asks_deliv_deal(S, (uint64_t)i, dl.dealer, gb(dl.tag), st));
}

static struct step_result d_asks_deliv_eval(void *self, sim_node i, struct eval_id e, uint64_t value) {
  HANDLER("asksHandleDelivEval", g->asks_deliv_eval(S, (uint64_t)i, e.deal.dealer, gb(e.deal.tag), gb(e.data), value, st));
}

static struct step_result d_crh_deliv_eval(void *self, sim_node i, struct bytes str, const uint8_t digest[32]) {
  struct glue_bytes dg = {digest, 32};
  HANDLER("crhHandleDelivEval", g->crh_deliv_eval(S, (uint64_t)i, gb(str), dg, st));
}

/* The poll cycle: the fixed order is part of the environment contract (docs/architecture.md 3.2.4). */
static struct step_result d_poll(void *self, sim_node i, uint64_t rand) {
  struct driver *d = self;
  struct step_result r;
  step_result_init(&r);
  if (i < 0 || i >= d->n || !d->states[i]) return r;
  const struct glue_vtable *g = &d->s->lib->g;
  void *S = d->s->handle, *st = d->states[i];
  uint64_t nid = (uint64_t)i;
  struct glue_list l;

  ABI(&r, "localStep", st = g->local_step(S, nid, st, rand));

  ABI(&r, "send", st = g->request(GLUE_SEND, S, nid, st, &l));
  for (size_t k = 0; k < l.count; k++) {
    struct glue_bytes b = g->list_bytes(&l, k);
    if (d->o.max_payload > 0 && (sim_bytes)b.len > d->o.max_payload)
      step_result_fail(&r, "max_payload: node %d sent a payload of %zu bytes (limit %lld)", (int)i, b.len, (long long)d->o.max_payload);
    else
      step_result_add_payload(&r, bytes_of(b.ptr, b.len), NULL, 0);
  }
  g->list_free(&l);

  ABI(&r, "asksActivate", st = g->request(GLUE_ASKS_ACTIVATE, S, nid, st, &l));
  for (size_t k = 0; k < l.count; k++) {
    struct deal_id dl;
    struct glue_bytes tag;
    g->list_deal(&l, k, &dl.dealer, &tag);
    dl.tag = bytes_of(tag.ptr, tag.len);
    step_result_add_activate(&r, dl);
  }
  g->list_free(&l);

  ABI(&r, "asksDeal", st = g->request(GLUE_ASKS_DEAL, S, nid, st, &l));
  for (size_t k = 0; k < l.count; k++) {
    struct glue_bytes b = g->list_bytes(&l, k);
    step_result_add_deal(&r, bytes_of(b.ptr, b.len));
  }
  g->list_free(&l);

  ABI(&r, "asksReconstruct", st = g->request(GLUE_ASKS_RECONSTRUCT, S, nid, st, &l));
  for (size_t k = 0; k < l.count; k++) {
    struct deal_id dl;
    struct glue_bytes tag;
    g->list_deal(&l, k, &dl.dealer, &tag);
    dl.tag = bytes_of(tag.ptr, tag.len);
    step_result_add_reconstruct(&r, dl);
  }
  g->list_free(&l);

  ABI(&r, "asksCallEval", st = g->request(GLUE_ASKS_CALL_EVAL, S, nid, st, &l));
  for (size_t k = 0; k < l.count; k++) {
    struct eval_id e;
    struct glue_bytes tag, data;
    g->list_eval(&l, k, &e.deal.dealer, &tag, &data);
    e.deal.tag = bytes_of(tag.ptr, tag.len);
    e.data = bytes_of(data.ptr, data.len);
    step_result_add_call_eval(&r, e);
  }
  g->list_free(&l);

  ABI(&r, "crhCallEval", st = g->request(GLUE_CRH_CALL_EVAL, S, nid, st, &l));
  for (size_t k = 0; k < l.count; k++) {
    struct glue_bytes b = g->list_bytes(&l, k);
    step_result_add_crh(&r, bytes_of(b.ptr, b.len));
  }
  g->list_free(&l);

  if (!d->committed[i]) {
    struct glue_bytes v = {NULL, 0};
    void *keep = NULL;
    int some = 0;
    ABI(&r, "tryReturn", some = g->try_return(S, nid, st, &v, &keep));
    if (some) {
      step_result_set_committed(&r, bytes_of(v.ptr, v.len));
      g->value_free(keep);
      ABI(&r, "markReturned", st = g->mark_returned(S, nid, st));
      d->committed[i] = true;
    }
  }
  d->states[i] = st;
  return r;
}

static void d_node_drop(void *self, sim_node i) {
  struct driver *d = self;
  if (i < 0 || i >= d->n || !d->states[i]) return;
  d->s->lib->g.state_free(d->states[i]);
  d->states[i] = NULL;
}

static void d_destroy(void *self) {
  struct driver *d = self;
  for (sim_node i = 0; i < d->n; i++) d_node_drop(d, i);
  free(d->states);
  free(d->committed);
  free(d);
}

struct protocol driver_create(struct protocol_session *s, const struct driver_opts *o) {
  struct driver *d = xcalloc(1, sizeof *d);
  d->s = s;
  if (o) d->o = *o;
  d->n = s->n;
  d->states = xcalloc((size_t)(s->n > 0 ? s->n : 1), sizeof *d->states);
  d->committed = xcalloc((size_t)(s->n > 0 ? s->n : 1), sizeof *d->committed);
  struct protocol p = {.self = d,
                       .node_init = d_node_init,
                       .propose = d_propose,
                       .add_valid_vote = d_add_valid_vote,
                       .deliver = d_deliver,
                       .asks_deliv_deal = d_asks_deliv_deal,
                       .asks_deliv_eval = d_asks_deliv_eval,
                       .crh_deliv_eval = d_crh_deliv_eval,
                       .poll = d_poll,
                       .func_allow = NULL,
                       .node_drop = d_node_drop,
                       .destroy = d_destroy};
  return p;
}
