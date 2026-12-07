/* Computation model: zero, table or measured (see compute.h). */
#include "resource_models/compute/compute.h"

#include <assert.h>
#include <stdlib.h>

#include "common/util.h"

struct compute_state {
  struct compute_params p;
};

static sim_time compute_cost(void *self, enum step_kind kind, const struct prim_calls *prims, int outs,
                             int64_t measured_ns) {
  const struct compute_params *p = &((const struct compute_state *)self)->p;
  assert((int)kind >= 0 && kind < STEP_KINDS);
  assert(outs >= 0);
  switch (p->model) {
    case COMPUTE_ZERO:
      return 0;
    case COMPUTE_MEASURED:
      return measured_ns > 0 ? measured_ns : 0;
    case COMPUTE_TABLE:
      break;
  }
  /* base: c_msg for a delivered message or an input, c_poll for a functionality callback or a bare poll */
  sim_time cost = (kind == STEP_MSG || kind == STEP_INPUT) ? p->c_msg : p->c_poll;
  if (prims) {
    for (int k = 0; k < PRIM_COUNT; k++) {
      assert(prims->n[k] >= 0);
      cost += p->c_prim[k] * prims->n[k];
    }
  }
  cost += p->c_out * outs;
  return cost;
}

static void compute_destroy(void *self) { free(self); }

struct compute compute_create(const struct compute_params *p) {
  assert(p);
  assert(p->model == COMPUTE_ZERO || p->model == COMPUTE_TABLE || p->model == COMPUTE_MEASURED);
  if (p->model == COMPUTE_TABLE) { /* the table is read by this model only */
    assert(p->c_msg >= 0 && p->c_poll >= 0 && p->c_out >= 0);
    for (int k = 0; k < PRIM_COUNT; k++) assert(p->c_prim[k] >= 0);
  }
  struct compute_state *m = xcalloc(1, sizeof *m);
  m->p = *p;
  struct compute c = {.self = m, .cost = compute_cost, .destroy = compute_destroy};
  return c;
}
