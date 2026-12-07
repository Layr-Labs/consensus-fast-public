/* Resource ledger (docs/architecture.md 3.6): the bytes each node retains, compared with memory_cap.
 * Every delivered datagram, of any class, is assumed to be kept by its receiver: its wire bytes are
 * added to the receiver's retained bytes. A node whose retained bytes exceed the cap is reported as a
 * violation; the execution itself is not changed. A cap of 0 turns the comparison off.
 *
 * Fields of the record written by finish, and by no other observer:
 *   per node  retained_bytes
 *   per run   ledger_violations (increasing node order) */
#include <stdlib.h>

#include "common/util.h"
#include "observers/observers.h"

struct ledger {
  int n;
  sim_bytes cap;
  int64_t *retained;
};

static void ledger_on(void *self, sim_time now, const struct event *e) {
  struct ledger *l = self;
  (void)now;
  if (e->kind != EV_DELIVERED || e->node < 0 || e->node >= l->n) return;
  l->retained[e->node] += e->size;
}

static void ledger_finish(void *self, struct result_run *run) {
  struct ledger *l = self;
  int n = l->n < run->n ? l->n : run->n;
  sim_node *over = xmalloc((size_t)(n > 0 ? n : 1) * sizeof *over);
  int k = 0;
  for (int i = 0; i < n; i++) {
    run->parties[i].retained_bytes = l->retained[i];
    if (l->cap > 0 && l->retained[i] > l->cap) over[k++] = i;
  }
  result_set_nodes(&run->ledger_violations, &run->n_ledger_violations, over, k);
  free(over);
}

static void ledger_destroy(void *self) {
  struct ledger *l = self;
  if (!l) return;
  free(l->retained);
  free(l);
}

struct observer obs_ledger_create(int n, sim_bytes cap) {
  struct ledger *l = xcalloc(1, sizeof *l);
  l->n = n > 0 ? n : 0;
  l->cap = cap;
  l->retained = xcalloc((size_t)l->n, sizeof *l->retained);
  struct observer o = {l, ledger_on, ledger_finish, ledger_destroy};
  return o;
}
