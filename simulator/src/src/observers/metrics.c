/* Metrics observer (docs/architecture.md 3.6): the per-node timestamps and counts, and the facts of
 * the execution that follow from them (start of the latency clock, decided value, its proposers).
 *
 * Fields of the record written by finish, and by no other observer:
 *   per node  faulty, crashed, proposed, commit, returned, input, commit_value, steps, payloads,
 *             payload_bytes, dg_sent, bytes_sent, dg_recv, bytes_recv, dg_dropped, func_requests,
 *             func_dropped, callbacks, cpu_ns, measured_ns
 *   per run   t1, decided, decided_value, proposers */
#include <stdlib.h>
#include <string.h>

#include "common/util.h"
#include "observers/observers.h"

struct metrics {
  int n;
  struct party_result *parties; /* only the fields listed above are used; the byte strings are owned */
  bool *has_input;              /* an input was assigned (an empty input is still an input) */
};

static void metrics_on(void *self, sim_time now, const struct event *e) {
  struct metrics *m = self;
  if (e->node < 0 || e->node >= m->n) return;
  struct party_result *p = &m->parties[e->node];
  switch (e->kind) {
    case EV_ASSIGNED:
      if (e->cls == IN_PROPOSE) {
        result_set_bytes(&p->input, e->value);
        m->has_input[e->node] = true;
      }
      break;
    case EV_PROPOSED:
      if (p->proposed == SIM_TIME_NEVER) p->proposed = now;
      break;
    case EV_COMMITTED:
      if (p->commit == SIM_TIME_NEVER) {
        p->commit = now;
        result_set_bytes(&p->commit_value, e->value);
      }
      break;
    case EV_RETURNED:
      if (p->returned == SIM_TIME_NEVER) p->returned = now;
      break;
    case EV_CRASHED:
      p->crashed = true;
      break;
    case EV_CPU_BEGIN:
      if (e->cls >= 0 && e->cls < STEP_KINDS) p->steps[e->cls]++;
      p->cpu_ns += e->t0;
      p->measured_ns += (int64_t)e->num;
      break;
    case EV_EMITTED:
      p->payloads++;
      p->payload_bytes += e->size;
      break;
    case EV_SENT:
      if (e->cls >= 0 && e->cls < DG_CLASSES) {
        p->dg_sent[e->cls]++;
        p->bytes_sent[e->cls] += e->size;
      }
      break;
    case EV_DELIVERED:
      if (e->cls >= 0 && e->cls < DG_CLASSES) {
        p->dg_recv[e->cls]++;
        p->bytes_recv[e->cls] += e->size;
      }
      break;
    case EV_DROPPED:
      p->dg_dropped++;
      break;
    case EV_FUNC_REQUEST:
      if (e->cls >= 0 && e->cls < FOP_COUNT) {
        p->func_requests[e->cls]++;
        if (e->count == FUNC_DROPPED) p->func_dropped++;
      }
      break;
    case EV_FUNC_DELIVERED:
      if (e->cls >= 0 && e->cls < CB_KINDS) p->callbacks[e->cls]++;
      break;
    default: /* EV_SELF_DELIVERED is not a datagram; the other kinds carry no count */
      break;
  }
}

static void metrics_finish(void *self, struct result_run *run) {
  struct metrics *m = self;
  int n = m->n < run->n ? m->n : run->n;
  for (int i = 0; i < n; i++) {
    const struct party_result *s = &m->parties[i];
    struct party_result *d = &run->parties[i];
    d->faulty = s->faulty;
    d->crashed = s->crashed;
    d->proposed = s->proposed;
    d->commit = s->commit;
    d->returned = s->returned;
    result_set_bytes(&d->input, s->input);
    result_set_bytes(&d->commit_value, s->commit_value);
    memcpy(d->steps, s->steps, sizeof d->steps);
    d->payloads = s->payloads;
    d->payload_bytes = s->payload_bytes;
    memcpy(d->dg_sent, s->dg_sent, sizeof d->dg_sent);
    memcpy(d->bytes_sent, s->bytes_sent, sizeof d->bytes_sent);
    memcpy(d->dg_recv, s->dg_recv, sizeof d->dg_recv);
    memcpy(d->bytes_recv, s->bytes_recv, sizeof d->bytes_recv);
    d->dg_dropped = s->dg_dropped;
    memcpy(d->func_requests, s->func_requests, sizeof d->func_requests);
    d->func_dropped = s->func_dropped;
    memcpy(d->callbacks, s->callbacks, sizeof d->callbacks);
    d->cpu_ns = s->cpu_ns;
    d->measured_ns = s->measured_ns;
  }

  /* t1: every non-faulty node that proposed has proposed */
  sim_time t1 = 0;
  for (int i = 0; i < m->n; i++) {
    const struct party_result *p = &m->parties[i];
    if (!p->faulty && p->proposed != SIM_TIME_NEVER && p->proposed > t1) t1 = p->proposed;
  }
  run->t1 = t1;

  /* the decided value: what the lowest-numbered non-faulty node that committed has committed */
  const struct party_result *first = NULL;
  for (int i = 0; i < m->n && !first; i++)
    if (!m->parties[i].faulty && m->parties[i].commit != SIM_TIME_NEVER) first = &m->parties[i];
  run->decided = first != NULL;
  struct bytes none = {NULL, 0};
  result_set_bytes(&run->decided_value, first ? first->commit_value : none);

  /* its proposers: every node, faulty or not, whose input is that value */
  sim_node *proposers = xmalloc((size_t)(m->n > 0 ? m->n : 1) * sizeof *proposers);
  int k = 0;
  for (int i = 0; first && i < m->n; i++)
    if (m->has_input[i] && bytes_eq(m->parties[i].input, first->commit_value)) proposers[k++] = i;
  result_set_nodes(&run->proposers, &run->n_proposers, proposers, k);
  free(proposers);
}

static void metrics_destroy(void *self) {
  struct metrics *m = self;
  if (!m) return;
  for (int i = 0; i < m->n; i++) {
    bytes_free(&m->parties[i].input);
    bytes_free(&m->parties[i].commit_value);
  }
  free(m->parties);
  free(m->has_input);
  free(m);
}

struct observer obs_metrics_create(int n, const bool *faulty) {
  struct metrics *m = xcalloc(1, sizeof *m);
  m->n = n > 0 ? n : 0;
  m->parties = xcalloc((size_t)m->n, sizeof *m->parties);
  m->has_input = xcalloc((size_t)m->n, sizeof *m->has_input);
  for (int i = 0; i < m->n; i++) {
    struct party_result *p = &m->parties[i];
    p->id = i;
    p->faulty = faulty && faulty[i];
    p->proposed = p->commit = p->returned = SIM_TIME_NEVER;
  }
  struct observer o = {m, metrics_on, metrics_finish, metrics_destroy};
  return o;
}
