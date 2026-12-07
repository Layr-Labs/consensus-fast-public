/* Fairness monitor (docs/architecture.md 3.6, P8): the realized constants of the fair-trace conditions
 * under which the liveness of a protocol is proved, so that a measured latency can be read against
 * them.
 *
 *   big_step       largest (now - t0) over delivered protocol datagrams whose sender and receiver are
 *                  both non-faulty (t0 = time the datagram was sent)
 *   poll_gap       largest time between two consecutive poll cycles of a non-faulty node that has not
 *                  crashed; the time from 0 to its first poll cycle counts too
 *   callback_wait  largest (now - t0) over callbacks handled by non-faulty nodes (t0 = time the
 *                  callback became due)
 *   small_step     the larger of poll_gap and callback_wait
 *   deal_delay     largest time, over deal callbacks handled by non-faulty nodes, since the later of
 *                  the dealer's accepted deal request and the node's own first accepted activation of
 *                  that deal (a request that was never seen counts as time 0)
 *   late_evals     evaluation callbacks (eval, crh) that were not prompt: between the event that made
 *                  the callback due and the event that handled it, the node ran the poll cycle of a
 *                  step that is not a callback step
 *   evals_prompt   late_evals == 0
 * A constant without a sample is SIM_TIME_NEVER.
 *
 * Field of the record written by finish, and by no other observer: fairness (all of it). */
#include <stdlib.h>
#include <string.h>

#include "common/util.h"
#include "observers/observers.h"

/* A deal of the secret-sharing functionality, identified by (dealer, tag). */
struct deal {
  int64_t dealer;
  struct bytes tag;    /* owned */
  uint64_t hash;
  sim_time dealt;      /* time of the dealer's accepted deal request; SIM_TIME_NEVER = not seen */
  sim_time *activated; /* per node: time of its first accepted activation; SIM_TIME_NEVER = not seen */
};

/* An evaluation callback that is due and not yet handled, identified by its callback id. */
struct pending {
  uint64_t id;
  sim_node node;
  int64_t polls; /* other_polls[node] when it became due */
  bool used;
};

struct fairness {
  int n;
  bool *faulty, *crashed;
  sim_time *last_poll;  /* per node: time of its last poll cycle; 0 before the first */
  int64_t *other_polls; /* per node: poll cycles of steps that are not callback steps, so far */
  sim_time big_step, poll_gap, callback_wait, deal_delay;
  int64_t late_evals;
  struct deal *deals;
  size_t n_deals, cap_deals;
  uint32_t *deal_slot; /* open addressing over `deals`: index + 1, 0 = empty */
  size_t deal_slots;   /* a power of two, or 0 */
  struct pending *pend; /* open addressing, linear probing */
  size_t pend_slots, n_pend;
};

static void keep_max(sim_time *max, sim_time v) {
  if (*max == SIM_TIME_NEVER || v > *max) *max = v;
}

static uint64_t mix64(uint64_t x) {
  x ^= x >> 30, x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27, x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

/* ---- deals ---- */

static void deal_place(struct fairness *f, uint32_t index) {
  size_t mask = f->deal_slots - 1;
  size_t i = (size_t)f->deals[index].hash & mask;
  while (f->deal_slot[i]) i = (i + 1) & mask;
  f->deal_slot[i] = index + 1;
}

/* The deal (dealer, tag); when it is not known yet, NULL or, with `create`, a new entry. The pointer is
 * valid until the next call. */
static struct deal *deal_get(struct fairness *f, int64_t dealer, struct bytes tag, bool create) {
  uint64_t h = bytes_fnv(BYTES_FNV_INIT, &dealer, sizeof dealer);
  h = mix64(bytes_fnv(h, tag.ptr, tag.len));
  if (f->deal_slots) {
    size_t mask = f->deal_slots - 1;
    for (size_t i = (size_t)h & mask; f->deal_slot[i]; i = (i + 1) & mask) {
      struct deal *d = &f->deals[f->deal_slot[i] - 1];
      if (d->hash == h && d->dealer == dealer && bytes_eq(d->tag, tag)) return d;
    }
  }
  if (!create) return NULL;
  VEC_RESERVE(f->deals, f->n_deals, f->cap_deals);
  struct deal *d = &f->deals[f->n_deals++];
  d->dealer = dealer;
  d->tag = bytes_dup(tag);
  d->hash = h;
  d->dealt = SIM_TIME_NEVER;
  d->activated = xmalloc((size_t)(f->n > 0 ? f->n : 1) * sizeof *d->activated);
  for (int i = 0; i < f->n; i++) d->activated[i] = SIM_TIME_NEVER;
  if (f->n_deals * 2 > f->deal_slots) { /* keep the table at most half full */
    f->deal_slots = f->deal_slots ? 2 * f->deal_slots : 64;
    free(f->deal_slot);
    f->deal_slot = xcalloc(f->deal_slots, sizeof *f->deal_slot);
    for (size_t k = 0; k < f->n_deals; k++) deal_place(f, (uint32_t)k);
  } else {
    deal_place(f, (uint32_t)(f->n_deals - 1));
  }
  return d;
}

/* ---- pending evaluation callbacks ---- */

static size_t pend_home(uint64_t id, size_t mask) { return (size_t)mix64(id) & mask; }

static struct pending *pend_find(struct fairness *f, uint64_t id) {
  if (!f->pend_slots) return NULL;
  size_t mask = f->pend_slots - 1;
  for (size_t i = pend_home(id, mask); f->pend[i].used; i = (i + 1) & mask)
    if (f->pend[i].id == id) return &f->pend[i];
  return NULL;
}

static void pend_put(struct fairness *f, uint64_t id, sim_node node, int64_t polls) {
  struct pending *p = pend_find(f, id);
  if (!p) {
    if ((f->n_pend + 1) * 2 > f->pend_slots) { /* keep the table at most half full */
      struct pending *old = f->pend;
      size_t old_slots = f->pend_slots;
      f->pend_slots = old_slots ? 2 * old_slots : 64;
      f->pend = xcalloc(f->pend_slots, sizeof *f->pend);
      for (size_t k = 0; k < old_slots; k++) {
        if (!old[k].used) continue;
        size_t j = pend_home(old[k].id, f->pend_slots - 1);
        while (f->pend[j].used) j = (j + 1) & (f->pend_slots - 1);
        f->pend[j] = old[k];
      }
      free(old);
    }
    size_t mask = f->pend_slots - 1;
    size_t i = pend_home(id, mask);
    while (f->pend[i].used) i = (i + 1) & mask;
    p = &f->pend[i];
    f->n_pend++;
  }
  p->id = id;
  p->node = node;
  p->polls = polls;
  p->used = true;
}

/* Removes an entry and closes the gap, so that every other entry stays reachable from its home slot. */
static void pend_remove(struct fairness *f, struct pending *p) {
  size_t mask = f->pend_slots - 1;
  size_t hole = (size_t)(p - f->pend), j = hole;
  for (;;) {
    j = (j + 1) & mask;
    if (!f->pend[j].used) break;
    size_t home = pend_home(f->pend[j].id, mask);
    /* the entry at j must stay where it is if its home lies cyclically in (hole, j] */
    bool stays = hole <= j ? (hole < home && home <= j) : (hole < home || home <= j);
    if (stays) continue;
    f->pend[hole] = f->pend[j];
    hole = j;
  }
  f->pend[hole].used = false;
  f->n_pend--;
}

/* ---- observer ---- */

static void fairness_on(void *self, sim_time now, const struct event *e) {
  struct fairness *f = self;
  sim_node i = e->node;
  if (i < 0 || i >= f->n) return;
  switch (e->kind) {
    case EV_DELIVERED:
      if (e->cls == DG_PROTOCOL && e->peer >= 0 && e->peer < f->n && !f->faulty[i] && !f->faulty[e->peer])
        keep_max(&f->big_step, now - e->t0);
      break;
    case EV_POLLED:
      if (!f->faulty[i] && !f->crashed[i]) {
        keep_max(&f->poll_gap, now - f->last_poll[i]);
        f->last_poll[i] = now;
      }
      if (e->cls != STEP_CALLBACK) f->other_polls[i]++;
      break;
    case EV_CRASHED:
      f->crashed[i] = true;
      break;
    case EV_FUNC_REQUEST:
      if (e->count != FUNC_ACCEPTED) break;
      if (e->cls == FOP_DEAL) { /* the dealer is the requesting node */
        struct deal *d = deal_get(f, i, e->value, true);
        if (d->dealt == SIM_TIME_NEVER) d->dealt = now;
      } else if (e->cls == FOP_ACTIVATE) {
        struct deal *d = deal_get(f, e->peer, e->value, true);
        if (d->activated[i] == SIM_TIME_NEVER) d->activated[i] = now;
      }
      break;
    case EV_FUNC_REVEAL:
      if (e->cls == CB_EVAL || e->cls == CB_CRH) pend_put(f, e->id, i, f->other_polls[i]);
      break;
    case EV_FUNC_DELIVERED:
      if (e->cls == CB_EVAL || e->cls == CB_CRH) {
        struct pending *p = pend_find(f, e->id);
        if (p && p->node == i) {
          if (f->other_polls[i] != p->polls) f->late_evals++;
          pend_remove(f, p);
        }
      }
      if (f->faulty[i]) break;
      keep_max(&f->callback_wait, now - e->t0);
      if (e->cls == CB_DEAL) {
        const struct deal *d = deal_get(f, e->peer, e->value, false);
        sim_time since = 0;
        if (d && d->dealt != SIM_TIME_NEVER) since = d->dealt;
        if (d && d->activated[i] != SIM_TIME_NEVER && d->activated[i] > since) since = d->activated[i];
        keep_max(&f->deal_delay, now - since);
      }
      break;
    default:
      break;
  }
}

static void fairness_finish(void *self, struct result_run *run) {
  const struct fairness *f = self;
  struct fairness_result *r = &run->fairness;
  r->big_step = f->big_step;
  r->poll_gap = f->poll_gap;
  r->callback_wait = f->callback_wait;
  if (f->poll_gap == SIM_TIME_NEVER) r->small_step = f->callback_wait;
  else if (f->callback_wait == SIM_TIME_NEVER) r->small_step = f->poll_gap;
  else r->small_step = f->poll_gap > f->callback_wait ? f->poll_gap : f->callback_wait;
  r->deal_delay = f->deal_delay;
  r->late_evals = f->late_evals;
  r->evals_prompt = f->late_evals == 0;
}

static void fairness_destroy(void *self) {
  struct fairness *f = self;
  if (!f) return;
  for (size_t k = 0; k < f->n_deals; k++) {
    bytes_free(&f->deals[k].tag);
    free(f->deals[k].activated);
  }
  free(f->deals);
  free(f->deal_slot);
  free(f->pend);
  free(f->faulty);
  free(f->crashed);
  free(f->last_poll);
  free(f->other_polls);
  free(f);
}

struct observer obs_fairness_create(int n, const bool *faulty) {
  struct fairness *f = xcalloc(1, sizeof *f);
  f->n = n > 0 ? n : 0;
  f->faulty = xcalloc((size_t)f->n, sizeof *f->faulty);
  f->crashed = xcalloc((size_t)f->n, sizeof *f->crashed);
  f->last_poll = xcalloc((size_t)f->n, sizeof *f->last_poll);
  f->other_polls = xcalloc((size_t)f->n, sizeof *f->other_polls);
  for (int i = 0; i < f->n; i++) f->faulty[i] = faulty && faulty[i];
  f->big_step = f->poll_gap = f->callback_wait = f->deal_delay = SIM_TIME_NEVER;
  struct observer o = {f, fairness_on, fairness_finish, fairness_destroy};
  return o;
}
