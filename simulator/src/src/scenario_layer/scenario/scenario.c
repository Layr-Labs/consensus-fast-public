/* Scenario driver: speed factors and arrival times under spikes, partitions, the hold policy and
 * per-link FIFO (see scenario.h). */
#include "scenario_layer/scenario/scenario.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

#include "common/rng.h"
#include "common/util.h"

struct scenario_state {
  int n;
  struct scenario_window *windows; /* own copy, with own copies of `pairs` and `group` */
  size_t n_windows;
  bool fifo;
  struct scenario_hold hold;
  double *cpu_speed;     /* n static factors, or NULL for 1.0 everywhere */
  bool *held;            /* n flags: the senders the hold policy selected */
  sim_time *last_arrive; /* n * n: the arrival time last returned for the link src -> dst */
};

static bool window_active(const struct scenario_window *w, sim_time now) { return w->from <= now && now < w->to; }

static bool link_selected(const struct scenario_window *w, sim_node src, sim_node dst) {
  switch (w->links) {
    case LINKS_ALL:
      return true;
    case LINKS_PARTY:
      return src == w->party || dst == w->party;
    case LINKS_PAIRS:
      for (size_t k = 0; k < w->n_pairs; k++) {
        sim_node a = w->pairs[2 * k], b = w->pairs[2 * k + 1];
        if ((a == src && b == dst) || (a == dst && b == src)) return true;
      }
      return false;
  }
  return false;
}

static double scenario_speed(void *self, sim_time now, sim_node node) {
  const struct scenario_state *s = self;
  assert(node >= 0 && node < s->n);
  double factor = s->cpu_speed ? s->cpu_speed[node] : 1.0;
  for (size_t k = 0; k < s->n_windows; k++) {
    const struct scenario_window *w = &s->windows[k];
    if (w->kind == WIN_SLOW && w->node == node && window_active(w, now)) factor *= w->factor;
  }
  return factor;
}

static sim_time scenario_schedule(void *self, sim_time now, sim_node src, sim_node dst, uint64_t seq, sim_time eligible) {
  struct scenario_state *s = self;
  assert(src >= 0 && src < s->n && dst >= 0 && dst < s->n);
  sim_time arrive = eligible;
  for (size_t k = 0; k < s->n_windows; k++) {
    const struct scenario_window *w = &s->windows[k];
    if (!window_active(w, now)) continue;
    switch (w->kind) {
      case WIN_SPIKE:
        if (link_selected(w, src, dst)) arrive += w->delta;
        break;
      case WIN_PARTITION:
        if (w->group[src] != w->group[dst] && arrive < w->to) arrive = w->to;
        break;
      case WIN_SLOW:
        break;
    }
  }
  if (s->hold.enabled && s->held[src]) {
    bool odd = (seq & 1) != 0;
    if (s->hold.parity == HOLD_ANY || (s->hold.parity == HOLD_ODD && odd) || (s->hold.parity == HOLD_EVEN && !odd))
      arrive += s->hold.delay;
  }
  sim_time *last = &s->last_arrive[(size_t)src * (size_t)s->n + (size_t)dst];
  if (s->fifo && arrive < *last) arrive = *last;
  *last = arrive;
  assert(arrive >= eligible);
  return arrive;
}

static void scenario_destroy(void *self) {
  struct scenario_state *s = self;
  if (!s) return;
  for (size_t k = 0; k < s->n_windows; k++) {
    free(s->windows[k].pairs);
    free(s->windows[k].group);
  }
  free(s->windows);
  free(s->cpu_speed);
  free(s->held);
  free(s->last_arrive);
  free(s);
}

/* A copy of `count` elements of `size` bytes. */
static void *copy_array(const void *src, size_t count, size_t size) {
  void *dst = xcalloc(count, size);
  memcpy(dst, src, count * size);
  return dst;
}

struct scenario scenario_create(const struct scenario_params *p, int n, const bool *faulty, uint64_t seed) {
  assert(p && n > 0);
  assert(p->n_windows == 0 || p->windows);
  struct scenario_state *s = xcalloc(1, sizeof *s);
  s->n = n;
  s->fifo = p->fifo;
  s->hold = p->hold;
  s->n_windows = p->n_windows;
  s->windows = xcalloc(p->n_windows, sizeof *s->windows);
  for (size_t k = 0; k < p->n_windows; k++) {
    /* only the fields of the window's kind are read: the others may be anything in the caller's struct */
    const struct scenario_window *from = &p->windows[k];
    struct scenario_window *w = &s->windows[k];
    w->kind = from->kind;
    w->from = from->from;
    w->to = from->to;
    switch (from->kind) {
      case WIN_SPIKE:
        assert(from->delta >= 0); /* a scenario only delays */
        assert(from->links == LINKS_ALL || from->links == LINKS_PARTY || from->links == LINKS_PAIRS);
        w->delta = from->delta;
        w->links = from->links;
        if (from->links == LINKS_PARTY) w->party = from->party;
        if (from->links == LINKS_PAIRS && from->n_pairs > 0) {
          assert(from->pairs);
          w->n_pairs = from->n_pairs;
          w->pairs = copy_array(from->pairs, 2 * from->n_pairs, sizeof *w->pairs);
        }
        break;
      case WIN_PARTITION:
        assert(from->group);
        w->group = copy_array(from->group, (size_t)n, sizeof *w->group);
        break;
      case WIN_SLOW:
        assert(from->factor > 0); /* the engine divides by the factor */
        w->node = from->node;
        w->factor = from->factor;
        break;
      default:
        assert(!"unknown window kind");
    }
  }
  if (p->cpu_speed) {
    for (int i = 0; i < n; i++) assert(p->cpu_speed[i] > 0);
    s->cpu_speed = copy_array(p->cpu_speed, (size_t)n, sizeof *s->cpu_speed);
  }
  /* the only random choice: the held senders, one draw per non-faulty node in node order */
  s->held = xcalloc((size_t)n, sizeof *s->held);
  if (p->hold.enabled) {
    assert(p->hold.delay >= 0);
    assert(p->hold.parity == HOLD_ANY || p->hold.parity == HOLD_ODD || p->hold.parity == HOLD_EVEN);
    struct rng rng;
    rng_seed(&rng, seed);
    for (int i = 0; i < n; i++)
      if (!(faulty && faulty[i])) s->held[i] = rng_unit(&rng) < p->hold.frac;
  }
  s->last_arrive = xcalloc((size_t)n * (size_t)n, sizeof *s->last_arrive);

  struct scenario sc = {.self = s, .speed = scenario_speed, .schedule = scenario_schedule, .destroy = scenario_destroy};
  return sc;
}

bool scenario_holds(const struct scenario *s, sim_node node) {
  const struct scenario_state *st = s->self;
  assert(node >= 0 && node < st->n);
  return st->held[node];
}
