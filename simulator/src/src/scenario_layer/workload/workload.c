/* Workload driver: the one-shot proposals and the valid votes (see workload.h). */
#include "scenario_layer/workload/workload.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

#include "common/rng.h"
#include "common/util.h"

/* Third argument of rng_derive for the order in which one node receives its votes of time zero. */
#define WORKLOAD_ORDER 200

struct workload_state {
  int n;
  size_t input_size;
  int n_private;              /* private votes per node */
  uint8_t *values;            /* n * input_size bytes; the value of node i starts at i * input_size */
  uint8_t *private_values;    /* n * n_private * input_size bytes; value j of node i is entry i * n_private + j */
  struct input_event *events; /* the list `initial` returns */
  size_t n_events;
};

static struct bytes value_of(const struct workload_state *w, sim_node i) {
  return bytes_of(w->values + (size_t)i * w->input_size, w->input_size);
}

static uint8_t *private_ptr(const struct workload_state *w, sim_node i, int j) {
  return w->private_values + ((size_t)i * (size_t)w->n_private + (size_t)j) * w->input_size;
}

static struct bytes private_of(const struct workload_state *w, sim_node i, int j) {
  return bytes_of(private_ptr(w, i, j), w->input_size);
}

static size_t workload_initial(void *self, const struct input_event **out) {
  const struct workload_state *w = self;
  if (out) *out = w->events;
  return w->n_events;
}

static void workload_destroy(void *self) {
  struct workload_state *w = self;
  if (!w) return;
  free(w->values);
  free(w->private_values);
  free(w->events);
  free(w);
}

/* A set of byte strings of one length, by open addressing. It keeps the private votes distinct from
 * the inputs and from one another. The strings are not copied. */
struct value_set {
  const uint8_t **slot;
  size_t cap; /* a power of two, more than twice the number of strings */
  size_t len;
};

/* Adds v. Returns false, and adds nothing, if an equal string is in the set. */
static bool value_set_add(struct value_set *s, const uint8_t *v) {
  size_t mask = s->cap - 1;
  for (size_t i = (size_t)bytes_fnv(BYTES_FNV_INIT, v, s->len) & mask;; i = (i + 1) & mask) {
    if (!s->slot[i]) {
      s->slot[i] = v;
      return true;
    }
    if (memcmp(s->slot[i], v, s->len) == 0) return false;
  }
}

/* The list without private votes: the proposals by node, then the valid votes by receiving node and
 * by source node, all at time 0. */
static void list_shared(struct workload_state *w, const bool *faulty, size_t n_sources) {
  int n = w->n;
  size_t n_votes = (size_t)n * n_sources;
  w->events = xcalloc((size_t)n + n_votes, sizeof *w->events);
  size_t k = 0;
  for (sim_node i = 0; i < n; i++) {
    struct input_event e = {.time = 0, .node = i, .kind = IN_PROPOSE, .source = i, .value = value_of(w, i)};
    w->events[k++] = e;
  }
  for (sim_node dst = 0; dst < n; dst++) {
    for (sim_node src = 0; src < n; src++) {
      if (faulty && faulty[src]) continue; /* the input of a faulty node is valid nowhere */
      struct input_event e = {.time = 0, .node = dst, .kind = IN_VALID_VOTE, .source = src, .value = value_of(w, src)};
      w->events[k++] = e;
    }
  }
  assert(k == (size_t)n + n_votes);
  w->n_events = k;
}

/* The list without private votes and with a spread of the inputs: at time 0 the proposals by node and
 * then the valid vote of every non-faulty node for its own input; at `at` the valid votes for the
 * inputs of the other non-faulty nodes, by receiving node and by source node. */
static void list_shared_spread(struct workload_state *w, const bool *faulty, size_t n_sources, sim_time at) {
  int n = w->n;
  size_t n_votes = (size_t)n * n_sources;
  w->events = xcalloc((size_t)n + n_votes, sizeof *w->events);
  size_t k = 0;
  for (sim_node i = 0; i < n; i++) {
    struct input_event e = {.time = 0, .node = i, .kind = IN_PROPOSE, .source = i, .value = value_of(w, i)};
    w->events[k++] = e;
  }
  for (sim_node i = 0; i < n; i++) {
    if (faulty && faulty[i]) continue; /* the input of a faulty node is valid nowhere, not even at the node */
    struct input_event e = {.time = 0, .node = i, .kind = IN_VALID_VOTE, .source = i, .value = value_of(w, i)};
    w->events[k++] = e;
  }
  for (sim_node dst = 0; dst < n; dst++) {
    for (sim_node src = 0; src < n; src++) {
      if (src == dst || (faulty && faulty[src])) continue;
      struct input_event e = {.time = at, .node = dst, .kind = IN_VALID_VOTE, .source = src, .value = value_of(w, src)};
      w->events[k++] = e;
    }
  }
  assert(k == (size_t)n + n_votes);
  w->n_events = k;
}

/* The list with private votes: per node its votes of time 0 in a random order and then its proposal;
 * then the spread. */
static void list_private(struct workload_state *w, const bool *faulty, size_t n_sources, sim_time spread, uint64_t seed, struct rng *legacy) {
  int n = w->n, np = w->n_private;
  size_t at_zero = n_sources + (size_t)np; /* votes one node holds at time 0 */
  size_t n_spread = (size_t)n * (size_t)(n - 1) * (size_t)np;
  w->events = xcalloc((size_t)n * (at_zero + 1) + n_spread, sizeof *w->events);
  /* a vote of time 0 is named by a code: a source node (< n) or n + the index of a private vote */
  int32_t *codes = xcalloc(at_zero ? at_zero : 1, sizeof *codes);
  size_t k = 0;
  for (sim_node dst = 0; dst < n; dst++) {
    size_t m = 0;
    for (sim_node src = 0; src < n; src++)
      if (!(faulty && faulty[src])) codes[m++] = src;
    for (int j = 0; j < np; j++) codes[m++] = n + j;
    assert(m == at_zero);
    /* a generator of its own for every node: the order one node sees says nothing about another's */
    struct rng order;
    if (rng_one_way()) rng_seed(&order, rng_derive(seed, (uint64_t)dst, WORKLOAD_ORDER));
    rng_shuffle(rng_one_way() ? &order : legacy, codes, m);
    for (size_t c = 0; c < m; c++) {
      bool shared = codes[c] < n;
      struct input_event e = {.time = 0,
                              .node = dst,
                              .kind = IN_VALID_VOTE,
                              .source = shared ? codes[c] : dst,
                              .value = shared ? value_of(w, codes[c]) : private_of(w, dst, codes[c] - n)};
      w->events[k++] = e;
    }
    struct input_event e = {.time = 0, .node = dst, .kind = IN_PROPOSE, .source = dst, .value = value_of(w, dst)};
    w->events[k++] = e;
  }
  for (sim_node dst = 0; dst < n; dst++) {
    for (sim_node owner = 0; owner < n; owner++) {
      if (owner == dst) continue;
      for (int j = 0; j < np; j++) {
        struct input_event e = {.time = spread, .node = dst, .kind = IN_VALID_VOTE, .source = owner, .value = private_of(w, owner, j)};
        w->events[k++] = e;
      }
    }
  }
  assert(k == (size_t)n * (at_zero + 1) + n_spread);
  w->n_events = k;
  free(codes);
}

/* The list with private votes and with a spread of the inputs: at time 0, per node, the valid vote for
 * its own input (a non-faulty node) and then its proposal; at `at`, per node, the valid votes for the
 * other non-faulty inputs and its private votes in a random order; then the spread of the private
 * votes. */
static void list_private_spread(struct workload_state *w, const bool *faulty, size_t n_sources, sim_time at, sim_time spread,
                                uint64_t seed, struct rng *legacy) {
  int n = w->n, np = w->n_private;
  size_t per_node = n_sources + (size_t)np; /* votes of one node before the spread of the private votes */
  size_t n_spread = (size_t)n * (size_t)(n - 1) * (size_t)np;
  w->events = xcalloc((size_t)n * (per_node + 1) + n_spread, sizeof *w->events);
  size_t k = 0;
  for (sim_node dst = 0; dst < n; dst++) {
    if (!(faulty && faulty[dst])) {
      struct input_event own = {.time = 0, .node = dst, .kind = IN_VALID_VOTE, .source = dst, .value = value_of(w, dst)};
      w->events[k++] = own;
    }
    struct input_event e = {.time = 0, .node = dst, .kind = IN_PROPOSE, .source = dst, .value = value_of(w, dst)};
    w->events[k++] = e;
  }
  /* a vote of time `at` is named by a code: a source node (< n) or n + the index of a private vote */
  int32_t *codes = xcalloc(per_node ? per_node : 1, sizeof *codes);
  for (sim_node dst = 0; dst < n; dst++) {
    size_t m = 0;
    for (sim_node src = 0; src < n; src++)
      if (src != dst && !(faulty && faulty[src])) codes[m++] = src;
    for (int j = 0; j < np; j++) codes[m++] = n + j;
    assert(m == per_node - ((faulty && faulty[dst]) ? 0 : 1));
    /* a generator of its own for every node: the order one node sees says nothing about another's */
    struct rng order;
    if (rng_one_way()) rng_seed(&order, rng_derive(seed, (uint64_t)dst, WORKLOAD_ORDER));
    rng_shuffle(rng_one_way() ? &order : legacy, codes, m);
    for (size_t c = 0; c < m; c++) {
      bool shared = codes[c] < n;
      struct input_event e = {.time = at,
                              .node = dst,
                              .kind = IN_VALID_VOTE,
                              .source = shared ? codes[c] : dst,
                              .value = shared ? value_of(w, codes[c]) : private_of(w, dst, codes[c] - n)};
      w->events[k++] = e;
    }
  }
  for (sim_node dst = 0; dst < n; dst++) {
    for (sim_node owner = 0; owner < n; owner++) {
      if (owner == dst) continue;
      for (int j = 0; j < np; j++) {
        struct input_event e = {.time = spread, .node = dst, .kind = IN_VALID_VOTE, .source = owner, .value = private_of(w, owner, j)};
        w->events[k++] = e;
      }
    }
  }
  assert(k == (size_t)n * (per_node + 1) + n_spread);
  w->n_events = k;
  free(codes);
}

struct workload workload_create(const struct workload_params *p, int n, const bool *faulty, uint64_t seed) {
  assert(p && n > 0);
  assert(p->inputs == INPUTS_DISTINCT || p->inputs == INPUTS_SAME || p->inputs == INPUTS_RANDOM);
  assert(p->input_size >= 0);
  assert(p->private_votes >= 0);
  assert(p->private_votes == 0 || (p->input_size >= WORKLOAD_PRIVATE_MIN_SIZE && p->private_spread >= 0));
  assert(p->input_spread >= 0);
  assert(p->private_votes == 0 || p->input_spread <= p->private_spread);
  struct workload_state *w = xcalloc(1, sizeof *w);
  w->n = n;
  w->input_size = (size_t)p->input_size;
  w->n_private = p->private_votes;
  w->values = xcalloc((size_t)n, w->input_size);

  /* One-way derivation: every random value is a one-way function of the seed and of its number
   * (rng_value), so a node, which is given its input and its private votes, learns nothing about the
   * values of another node. Value i is the input of node i; the private values are numbered from n on.
   * Legacy derivation: all values and all shuffles out of one generator, the inputs first. */
  const bool one_way = rng_one_way();
  struct rng rng;
  rng_seed(&rng, seed);
  for (sim_node i = 0; i < n; i++) {
    uint8_t *v = w->values + (size_t)i * w->input_size;
    switch (p->inputs) {
      case INPUTS_DISTINCT: sim_distinct_value((uint64_t)i, v, w->input_size); break;
      case INPUTS_SAME: sim_distinct_value(0, v, w->input_size); break;
      case INPUTS_RANDOM:
        if (one_way) rng_value(seed, (uint64_t)i, v, w->input_size);
        else rng_fill(&rng, v, w->input_size);
        break;
    }
  }

  /* Only the inputs of non-faulty nodes become valid votes, unless the inputs of faulty nodes are
   * valid too; every node receives them, the faulty ones included. From here on `faulty` marks the
   * nodes whose input is valid nowhere. */
  if (p->faulty_inputs_valid) faulty = NULL;
  size_t n_sources = 0;
  for (sim_node i = 0; i < n; i++) n_sources += !(faulty && faulty[i]);

  if (w->n_private == 0) {
    if (p->input_spread > 0) list_shared_spread(w, faulty, n_sources, p->input_spread);
    else list_shared(w, faulty, n_sources);
  } else {
    /* the private values: random, and different from every input and from one another */
    size_t n_values = (size_t)n * (size_t)w->n_private;
    w->private_values = xcalloc(n_values, w->input_size);
    struct value_set seen = {.len = w->input_size, .cap = 16};
    while (seen.cap < 2 * ((size_t)n + n_values) + 1) seen.cap *= 2;
    seen.slot = xcalloc(seen.cap, sizeof *seen.slot);
    for (sim_node i = 0; i < n; i++) value_set_add(&seen, w->values + (size_t)i * w->input_size); /* equal inputs count once */
    uint64_t next = (uint64_t)n;
    for (sim_node i = 0; i < n; i++) {
      for (int j = 0; j < w->n_private; j++) {
        uint8_t *v = private_ptr(w, i, j);
        do {
          if (one_way) rng_value(seed, next++, v, w->input_size);
          else rng_fill(&rng, v, w->input_size);
        } while (!value_set_add(&seen, v));
      }
    }
    free(seen.slot);
    if (p->input_spread > 0) list_private_spread(w, faulty, n_sources, p->input_spread, p->private_spread, seed, &rng);
    else list_private(w, faulty, n_sources, p->private_spread, seed, &rng);
  }

  struct workload wl = {.self = w, .initial = workload_initial, .destroy = workload_destroy};
  return wl;
}

struct bytes workload_value(const struct workload *w, sim_node i) {
  const struct workload_state *s = w->self;
  assert(i >= 0 && i < s->n);
  return value_of(s, i);
}

struct bytes workload_private_value(const struct workload *w, sim_node i, int j) {
  const struct workload_state *s = w->self;
  assert(i >= 0 && i < s->n && j >= 0 && j < s->n_private);
  return private_of(s, i, j);
}
