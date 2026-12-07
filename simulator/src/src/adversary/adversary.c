/* Adversary: the draw of one execution and the wrapper around the protocol (see adversary.h). */
#include "adversary/adversary.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/rng.h"
#include "common/util.h"

const char *const adv_behaviour_names[ADV_BEHAVIOURS] = {"none", "crash", "withhold", "split_brain"};

struct adversary {
  int n;
  enum adv_behaviour behaviour;
  bool *faulty;          /* n flags */
  sim_node *faulty_list; /* the faulty nodes, increasing */
  int n_faulty;
  sim_time crash_at;           /* crash */
  struct crash_event *crashes; /* crash: one event per faulty node */
  size_t n_crashes;
  sim_node *targets; /* withhold: honest nodes that receive nothing from the faulty nodes, increasing */
  int n_targets;
  sim_node *group_a, *group_b; /* split_brain: the two groups of honest nodes, increasing */
  int n_group_a, n_group_b;
  uint8_t *split_input; /* split_brain: the input of the second instance */
  size_t split_input_len;
  /* Destination masks of n bytes each. They are owned here and referenced by the payloads of the
   * faulty nodes, which is why the adversary must outlive the wrapper and its step results. */
  uint8_t *mask_withhold;   /* withhold: 0 for the targets, 1 for every other node */
  uint8_t *mask_a, *mask_b; /* split_brain: 1 for the group and for every faulty node */
  bool garbage;             /* the garbage behaviour is on and there are faulty nodes */
  size_t garbage_bytes;
  sim_time garbage_period;
  struct rng rng; /* the adversary stream: first the draws of adversary_create, then the garbage payloads */
};

/* ---- the draw ---- */

/* The ids of `ids` that lie in [0, n) and, when `keep` is given, have their flag set; written to `out`
 * (room for n) in increasing order, each once. Returns their number. */
static int select_nodes(const sim_node *ids, int n_ids, const bool *keep, int n, sim_node *out) {
  bool *seen = xcalloc((size_t)n, sizeof *seen);
  for (int k = 0; k < n_ids; k++) {
    sim_node id = ids[k];
    if (id >= 0 && id < n && (!keep || keep[id])) seen[id] = true;
  }
  int count = 0;
  for (sim_node id = 0; id < n; id++)
    if (seen[id]) out[count++] = id;
  free(seen);
  return count;
}

/* A set of honest nodes by the rule of `sub` (the targets of withhold, group A of split_brain), written
 * to `out` (room for n) in increasing order. Returns its size. */
static int draw_subset(struct rng *rng, const struct adv_subset *sub, const sim_node *honest, int n_honest,
                       const bool *is_honest, int n, sim_node *out) {
  int most = n_honest - 1 > 1 ? n_honest - 1 : 1; /* a drawn set leaves one honest node out when it can */
  switch (sub->kind) {
    case ADV_SUBSET_PARTIES:
      assert(sub->n_parties >= 0 && (sub->n_parties == 0 || sub->parties));
      return select_nodes(sub->parties, sub->n_parties, is_honest, n, out);
    case ADV_SUBSET_SIZE: {
      int size = sub->size < 1 ? 1 : sub->size > most ? most : sub->size;
      return (int)rng_subset(rng, honest, (size_t)n_honest, (size_t)size, out);
    }
    case ADV_SUBSET_RANDOM: {
      int size = 1 + (int)rng_below(rng, (uint64_t)most);
      return (int)rng_subset(rng, honest, (size_t)n_honest, (size_t)size, out);
    }
  }
  assert(!"unknown subset kind");
  return 0;
}

struct adversary *adversary_create(const struct adversary_params *p, int n, int f, sim_time t_max, uint64_t seed) {
  assert(p && n > 0 && f >= 0 && t_max >= 0);
  assert(p->n_allowed >= 0 && p->n_allowed <= ADV_BEHAVIOURS);
  struct adversary *a = xcalloc(1, sizeof *a);
  a->n = n;
  a->faulty = xcalloc((size_t)n, sizeof *a->faulty);
  a->faulty_list = xcalloc((size_t)n, sizeof *a->faulty_list);
  rng_seed(&a->rng, seed);

  /* 1. the behaviour: one of the allowed list (the draw is made even when f = 0 forces none) */
  enum adv_behaviour behaviour = ADV_NONE;
  if (p->n_allowed > 0) {
    behaviour = p->allowed[rng_below(&a->rng, (uint64_t)p->n_allowed)];
    assert((int)behaviour >= 0 && behaviour < ADV_BEHAVIOURS);
    if (f == 0) behaviour = ADV_NONE;
  }

  /* 2. the number of faulty nodes; no bound by f is enforced */
  int k = 0;
  if (behaviour != ADV_NONE) {
    switch (p->count) {
      case ADV_COUNT_F: k = f; break;
      case ADV_COUNT_K: k = p->count_k < 0 ? 0 : p->count_k > n ? n : p->count_k; break;
      case ADV_COUNT_RANDOM: k = 1 + (int)rng_below(&a->rng, (uint64_t)(f > 1 ? f : 1)); break;
      default: assert(!"unknown faulty count rule");
    }
  }

  /* 3. the faulty set: given, or k nodes drawn out of 0 .. n-1; without faulty node the behaviour is none */
  if (behaviour != ADV_NONE) {
    if (p->set_given) {
      assert(p->n_faulty_set >= 0 && (p->n_faulty_set == 0 || p->faulty_set));
      a->n_faulty = select_nodes(p->faulty_set, p->n_faulty_set, NULL, n, a->faulty_list);
    } else {
      sim_node *all = xcalloc((size_t)n, sizeof *all);
      for (sim_node i = 0; i < n; i++) all[i] = i;
      a->n_faulty = (int)rng_subset(&a->rng, all, (size_t)n, (size_t)k, a->faulty_list);
      free(all);
    }
    if (a->n_faulty == 0) behaviour = ADV_NONE;
  }
  a->behaviour = behaviour;
  for (int j = 0; j < a->n_faulty; j++) a->faulty[a->faulty_list[j]] = true;
  sim_node *honest = xcalloc((size_t)n, sizeof *honest);
  bool *is_honest = xcalloc((size_t)n, sizeof *is_honest);
  int n_honest = 0;
  for (sim_node i = 0; i < n; i++) {
    is_honest[i] = !a->faulty[i];
    if (is_honest[i]) honest[n_honest++] = i;
  }

  /* 4. crash: the time the faulty nodes stop */
  if (behaviour == ADV_CRASH) {
    assert(p->crash_random || p->crash_at >= 0);
    a->crash_at = p->crash_random ? (sim_time)rng_below(&a->rng, (uint64_t)t_max + 1) : p->crash_at;
    a->n_crashes = (size_t)a->n_faulty;
    a->crashes = xcalloc(a->n_crashes, sizeof *a->crashes);
    for (int j = 0; j < a->n_faulty; j++) {
      a->crashes[j].node = a->faulty_list[j];
      a->crashes[j].at = a->crash_at;
    }
  }

  /* 5. withhold: the targets */
  if (behaviour == ADV_WITHHOLD) {
    a->targets = xcalloc((size_t)n, sizeof *a->targets);
    a->n_targets = draw_subset(&a->rng, &p->withhold_set, honest, n_honest, is_honest, n, a->targets);
    a->mask_withhold = xmalloc((size_t)n);
    memset(a->mask_withhold, 1, (size_t)n);
    for (int j = 0; j < a->n_targets; j++) a->mask_withhold[a->targets[j]] = 0;
  }

  /* 6. split_brain: group A, group B is the rest of the honest nodes; 7. the second input */
  if (behaviour == ADV_SPLIT_BRAIN) {
    assert(p->input_size >= 0);
    a->group_a = xcalloc((size_t)n, sizeof *a->group_a);
    a->group_b = xcalloc((size_t)n, sizeof *a->group_b);
    a->n_group_a = draw_subset(&a->rng, &p->split, honest, n_honest, is_honest, n, a->group_a);
    a->mask_a = xmalloc((size_t)n);
    a->mask_b = xmalloc((size_t)n);
    for (sim_node i = 0; i < n; i++) a->mask_a[i] = a->mask_b[i] = a->faulty[i] ? 1 : 0;
    for (int j = 0; j < a->n_group_a; j++) a->mask_a[a->group_a[j]] = 1;
    for (int j = 0; j < n_honest; j++) {
      if (a->mask_a[honest[j]]) continue;
      a->group_b[a->n_group_b++] = honest[j];
      a->mask_b[honest[j]] = 1;
    }
    a->split_input_len = (size_t)p->input_size;
    a->split_input = xmalloc(a->split_input_len);
    if (p->split_input_random) rng_fill(&a->rng, a->split_input, a->split_input_len);
    else sim_distinct_value(p->split_input_id, a->split_input, a->split_input_len);
  }

  /* garbage draws nothing here: its payloads come from the rest of the stream, at the polls */
  a->garbage = p->garbage_bytes > 0 && p->garbage_period > 0 && a->n_faulty > 0;
  if (a->garbage) {
    a->garbage_bytes = (size_t)p->garbage_bytes;
    a->garbage_period = p->garbage_period;
  }
  free(honest);
  free(is_honest);
  return a;
}

void adversary_destroy(struct adversary *a) {
  if (!a) return;
  free(a->faulty);
  free(a->faulty_list);
  free(a->crashes);
  free(a->targets);
  free(a->group_a);
  free(a->group_b);
  free(a->split_input);
  free(a->mask_withhold);
  free(a->mask_a);
  free(a->mask_b);
  free(a);
}

enum adv_behaviour adversary_behaviour(const struct adversary *a) { return a->behaviour; }

const bool *adversary_faulty(const struct adversary *a) { return a->faulty; }

size_t adversary_crashes(const struct adversary *a, const struct crash_event **out) {
  if (out) *out = a->crashes;
  return a->n_crashes;
}

bool adversary_needs_shadow(const struct adversary *a) { return a->behaviour == ADV_SPLIT_BRAIN; }

void adversary_record(const struct adversary *a, struct adversary_draw *out) {
  snprintf(out->behaviour, sizeof out->behaviour, "%s", adv_behaviour_names[a->behaviour]);
  out->garbage = a->garbage;
  result_set_nodes(&out->faulty, &out->n_faulty, a->faulty_list, a->n_faulty);
  out->crash_at = a->crash_at;
  result_set_nodes(&out->targets, &out->n_targets, a->targets, a->n_targets);
  result_set_nodes(&out->group_a, &out->n_group_a, a->group_a, a->n_group_a);
  result_set_nodes(&out->group_b, &out->n_group_b, a->group_b, a->n_group_b);
  result_set_bytes(&out->split_input, bytes_of(a->split_input, a->split_input_len));
}

/* ---- the wrapper ---- */

struct wrapper {
  struct adversary *a;
  struct protocol inner;
  struct protocol shadow; /* the second instance of the split-brain nodes; valid when has_shadow */
  bool has_shadow;
  const sim_time *now;    /* the simulated clock, for the garbage period; may be NULL */
  sim_time *next_garbage; /* per node: the time from which its next poll emits a garbage payload */
  uint8_t *garbage_buf;   /* garbage_bytes bytes of scratch */
};

/* Node i holds two states: every call goes to both instances. Every wrapped call starts here, so this is
 * also where a node id outside 0 .. n-1 is caught. */
static bool is_split(const struct wrapper *w, sim_node i) {
  assert(i >= 0 && i < w->a->n);
  return w->a->behaviour == ADV_SPLIT_BRAIN && w->a->faulty[i];
}

/* The destinations of everything a withholding node sends; NULL for every other node. */
static const uint8_t *withhold_mask(const struct wrapper *w, sim_node i) {
  assert(i >= 0 && i < w->a->n);
  return w->a->behaviour == ADV_WITHHOLD && w->a->faulty[i] ? w->a->mask_withhold : NULL;
}

static void set_allow(struct step_result *r, const uint8_t *mask) {
  for (size_t k = 0; k < r->n_payloads; k++) r->payloads[k].allow = mask;
}

/* The result of a non-split node: untouched, except that a withholding node's payloads get its mask. */
static void restrict_payloads(const struct wrapper *w, sim_node i, struct step_result *r) {
  const uint8_t *mask = withhold_mask(w, i);
  if (mask) set_allow(r, mask);
}

/* The result of a split-brain node: the first instance's result, then the second's. Each instance
 * reaches its own group and the faulty nodes. What the node is seen to commit is the first instance's
 * value only. */
static void merge(const struct wrapper *w, struct step_result *first, struct step_result *second) {
  set_allow(first, w->a->mask_a);
  set_allow(second, w->a->mask_b);
  second->committed = false;
  second->value = bytes_of(NULL, 0);
  step_result_absorb(first, second);
}

static void wrap_node_init(void *self, sim_node i) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  w->inner.node_init(w->inner.self, i);
  if (split) w->shadow.node_init(w->shadow.self, i);
}

static struct step_result wrap_propose(void *self, sim_node i, struct bytes value) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  struct step_result r = w->inner.propose(w->inner.self, i, value);
  if (split) {
    struct bytes second_input = bytes_of(w->a->split_input, w->a->split_input_len);
    struct step_result r2 = w->shadow.propose(w->shadow.self, i, second_input);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  return r;
}

static struct step_result wrap_add_valid_vote(void *self, sim_node i, struct bytes value) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  struct step_result r = w->inner.add_valid_vote(w->inner.self, i, value);
  if (split) {
    struct step_result r2 = w->shadow.add_valid_vote(w->shadow.self, i, value);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  return r;
}

static struct step_result wrap_deliver(void *self, sim_node i, sim_node sender, struct bytes payload) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  struct step_result r = w->inner.deliver(w->inner.self, i, sender, payload);
  if (split) {
    struct step_result r2 = w->shadow.deliver(w->shadow.self, i, sender, payload);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  return r;
}

static struct step_result wrap_asks_deliv_deal(void *self, sim_node i, struct deal_id d) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  struct step_result r = w->inner.asks_deliv_deal(w->inner.self, i, d);
  if (split) {
    struct step_result r2 = w->shadow.asks_deliv_deal(w->shadow.self, i, d);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  return r;
}

static struct step_result wrap_asks_deliv_eval(void *self, sim_node i, struct eval_id e, uint64_t value) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  struct step_result r = w->inner.asks_deliv_eval(w->inner.self, i, e, value);
  if (split) {
    struct step_result r2 = w->shadow.asks_deliv_eval(w->shadow.self, i, e, value);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  return r;
}

static struct step_result wrap_crh_deliv_eval(void *self, sim_node i, struct bytes str, const uint8_t digest[32]) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  struct step_result r = w->inner.crh_deliv_eval(w->inner.self, i, str, digest);
  if (split) {
    struct step_result r2 = w->shadow.crh_deliv_eval(w->shadow.self, i, str, digest);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  return r;
}

static struct step_result wrap_poll(void *self, sim_node i, uint64_t rand) {
  struct wrapper *w = self;
  struct adversary *a = w->a;
  bool split = is_split(w, i);
  struct step_result r = w->inner.poll(w->inner.self, i, rand);
  if (split) {
    struct step_result r2 = w->shadow.poll(w->shadow.self, i, rand);
    merge(w, &r, &r2);
  } else {
    restrict_payloads(w, i, &r);
  }
  /* garbage: one more payload of random bytes, at most once per period and per faulty node */
  if (a->garbage && a->faulty[i] && w->now && *w->now >= w->next_garbage[i]) {
    rng_fill(&a->rng, w->garbage_buf, a->garbage_bytes);
    step_result_add_payload(&r, bytes_of(w->garbage_buf, a->garbage_bytes), NULL, 0);
    r.payloads[r.n_payloads - 1].allow = withhold_mask(w, i);
    w->next_garbage[i] = *w->now + a->garbage_period;
  }
  return r;
}

static const uint8_t *wrap_func_allow(void *self, sim_node src) {
  struct wrapper *w = self;
  const uint8_t *mask = withhold_mask(w, src);
  if (mask) return mask;
  return w->inner.func_allow ? w->inner.func_allow(w->inner.self, src) : NULL;
}

static void wrap_node_drop(void *self, sim_node i) {
  struct wrapper *w = self;
  bool split = is_split(w, i);
  if (w->inner.node_drop) w->inner.node_drop(w->inner.self, i);
  if (split && w->shadow.node_drop) w->shadow.node_drop(w->shadow.self, i);
}

static void wrap_destroy(void *self) {
  struct wrapper *w = self;
  if (!w) return;
  if (w->inner.destroy) w->inner.destroy(w->inner.self);
  if (w->has_shadow && w->shadow.destroy) w->shadow.destroy(w->shadow.self);
  free(w->next_garbage);
  free(w->garbage_buf);
  free(w);
}

struct protocol adversary_wrap(struct adversary *a, struct protocol inner, const struct protocol *shadow, const sim_time *now) {
  assert(a);
  assert(a->behaviour != ADV_SPLIT_BRAIN || shadow); /* the second states need a second instance */
  struct wrapper *w = xcalloc(1, sizeof *w);
  w->a = a;
  w->inner = inner;
  if (shadow) {
    w->shadow = *shadow;
    w->has_shadow = true;
  }
  w->now = now;
  w->next_garbage = xcalloc((size_t)a->n, sizeof *w->next_garbage);
  if (a->garbage) w->garbage_buf = xmalloc(a->garbage_bytes);
  struct protocol p = {
      .self = w,
      .node_init = wrap_node_init,
      .propose = wrap_propose,
      .add_valid_vote = wrap_add_valid_vote,
      .deliver = wrap_deliver,
      .asks_deliv_deal = wrap_asks_deliv_deal,
      .asks_deliv_eval = wrap_asks_deliv_eval,
      .crh_deliv_eval = wrap_crh_deliv_eval,
      .poll = wrap_poll,
      .func_allow = wrap_func_allow,
      .node_drop = wrap_node_drop,
      .destroy = wrap_destroy,
  };
  return p;
}
