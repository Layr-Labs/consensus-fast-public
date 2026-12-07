/* The secret-sharing server: the rules of AsksStep (AsyncLean/Specs/SecretSharing.lean) with timing.
 *
 * A deal is created on first mention (an activation may come before the deal exists). Its life:
 *
 *   activate(i, d)     node i takes part in d. Local.
 *   deal(i, tag)       the dealer commits d = (i, tag); requires its own activation. Starts the
 *                      sharing: `rounds` broadcast rounds. Round 1 is the dealer's datagram to every
 *                      node. A node completes round 1 when that datagram arrives, and round r >= 2
 *                      when it holds round-r datagrams of q nodes, its own included. A node that
 *                      completes round r < rounds broadcasts its round-(r+1) datagram. A node that
 *                      completes the last round has its share; it learns the deal (callback) as soon
 *                      as it has also activated it.
 *   reconstruct(i, d)  requires that i activated and learned d. i broadcasts one datagram; the request
 *                      is effective when it reached every non-faulty node.
 *   reveal             when w requests are effective, every evaluation of the deal has a value.
 *   call_eval(i, e)    requires i's own reconstruction request. Answered at once if the deal is
 *                      revealed, at the reveal otherwise.
 *
 * Requests whose precondition does not hold are dropped, as the batched requests of the specification
 * do. A request that was recorded before is reported as repeated and changes nothing. */
#include <stdlib.h>
#include <string.h>

#include "common/util.h"
#include "resource_models/functionality/func_internal.h"

struct eval {
  struct bytes data;  /* owned by the server's arena */
  uint8_t *called;    /* n flags: the node asked for it */
  uint8_t *delivered; /* n flags: the callback was issued */
};

struct deal {
  uint64_t dealer;
  struct bytes tag; /* owned by the server's arena */
  bool exists;      /* committed by its dealer */
  bool revealed;
  uint8_t *activated, *learned, *has_share, *requested, *effective; /* n flags each */
  uint32_t *reached; /* n counters: non-faulty nodes the node's reconstruction datagram has reached */
  uint32_t *got;     /* (rounds + 1) * n counters: datagrams of round r held by node j */
  uint8_t *done;     /* (rounds + 1) * n flags: node j completed round r */
  uint8_t *sent;     /* (rounds + 1) * n flags: node j broadcast its round-r datagram */
  int n_effective;
  struct eval *evals;
  size_t n_evals, cap_evals;
  struct bmap eval_index; /* data -> index into evals */
};

struct asks {
  struct func_params p;
  int n, q, w;
  bool *faulty;
  int n_honest;
  uint64_t seed;
  struct bmap index; /* (dealer, tag) -> index into deals */
  struct deal **deals;
  size_t n_deals, cap_deals;
  struct arena mem;
  struct func_stats *stats;
  uint8_t *keybuf;
  size_t keycap;
};

struct asks *asks_create(const struct func_params *p, int n, int q, int w, const bool *faulty, uint64_t seed,
                         struct func_stats *stats) {
  struct asks *a = xcalloc(1, sizeof *a);
  a->p = *p;
  if (a->p.asks_deal_rounds < 1) a->p.asks_deal_rounds = 1;
  if (a->p.asks_int_max < 1) a->p.asks_int_max = 1;
  a->n = n, a->q = q < 1 ? 1 : q, a->w = w < 1 ? 1 : w;
  a->faulty = xcalloc((size_t)(n > 0 ? n : 1), sizeof *a->faulty);
  for (int i = 0; i < n; i++) {
    a->faulty[i] = faulty && faulty[i];
    if (!a->faulty[i]) a->n_honest++;
  }
  a->seed = seed;
  a->stats = stats;
  bmap_init(&a->index);
  arena_init(&a->mem);
  return a;
}

void asks_destroy(struct asks *a) {
  if (!a) return;
  for (size_t i = 0; i < a->n_deals; i++) {
    bmap_free(&a->deals[i]->eval_index);
    free(a->deals[i]->evals);
  }
  free(a->deals);
  free(a->faulty);
  free(a->keybuf);
  bmap_free(&a->index);
  arena_free(&a->mem);
  free(a);
}

/* The deal (dealer, tag); created when absent and `create` is set, NULL otherwise. */
static struct deal *deal_get(struct asks *a, struct deal_id id, bool create, uint64_t *index) {
  size_t klen = 8 + id.tag.len;
  if (klen > a->keycap) {
    a->keycap = klen + 64;
    a->keybuf = xrealloc(a->keybuf, a->keycap);
  }
  for (int k = 0; k < 8; k++) a->keybuf[k] = (uint8_t)(id.dealer >> (8 * k));
  if (id.tag.len) memcpy(a->keybuf + 8, id.tag.ptr, id.tag.len);
  struct bytes key = bytes_of(a->keybuf, klen);
  int64_t i;
  if (!create) {
    i = bmap_find(&a->index, key);
    if (i < 0) return NULL;
  } else {
    bool added;
    i = bmap_put(&a->index, key, &added);
    if (added) {
      size_t n = (size_t)a->n, rn = (size_t)(a->p.asks_deal_rounds + 1) * n;
      struct deal *d = arena_alloc(&a->mem, sizeof *d);
      d->dealer = id.dealer;
      d->tag = arena_bytes(&a->mem, id.tag);
      d->activated = arena_alloc(&a->mem, n);
      d->learned = arena_alloc(&a->mem, n);
      d->has_share = arena_alloc(&a->mem, n);
      d->requested = arena_alloc(&a->mem, n);
      d->effective = arena_alloc(&a->mem, n);
      d->reached = arena_alloc(&a->mem, n * sizeof *d->reached);
      d->got = arena_alloc(&a->mem, rn * sizeof *d->got);
      d->done = arena_alloc(&a->mem, rn);
      d->sent = arena_alloc(&a->mem, rn);
      bmap_init(&d->eval_index);
      VEC_RESERVE(a->deals, a->n_deals, a->cap_deals);
      a->deals[a->n_deals++] = d;
    }
  }
  if (index) *index = (uint64_t)i;
  return a->deals[i];
}

static struct deal_id deal_name(const struct deal *d) {
  struct deal_id id = {d->dealer, d->tag};
  return id;
}

/* Node j learns the deal once it has its share and has activated it. */
static void try_learn(struct asks *a, struct deal *d, sim_node j, struct func_out *out) {
  if (!d->has_share[j] || !d->activated[j] || d->learned[j]) return;
  d->learned[j] = 1;
  a->stats->deals_learned++;
  struct callback cb = {.kind = CB_DEAL, .node = j, .deal = deal_name(d)};
  func_out_add_cb(out, &cb);
}

static void round_done(struct asks *a, struct deal *d, uint64_t di, int r, sim_node j, struct func_out *out);

/* Node j broadcasts its datagram of round r (once) and counts its own. */
static void round_send(struct asks *a, struct deal *d, uint64_t di, int r, sim_node j, struct func_out *out) {
  size_t at = (size_t)r * (size_t)a->n + (size_t)j;
  if (d->sent[at]) return;
  d->sent[at] = 1;
  for (sim_node k = 0; k < a->n; k++) {
    if (k == j) continue;
    struct datagram dg = {.cls = DG_ASKS_SHARE, .src = j, .dst = k, .payload_len = a->p.asks_share_bytes, .ref = di, .aux = (uint32_t)r};
    func_out_add_dg(out, &dg);
  }
  d->got[at]++;
  if (d->got[at] >= (uint32_t)a->q) round_done(a, d, di, r, j, out);
}

static void round_done(struct asks *a, struct deal *d, uint64_t di, int r, sim_node j, struct func_out *out) {
  size_t at = (size_t)r * (size_t)a->n + (size_t)j;
  if (d->done[at]) return;
  d->done[at] = 1;
  if (r < a->p.asks_deal_rounds) {
    round_send(a, d, di, r + 1, j, out);
  } else {
    d->has_share[j] = 1;
    try_learn(a, d, j, out);
  }
}

static void eval_deliver(struct asks *a, struct deal *d, struct eval *e, sim_node j, struct func_out *out) {
  if (e->delivered[j]) return;
  e->delivered[j] = 1;
  a->stats->eval_delivered++;
  struct callback cb = {.kind = CB_EVAL, .node = j, .deal = deal_name(d), .data = e->data};
  cb.value = func_asks_value(a->seed, a->p.asks_int_max, d->dealer, d->tag, e->data);
  func_out_add_cb(out, &cb);
}

/* Reveal: allowed once the deal exists and w reconstruction requests are effective. Every evaluation
 * requested so far is answered, evaluations in the order they were first requested, nodes in order. */
static void try_reveal(struct asks *a, struct deal *d, struct func_out *out) {
  if (d->revealed || !d->exists || d->n_effective < a->w) return;
  d->revealed = true;
  a->stats->reveals++;
  for (size_t k = 0; k < d->n_evals; k++)
    for (sim_node j = 0; j < a->n; j++)
      if (d->evals[k].called[j]) eval_deliver(a, d, &d->evals[k], j, out);
}

static void mark_effective(struct asks *a, struct deal *d, sim_node i, struct func_out *out) {
  if (d->effective[i]) return;
  d->effective[i] = 1;
  d->n_effective++;
  a->stats->effective_reconstructions++;
  try_reveal(a, d, out);
}

int asks_activate(struct asks *a, sim_time now, sim_node i, struct deal_id id, struct func_out *out) {
  (void)now;
  struct deal *d = deal_get(a, id, true, NULL);
  if (d->activated[i]) {
    a->stats->repeated++;
    return FUNC_REPEATED;
  }
  d->activated[i] = 1;
  a->stats->activations++;
  try_learn(a, d, i, out);
  return FUNC_ACCEPTED;
}

int asks_deal(struct asks *a, sim_time now, sim_node i, struct bytes tag, struct func_out *out) {
  (void)now;
  struct deal_id id = {(uint64_t)i, tag};
  uint64_t di;
  struct deal *d = deal_get(a, id, false, &di);
  if (!d || !d->activated[i]) {
    a->stats->dropped++;
    return FUNC_DROPPED;
  }
  if (d->exists) {
    a->stats->repeated++;
    return FUNC_REPEATED;
  }
  d->exists = true;
  a->stats->deals++;
  /* round 1: the dealer's datagram to every node; the dealer itself has it at once */
  size_t at = (size_t)a->n + (size_t)i;
  d->sent[at] = 1;
  for (sim_node k = 0; k < a->n; k++) {
    if (k == i) continue;
    struct datagram dg = {.cls = DG_ASKS_SHARE, .src = i, .dst = k, .payload_len = a->p.asks_share_bytes, .ref = di, .aux = 1};
    func_out_add_dg(out, &dg);
  }
  d->got[at]++;
  round_done(a, d, di, 1, i, out);
  try_reveal(a, d, out);
  return FUNC_ACCEPTED;
}

int asks_reconstruct(struct asks *a, sim_time now, sim_node i, struct deal_id id, struct func_out *out) {
  (void)now;
  uint64_t di;
  struct deal *d = deal_get(a, id, false, &di);
  if (!d || !d->activated[i] || !d->learned[i]) {
    a->stats->dropped++;
    return FUNC_DROPPED;
  }
  if (d->requested[i]) {
    a->stats->repeated++;
    return FUNC_REPEATED;
  }
  d->requested[i] = 1;
  a->stats->reconstructions++;
  for (sim_node k = 0; k < a->n; k++) {
    if (k == i) continue;
    struct datagram dg = {.cls = DG_ASKS_RECON, .src = i, .dst = k, .payload_len = a->p.asks_recon_bytes, .ref = di, .aux = 0};
    func_out_add_dg(out, &dg);
  }
  /* effective at once when there is no other non-faulty node to reach */
  if (a->n_honest - (a->faulty[i] ? 0 : 1) <= 0) mark_effective(a, d, i, out);
  return FUNC_ACCEPTED;
}

int asks_call_eval(struct asks *a, sim_time now, sim_node i, struct eval_id e, struct func_out *out) {
  (void)now;
  struct deal *d = deal_get(a, e.deal, false, NULL);
  if (!d || !d->requested[i]) {
    a->stats->dropped++;
    return FUNC_DROPPED;
  }
  bool added;
  int64_t k = bmap_put(&d->eval_index, e.data, &added);
  if (added) {
    VEC_RESERVE(d->evals, d->n_evals, d->cap_evals);
    struct eval *ne = &d->evals[d->n_evals++];
    ne->data = arena_bytes(&a->mem, e.data);
    ne->called = arena_alloc(&a->mem, (size_t)a->n);
    ne->delivered = arena_alloc(&a->mem, (size_t)a->n);
  }
  struct eval *ev = &d->evals[k];
  if (ev->called[i]) {
    a->stats->repeated++;
    return FUNC_REPEATED;
  }
  ev->called[i] = 1;
  a->stats->eval_calls++;
  if (d->revealed) eval_deliver(a, d, ev, i, out);
  return FUNC_ACCEPTED;
}

void asks_datagram_arrived(struct asks *a, sim_time now, const struct datagram *dg, struct func_out *out) {
  (void)now;
  if (dg->ref >= a->n_deals || dg->dst < 0 || dg->dst >= a->n || dg->src < 0 || dg->src >= a->n) return;
  struct deal *d = a->deals[dg->ref];
  if (dg->cls == DG_ASKS_SHARE) {
    int r = (int)dg->aux;
    if (r < 1 || r > a->p.asks_deal_rounds) return;
    size_t at = (size_t)r * (size_t)a->n + (size_t)dg->dst;
    d->got[at]++;
    if (r == 1 || d->got[at] >= (uint32_t)a->q) round_done(a, d, dg->ref, r, dg->dst, out);
  } else if (dg->cls == DG_ASKS_RECON) {
    if (a->faulty[dg->dst] || !d->requested[dg->src]) return;
    d->reached[dg->src]++;
    int need = a->n_honest - (a->faulty[dg->src] ? 0 : 1);
    if ((int)d->reached[dg->src] >= need) mark_effective(a, d, dg->src, out);
  }
}
