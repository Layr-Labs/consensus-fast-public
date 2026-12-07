/* Tests of the adversary: the draw of an execution (behaviour, faulty set, crash time, targets,
 * bisection, second input) and the wrapper around the protocol (identity for honest nodes, destination
 * masks of withhold, the two instances of split_brain, garbage payloads), over a mock protocol.
 *
 * The draws written here as literals were computed with an independent implementation of the generator
 * of common/rng.h, following the documented order of the draws: behaviour, number of faulty nodes,
 * faulty set, crash time, targets, group A, second input, and then the garbage payloads. */
#include "adversary/adversary.h"

#include "common/rng.h"
#include "common/test_util.h"
#include "common/util.h"

/* ---- a mock protocol: a table of counters behind the PROTOCOL signature ----
 * propose stores the value. deliver counts and answers with a payload (tag, 0xEE, sender). poll emits
 * one payload (tag, node id, stored value) and one activate request, commits the stored value at its
 * commit_at-th poll and fails at its fail_at-th poll. The tag tells two instances apart. A `chatty`
 * mock also answers every other handler with a payload (tag, code of the handler, node id). */

enum { MOCK_VALUE_MAX = 64 };

struct mock_node {
  int inits, drops;
  uint8_t value[MOCK_VALUE_MAX];
  size_t value_len;
  int proposals;
  int votes;
  uint64_t vote_fp;
  int delivered;
  sim_node last_sender;
  uint64_t deliver_fp;
  int deals, evals, crhs;
  uint64_t cb_fp;
  int polls;
  uint64_t last_rand;
};

struct mock {
  int n;
  uint8_t tag;
  int commit_at, fail_at;
  bool chatty;
  const uint8_t *func_mask; /* what func_allow answers for func_node (NULL for the others) */
  sim_node func_node;
  struct mock_node *nodes;
  int *destroyed; /* counter owned by the test */
};

static struct step_result mock_result(int abi_calls, int64_t measured_ns) {
  struct step_result r;
  step_result_init(&r);
  r.abi_calls = abi_calls;
  r.measured_ns = measured_ns;
  return r;
}

/* The result of a handler other than deliver and poll. */
static struct step_result mock_answer(const struct mock *m, sim_node i, uint8_t code, int64_t measured_ns) {
  struct step_result r = mock_result(1, measured_ns);
  if (m->chatty) {
    uint8_t answer[3] = {m->tag, code, (uint8_t)i};
    step_result_add_payload(&r, bytes_of(answer, sizeof answer), NULL, 0);
  }
  return r;
}

static void mock_node_init(void *self, sim_node i) {
  struct mock *m = self;
  m->nodes[i].inits++;
}

static struct step_result mock_propose(void *self, sim_node i, struct bytes value) {
  struct mock *m = self;
  struct mock_node *nd = &m->nodes[i];
  nd->proposals++;
  nd->value_len = value.len < MOCK_VALUE_MAX ? value.len : MOCK_VALUE_MAX;
  if (nd->value_len) memcpy(nd->value, value.ptr, nd->value_len);
  return mock_answer(m, i, 0xE1, 100);
}

static struct step_result mock_add_valid_vote(void *self, sim_node i, struct bytes value) {
  struct mock *m = self;
  m->nodes[i].votes++;
  m->nodes[i].vote_fp = bytes_fnv(m->nodes[i].vote_fp ^ BYTES_FNV_INIT, value.ptr, value.len);
  return mock_answer(m, i, 0xE2, 100);
}

static struct step_result mock_deliver(void *self, sim_node i, sim_node sender, struct bytes payload) {
  struct mock *m = self;
  struct mock_node *nd = &m->nodes[i];
  nd->delivered++;
  nd->last_sender = sender;
  nd->deliver_fp = bytes_fnv(nd->deliver_fp ^ BYTES_FNV_INIT, payload.ptr, payload.len);
  struct step_result r = mock_result(1, 10);
  uint8_t ack[3] = {m->tag, 0xEE, (uint8_t)sender};
  step_result_add_payload(&r, bytes_of(ack, sizeof ack), NULL, 0);
  return r;
}

static struct step_result mock_asks_deliv_deal(void *self, sim_node i, struct deal_id d) {
  struct mock *m = self;
  m->nodes[i].deals++;
  m->nodes[i].cb_fp = bytes_fnv(m->nodes[i].cb_fp ^ BYTES_FNV_INIT ^ d.dealer, d.tag.ptr, d.tag.len);
  return mock_answer(m, i, 0xE3, 10);
}

static struct step_result mock_asks_deliv_eval(void *self, sim_node i, struct eval_id e, uint64_t value) {
  struct mock *m = self;
  m->nodes[i].evals++;
  m->nodes[i].cb_fp = bytes_fnv(m->nodes[i].cb_fp ^ BYTES_FNV_INIT ^ value, e.data.ptr, e.data.len);
  return mock_answer(m, i, 0xE4, 10);
}

static struct step_result mock_crh_deliv_eval(void *self, sim_node i, struct bytes str, const uint8_t digest[32]) {
  struct mock *m = self;
  m->nodes[i].crhs++;
  m->nodes[i].cb_fp = bytes_fnv(bytes_fnv(m->nodes[i].cb_fp ^ BYTES_FNV_INIT, str.ptr, str.len), digest, 32);
  return mock_answer(m, i, 0xE5, 10);
}

static struct step_result mock_poll(void *self, sim_node i, uint64_t rand) {
  struct mock *m = self;
  struct mock_node *nd = &m->nodes[i];
  nd->polls++;
  nd->last_rand = rand;
  struct step_result r = mock_result(8, 1000);
  uint8_t buf[2 + MOCK_VALUE_MAX] = {m->tag, (uint8_t)i};
  if (nd->value_len) memcpy(buf + 2, nd->value, nd->value_len);
  step_result_add_payload(&r, bytes_of(buf, 2 + nd->value_len), NULL, 0);
  struct deal_id d = {.dealer = (uint64_t)i, .tag = bytes_of(&m->tag, 1)};
  step_result_add_activate(&r, d);
  if (nd->polls == m->commit_at) step_result_set_committed(&r, bytes_of(nd->value, nd->value_len));
  if (nd->polls == m->fail_at) step_result_fail(&r, "mock %02x failed at node %d", (unsigned)m->tag, (int)i);
  return r;
}

static const uint8_t *mock_func_allow(void *self, sim_node src) {
  struct mock *m = self;
  return src == m->func_node ? m->func_mask : NULL;
}

static void mock_node_drop(void *self, sim_node i) {
  struct mock *m = self;
  m->nodes[i].drops++;
}

static void mock_destroy(void *self) {
  struct mock *m = self;
  if (m->destroyed) (*m->destroyed)++;
  free(m->nodes);
  free(m);
}

/* A mock for n nodes. The table is returned through `out` so that the test can look inside. */
static struct protocol mock_new(int n, uint8_t tag, int commit_at, int *destroyed, struct mock **out) {
  struct mock *m = xcalloc(1, sizeof *m);
  m->n = n;
  m->tag = tag;
  m->commit_at = commit_at;
  m->func_node = -1;
  m->destroyed = destroyed;
  m->nodes = xcalloc((size_t)n, sizeof *m->nodes);
  for (int i = 0; i < n; i++) m->nodes[i].last_sender = -1;
  if (out) *out = m;
  struct protocol p = {
      .self = m,
      .node_init = mock_node_init,
      .propose = mock_propose,
      .add_valid_vote = mock_add_valid_vote,
      .deliver = mock_deliver,
      .asks_deliv_deal = mock_asks_deliv_deal,
      .asks_deliv_eval = mock_asks_deliv_eval,
      .crh_deliv_eval = mock_crh_deliv_eval,
      .poll = mock_poll,
      .func_allow = NULL, /* allowed by the signature */
      .node_drop = mock_node_drop,
      .destroy = mock_destroy,
  };
  return p;
}

/* Whether node i of the mock was never touched. */
static bool mock_untouched(const struct mock *m, sim_node i) {
  const struct mock_node *nd = &m->nodes[i];
  return nd->inits == 0 && nd->drops == 0 && nd->proposals == 0 && nd->votes == 0 && nd->delivered == 0 && nd->deals == 0 &&
         nd->evals == 0 && nd->crhs == 0 && nd->polls == 0;
}

/* ---- helpers ---- */

/* Same payload bytes in the same order, same requests, same commit, counters and failure; with
 * `with_allow`, also the same destination masks (the same pointers). */
static bool same_result(const struct step_result *a, const struct step_result *b, bool with_allow) {
  if (a->n_payloads != b->n_payloads) return false;
  for (size_t k = 0; k < a->n_payloads; k++) {
    if (!bytes_eq(a->payloads[k].data, b->payloads[k].data)) return false;
    if (with_allow && a->payloads[k].allow != b->payloads[k].allow) return false;
  }
  return step_result_fingerprint(a) == step_result_fingerprint(b) && a->reqs.n_activate == b->reqs.n_activate &&
         a->committed == b->committed && bytes_eq(a->value, b->value) && memcmp(&a->prims, &b->prims, sizeof a->prims) == 0 &&
         a->abi_calls == b->abi_calls && a->measured_ns == b->measured_ns && a->failed == b->failed &&
         strcmp(a->fail_reason, b->fail_reason) == 0;
}

static bool same_and_free(struct step_result a, struct step_result b, bool with_allow) {
  bool same = same_result(&a, &b, with_allow);
  step_result_free(&a);
  step_result_free(&b);
  return same;
}

/* Drives node i of `p` and of the reference `ref` through one call of every kind and four polls. True
 * if every result of `p` is the result of the reference (with `with_allow`: masks included, that is,
 * none). */
static bool same_script(struct protocol *p, struct protocol *ref, sim_node i, int n, bool with_allow) {
  uint8_t v[8], digest[32];
  sim_distinct_value((uint64_t)i + 10, v, sizeof v);
  memset(digest, 0xd1, sizeof digest);
  struct bytes value = bytes_of(v, sizeof v), msg = bytes_of("hello", 5), str = bytes_of("str", 3);
  struct deal_id deal = {.dealer = 1, .tag = bytes_of("tg", 2)};
  struct eval_id eval = {.deal = deal, .data = bytes_of("dd", 2)};
  sim_node sender = (sim_node)((i + 1) % n);
  bool same = true;
  p->node_init(p->self, i);
  ref->node_init(ref->self, i);
  same = same_and_free(p->propose(p->self, i, value), ref->propose(ref->self, i, value), with_allow) && same;
  same = same_and_free(p->add_valid_vote(p->self, i, value), ref->add_valid_vote(ref->self, i, value), with_allow) && same;
  same = same_and_free(p->deliver(p->self, i, sender, msg), ref->deliver(ref->self, i, sender, msg), with_allow) && same;
  same = same_and_free(p->asks_deliv_deal(p->self, i, deal), ref->asks_deliv_deal(ref->self, i, deal), with_allow) && same;
  same = same_and_free(p->asks_deliv_eval(p->self, i, eval, 42), ref->asks_deliv_eval(ref->self, i, eval, 42), with_allow) && same;
  same = same_and_free(p->crh_deliv_eval(p->self, i, str, digest), ref->crh_deliv_eval(ref->self, i, str, digest), with_allow) && same;
  for (uint64_t k = 0; k < 4; k++)
    same = same_and_free(p->poll(p->self, i, 100 + k), ref->poll(ref->self, i, 100 + k), with_allow) && same;
  return same;
}

/* Whether the script above reached node i of the mock exactly once per call. */
static bool script_reached(const struct mock *m, sim_node i) {
  const struct mock_node *nd = &m->nodes[i];
  return nd->inits == 1 && nd->proposals == 1 && nd->votes == 1 && nd->delivered == 1 && nd->deals == 1 && nd->evals == 1 &&
         nd->crhs == 1 && nd->polls == 4 && nd->last_rand == 103;
}

/* Calls every handler and one poll of node i. True if every result has `per_call` payloads and the
 * k-th payload of every result has the mask masks[k] (the same pointer; NULL = no mask). */
static bool masks_of_every_call(struct protocol *p, sim_node i, size_t per_call, const uint8_t *const *masks) {
  uint8_t v[8] = {1, 2, 3, 4, 5, 6, 7, 8}, digest[32] = {0};
  struct bytes value = bytes_of(v, sizeof v);
  struct deal_id deal = {.dealer = 1, .tag = bytes_of("tg", 2)};
  struct eval_id eval = {.deal = deal, .data = bytes_of("dd", 2)};
  struct step_result r[7];
  r[0] = p->propose(p->self, i, value);
  r[1] = p->add_valid_vote(p->self, i, value);
  r[2] = p->deliver(p->self, i, 1, bytes_of("m", 1));
  r[3] = p->asks_deliv_deal(p->self, i, deal);
  r[4] = p->asks_deliv_eval(p->self, i, eval, 7);
  r[5] = p->crh_deliv_eval(p->self, i, bytes_of("s", 1), digest);
  r[6] = p->poll(p->self, i, 1);
  bool ok = true;
  for (int c = 0; c < 7; c++) {
    ok = ok && r[c].n_payloads == per_call;
    for (size_t k = 0; ok && k < per_call; k++) ok = r[c].payloads[k].allow == masks[k];
    step_result_free(&r[c]);
  }
  return ok;
}

static struct adversary_draw record_of(const struct adversary *a) {
  struct adversary_draw d;
  memset(&d, 0, sizeof d);
  adversary_record(a, &d);
  return d;
}

static void draw_free(struct adversary_draw *d) {
  free(d->faulty);
  free(d->targets);
  free(d->group_a);
  free(d->group_b);
  bytes_free(&d->split_input);
}

static bool same_draw(const struct adversary_draw *a, const struct adversary_draw *b) {
  return strcmp(a->behaviour, b->behaviour) == 0 && a->garbage == b->garbage && a->crash_at == b->crash_at &&
         a->n_faulty == b->n_faulty && (a->n_faulty == 0 || memcmp(a->faulty, b->faulty, (size_t)a->n_faulty * sizeof *a->faulty) == 0) &&
         a->n_targets == b->n_targets && (a->n_targets == 0 || memcmp(a->targets, b->targets, (size_t)a->n_targets * sizeof *a->targets) == 0) &&
         a->n_group_a == b->n_group_a && (a->n_group_a == 0 || memcmp(a->group_a, b->group_a, (size_t)a->n_group_a * sizeof *a->group_a) == 0) &&
         a->n_group_b == b->n_group_b && (a->n_group_b == 0 || memcmp(a->group_b, b->group_b, (size_t)a->n_group_b * sizeof *a->group_b) == 0) &&
         bytes_eq(a->split_input, b->split_input);
}

/* A literal list of node ids and its length, as two arguments. */
#define IDS(...) (const sim_node[]){__VA_ARGS__}, (int)(sizeof((const sim_node[]){__VA_ARGS__}) / sizeof(sim_node))

static bool ids_eq(const sim_node *got, int n_got, const sim_node *want, int n_want) {
  if (n_got != n_want) return false;
  for (int k = 0; k < n_got; k++)
    if (got[k] != want[k]) return false;
  return true;
}

/* Strictly increasing ids within [0, n). */
static bool increasing(const sim_node *ids, int count, int n) {
  for (int k = 0; k < count; k++)
    if (ids[k] < 0 || ids[k] >= n || (k > 0 && ids[k - 1] >= ids[k])) return false;
  return true;
}

static int count_flags(const bool *flags, int n) {
  int c = 0;
  for (int i = 0; i < n; i++) c += flags[i];
  return c;
}

/* The mask allows exactly the nodes marked '1' in `want` ("1011": every node but node 1). */
static bool mask_is(const uint8_t *mask, const char *want) {
  if (!mask) return false;
  for (size_t j = 0; want[j]; j++)
    if ((mask[j] != 0) != (want[j] == '1')) return false;
  return true;
}

static bool hex_is(struct bytes b, const char *hex) {
  char buf[512];
  if (2 * b.len + 1 > sizeof buf) return false;
  return strcmp(bytes_hex(b, b.len, buf, sizeof buf), hex) == 0;
}

/* Params with one allowed behaviour, f faulty nodes drawn at random, random subsets, a random second
 * input of 8 bytes and no garbage. */
static struct adversary_params params(enum adv_behaviour behaviour) {
  struct adversary_params p;
  memset(&p, 0, sizeof p);
  p.allowed[0] = behaviour;
  p.n_allowed = 1;
  p.count = ADV_COUNT_F;
  p.withhold_set.kind = ADV_SUBSET_RANDOM;
  p.split.kind = ADV_SUBSET_RANDOM;
  p.split_input_random = true;
  p.input_size = 8;
  return p;
}

static void allow_all(struct adversary_params *p) {
  p->allowed[0] = ADV_NONE, p->allowed[1] = ADV_CRASH, p->allowed[2] = ADV_WITHHOLD, p->allowed[3] = ADV_SPLIT_BRAIN;
  p->n_allowed = 4;
}

static void give_set(struct adversary_params *p, sim_node *ids, int count) {
  p->set_given = true;
  p->faulty_set = ids;
  p->n_faulty_set = count;
}

static struct adv_subset parties(sim_node *ids, int count) {
  struct adv_subset s = {.kind = ADV_SUBSET_PARTIES, .parties = ids, .n_parties = count};
  return s;
}

static struct adv_subset of_size(int size) {
  struct adv_subset s = {.kind = ADV_SUBSET_SIZE, .size = size};
  return s;
}

/* ---- the draw ---- */

static void test_none(void) {
  T_SECTION("adversary: behaviour none");
  T_CHECK_STR("name of ADV_NONE", adv_behaviour_names[ADV_NONE], "none");
  T_CHECK_STR("name of ADV_CRASH", adv_behaviour_names[ADV_CRASH], "crash");
  T_CHECK_STR("name of ADV_WITHHOLD", adv_behaviour_names[ADV_WITHHOLD], "withhold");
  T_CHECK_STR("name of ADV_SPLIT_BRAIN", adv_behaviour_names[ADV_SPLIT_BRAIN], "split_brain");

  struct adversary_params p;
  memset(&p, 0, sizeof p); /* n_allowed = 0 */
  struct adversary *a = adversary_create(&p, 7, 2, 1000, 1);
  struct adversary_draw d = record_of(a);
  T_CHECK("an empty allowed list gives none", adversary_behaviour(a) == ADV_NONE);
  T_CHECK_INT("no node is faulty", count_flags(adversary_faulty(a), 7), 0);
  T_CHECK_INT("no crash event", adversary_crashes(a, NULL), 0);
  T_CHECK("no second instance is needed", !adversary_needs_shadow(a));
  T_CHECK_STR("record: behaviour", d.behaviour, "none");
  T_CHECK("record: nothing was drawn", !d.garbage && d.n_faulty == 0 && d.faulty == NULL && d.crash_at == 0 && d.n_targets == 0 &&
                                           d.n_group_a == 0 && d.n_group_b == 0 && d.split_input.len == 0);
  draw_free(&d);
  adversary_destroy(a);

  p = params(ADV_NONE);
  p.garbage_bytes = 100, p.garbage_period = SIM_NS_PER_S;
  a = adversary_create(&p, 7, 2, 1000, 1);
  d = record_of(a);
  T_CHECK("none as the only allowed behaviour gives none", adversary_behaviour(a) == ADV_NONE && count_flags(adversary_faulty(a), 7) == 0);
  T_CHECK("without faulty node there is no garbage, even when configured", !d.garbage);
  draw_free(&d);
  adversary_destroy(a);

  T_SECTION("adversary: f = 0 forces none");
  p = params(ADV_CRASH);
  allow_all(&p);
  p.count = ADV_COUNT_RANDOM;
  p.garbage_bytes = 100, p.garbage_period = SIM_NS_PER_S;
  bool all_none = true;
  for (uint64_t seed = 0; seed < 50; seed++) {
    a = adversary_create(&p, 4, 0, 1000, seed);
    d = record_of(a);
    all_none = all_none && adversary_behaviour(a) == ADV_NONE && count_flags(adversary_faulty(a), 4) == 0 && adversary_crashes(a, NULL) == 0 &&
               strcmp(d.behaviour, "none") == 0 && !d.garbage && d.n_faulty == 0;
    draw_free(&d);
    adversary_destroy(a);
  }
  T_CHECK("50 seeds with every behaviour allowed: always none, never a faulty node", all_none);
  sim_node given[1] = {1};
  p = params(ADV_WITHHOLD);
  give_set(&p, given, 1);
  a = adversary_create(&p, 4, 0, 1000, 1);
  T_CHECK("an explicit faulty set does not override f = 0", adversary_behaviour(a) == ADV_NONE && count_flags(adversary_faulty(a), 4) == 0);
  adversary_destroy(a);
}

static void test_draw_pinned(void) {
  T_SECTION("adversary: the draw, pinned for given seeds");
  struct adversary_params p = params(ADV_WITHHOLD);
  struct adversary *a = adversary_create(&p, 7, 2, 0, 5);
  struct adversary_draw d = record_of(a);
  T_CHECK_STR("withhold, seed 5, n = 7, f = 2: behaviour", d.behaviour, "withhold");
  T_CHECK("withhold, seed 5: faulty nodes 0 and 1", ids_eq(d.faulty, d.n_faulty, IDS(0, 1)));
  T_CHECK("withhold, seed 5: targets 5 and 6", ids_eq(d.targets, d.n_targets, IDS(5, 6)));
  T_CHECK("withhold, seed 5: nothing else", d.n_group_a == 0 && d.n_group_b == 0 && d.split_input.len == 0 && d.crash_at == 0);
  draw_free(&d);
  adversary_destroy(a);

  p = params(ADV_SPLIT_BRAIN);
  a = adversary_create(&p, 7, 2, 0, 9);
  d = record_of(a);
  T_CHECK_STR("split_brain, seed 9, n = 7, f = 2: behaviour", d.behaviour, "split_brain");
  T_CHECK("split_brain, seed 9: faulty nodes 0 and 4", ids_eq(d.faulty, d.n_faulty, IDS(0, 4)));
  T_CHECK("split_brain, seed 9: group A = 1, 2, 5, 6", ids_eq(d.group_a, d.n_group_a, IDS(1, 2, 5, 6)));
  T_CHECK("split_brain, seed 9: group B = 3", ids_eq(d.group_b, d.n_group_b, IDS(3)));
  T_CHECK("split_brain, seed 9: the random second input", hex_is(d.split_input, "2c425617d3adeb2b"));
  draw_free(&d);
  adversary_destroy(a);

  /* every behaviour allowed, a random number of faulty nodes, a random crash time, sets of given size */
  p = params(ADV_NONE);
  allow_all(&p);
  p.count = ADV_COUNT_RANDOM;
  p.crash_random = true;
  p.withhold_set = of_size(3);
  p.split = of_size(2);
  p.input_size = 4;
  const sim_time t_max = 120 * SIM_NS_PER_S;
  a = adversary_create(&p, 13, 4, t_max, 0);
  d = record_of(a);
  T_CHECK("four behaviours, seed 0: none", strcmp(d.behaviour, "none") == 0 && d.n_faulty == 0);
  draw_free(&d);
  adversary_destroy(a);
  a = adversary_create(&p, 13, 4, t_max, 1);
  d = record_of(a);
  const struct crash_event *ce = NULL;
  size_t n_ce = adversary_crashes(a, &ce);
  T_CHECK("four behaviours, seed 1: crash of nodes 0, 8, 10", strcmp(d.behaviour, "crash") == 0 && ids_eq(d.faulty, d.n_faulty, IDS(0, 8, 10)));
  T_CHECK_INT("four behaviours, seed 1: the random crash time", d.crash_at, 102964388098LL);
  T_CHECK("four behaviours, seed 1: one crash event per faulty node, at that time",
          n_ce == 3 && ce[0].node == 0 && ce[1].node == 8 && ce[2].node == 10 && ce[0].at == 102964388098LL && ce[1].at == 102964388098LL &&
              ce[2].at == 102964388098LL);
  draw_free(&d);
  adversary_destroy(a);
  a = adversary_create(&p, 13, 4, t_max, 2);
  d = record_of(a);
  T_CHECK("four behaviours, seed 2: split_brain of nodes 1, 4, 12", strcmp(d.behaviour, "split_brain") == 0 && ids_eq(d.faulty, d.n_faulty, IDS(1, 4, 12)));
  T_CHECK("four behaviours, seed 2: group A = 2, 7", ids_eq(d.group_a, d.n_group_a, IDS(2, 7)));
  T_CHECK("four behaviours, seed 2: group B = the 8 other honest nodes", ids_eq(d.group_b, d.n_group_b, IDS(0, 3, 5, 6, 8, 9, 10, 11)));
  T_CHECK("four behaviours, seed 2: second input", hex_is(d.split_input, "562f6690"));
  draw_free(&d);
  adversary_destroy(a);
  a = adversary_create(&p, 13, 4, t_max, 7);
  d = record_of(a);
  T_CHECK("four behaviours, seed 7: withhold by nodes 3, 7, 9", strcmp(d.behaviour, "withhold") == 0 && ids_eq(d.faulty, d.n_faulty, IDS(3, 7, 9)));
  T_CHECK("four behaviours, seed 7: targets 1, 5, 12", ids_eq(d.targets, d.n_targets, IDS(1, 5, 12)));
  draw_free(&d);
  adversary_destroy(a);

  /* sets of a given size, the second input by id */
  p = params(ADV_SPLIT_BRAIN);
  p.split = of_size(3);
  p.split_input_random = false;
  p.split_input_id = 1000;
  a = adversary_create(&p, 10, 3, 0, 6);
  d = record_of(a);
  T_CHECK("split of size 3, seed 6, n = 10, f = 3: faulty 5, 8, 9", ids_eq(d.faulty, d.n_faulty, IDS(5, 8, 9)));
  T_CHECK("split of size 3, seed 6: group A = 1, 4, 6", ids_eq(d.group_a, d.n_group_a, IDS(1, 4, 6)));
  T_CHECK("split of size 3, seed 6: group B = 0, 2, 3, 7", ids_eq(d.group_b, d.n_group_b, IDS(0, 2, 3, 7)));
  T_CHECK("second input by id 1000: 00 00 03 e8, then e8", hex_is(d.split_input, "000003e8e8e8e8e8"));
  draw_free(&d);
  adversary_destroy(a);
  p = params(ADV_WITHHOLD);
  p.withhold_set = of_size(2);
  a = adversary_create(&p, 10, 3, 0, 6);
  d = record_of(a);
  T_CHECK("withhold of size 2, seed 6: the same faulty set 5, 8, 9", ids_eq(d.faulty, d.n_faulty, IDS(5, 8, 9)));
  T_CHECK("withhold of size 2, seed 6: targets 4, 6", ids_eq(d.targets, d.n_targets, IDS(4, 6)));
  draw_free(&d);
  adversary_destroy(a);

  /* a random count is drawn even when the set is given: the later draws move */
  sim_node set14[2] = {1, 4};
  p = params(ADV_SPLIT_BRAIN);
  p.input_size = 6;
  give_set(&p, set14, 2);
  a = adversary_create(&p, 7, 2, 0, 4);
  d = record_of(a);
  T_CHECK("given set {1, 4}, count f, seed 4: group A = 3, B = 0, 2, 5, 6",
          ids_eq(d.faulty, d.n_faulty, IDS(1, 4)) && ids_eq(d.group_a, d.n_group_a, IDS(3)) && ids_eq(d.group_b, d.n_group_b, IDS(0, 2, 5, 6)));
  T_CHECK("given set, count f, seed 4: second input", hex_is(d.split_input, "021a6237e0d6"));
  draw_free(&d);
  adversary_destroy(a);
  p.count = ADV_COUNT_RANDOM;
  a = adversary_create(&p, 7, 2, 0, 4);
  d = record_of(a);
  T_CHECK("given set {1, 4}, count random, seed 4: group A = 0, 5, 6, B = 2, 3",
          ids_eq(d.faulty, d.n_faulty, IDS(1, 4)) && ids_eq(d.group_a, d.n_group_a, IDS(0, 5, 6)) && ids_eq(d.group_b, d.n_group_b, IDS(2, 3)));
  T_CHECK("given set, count random, seed 4: second input", hex_is(d.split_input, "3242b98a9724"));
  draw_free(&d);
  adversary_destroy(a);
}

static void test_draw_properties(void) {
  T_SECTION("adversary: the draw is a function of the seed");
  struct adversary_params p = params(ADV_WITHHOLD);
  p.allowed[1] = ADV_SPLIT_BRAIN;
  p.n_allowed = 2;
  bool same = true;
  bool seen[ADV_BEHAVIOURS] = {false};
  int changes = 0;
  struct adversary_draw prev;
  memset(&prev, 0, sizeof prev);
  for (uint64_t seed = 0; seed < 64; seed++) {
    struct adversary *a = adversary_create(&p, 13, 4, 1000, seed), *b = adversary_create(&p, 13, 4, 1000, seed);
    struct adversary_draw da = record_of(a), db = record_of(b);
    same = same && same_draw(&da, &db) && adversary_behaviour(a) == adversary_behaviour(b) &&
           memcmp(adversary_faulty(a), adversary_faulty(b), 13 * sizeof(bool)) == 0;
    seen[adversary_behaviour(a)] = true;
    if (seed > 0 && !same_draw(&da, &prev)) changes++;
    draw_free(&prev);
    prev = da;
    draw_free(&db);
    adversary_destroy(a);
    adversary_destroy(b);
  }
  draw_free(&prev);
  T_CHECK("the same seed gives the same draw (64 seeds)", same);
  T_CHECK("both allowed behaviours are drawn, and no other", seen[ADV_WITHHOLD] && seen[ADV_SPLIT_BRAIN] && !seen[ADV_NONE] && !seen[ADV_CRASH]);
  T_CHECK_INT("consecutive seeds give different draws", changes, 63);

  T_SECTION("adversary: withhold, sizes and membership over 200 seeds (n = 7, f = 2)");
  p = params(ADV_WITHHOLD);
  bool sets_ok = true, targets_ok = true, flags_ok = true;
  bool size_seen[8] = {false};
  for (uint64_t seed = 0; seed < 200; seed++) {
    struct adversary *a = adversary_create(&p, 7, 2, 1000, seed);
    struct adversary_draw d = record_of(a);
    const bool *faulty = adversary_faulty(a);
    sets_ok = sets_ok && adversary_behaviour(a) == ADV_WITHHOLD && d.n_faulty == 2 && increasing(d.faulty, d.n_faulty, 7);
    flags_ok = flags_ok && count_flags(faulty, 7) == 2 && faulty[d.faulty[0]] && faulty[d.faulty[1]];
    targets_ok = targets_ok && d.n_targets >= 1 && d.n_targets <= 4 && increasing(d.targets, d.n_targets, 7);
    for (int k = 0; k < d.n_targets; k++) targets_ok = targets_ok && !faulty[d.targets[k]];
    size_seen[d.n_targets] = true;
    targets_ok = targets_ok && d.n_group_a == 0 && d.n_group_b == 0 && d.split_input.len == 0 && adversary_crashes(a, NULL) == 0 &&
                 !adversary_needs_shadow(a);
    draw_free(&d);
    adversary_destroy(a);
  }
  T_CHECK("always f = 2 faulty nodes, increasing, inside 0 .. n-1", sets_ok);
  T_CHECK("the faulty flags are the faulty list", flags_ok);
  T_CHECK("the targets are 1 to 4 honest nodes: never empty, never every honest node", targets_ok);
  T_CHECK("every target count from 1 to 4 occurs", size_seen[1] && size_seen[2] && size_seen[3] && size_seen[4] && !size_seen[0] && !size_seen[5]);

  T_SECTION("adversary: split_brain, the bisection over 200 seeds (n = 7, f = 2)");
  p = params(ADV_SPLIT_BRAIN);
  bool partition_ok = true, input_ok = true;
  bool a_seen[8] = {false};
  for (uint64_t seed = 0; seed < 200; seed++) {
    struct adversary *a = adversary_create(&p, 7, 2, 1000, seed);
    struct adversary_draw d = record_of(a);
    const bool *faulty = adversary_faulty(a);
    int mark[7] = {0};
    for (int k = 0; k < d.n_faulty; k++) mark[d.faulty[k]] += 1;
    for (int k = 0; k < d.n_group_a; k++) mark[d.group_a[k]] += 10;
    for (int k = 0; k < d.n_group_b; k++) mark[d.group_b[k]] += 100;
    partition_ok = partition_ok && d.n_faulty == 2 && d.n_group_a >= 1 && d.n_group_b >= 1 && d.n_group_a + d.n_group_b == 5 &&
                   increasing(d.group_a, d.n_group_a, 7) && increasing(d.group_b, d.n_group_b, 7);
    for (int i = 0; i < 7; i++) partition_ok = partition_ok && (mark[i] == 1 || mark[i] == 10 || mark[i] == 100) && (mark[i] == 1) == faulty[i];
    a_seen[d.n_group_a] = true;
    input_ok = input_ok && d.split_input.len == 8 && d.n_targets == 0 && adversary_needs_shadow(a) && adversary_crashes(a, NULL) == 0;
    draw_free(&d);
    adversary_destroy(a);
  }
  T_CHECK("groups A and B are disjoint, non-empty and cover exactly the honest nodes", partition_ok);
  T_CHECK("every size of group A from 1 to 4 occurs", a_seen[1] && a_seen[2] && a_seen[3] && a_seen[4] && !a_seen[0] && !a_seen[5]);
  T_CHECK("a second input of input_size bytes; a second instance is needed", input_ok);

  struct adversary *a1 = adversary_create(&p, 7, 2, 1000, 1), *a2 = adversary_create(&p, 7, 2, 1000, 2);
  struct adversary_draw d1 = record_of(a1), d2 = record_of(a2);
  T_CHECK("random second inputs differ between seeds", !bytes_eq(d1.split_input, d2.split_input));
  draw_free(&d1);
  draw_free(&d2);
  adversary_destroy(a1);
  adversary_destroy(a2);

  T_SECTION("adversary: the draws are uniform (800 seeds, n = 4, f = 1)");
  p = params(ADV_CRASH);
  p.allowed[1] = ADV_CRASH, p.allowed[2] = ADV_NONE; /* crash is listed twice: two chances out of three */
  p.n_allowed = 3;
  int crash_draws = 0;
  int faulty_at[4] = {0};
  for (uint64_t seed = 0; seed < 800; seed++) {
    struct adversary *a = adversary_create(&p, 4, 1, 1000, seed);
    const bool *faulty = adversary_faulty(a);
    crash_draws += adversary_behaviour(a) == ADV_CRASH;
    for (int i = 0; i < 4; i++) faulty_at[i] += faulty[i];
    adversary_destroy(a);
  }
  /* expected 533 of 800, standard deviation 13 */
  T_CHECK("a behaviour listed twice among three is drawn about two times out of three", crash_draws > 470 && crash_draws < 600);
  /* expected crash_draws / 4 = about 133 each, standard deviation 10 */
  T_CHECK("each node is the faulty one about equally often",
          faulty_at[0] > 90 && faulty_at[0] < 180 && faulty_at[1] > 90 && faulty_at[1] < 180 && faulty_at[2] > 90 && faulty_at[2] < 180 &&
              faulty_at[3] > 90 && faulty_at[3] < 180);
  T_CHECK_INT("one faulty node per crash draw, none otherwise", faulty_at[0] + faulty_at[1] + faulty_at[2] + faulty_at[3], crash_draws);
}

static void test_sets_and_counts(void) {
  T_SECTION("adversary: a given faulty set");
  struct adversary_params p = params(ADV_CRASH);
  sim_node s56[2] = {5, 6};
  give_set(&p, s56, 2);
  struct adversary *a = adversary_create(&p, 7, 2, 1000, 1);
  struct adversary_draw d = record_of(a);
  const bool *faulty = adversary_faulty(a);
  T_CHECK("parties 5 and 6", ids_eq(d.faulty, d.n_faulty, IDS(5, 6)) && faulty[5] && faulty[6] && count_flags(faulty, 7) == 2);
  draw_free(&d);
  adversary_destroy(a);
  sim_node messy[6] = {6, 9, 2, 6, -1, 7};
  give_set(&p, messy, 6);
  a = adversary_create(&p, 7, 2, 1000, 1);
  d = record_of(a);
  T_CHECK("ids outside 0 .. n-1 are dropped, the rest is sorted and deduplicated", ids_eq(d.faulty, d.n_faulty, IDS(2, 6)));
  draw_free(&d);
  adversary_destroy(a);
  sim_node three[3] = {3, 1, 2};
  give_set(&p, three, 3);
  p.count = ADV_COUNT_K, p.count_k = 1;
  a = adversary_create(&p, 7, 2, 1000, 1);
  d = record_of(a);
  T_CHECK("a given set ignores the count", ids_eq(d.faulty, d.n_faulty, IDS(1, 2, 3)));
  draw_free(&d);
  adversary_destroy(a);
  sim_node outside[2] = {7, 100};
  p = params(ADV_CRASH);
  give_set(&p, outside, 2);
  a = adversary_create(&p, 7, 2, 1000, 1);
  T_CHECK("a given set without any valid id: no faulty node, behaviour none",
          adversary_behaviour(a) == ADV_NONE && count_flags(adversary_faulty(a), 7) == 0 && adversary_crashes(a, NULL) == 0);
  adversary_destroy(a);
  give_set(&p, NULL, 0);
  a = adversary_create(&p, 7, 2, 1000, 1);
  T_CHECK("an empty given set: behaviour none", adversary_behaviour(a) == ADV_NONE);
  adversary_destroy(a);

  T_SECTION("adversary: the number of faulty nodes");
  p = params(ADV_WITHHOLD);
  a = adversary_create(&p, 13, 4, 1000, 3);
  T_CHECK_INT("count f: f nodes", count_flags(adversary_faulty(a), 13), 4);
  adversary_destroy(a);
  p.count = ADV_COUNT_K, p.count_k = 5;
  a = adversary_create(&p, 7, 2, 1000, 3);
  T_CHECK_INT("count 5 with f = 2: five nodes, the fault bound is not enforced", count_flags(adversary_faulty(a), 7), 5);
  adversary_destroy(a);
  p.count_k = 1;
  a = adversary_create(&p, 7, 2, 1000, 3);
  T_CHECK_INT("count 1 with f = 2: one node", count_flags(adversary_faulty(a), 7), 1);
  adversary_destroy(a);
  p.count_k = 100;
  a = adversary_create(&p, 7, 2, 1000, 3);
  d = record_of(a);
  T_CHECK("count 100 is clipped to n: every node is faulty", adversary_behaviour(a) == ADV_WITHHOLD && ids_eq(d.faulty, d.n_faulty, IDS(0, 1, 2, 3, 4, 5, 6)));
  T_CHECK_INT("with no honest node there is no target", d.n_targets, 0);
  draw_free(&d);
  adversary_destroy(a);
  p.count_k = 0;
  a = adversary_create(&p, 7, 2, 1000, 3);
  T_CHECK("count 0: no faulty node, behaviour none", adversary_behaviour(a) == ADV_NONE && count_flags(adversary_faulty(a), 7) == 0);
  adversary_destroy(a);
  p.count_k = -3;
  a = adversary_create(&p, 7, 2, 1000, 3);
  T_CHECK("a negative count is clipped to 0: behaviour none", adversary_behaviour(a) == ADV_NONE && count_flags(adversary_faulty(a), 7) == 0);
  adversary_destroy(a);
  p = params(ADV_SPLIT_BRAIN);
  p.count = ADV_COUNT_K, p.count_k = 7;
  a = adversary_create(&p, 7, 2, 1000, 3);
  d = record_of(a);
  T_CHECK("split_brain with every node faulty: both groups are empty", adversary_behaviour(a) == ADV_SPLIT_BRAIN && d.n_faulty == 7 && d.n_group_a == 0 && d.n_group_b == 0);
  draw_free(&d);
  adversary_destroy(a);

  p = params(ADV_WITHHOLD);
  p.count = ADV_COUNT_RANDOM;
  bool in_range = true;
  bool k_seen[14] = {false};
  for (uint64_t seed = 0; seed < 200; seed++) {
    a = adversary_create(&p, 13, 4, 1000, seed);
    int k = count_flags(adversary_faulty(a), 13);
    in_range = in_range && k >= 1 && k <= 4;
    if (k >= 0 && k < 14) k_seen[k] = true;
    adversary_destroy(a);
  }
  T_CHECK("count random with f = 4: between 1 and 4 nodes", in_range);
  T_CHECK("count random: each of 1, 2, 3, 4 occurs over 200 seeds", k_seen[1] && k_seen[2] && k_seen[3] && k_seen[4]);

  T_SECTION("adversary: targets and group A by size or by parties");
  sim_node f3[1] = {3};
  p = params(ADV_WITHHOLD);
  give_set(&p, f3, 1);
  p.withhold_set = of_size(2);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK("size 2: two honest targets", d.n_targets == 2 && increasing(d.targets, 2, 7) && d.targets[0] != 3 && d.targets[1] != 3);
  draw_free(&d);
  adversary_destroy(a);
  p.withhold_set = of_size(100);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK_INT("size 100 is clipped to honest - 1 = 5", d.n_targets, 5);
  draw_free(&d);
  adversary_destroy(a);
  p.withhold_set = of_size(0);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK_INT("size 0 is raised to 1", d.n_targets, 1);
  draw_free(&d);
  adversary_destroy(a);
  p.withhold_set = of_size(-4);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK_INT("a negative size is raised to 1", d.n_targets, 1);
  draw_free(&d);
  adversary_destroy(a);
  sim_node tg[6] = {6, 1, 1, 3, 99, -2};
  p.withhold_set = parties(tg, 6);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK("parties: the honest ones of the given ids, sorted, each once (3 is faulty)", ids_eq(d.targets, d.n_targets, IDS(1, 6)));
  draw_free(&d);
  adversary_destroy(a);
  sim_node only_faulty[1] = {3};
  p.withhold_set = parties(only_faulty, 1);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK("parties naming no honest node: withhold without target", adversary_behaviour(a) == ADV_WITHHOLD && d.n_targets == 0);
  draw_free(&d);
  adversary_destroy(a);

  /* two honest nodes: a drawn set has exactly one of them; one honest node: it is the set */
  sim_node five[5] = {0, 1, 2, 3, 4};
  p = params(ADV_SPLIT_BRAIN);
  give_set(&p, five, 5);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK("two honest nodes: one in each group", d.n_group_a == 1 && d.n_group_b == 1 && d.group_a[0] + d.group_b[0] == 11);
  draw_free(&d);
  adversary_destroy(a);
  sim_node six[6] = {0, 1, 2, 3, 4, 5};
  give_set(&p, six, 6);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK("one honest node: it is group A, group B is empty", ids_eq(d.group_a, d.n_group_a, IDS(6)) && d.n_group_b == 0);
  draw_free(&d);
  adversary_destroy(a);
  sim_node ga[3] = {5, 0, 3};
  sim_node f0[1] = {0};
  give_set(&p, f0, 1);
  p.split = parties(ga, 3);
  a = adversary_create(&p, 7, 2, 1000, 8);
  d = record_of(a);
  T_CHECK("group A by parties: the honest ones (0 is faulty); group B is the rest",
          ids_eq(d.group_a, d.n_group_a, IDS(3, 5)) && ids_eq(d.group_b, d.n_group_b, IDS(1, 2, 4, 6)));
  draw_free(&d);
  adversary_destroy(a);
}

/* ---- crash ---- */

static void test_crash(void) {
  T_SECTION("adversary: crash");
  struct adversary_params p = params(ADV_CRASH);
  sim_node s56[2] = {6, 5};
  give_set(&p, s56, 2);
  p.crash_at = 250 * SIM_NS_PER_MS;
  struct adversary *a = adversary_create(&p, 7, 2, 120 * SIM_NS_PER_S, 1);
  const struct crash_event *ce = NULL;
  size_t n_ce = adversary_crashes(a, &ce);
  struct adversary_draw d = record_of(a);
  T_CHECK("behaviour crash, no second instance", adversary_behaviour(a) == ADV_CRASH && !adversary_needs_shadow(a));
  T_CHECK_INT("one crash event per faulty node", n_ce, 2);
  T_CHECK("the events are (5, 250 ms) and (6, 250 ms), in node order",
          n_ce == 2 && ce[0].node == 5 && ce[0].at == 250000000 && ce[1].node == 6 && ce[1].at == 250000000);
  T_CHECK_STR("record: behaviour", d.behaviour, "crash");
  T_CHECK("record: faulty nodes, crash time, nothing else",
          ids_eq(d.faulty, d.n_faulty, IDS(5, 6)) && d.crash_at == 250000000 && d.n_targets == 0 && d.n_group_a == 0 && d.n_group_b == 0 &&
              d.split_input.len == 0 && !d.garbage);
  draw_free(&d);

  /* the wrapper changes nothing, also for the nodes that will crash */
  int destroyed = 0, ref_destroyed = 0;
  struct mock *m = NULL;
  struct protocol inner = mock_new(7, 0xA1, 3, &destroyed, &m), ref = mock_new(7, 0xA1, 3, &ref_destroyed, NULL);
  struct protocol w = adversary_wrap(a, inner, NULL, NULL);
  bool same = true, reached = true, no_mask = true;
  for (sim_node i = 0; i < 7; i++) {
    same = same_script(&w, &ref, i, 7, true) && same;
    reached = reached && script_reached(m, i);
    no_mask = no_mask && w.func_allow(w.self, i) == NULL;
  }
  T_CHECK("wrapper: every call of every node, faulty or not, is the inner protocol's", same && reached);
  T_CHECK("wrapper: no destination mask for functionality datagrams", no_mask);
  w.destroy(w.self);
  ref.destroy(ref.self);
  T_CHECK_INT("wrapper: destroy reached the inner protocol", destroyed, 1);
  adversary_destroy(a);

  p.crash_at = 0;
  a = adversary_create(&p, 7, 2, 120 * SIM_NS_PER_S, 1);
  n_ce = adversary_crashes(a, &ce);
  T_CHECK("crash_at = 0: the nodes never start", n_ce == 2 && ce[0].at == 0 && ce[1].at == 0);
  adversary_destroy(a);

  T_SECTION("adversary: random crash time");
  p = params(ADV_CRASH);
  p.crash_random = true;
  p.crash_at = 777; /* ignored */
  a = adversary_create(&p, 4, 1, 500, 1);
  n_ce = adversary_crashes(a, &ce);
  T_CHECK("seed 1, t_max = 500 ns: node 3 at 307", n_ce == 1 && ce[0].node == 3 && ce[0].at == 307);
  adversary_destroy(a);
  a = adversary_create(&p, 4, 1, 500, 3);
  n_ce = adversary_crashes(a, &ce);
  T_CHECK("seed 3, t_max = 500 ns: node 2 at 176", n_ce == 1 && ce[0].node == 2 && ce[0].at == 176);
  adversary_destroy(a);
  bool in_range = true, early = false, late = false;
  for (uint64_t seed = 0; seed < 200; seed++) {
    a = adversary_create(&p, 4, 1, 1000, seed);
    n_ce = adversary_crashes(a, &ce);
    in_range = in_range && n_ce == 1 && ce[0].at >= 0 && ce[0].at <= 1000;
    early = early || (n_ce == 1 && ce[0].at < 250);
    late = late || (n_ce == 1 && ce[0].at > 750);
    adversary_destroy(a);
  }
  T_CHECK("200 seeds: the time stays within [0, t_max]", in_range);
  T_CHECK("200 seeds: early and late times occur", early && late);
  a = adversary_create(&p, 4, 1, 0, 5);
  n_ce = adversary_crashes(a, &ce);
  T_CHECK("t_max = 0: the only possible time is 0", n_ce == 1 && ce[0].at == 0);
  adversary_destroy(a);
}

/* ---- the wrapper ---- */

static void test_identity(void) {
  T_SECTION("adversary: with behaviour none the wrapper is the identity");
  struct adversary_params p = params(ADV_NONE);
  p.garbage_bytes = 50, p.garbage_period = 1; /* garbage needs a faulty node */
  struct adversary *a = adversary_create(&p, 4, 1, 1000, 1);
  int destroyed = 0, ref_destroyed = 0;
  struct mock *m = NULL;
  struct protocol inner = mock_new(4, 0xA1, 3, &destroyed, &m), ref = mock_new(4, 0xA1, 3, &ref_destroyed, NULL);
  sim_time now = 0;
  struct protocol w = adversary_wrap(a, inner, NULL, &now);
  bool same = true, reached = true, no_mask = true;
  for (sim_node i = 0; i < 4; i++) {
    now += SIM_NS_PER_S;
    same = same_script(&w, &ref, i, 4, true) && same;
    reached = reached && script_reached(m, i);
    no_mask = no_mask && w.func_allow(w.self, i) == NULL;
  }
  T_CHECK("every result is the inner protocol's: same payload bytes, no mask, same requests, commit and counters", same);
  T_CHECK("every call reached the inner protocol exactly once, with its arguments", reached);
  T_CHECK("func_allow is NULL for every node", no_mask);
  struct step_result r = w.poll(w.self, 2, 9);
  T_CHECK("a poll gives the one payload of the inner protocol: tag, node id, stored value",
          r.n_payloads == 1 && r.payloads[0].allow == NULL && hex_is(r.payloads[0].data, "a1020000000c0c0c0c0c") && r.reqs.n_activate == 1 &&
              r.reqs.activate[0].dealer == 2);
  step_result_free(&r);
  w.node_drop(w.self, 2);
  T_CHECK("node_drop is forwarded", m->nodes[2].drops == 1 && m->nodes[0].drops == 0);
  T_CHECK_INT("nothing is destroyed before destroy", destroyed, 0);
  w.destroy(w.self);
  T_CHECK_INT("destroy reaches the inner protocol", destroyed, 1);
  ref.destroy(ref.self);
  adversary_destroy(a);
}

static void test_withhold(void) {
  T_SECTION("adversary: withhold, destination masks");
  struct adversary_params p = params(ADV_WITHHOLD);
  sim_node f0[1] = {0}, t1[1] = {1};
  give_set(&p, f0, 1);
  p.withhold_set = parties(t1, 1);
  struct adversary *a = adversary_create(&p, 4, 1, 1000, 1);
  struct adversary_draw d = record_of(a);
  T_CHECK_STR("record: behaviour", d.behaviour, "withhold");
  T_CHECK("record: faulty 0, target 1", ids_eq(d.faulty, d.n_faulty, IDS(0)) && ids_eq(d.targets, d.n_targets, IDS(1)) && d.n_group_a == 0 &&
                                            d.n_group_b == 0 && d.split_input.len == 0 && d.crash_at == 0 && !d.garbage);
  draw_free(&d);
  T_CHECK("no crash event, no second instance", adversary_crashes(a, NULL) == 0 && !adversary_needs_shadow(a));

  int destroyed = 0, ref_destroyed = 0;
  struct mock *m = NULL;
  struct protocol inner = mock_new(4, 0xA1, 3, &destroyed, &m), ref = mock_new(4, 0xA1, 3, &ref_destroyed, NULL);
  struct protocol w = adversary_wrap(a, inner, NULL, NULL);
  const uint8_t *mask = w.func_allow(w.self, 0);
  T_CHECK("func_allow of the faulty node: every node but the target", mask_is(mask, "1011"));
  T_CHECK("func_allow of the honest nodes: NULL",
          w.func_allow(w.self, 1) == NULL && w.func_allow(w.self, 2) == NULL && w.func_allow(w.self, 3) == NULL);

  /* the faulty node runs the protocol: same bytes, same requests, only the destinations change */
  bool same = same_script(&w, &ref, 0, 4, false);
  T_CHECK("the faulty node's results carry the inner protocol's bytes, requests, commit and counters", same && script_reached(m, 0));
  uint8_t v[8] = {9, 9, 9, 9, 9, 9, 9, 9};
  struct step_result r = w.propose(w.self, 0, bytes_of(v, 8));
  T_CHECK("a result without payload stays without payload", r.n_payloads == 0 && r.abi_calls == 1);
  step_result_free(&r);
  r = w.deliver(w.self, 0, 2, bytes_of("x", 1));
  T_CHECK("deliver: the payload of the faulty node gets the mask", r.n_payloads == 1 && r.payloads[0].allow == mask && hex_is(r.payloads[0].data, "a1ee02"));
  step_result_free(&r);
  r = w.poll(w.self, 0, 1);
  T_CHECK("poll: the payload of the faulty node gets the same mask as func_allow", r.n_payloads == 1 && r.payloads[0].allow == mask);
  T_CHECK("poll: allow[target] = 0, allow of every other node = 1, the sender included",
          r.n_payloads == 1 && r.payloads[0].allow && r.payloads[0].allow[0] == 1 && r.payloads[0].allow[1] == 0 && r.payloads[0].allow[2] == 1 &&
              r.payloads[0].allow[3] == 1);
  T_CHECK("poll: the payload bytes are untouched", r.n_payloads == 1 && hex_is(r.payloads[0].data, "a1000909090909090909"));
  T_CHECK("poll: the requests are untouched", r.reqs.n_activate == 1 && r.reqs.activate[0].dealer == 0 && r.prims.n[PRIM_ASKS_ACTIVATE] == 1);
  step_result_free(&r);

  /* honest nodes are not touched, the target included */
  bool honest_same = true;
  for (sim_node i = 1; i < 4; i++) honest_same = same_script(&w, &ref, i, 4, true) && honest_same;
  T_CHECK("honest nodes: every result is the inner protocol's, without mask", honest_same && script_reached(m, 1) && script_reached(m, 3));
  w.node_drop(w.self, 0);
  T_CHECK_INT("node_drop of the faulty node is forwarded", m->nodes[0].drops, 1);
  w.destroy(w.self);
  ref.destroy(ref.self);
  T_CHECK_INT("destroy reaches the inner protocol", destroyed, 1);
  adversary_destroy(a);

  T_SECTION("adversary: withhold, the payloads of every kind of call are masked");
  a = adversary_create(&p, 4, 1, 1000, 1);
  inner = mock_new(4, 0xA1, 3, NULL, &m);
  m->chatty = true;
  w = adversary_wrap(a, inner, NULL, NULL);
  for (sim_node i = 0; i < 4; i++) w.node_init(w.self, i);
  const uint8_t *of_faulty[1] = {w.func_allow(w.self, 0)}, *of_honest[1] = {NULL};
  T_CHECK("faulty node: propose, valid vote, deliver, the three callbacks and poll all carry the mask",
          of_faulty[0] != NULL && masks_of_every_call(&w, 0, 1, of_faulty));
  T_CHECK("honest nodes: none of them carries a mask", masks_of_every_call(&w, 1, 1, of_honest) && masks_of_every_call(&w, 3, 1, of_honest));
  r = w.asks_deliv_deal(w.self, 0, (struct deal_id){.dealer = 2, .tag = bytes_of("t", 1)});
  T_CHECK("the bytes of a callback's payload are the protocol's", r.n_payloads == 1 && hex_is(r.payloads[0].data, "a1e300") && mask_is(r.payloads[0].allow, "1011"));
  step_result_free(&r);
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: withhold, several faulty nodes share the mask");
  sim_node f02[2] = {0, 2}, t13[2] = {3, 1};
  p = params(ADV_WITHHOLD);
  give_set(&p, f02, 2);
  p.withhold_set = parties(t13, 2);
  a = adversary_create(&p, 5, 2, 1000, 1);
  destroyed = 0;
  inner = mock_new(5, 0xA1, 3, &destroyed, &m);
  w = adversary_wrap(a, inner, NULL, NULL);
  for (sim_node i = 0; i < 5; i++) w.node_init(w.self, i);
  struct step_result r0 = w.poll(w.self, 0, 1), r2 = w.poll(w.self, 2, 1), r4 = w.poll(w.self, 4, 1);
  T_CHECK("faulty 0 and 2, targets 1 and 3: both send to 0, 2 and 4 only",
          r0.n_payloads == 1 && r2.n_payloads == 1 && mask_is(r0.payloads[0].allow, "10101") && mask_is(r2.payloads[0].allow, "10101"));
  T_CHECK("the mask is the same array for both, and for func_allow",
          r0.payloads[0].allow == r2.payloads[0].allow && w.func_allow(w.self, 0) == r0.payloads[0].allow && w.func_allow(w.self, 2) == r0.payloads[0].allow);
  T_CHECK("the honest node 4 sends to everyone", r4.n_payloads == 1 && r4.payloads[0].allow == NULL && w.func_allow(w.self, 4) == NULL);
  step_result_free(&r0);
  step_result_free(&r2);
  step_result_free(&r4);
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: withhold, drawn targets receive nothing directly (50 seeds, n = 7, f = 2)");
  p = params(ADV_WITHHOLD);
  bool masks_ok = true;
  for (uint64_t seed = 0; seed < 50; seed++) {
    a = adversary_create(&p, 7, 2, 1000, seed);
    d = record_of(a);
    const bool *faulty = adversary_faulty(a);
    inner = mock_new(7, 0xA1, 3, NULL, NULL);
    w = adversary_wrap(a, inner, NULL, NULL);
    bool is_target[7] = {false};
    for (int k = 0; k < d.n_targets; k++) is_target[d.targets[k]] = true;
    for (sim_node i = 0; i < 7; i++) {
      w.node_init(w.self, i);
      r = w.poll(w.self, i, seed);
      masks_ok = masks_ok && r.n_payloads == 1 && (r.payloads[0].allow != NULL) == faulty[i] && w.func_allow(w.self, i) == r.payloads[0].allow;
      for (int j = 0; masks_ok && faulty[i] && j < 7; j++) masks_ok = (r.payloads[0].allow[j] != 0) == !is_target[j];
      step_result_free(&r);
    }
    w.destroy(w.self);
    draw_free(&d);
    adversary_destroy(a);
  }
  T_CHECK("exactly the faulty nodes carry a mask, and it excludes exactly the targets", masks_ok);
}

static void test_split_brain(void) {
  T_SECTION("adversary: split_brain, two instances per faulty node");
  struct adversary_params p = params(ADV_SPLIT_BRAIN);
  sim_node f0[1] = {0}, ga[1] = {1};
  give_set(&p, f0, 1);
  p.split = parties(ga, 1);
  p.split_input_random = false;
  p.split_input_id = 99;
  struct adversary *a = adversary_create(&p, 4, 1, 1000, 1);
  struct adversary_draw d = record_of(a);
  T_CHECK_STR("record: behaviour", d.behaviour, "split_brain");
  T_CHECK("record: faulty 0, group A = 1, group B = 2, 3",
          ids_eq(d.faulty, d.n_faulty, IDS(0)) && ids_eq(d.group_a, d.n_group_a, IDS(1)) && ids_eq(d.group_b, d.n_group_b, IDS(2, 3)) && d.n_targets == 0);
  T_CHECK("record: the second input is the distinct value of id 99", hex_is(d.split_input, "0000006363636363"));
  draw_free(&d);
  T_CHECK("a second instance is needed, no crash event", adversary_needs_shadow(a) && adversary_crashes(a, NULL) == 0);

  int destroyed_a = 0, destroyed_b = 0, ref_destroyed = 0;
  struct mock *ma = NULL, *mb = NULL;
  /* the first instance commits at its third poll, the second already at its first */
  struct protocol inner = mock_new(4, 0xA1, 3, &destroyed_a, &ma), shadow = mock_new(4, 0xB2, 1, &destroyed_b, &mb);
  struct protocol ref = mock_new(4, 0xA1, 3, &ref_destroyed, NULL);
  struct protocol w = adversary_wrap(a, inner, &shadow, NULL);
  for (sim_node i = 0; i < 4; i++) w.node_init(w.self, i);
  T_CHECK("node_init: the faulty node exists in both instances", ma->nodes[0].inits == 1 && mb->nodes[0].inits == 1);
  T_CHECK("node_init: honest nodes exist in the first instance only",
          ma->nodes[1].inits == 1 && ma->nodes[2].inits == 1 && ma->nodes[3].inits == 1 && mock_untouched(mb, 1) && mock_untouched(mb, 2) && mock_untouched(mb, 3));

  uint8_t v0[8] = {7, 7, 7, 7, 7, 7, 7, 7};
  struct step_result r = w.propose(w.self, 0, bytes_of(v0, 8));
  T_CHECK("propose: the first instance gets the node's input",
          ma->nodes[0].proposals == 1 && ma->nodes[0].value_len == 8 && memcmp(ma->nodes[0].value, v0, 8) == 0);
  T_CHECK("propose: the second instance gets the second input",
          mb->nodes[0].proposals == 1 && mb->nodes[0].value_len == 8 && memcmp(mb->nodes[0].value, "\0\0\0\x63\x63\x63\x63\x63", 8) == 0);
  T_CHECK("propose: the counters of both calls add up", r.abi_calls == 2 && r.measured_ns == 200 && r.n_payloads == 0 && !r.failed);
  step_result_free(&r);

  r = w.add_valid_vote(w.self, 0, bytes_of(v0, 8));
  T_CHECK("add_valid_vote: both instances, same value", ma->nodes[0].votes == 1 && mb->nodes[0].votes == 1 && ma->nodes[0].vote_fp == mb->nodes[0].vote_fp && r.abi_calls == 2);
  step_result_free(&r);

  r = w.deliver(w.self, 0, 2, bytes_of("message", 7));
  T_CHECK("deliver: both instances get the message, from the same sender",
          ma->nodes[0].delivered == 1 && mb->nodes[0].delivered == 1 && ma->nodes[0].last_sender == 2 && mb->nodes[0].last_sender == 2 &&
              ma->nodes[0].deliver_fp == mb->nodes[0].deliver_fp && ma->nodes[0].deliver_fp != 0);
  T_CHECK("deliver: the answer of the first instance comes first and goes to group A and the faulty node",
          r.n_payloads == 2 && hex_is(r.payloads[0].data, "a1ee02") && mask_is(r.payloads[0].allow, "1100"));
  T_CHECK("deliver: the answer of the second instance goes to group B and the faulty node",
          r.n_payloads == 2 && hex_is(r.payloads[1].data, "b2ee02") && mask_is(r.payloads[1].allow, "1011"));
  step_result_free(&r);

  struct deal_id deal = {.dealer = 3, .tag = bytes_of("tag", 3)};
  struct eval_id eval = {.deal = deal, .data = bytes_of("data", 4)};
  uint8_t digest[32];
  memset(digest, 0x5a, sizeof digest);
  r = w.asks_deliv_deal(w.self, 0, deal);
  step_result_free(&r);
  r = w.asks_deliv_eval(w.self, 0, eval, 4242);
  step_result_free(&r);
  r = w.crh_deliv_eval(w.self, 0, bytes_of("str", 3), digest);
  T_CHECK("the three callbacks reach both instances with the same arguments",
          ma->nodes[0].deals == 1 && mb->nodes[0].deals == 1 && ma->nodes[0].evals == 1 && mb->nodes[0].evals == 1 && ma->nodes[0].crhs == 1 &&
              mb->nodes[0].crhs == 1 && ma->nodes[0].cb_fp == mb->nodes[0].cb_fp && ma->nodes[0].cb_fp != 0 && r.abi_calls == 2);
  step_result_free(&r);

  r = w.poll(w.self, 0, 77);
  T_CHECK("poll: both instances are polled with the same random number",
          ma->nodes[0].polls == 1 && mb->nodes[0].polls == 1 && ma->nodes[0].last_rand == 77 && mb->nodes[0].last_rand == 77);
  T_CHECK("poll: first the payload of the first instance (the node's input), to group A and the faulty node",
          r.n_payloads == 2 && hex_is(r.payloads[0].data, "a1000707070707070707") && mask_is(r.payloads[0].allow, "1100"));
  T_CHECK("poll: then the payload of the second instance (the second input), to group B and the faulty node",
          r.n_payloads == 2 && hex_is(r.payloads[1].data, "b2000000006363636363") && mask_is(r.payloads[1].allow, "1011"));
  T_CHECK("poll: no honest node is allowed both payloads, every honest node is allowed one",
          r.n_payloads == 2 && r.payloads[0].allow && r.payloads[1].allow && r.payloads[0].allow[1] + r.payloads[1].allow[1] == 1 &&
              r.payloads[0].allow[2] + r.payloads[1].allow[2] == 1 && r.payloads[0].allow[3] + r.payloads[1].allow[3] == 1 &&
              r.payloads[0].allow[0] == 1 && r.payloads[1].allow[0] == 1);
  T_CHECK("poll: the requests of both instances, first instance first",
          r.reqs.n_activate == 2 && hex_is(r.reqs.activate[0].tag, "a1") && hex_is(r.reqs.activate[1].tag, "b2") && r.prims.n[PRIM_ASKS_ACTIVATE] == 2);
  T_CHECK("poll: the counters add up", r.abi_calls == 16 && r.measured_ns == 2000);
  T_CHECK("poll: the commit of the second instance is discarded", !r.committed && r.value.len == 0);
  step_result_free(&r);
  r = w.poll(w.self, 0, 78);
  T_CHECK("second poll: no commit yet", !r.committed && r.n_payloads == 2);
  step_result_free(&r);
  r = w.poll(w.self, 0, 79);
  T_CHECK("third poll: the commit of the first instance, with its value", r.committed && bytes_eq(r.value, bytes_of(v0, 8)) && mb->nodes[0].polls == 3);
  step_result_free(&r);
  T_CHECK("func_allow is NULL under split_brain, also for the faulty node", w.func_allow(w.self, 0) == NULL && w.func_allow(w.self, 1) == NULL);

  /* honest nodes: the first instance only, untouched */
  bool honest_same = true;
  for (sim_node i = 1; i < 4; i++) {
    ma->nodes[i].inits = 0; /* the script initialises the node again */
    honest_same = same_script(&w, &ref, i, 4, true) && honest_same;
  }
  T_CHECK("honest nodes: every result is the first instance's, without mask", honest_same && script_reached(ma, 1) && script_reached(ma, 2) && script_reached(ma, 3));
  T_CHECK("honest nodes never reach the second instance",
          mb->nodes[1].proposals == 0 && mb->nodes[1].polls == 0 && mb->nodes[2].delivered == 0 && mb->nodes[3].votes == 0 && mb->nodes[3].polls == 0);

  w.node_drop(w.self, 0);
  w.node_drop(w.self, 2);
  T_CHECK("node_drop of the faulty node reaches both instances", ma->nodes[0].drops == 1 && mb->nodes[0].drops == 1);
  T_CHECK("node_drop of an honest node reaches the first only", ma->nodes[2].drops == 1 && mb->nodes[2].drops == 0);
  T_CHECK("nothing is destroyed before destroy", destroyed_a == 0 && destroyed_b == 0);
  w.destroy(w.self);
  T_CHECK("destroy reaches both instances, once each", destroyed_a == 1 && destroyed_b == 1);
  ref.destroy(ref.self);
  adversary_destroy(a);

  T_SECTION("adversary: split_brain, the payloads of every kind of call are split");
  a = adversary_create(&p, 4, 1, 1000, 1);
  inner = mock_new(4, 0xA1, 3, NULL, &ma), shadow = mock_new(4, 0xB2, 3, NULL, &mb);
  ma->chatty = mb->chatty = true;
  w = adversary_wrap(a, inner, &shadow, NULL);
  for (sim_node i = 0; i < 4; i++) w.node_init(w.self, i);
  r = w.asks_deliv_eval(w.self, 0, (struct eval_id){.deal = {.dealer = 2, .tag = bytes_of("t", 1)}, .data = bytes_of("d", 1)}, 5);
  T_CHECK("a callback: the answer of the first instance to group A, of the second to group B",
          r.n_payloads == 2 && hex_is(r.payloads[0].data, "a1e400") && mask_is(r.payloads[0].allow, "1100") && hex_is(r.payloads[1].data, "b2e400") &&
              mask_is(r.payloads[1].allow, "1011"));
  const uint8_t *of_split[2] = {r.n_payloads == 2 ? r.payloads[0].allow : NULL, r.n_payloads == 2 ? r.payloads[1].allow : NULL};
  const uint8_t *of_other[1] = {NULL};
  step_result_free(&r);
  T_CHECK("faulty node: propose, valid vote, deliver, the three callbacks and poll all give one payload per instance, each with its mask",
          of_split[0] != NULL && of_split[1] != NULL && of_split[0] != of_split[1] && masks_of_every_call(&w, 0, 2, of_split));
  T_CHECK("honest nodes: one payload per call, no mask", masks_of_every_call(&w, 1, 1, of_other) && masks_of_every_call(&w, 2, 1, of_other));
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: split_brain, a failure of either instance is kept");
  a = adversary_create(&p, 4, 1, 1000, 1);
  inner = mock_new(4, 0xA1, 3, NULL, &ma), shadow = mock_new(4, 0xB2, 3, NULL, &mb);
  mb->fail_at = 2;
  w = adversary_wrap(a, inner, &shadow, NULL);
  w.node_init(w.self, 0);
  r = w.poll(w.self, 0, 1);
  T_CHECK("no failure while both instances work", !r.failed);
  step_result_free(&r);
  r = w.poll(w.self, 0, 2);
  T_CHECK("the failure of the second instance fails the step", r.failed);
  T_CHECK_STR("with its reason", r.fail_reason, "mock b2 failed at node 0");
  step_result_free(&r);
  w.destroy(w.self);
  inner = mock_new(4, 0xA1, 3, NULL, &ma), shadow = mock_new(4, 0xB2, 3, NULL, &mb);
  ma->fail_at = 1, mb->fail_at = 1;
  w = adversary_wrap(a, inner, &shadow, NULL);
  w.node_init(w.self, 0);
  r = w.poll(w.self, 0, 1);
  T_CHECK("both fail: the step fails", r.failed);
  T_CHECK_STR("with the reason of the first instance", r.fail_reason, "mock a1 failed at node 0");
  step_result_free(&r);
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: split_brain, several faulty nodes");
  sim_node f03[2] = {0, 3};
  give_set(&p, f03, 2);
  a = adversary_create(&p, 4, 1, 1000, 1);
  inner = mock_new(4, 0xA1, 3, NULL, &ma), shadow = mock_new(4, 0xB2, 3, NULL, &mb);
  w = adversary_wrap(a, inner, &shadow, NULL);
  for (sim_node i = 0; i < 4; i++) w.node_init(w.self, i);
  r = w.poll(w.self, 3, 5);
  T_CHECK("faulty 0 and 3, group A = 1, group B = 2: the masks include both faulty nodes",
          r.n_payloads == 2 && mask_is(r.payloads[0].allow, "1101") && mask_is(r.payloads[1].allow, "1011"));
  T_CHECK("both faulty nodes hold a second state, the honest ones do not",
          mb->nodes[0].inits == 1 && mb->nodes[3].inits == 1 && mb->nodes[3].polls == 1 && mock_untouched(mb, 1) && mock_untouched(mb, 2));
  step_result_free(&r);
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: split_brain, drawn bisections reach only their group (50 seeds, n = 7, f = 2)");
  p = params(ADV_SPLIT_BRAIN);
  bool masks_ok = true, inputs_ok = true;
  for (uint64_t seed = 0; seed < 50; seed++) {
    a = adversary_create(&p, 7, 2, 1000, seed);
    d = record_of(a);
    const bool *faulty = adversary_faulty(a);
    inner = mock_new(7, 0xA1, 3, NULL, &ma), shadow = mock_new(7, 0xB2, 3, NULL, &mb);
    w = adversary_wrap(a, inner, &shadow, NULL);
    int group[7] = {0}; /* 1 = A, 2 = B */
    for (int k = 0; k < d.n_group_a; k++) group[d.group_a[k]] = 1;
    for (int k = 0; k < d.n_group_b; k++) group[d.group_b[k]] = 2;
    uint8_t own[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    for (sim_node i = 0; i < 7; i++) {
      w.node_init(w.self, i);
      r = w.propose(w.self, i, bytes_of(own, 8));
      step_result_free(&r);
      r = w.poll(w.self, i, seed);
      if (!faulty[i]) {
        masks_ok = masks_ok && r.n_payloads == 1 && r.payloads[0].allow == NULL && mock_untouched(mb, i);
      } else {
        masks_ok = masks_ok && r.n_payloads == 2 && r.payloads[0].allow && r.payloads[1].allow;
        for (int j = 0; masks_ok && j < 7; j++)
          masks_ok = (r.payloads[0].allow[j] != 0) == (faulty[j] || group[j] == 1) && (r.payloads[1].allow[j] != 0) == (faulty[j] || group[j] == 2);
        inputs_ok = inputs_ok && bytes_eq(bytes_of(ma->nodes[i].value, ma->nodes[i].value_len), bytes_of(own, 8)) &&
                    bytes_eq(bytes_of(mb->nodes[i].value, mb->nodes[i].value_len), d.split_input);
      }
      step_result_free(&r);
    }
    w.destroy(w.self);
    draw_free(&d);
    adversary_destroy(a);
  }
  T_CHECK("first-instance payloads reach group A and the faulty nodes, second-instance payloads group B and the faulty nodes", masks_ok);
  T_CHECK("the first instance holds the node's input, the second the drawn second input", inputs_ok);
}

static void test_garbage(void) {
  T_SECTION("adversary: garbage payloads, once per period and per faulty node");
  struct adversary_params p = params(ADV_WITHHOLD);
  sim_node f02[2] = {0, 2}, t1[1] = {1};
  give_set(&p, f02, 2);
  p.withhold_set = parties(t1, 1);
  p.garbage_bytes = 100;
  p.garbage_period = SIM_NS_PER_S;
  struct adversary *a = adversary_create(&p, 4, 2, 1000, 1);
  struct adversary_draw d = record_of(a);
  T_CHECK("record: garbage is on", d.garbage && strcmp(d.behaviour, "withhold") == 0);
  draw_free(&d);
  struct mock *m = NULL;
  struct protocol inner = mock_new(4, 0xA1, 3, NULL, &m);
  sim_time now = 0;
  struct protocol w = adversary_wrap(a, inner, NULL, &now);
  for (sim_node i = 0; i < 4; i++) w.node_init(w.self, i);

  struct step_result r = w.poll(w.self, 0, 1);
  T_CHECK_INT("first poll of a faulty node at time 0: its payload and one garbage payload", r.n_payloads, 2);
  T_CHECK("the protocol's payload comes first and is unchanged", r.n_payloads == 2 && hex_is(r.payloads[0].data, "a100"));
  T_CHECK_INT("the garbage payload has garbage_bytes bytes", r.n_payloads == 2 ? (long long)r.payloads[1].data.len : -1, 100);
  T_CHECK("under withhold the garbage payload gets the mask of the node's other payloads",
          r.n_payloads == 2 && r.payloads[1].allow == r.payloads[0].allow && mask_is(r.payloads[1].allow, "1011") && r.payloads[1].allow == w.func_allow(w.self, 0));
  T_CHECK("garbage adds no request and no commit", r.reqs.n_activate == 1 && !r.committed && r.abi_calls == 8);
  uint8_t first[100] = {0};
  int nonzero = 0;
  if (r.n_payloads == 2) memcpy(first, r.payloads[1].data.ptr, 100);
  for (int k = 0; k < 100; k++) nonzero += first[k] != 0;
  T_CHECK("the bytes are random: most of them are not zero", nonzero > 80);
  step_result_free(&r);

  r = w.poll(w.self, 0, 2);
  T_CHECK_INT("second poll at the same time: no garbage", r.n_payloads, 1);
  step_result_free(&r);
  now = SIM_NS_PER_S - 1;
  r = w.poll(w.self, 0, 3);
  T_CHECK_INT("one nanosecond before the period ends: no garbage", r.n_payloads, 1);
  step_result_free(&r);
  now = SIM_NS_PER_S;
  r = w.poll(w.self, 0, 4);
  T_CHECK("when the period has elapsed: garbage again, with other bytes",
          r.n_payloads == 2 && r.payloads[1].data.len == 100 && memcmp(first, r.payloads[1].data.ptr, 100) != 0);
  step_result_free(&r);
  now = SIM_NS_PER_S + SIM_NS_PER_S / 2;
  r = w.poll(w.self, 0, 5);
  T_CHECK_INT("half a period later: no garbage", r.n_payloads, 1);
  step_result_free(&r);
  now = 5 * SIM_NS_PER_S;
  r = w.poll(w.self, 0, 6);
  T_CHECK_INT("a late poll at 5 s: garbage", r.n_payloads, 2);
  step_result_free(&r);
  now = 6 * SIM_NS_PER_S - 1;
  r = w.poll(w.self, 0, 7);
  T_CHECK_INT("the period counts from the last garbage payload: nothing just before 6 s", r.n_payloads, 1);
  step_result_free(&r);
  now = 6 * SIM_NS_PER_S;
  r = w.poll(w.self, 0, 8);
  T_CHECK_INT("garbage at 6 s", r.n_payloads, 2);
  step_result_free(&r);
  r = w.poll(w.self, 2, 9);
  T_CHECK("the other faulty node has its own period: its first poll emits garbage", r.n_payloads == 2 && r.payloads[1].data.len == 100 && mask_is(r.payloads[1].allow, "1011"));
  step_result_free(&r);
  r = w.poll(w.self, 2, 10);
  T_CHECK_INT("and its next poll at the same time does not", r.n_payloads, 1);
  step_result_free(&r);
  bool honest_clean = true;
  for (sim_node i = 1; i < 4; i += 2) {
    r = w.poll(w.self, i, 11);
    honest_clean = honest_clean && r.n_payloads == 1 && r.payloads[0].allow == NULL;
    step_result_free(&r);
  }
  T_CHECK("honest nodes never emit garbage", honest_clean);
  now = 100 * SIM_NS_PER_S;
  r = w.deliver(w.self, 0, 1, bytes_of("m", 1));
  T_CHECK_INT("only polls emit garbage: a delivery at a late time has the protocol's answer alone", r.n_payloads, 1);
  step_result_free(&r);
  uint8_t v[8] = {0};
  r = w.propose(w.self, 0, bytes_of(v, 8));
  T_CHECK_INT("a proposal has no garbage either", r.n_payloads, 0);
  step_result_free(&r);
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: garbage, switches");
  a = adversary_create(&p, 4, 2, 1000, 1);
  inner = mock_new(4, 0xA1, 3, NULL, &m);
  w = adversary_wrap(a, inner, NULL, NULL);
  w.node_init(w.self, 0);
  r = w.poll(w.self, 0, 1);
  T_CHECK_INT("without a clock (now = NULL) no garbage is emitted", r.n_payloads, 1);
  step_result_free(&r);
  w.destroy(w.self);
  adversary_destroy(a);
  struct adversary_params off = p;
  off.garbage_bytes = 0;
  a = adversary_create(&off, 4, 2, 1000, 1);
  d = record_of(a);
  inner = mock_new(4, 0xA1, 3, NULL, &m);
  now = 0;
  w = adversary_wrap(a, inner, NULL, &now);
  w.node_init(w.self, 0);
  r = w.poll(w.self, 0, 1);
  T_CHECK("garbage_bytes = 0: off", !d.garbage && r.n_payloads == 1);
  step_result_free(&r);
  w.destroy(w.self);
  draw_free(&d);
  adversary_destroy(a);
  off = p;
  off.garbage_period = 0;
  a = adversary_create(&off, 4, 2, 1000, 1);
  d = record_of(a);
  inner = mock_new(4, 0xA1, 3, NULL, &m);
  w = adversary_wrap(a, inner, NULL, &now);
  w.node_init(w.self, 0);
  r = w.poll(w.self, 0, 1);
  T_CHECK("garbage_period = 0: off", !d.garbage && r.n_payloads == 1);
  step_result_free(&r);
  w.destroy(w.self);
  draw_free(&d);
  adversary_destroy(a);

  T_SECTION("adversary: garbage under crash and split_brain goes to every node");
  struct adversary_params pc = params(ADV_CRASH);
  sim_node f2[1] = {2};
  give_set(&pc, f2, 1);
  pc.crash_at = 3 * SIM_NS_PER_S;
  pc.garbage_bytes = 16;
  pc.garbage_period = SIM_NS_PER_S;
  a = adversary_create(&pc, 4, 1, 1000, 11);
  d = record_of(a);
  inner = mock_new(4, 0xA1, 3, NULL, &m);
  now = 0;
  w = adversary_wrap(a, inner, NULL, &now);
  w.node_init(w.self, 2);
  r = w.poll(w.self, 2, 1);
  T_CHECK("crash: record says garbage; the faulty node emits it until it stops", d.garbage && r.n_payloads == 2 && r.payloads[1].data.len == 16);
  T_CHECK("crash: neither payload has a mask", r.n_payloads == 2 && r.payloads[0].allow == NULL && r.payloads[1].allow == NULL && w.func_allow(w.self, 2) == NULL);
  /* the garbage bytes continue the stream of the draw: here the draw took one number (the behaviour) */
  T_CHECK("crash, seed 11: the first garbage payload", r.n_payloads == 2 && hex_is(r.payloads[1].data, "81a0555c5ffe5416ad1436462868c93e"));
  step_result_free(&r);
  now = SIM_NS_PER_S;
  r = w.poll(w.self, 2, 2);
  T_CHECK("crash, seed 11: the second garbage payload", r.n_payloads == 2 && hex_is(r.payloads[1].data, "384e49ceae3c9b7156fe5f90ce12d315"));
  step_result_free(&r);
  w.destroy(w.self);
  draw_free(&d);
  adversary_destroy(a);

  struct adversary_params pw = params(ADV_WITHHOLD);
  pw.garbage_bytes = 10;
  pw.garbage_period = 1;
  a = adversary_create(&pw, 7, 2, 1000, 21);
  d = record_of(a);
  inner = mock_new(7, 0xA1, 3, NULL, &m);
  now = 0;
  w = adversary_wrap(a, inner, NULL, &now);
  w.node_init(w.self, 4);
  r = w.poll(w.self, 4, 1);
  T_CHECK("withhold, seed 21: faulty 4, 5 and targets 1, 2, 3, 6", ids_eq(d.faulty, d.n_faulty, IDS(4, 5)) && ids_eq(d.targets, d.n_targets, IDS(1, 2, 3, 6)));
  T_CHECK("withhold, seed 21: the first garbage payload follows the draws in the stream", r.n_payloads == 2 && hex_is(r.payloads[1].data, "ffc08e5c0c84d6ef0b9b"));
  step_result_free(&r);
  w.destroy(w.self);
  draw_free(&d);
  adversary_destroy(a);

  struct adversary_params ps = params(ADV_SPLIT_BRAIN);
  sim_node f0[1] = {0}, ga[1] = {1};
  give_set(&ps, f0, 1);
  ps.split = parties(ga, 1);
  ps.garbage_bytes = 32;
  ps.garbage_period = SIM_NS_PER_S;
  a = adversary_create(&ps, 4, 1, 1000, 1);
  struct protocol shadow = mock_new(4, 0xB2, 3, NULL, NULL);
  inner = mock_new(4, 0xA1, 3, NULL, &m);
  now = 0;
  w = adversary_wrap(a, inner, &shadow, &now);
  w.node_init(w.self, 0);
  r = w.poll(w.self, 0, 1);
  T_CHECK("split_brain: the payloads of the two instances, then one garbage payload", r.n_payloads == 3 && r.payloads[2].data.len == 32);
  T_CHECK("split_brain: the garbage payload has no mask, the others keep theirs",
          r.n_payloads == 3 && mask_is(r.payloads[0].allow, "1100") && mask_is(r.payloads[1].allow, "1011") && r.payloads[2].allow == NULL);
  step_result_free(&r);
  w.destroy(w.self);
  adversary_destroy(a);

  T_SECTION("adversary: garbage is deterministic");
  uint8_t g[2][3][100];
  for (int run = 0; run < 2; run++) {
    a = adversary_create(&p, 4, 2, 1000, 77);
    inner = mock_new(4, 0xA1, 3, NULL, &m);
    now = 0;
    w = adversary_wrap(a, inner, NULL, &now);
    w.node_init(w.self, 0);
    w.node_init(w.self, 2);
    for (int k = 0; k < 3; k++) {
      r = w.poll(w.self, k == 1 ? 2 : 0, 1);
      memset(g[run][k], 0, 100);
      if (r.n_payloads == 2 && r.payloads[1].data.len == 100) memcpy(g[run][k], r.payloads[1].data.ptr, 100);
      step_result_free(&r);
      if (k == 1) now += SIM_NS_PER_S;
    }
    w.destroy(w.self);
    adversary_destroy(a);
  }
  T_CHECK("the same seed and the same polls give the same garbage bytes", memcmp(g[0], g[1], sizeof g[0]) == 0);
  T_CHECK("successive garbage payloads differ", memcmp(g[0][0], g[0][1], 100) != 0 && memcmp(g[0][1], g[0][2], 100) != 0);
}

static void test_record_and_optional(void) {
  T_SECTION("adversary: the draw in the execution record");
  uint64_t seeds[SIM_STREAMS] = {1, 2, 3, 4, 5, 6, 7};
  struct result_run run;
  result_run_init(&run, 0, seeds, 13, 4, 9, 5);
  struct adversary_params p = params(ADV_NONE);
  allow_all(&p);
  p.count = ADV_COUNT_RANDOM;
  p.crash_random = true;
  p.withhold_set = of_size(3);
  p.split = of_size(2);
  p.input_size = 4;
  /* seed 2: split_brain; seed 7: withhold; seed 1: crash; seed 0: none (see the pinned draws) */
  struct adversary *a = adversary_create(&p, 13, 4, 120 * SIM_NS_PER_S, 2);
  adversary_record(a, &run.adversary);
  T_CHECK("a split_brain draw written into a fresh record",
          strcmp(run.adversary.behaviour, "split_brain") == 0 && run.adversary.n_faulty == 3 && run.adversary.n_group_a == 2 &&
              run.adversary.n_group_b == 8 && run.adversary.split_input.len == 4 && run.adversary.n_targets == 0);
  adversary_destroy(a);
  T_CHECK("the record owns its lists: they outlive the adversary",
          ids_eq(run.adversary.faulty, run.adversary.n_faulty, IDS(1, 4, 12)) && ids_eq(run.adversary.group_a, run.adversary.n_group_a, IDS(2, 7)) &&
              hex_is(run.adversary.split_input, "562f6690"));
  a = adversary_create(&p, 13, 4, 120 * SIM_NS_PER_S, 7);
  adversary_record(a, &run.adversary);
  adversary_destroy(a);
  T_CHECK("a withhold draw replaces it completely",
          strcmp(run.adversary.behaviour, "withhold") == 0 && ids_eq(run.adversary.faulty, run.adversary.n_faulty, IDS(3, 7, 9)) &&
              ids_eq(run.adversary.targets, run.adversary.n_targets, IDS(1, 5, 12)) && run.adversary.n_group_a == 0 && run.adversary.group_a == NULL &&
              run.adversary.n_group_b == 0 && run.adversary.split_input.len == 0 && run.adversary.crash_at == 0);
  a = adversary_create(&p, 13, 4, 120 * SIM_NS_PER_S, 1);
  adversary_record(a, &run.adversary);
  adversary_destroy(a);
  T_CHECK("a crash draw replaces it",
          strcmp(run.adversary.behaviour, "crash") == 0 && run.adversary.crash_at == 102964388098LL && run.adversary.n_targets == 0 &&
              run.adversary.targets == NULL && run.adversary.n_faulty == 3);
  a = adversary_create(&p, 13, 4, 120 * SIM_NS_PER_S, 0);
  adversary_record(a, &run.adversary);
  adversary_destroy(a);
  T_CHECK("a none draw empties it",
          strcmp(run.adversary.behaviour, "none") == 0 && run.adversary.n_faulty == 0 && run.adversary.faulty == NULL && run.adversary.crash_at == 0);
  result_run_free(&run);

  T_SECTION("adversary: optional functions of the inner protocol");
  sim_node f0[1] = {0}, t1[1] = {1};
  p = params(ADV_WITHHOLD);
  give_set(&p, f0, 1);
  p.withhold_set = parties(t1, 1);
  a = adversary_create(&p, 4, 1, 1000, 1);
  struct mock *m = NULL;
  int destroyed = 0;
  struct protocol inner = mock_new(4, 0xA1, 3, &destroyed, &m);
  static const uint8_t inner_mask[4] = {0, 1, 1, 1};
  inner.func_allow = mock_func_allow;
  inner.node_drop = NULL;
  m->func_mask = inner_mask;
  m->func_node = 3;
  struct protocol w = adversary_wrap(a, inner, NULL, NULL);
  w.node_init(w.self, 0);
  w.node_drop(w.self, 0); /* must not call a missing node_drop */
  T_CHECK("an inner protocol without node_drop: dropping a node is a no-op", m->nodes[0].drops == 0);
  T_CHECK("func_allow of a withholding node is the adversary's mask", mask_is(w.func_allow(w.self, 0), "1011"));
  T_CHECK("func_allow of the other nodes is the inner protocol's answer", w.func_allow(w.self, 3) == inner_mask && w.func_allow(w.self, 1) == NULL);
  w.destroy(w.self);
  T_CHECK_INT("destroy reaches the inner protocol", destroyed, 1);

  /* a second instance handed over although the behaviour needs none: owned and destroyed, never called */
  struct mock *ms = NULL;
  int destroyed_shadow = 0;
  destroyed = 0;
  inner = mock_new(4, 0xA1, 3, &destroyed, &m);
  struct protocol shadow = mock_new(4, 0xB2, 3, &destroyed_shadow, &ms);
  w = adversary_wrap(a, inner, &shadow, NULL);
  struct protocol ref = mock_new(4, 0xA1, 3, NULL, NULL);
  bool same = true, untouched = true;
  for (sim_node i = 0; i < 4; i++) same = same_script(&w, &ref, i, 4, false) && same;
  for (sim_node i = 0; i < 4; i++) untouched = untouched && mock_untouched(ms, i);
  T_CHECK("without split_brain the second instance is never called", same && untouched);
  w.destroy(w.self);
  ref.destroy(ref.self);
  T_CHECK("but the wrapper owns it: destroy releases both", destroyed == 1 && destroyed_shadow == 1);
  adversary_destroy(a);
  adversary_destroy(NULL); /* accepted */
}

int main(void) {
  test_none();
  test_draw_pinned();
  test_draw_properties();
  test_sets_and_counts();
  test_crash();
  test_identity();
  test_withhold();
  test_split_brain();
  test_garbage();
  test_record_and_optional();
  return T_DONE();
}
