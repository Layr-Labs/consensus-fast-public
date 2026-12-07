/* Tests of the workload driver: the proposals and valid votes of a one-shot execution, their values,
 * their time (0 for every event) and order, the treatment of faulty nodes, and the random draws.
 *
 * The random values written here as literals were computed with an independent implementation of the
 * generator of common/rng.h (splitmix64 seeding, xoshiro256**) following the documented draw order:
 * one rng_fill per node, node 0 first, and nothing else.
 *
 * Private votes are checked against the generator itself, in the documented draw order: the random
 * inputs, the private values by node and index, then one shuffle per node.
 *
 * The spread of the inputs (input_spread) and the valid inputs of faulty nodes (faulty_inputs_valid)
 * are checked the same way, and by what a node holds at each time. */
#include "scenario_layer/workload/workload.h"

#include "common/rng.h"
#include "common/test_util.h"

#define P IN_PROPOSE
#define V IN_VALID_VOTE

struct expect {
  sim_node node;
  enum input_kind kind;
  sim_node source;
};

static struct workload make(enum workload_inputs inputs, sim_bytes size, int n, const bool *faulty, uint64_t seed) {
  struct workload_params p = {.inputs = inputs, .input_size = size};
  return workload_create(&p, n, faulty, seed);
}

/* The list of w is exactly `want`, every event is at time 0 and carries the value of its source. */
static bool list_is(const struct workload *w, const struct expect *want, size_t n_want) {
  const struct input_event *ev = NULL;
  size_t n = w->initial(w->self, &ev);
  if (n != n_want) {
    printf("    list has %zu events, want %zu\n", n, n_want);
    return false;
  }
  for (size_t k = 0; k < n; k++) {
    if (ev[k].time != 0 || ev[k].node != want[k].node || ev[k].kind != want[k].kind || ev[k].source != want[k].source) {
      printf("    event %zu is (%lld, node %d, %s, source %d), want (0, node %d, %s, source %d)\n", k, (long long)ev[k].time, ev[k].node,
             input_kind_names[ev[k].kind], ev[k].source, want[k].node, input_kind_names[want[k].kind], want[k].source);
      return false;
    }
    if (!bytes_eq(ev[k].value, workload_value(w, ev[k].source))) {
      printf("    event %zu does not carry the value of node %d\n", k, ev[k].source);
      return false;
    }
  }
  return true;
}

static bool value_is(const struct workload *w, sim_node i, const char *bytes, size_t len) {
  return bytes_eq(workload_value(w, i), bytes_of(bytes, len));
}

static void test_distinct(void) {
  T_SECTION("workload: distinct inputs");
  struct workload w = make(INPUTS_DISTINCT, 8, 4, NULL, 1);
  const struct input_event *ev = NULL, *again = NULL;
  size_t n = w.initial(w.self, &ev);
  T_CHECK_INT("4 proposals and 4 * 4 valid votes", n, 20);
  static const struct expect want[20] = {
      {0, P, 0}, {1, P, 1}, {2, P, 2}, {3, P, 3}, /* every proposal first, by node */
      {0, V, 0}, {0, V, 1}, {0, V, 2}, {0, V, 3}, /* then the votes by receiver, then by source */
      {1, V, 0}, {1, V, 1}, {1, V, 2}, {1, V, 3}, {2, V, 0}, {2, V, 1},
      {2, V, 2}, {2, V, 3}, {3, V, 0}, {3, V, 1}, {3, V, 2}, {3, V, 3},
  };
  T_CHECK("order: proposals by node, then valid votes by receiving node and source, all at time 0", list_is(&w, want, 20));
  T_CHECK("node 0 proposes eight zero bytes", value_is(&w, 0, "\0\0\0\0\0\0\0\0", 8));
  T_CHECK("node 3 proposes its id in four big-endian bytes, then its low byte", value_is(&w, 3, "\0\0\0\3\3\3\3\3", 8));
  T_CHECK("the proposal event of node 2 carries its value", ev[2].value.len == 8 && memcmp(ev[2].value.ptr, "\0\0\0\2\2\2\2\2", 8) == 0);
  T_CHECK("the vote that node 1 receives for the input of node 3 carries that input",
          ev[11].node == 1 && ev[11].source == 3 && ev[11].value.len == 8 && memcmp(ev[11].value.ptr, "\0\0\0\3\3\3\3\3", 8) == 0);
  const struct input_event *third = NULL;
  T_CHECK("initial returns the same array and length on every call",
          w.initial(w.self, &again) == 20 && again == ev && w.initial(w.self, &third) == 20 && third == ev);
  T_CHECK_INT("the length alone can be asked for", w.initial(w.self, NULL), 20);
  w.destroy(w.self);

  T_SECTION("workload: input sizes");
  w = make(INPUTS_DISTINCT, 512, 4, NULL, 1);
  struct bytes v2 = workload_value(&w, 2);
  bool tail = v2.len == 512;
  for (size_t k = 4; tail && k < 512; k++) tail = v2.ptr[k] == 2;
  T_CHECK("512-byte inputs: id in the first four bytes, low byte of the id in the other 508", tail && memcmp(v2.ptr, "\0\0\0\2", 4) == 0);
  w.destroy(w.self);
  w = make(INPUTS_DISTINCT, 2, 300, NULL, 1);
  T_CHECK("2-byte inputs: the two low bytes of the id (node 258 = 0x0102)", value_is(&w, 258, "\1\2", 2) && value_is(&w, 3, "\0\3", 2));
  T_CHECK_INT("n = 300: 300 proposals and 300 * 300 valid votes", w.initial(w.self, NULL), 300 + 300 * 300);
  w.destroy(w.self);
  w = make(INPUTS_DISTINCT, 8, 300, NULL, 1);
  T_CHECK("8-byte input of node 258: 00 00 01 02, then 02", value_is(&w, 258, "\0\0\1\2\2\2\2\2", 8));
  w.destroy(w.self);
  w = make(INPUTS_DISTINCT, 1, 4, NULL, 1);
  T_CHECK("1-byte inputs", value_is(&w, 3, "\3", 1) && value_is(&w, 0, "\0", 1));
  w.destroy(w.self);
  w = make(INPUTS_DISTINCT, 0, 4, NULL, 1);
  n = w.initial(w.self, &ev);
  T_CHECK("empty inputs: the events exist, the values are empty", n == 20 && ev[0].value.len == 0 && ev[19].value.len == 0 && workload_value(&w, 3).len == 0);
  w.destroy(w.self);

  T_SECTION("workload: the same input for every node");
  w = make(INPUTS_SAME, 8, 4, NULL, 1);
  T_CHECK("every node proposes the value of id 0",
          value_is(&w, 0, "\0\0\0\0\0\0\0\0", 8) && value_is(&w, 1, "\0\0\0\0\0\0\0\0", 8) && value_is(&w, 3, "\0\0\0\0\0\0\0\0", 8));
  T_CHECK("the list has the same shape as with distinct inputs", list_is(&w, want, 20));
  w.destroy(w.self);

  T_SECTION("workload: a single node");
  w = make(INPUTS_DISTINCT, 8, 1, NULL, 1);
  static const struct expect one[2] = {{0, P, 0}, {0, V, 0}};
  T_CHECK("n = 1: its proposal, then the valid vote for it", list_is(&w, one, 2));
  w.destroy(w.self);
}

static void test_faulty(void) {
  T_SECTION("workload: faulty nodes");
  const bool faulty[4] = {false, true, false, false};
  struct workload w = make(INPUTS_DISTINCT, 8, 4, faulty, 1);
  static const struct expect all[16] = {
      {0, P, 0}, {1, P, 1}, {2, P, 2}, {3, P, 3}, /* the faulty node 1 proposes too */
      {0, V, 0}, {0, V, 2}, {0, V, 3},            /* no vote for the input of node 1 */
      {1, V, 0}, {1, V, 2}, {1, V, 3},            /* node 1 receives the votes of the others */
      {2, V, 0}, {2, V, 2}, {2, V, 3}, {3, V, 0}, {3, V, 2}, {3, V, 3},
  };
  T_CHECK("n proposals and n * (n - 1) votes; the input of the faulty node is valid nowhere", list_is(&w, all, 16));
  w.destroy(w.self);

  const bool everyone[4] = {true, true, true, true};
  w = make(INPUTS_DISTINCT, 8, 4, everyone, 1);
  T_CHECK("all nodes faulty: the four proposals and no valid vote", list_is(&w, all, 4));
  w.destroy(w.self);

  const bool two[7] = {false, false, true, false, false, true, false};
  w = make(INPUTS_DISTINCT, 8, 7, two, 1);
  const struct input_event *ev = NULL;
  size_t n = w.initial(w.self, &ev);
  T_CHECK_INT("n = 7 with 2 faulty nodes: 7 + 7 * 5 events", n, 42);
  int from_faulty = 0, to_faulty = 0, proposals_of_faulty = 0;
  for (size_t k = 0; k < n; k++) {
    from_faulty += ev[k].kind == V && two[ev[k].source];
    to_faulty += ev[k].kind == V && two[ev[k].node];
    proposals_of_faulty += ev[k].kind == P && two[ev[k].node];
  }
  T_CHECK_INT("no vote for a faulty node's input", from_faulty, 0);
  T_CHECK_INT("the faulty nodes receive the votes for the 5 other inputs", to_faulty, 10);
  T_CHECK_INT("the faulty nodes propose", proposals_of_faulty, 2);
  w.destroy(w.self);

  const bool none[4] = {false, false, false, false};
  struct workload a = make(INPUTS_DISTINCT, 8, 4, none, 1), b = make(INPUTS_DISTINCT, 8, 4, NULL, 1);
  T_CHECK_INT("flags that are all false are the same as no flags", a.initial(a.self, NULL), b.initial(b.self, NULL));
  a.destroy(a.self);
  b.destroy(b.self);
}

/* Every input is available at time 0: there is no start offset and no delay before a valid vote. */
static void test_times(void) {
  T_SECTION("workload: every event is at time 0");
  static const int sizes[] = {1, 2, 4, 7, 10, 16, 31};
  static const enum workload_inputs modes[] = {INPUTS_DISTINCT, INPUTS_SAME, INPUTS_RANDOM};
  bool at_zero = true, counts = true, votes_cover = true;
  for (size_t si = 0; si < sizeof sizes / sizeof sizes[0]; si++) {
    int n = sizes[si];
    for (int pattern = 0; pattern < 3; pattern++) { /* no faulty node; every third node; all but node 0 */
      bool faulty[31];
      int honest = 0;
      for (int i = 0; i < n; i++) {
        faulty[i] = pattern == 1 ? i % 3 == 2 : pattern == 2 ? i > 0 : false;
        honest += !faulty[i];
      }
      for (size_t mi = 0; mi < 3; mi++) {
        for (uint64_t seed = 1; seed <= 3; seed++) {
          struct workload w = make(modes[mi], 24, n, pattern ? faulty : NULL, seed);
          const struct input_event *ev = NULL;
          size_t count = w.initial(w.self, &ev);
          counts = counts && count == (size_t)n + (size_t)n * (size_t)honest;
          int held[31][31] = {{0}};
          for (size_t k = 0; k < count; k++) {
            at_zero = at_zero && ev[k].time == 0;
            if (ev[k].kind == V) held[ev[k].node][ev[k].source]++;
          }
          for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) votes_cover = votes_cover && held[i][j] == (faulty[j] && pattern ? 0 : 1);
          w.destroy(w.self);
        }
      }
    }
  }
  T_CHECK("for n = 1 .. 31, every input mode, three seeds and three fault patterns: every proposal and every vote is at time 0", at_zero);
  T_CHECK("n proposals and n votes per non-faulty input, in every case", counts);
  T_CHECK("every node, faulty or not, holds exactly one valid vote for the input of every non-faulty node, and none for another", votes_cover);
}

static void test_random(void) {
  T_SECTION("workload: random inputs (seed 7)");
  struct workload w = make(INPUTS_RANDOM, 8, 4, NULL, 7);
  T_CHECK("value of node 0", value_is(&w, 0, "\x5a\x76\xf9\x4e\xf7\xfa\x58\xb3", 8));
  T_CHECK("value of node 1", value_is(&w, 1, "\xd2\x2c\x48\x4f\x96\x3d\x5c\x47", 8));
  T_CHECK("value of node 2", value_is(&w, 2, "\x96\x79\x2c\x95\x49\xd3\xf1\xd6", 8));
  T_CHECK("value of node 3", value_is(&w, 3, "\x40\x72\x80\x1e\x73\x38\x29\xfb", 8));
  static const struct expect want[20] = {
      {0, P, 0}, {1, P, 1}, {2, P, 2}, {3, P, 3}, {0, V, 0}, {0, V, 1}, {0, V, 2}, {0, V, 3}, {1, V, 0}, {1, V, 1},
      {1, V, 2}, {1, V, 3}, {2, V, 0}, {2, V, 1}, {2, V, 2}, {2, V, 3}, {3, V, 0}, {3, V, 1}, {3, V, 2}, {3, V, 3},
  };
  T_CHECK("random values do not change the list: same order, time 0, every event with the value of its source", list_is(&w, want, 20));
  w.destroy(w.self);

  w = make(INPUTS_RANDOM, 5, 3, NULL, 7);
  T_CHECK("5-byte values: one fill per node, each starting a fresh 64-bit draw",
          value_is(&w, 0, "\x5a\x76\xf9\x4e\xf7", 5) && value_is(&w, 1, "\xd2\x2c\x48\x4f\x96", 5) && value_is(&w, 2, "\x96\x79\x2c\x95\x49", 5));
  w.destroy(w.self);

  w = make(INPUTS_RANDOM, 12, 4, NULL, 3);
  T_CHECK("seed 3, 12-byte values",
          value_is(&w, 0, "\xc0\x8c\x66\xe5\xda\xab\xcd\xb0\xee\x64\x18\x5e", 12) && value_is(&w, 1, "\x51\xfd\x29\x32\xfb\x0a\xe0\x37\xea\x3b\x6f\x23", 12) &&
              value_is(&w, 2, "\x0a\x98\x24\xb2\x8f\x4c\xb2\x6c\x83\x80\xa9\xe2", 12) && value_is(&w, 3, "\x56\x72\xfa\xe1\xb5\x8b\xcd\x35\xe6\xb4\x6f\x6b", 12));
  w.destroy(w.self);

  T_SECTION("workload: the draw order against the generator (n = 16, 100-byte values)");
  enum { N = 16, LEN = 100 };
  w = make(INPUTS_RANDOM, LEN, N, NULL, 4242);
  struct rng r;
  rng_seed(&r, 4242);
  bool values_ok = true, differ = true;
  uint8_t buf[N][LEN];
  for (sim_node i = 0; i < N; i++) {
    rng_fill(&r, buf[i], LEN);
    values_ok = values_ok && bytes_eq(workload_value(&w, i), bytes_of(buf[i], LEN));
  }
  for (sim_node i = 0; i < N; i++)
    for (sim_node j = i + 1; j < N; j++) differ = differ && !bytes_eq(workload_value(&w, i), workload_value(&w, j));
  T_CHECK("values: one rng_fill per node, node 0 first", values_ok);
  T_CHECK("random values of different nodes differ", differ);
  w.destroy(w.self);

  /* the faulty flags take no draw: the values are the same with and without faulty nodes */
  const bool faulty[N] = {[1] = true, [5] = true, [15] = true};
  struct workload with = make(INPUTS_RANDOM, LEN, N, faulty, 4242), without = make(INPUTS_RANDOM, LEN, N, NULL, 4242);
  bool same = true;
  for (sim_node i = 0; i < N; i++) same = same && bytes_eq(workload_value(&with, i), workload_value(&without, i));
  T_CHECK("the faulty flags do not change the values", same);
  with.destroy(with.self);
  without.destroy(without.self);
}

/* Structural checks of a larger list. */
static void test_invariants(void) {
  T_SECTION("workload: order invariants (n = 16, three faulty nodes, random inputs)");
  enum { N = 16 };
  bool faulty[N] = {false};
  faulty[3] = faulty[8] = faulty[15] = true;
  struct workload w = make(INPUTS_RANDOM, 16, N, faulty, 11);
  const struct input_event *ev = NULL;
  size_t n = w.initial(w.self, &ev);
  T_CHECK_INT("16 proposals and 16 * 13 votes", n, 224);
  bool sorted = true, times = true, sources = true, values = true, own_first = true, proposals_first = true;
  int proposals[N] = {0}, votes[N][N] = {{0}};
  bool proposed[N] = {false};
  for (size_t k = 0; k < n; k++) {
    const struct input_event *e = &ev[k];
    if (k > 0) {
      const struct input_event *d = &ev[k - 1];
      bool before = d->kind < e->kind || (d->kind == e->kind && (d->node < e->node || (d->node == e->node && d->source < e->source)));
      sorted = sorted && before;
    }
    values = values && bytes_eq(e->value, workload_value(&w, e->source));
    times = times && e->time == 0;
    proposals_first = proposals_first && (e->kind == P) == (k < N);
    if (e->kind == P) {
      times = times && e->source == e->node;
      proposals[e->node]++;
      proposed[e->node] = true;
    } else {
      sources = sources && !faulty[e->source];
      votes[e->node][e->source]++;
      if (e->node == e->source) own_first = own_first && proposed[e->node];
    }
  }
  bool counts = true;
  for (int i = 0; i < N; i++) {
    counts = counts && proposals[i] == 1;
    for (int j = 0; j < N; j++) counts = counts && votes[i][j] == (faulty[j] ? 0 : 1);
  }
  T_CHECK("strictly sorted by (proposal before vote, receiving node, source node)", sorted);
  T_CHECK("the first n events are the proposals, the others the valid votes", proposals_first);
  T_CHECK("every event is at time 0, and a node proposes its own value", times);
  T_CHECK("no vote has a faulty source", sources);
  T_CHECK("one proposal per node, one vote per (node, non-faulty source)", counts);
  T_CHECK("every event carries the value of its source", values);
  T_CHECK("a node handles its own proposal before the valid vote for it", own_first);
  w.destroy(w.self);
}

static bool same_lists(const struct workload *a, const struct workload *b) {
  const struct input_event *ea = NULL, *eb = NULL;
  size_t na = a->initial(a->self, &ea), nb = b->initial(b->self, &eb);
  if (na != nb) return false;
  for (size_t k = 0; k < na; k++)
    if (ea[k].time != eb[k].time || ea[k].node != eb[k].node || ea[k].kind != eb[k].kind || ea[k].source != eb[k].source ||
        !bytes_eq(ea[k].value, eb[k].value))
      return false;
  return true;
}

static void test_determinism(void) {
  T_SECTION("workload: determinism");
  const bool faulty[7] = {false, true, false, false, false, false, true};
  struct workload a = make(INPUTS_RANDOM, 64, 7, faulty, 5);
  struct workload b = make(INPUTS_RANDOM, 64, 7, faulty, 5);
  struct workload c = make(INPUTS_RANDOM, 64, 7, faulty, 6);
  T_CHECK("the same seed gives the same list, values included", same_lists(&a, &b));
  T_CHECK("another seed gives other values", !bytes_eq(workload_value(&a, 0), workload_value(&c, 0)) && !same_lists(&a, &c));
  T_CHECK("the two instances own separate storage", workload_value(&a, 0).ptr != workload_value(&b, 0).ptr);
  a.destroy(a.self);
  b.destroy(b.self);
  c.destroy(c.self);

  a = make(INPUTS_DISTINCT, 32, 7, faulty, 1);
  b = make(INPUTS_DISTINCT, 32, 7, faulty, 999);
  T_CHECK("distinct inputs draw nothing: the seed changes nothing", same_lists(&a, &b));
  a.destroy(a.self);
  b.destroy(b.self);
  a = make(INPUTS_SAME, 32, 7, faulty, 1);
  b = make(INPUTS_SAME, 32, 7, faulty, 999);
  T_CHECK("neither do equal inputs", same_lists(&a, &b));
  a.destroy(a.self);
  b.destroy(b.self);

  /* the params and the faulty flags are copied: the caller may release them */
  struct workload_params *p = calloc(1, sizeof *p);
  bool *flags = calloc(4, sizeof *flags);
  p->inputs = INPUTS_DISTINCT, p->input_size = 8, p->private_votes = 0, p->private_spread = 0;
  flags[1] = true;
  a = workload_create(p, 4, flags, 1);
  p->inputs = INPUTS_SAME, p->input_size = 1;
  flags[1] = false, flags[2] = true;
  free(p);
  free(flags);
  static const struct expect want[16] = {
      {0, P, 0}, {1, P, 1}, {2, P, 2}, {3, P, 3}, {0, V, 0}, {0, V, 2}, {0, V, 3}, {1, V, 0},
      {1, V, 2}, {1, V, 3}, {2, V, 0}, {2, V, 2}, {2, V, 3}, {3, V, 0}, {3, V, 2}, {3, V, 3},
  };
  T_CHECK("the instance does not depend on the caller's params after creation",
          list_is(&a, want, 16) && workload_value(&a, 1).len == 8 && value_is(&a, 3, "\0\0\0\3\3\3\3\3", 8));
  a.destroy(a.self);
}

/* ---- private votes ---- */

static struct workload make_private(enum workload_inputs inputs, sim_bytes size, int n, const bool *faulty, uint64_t seed, int votes,
                                    sim_time spread) {
  struct workload_params p = {.inputs = inputs, .input_size = size, .private_votes = votes, .private_spread = spread};
  return workload_create(&p, n, faulty, seed);
}

static void test_private(void) {
  enum { N = 4, NP = 3, LEN = 16 };
  const sim_time spread = 10 * (sim_time)1000000000;

  T_SECTION("workload: private votes (n = 4, 3 private votes, random inputs)");
  struct workload w = make_private(INPUTS_RANDOM, LEN, N, NULL, 21, NP, spread);
  const struct input_event *ev = NULL;
  size_t n = w.initial(w.self, &ev);
  T_CHECK_INT("per node 4 + 3 votes and a proposal at time 0, then 4 * 3 * 3 votes of the spread", n, N * (N + NP + 1) + N * (N - 1) * NP);

  /* the list against the generator: inputs, private values by node and index, one shuffle per node */
  struct rng r;
  rng_seed(&r, 21);
  uint8_t in[N][LEN], priv[N][NP][LEN];
  for (int i = 0; i < N; i++) rng_fill(&r, in[i], LEN);
  for (int i = 0; i < N; i++)
    for (int j = 0; j < NP; j++) rng_fill(&r, priv[i][j], LEN);
  bool inputs_ok = true, private_ok = true;
  for (int i = 0; i < N; i++) {
    inputs_ok = inputs_ok && bytes_eq(workload_value(&w, i), bytes_of(in[i], LEN));
    for (int j = 0; j < NP; j++) private_ok = private_ok && bytes_eq(workload_private_value(&w, i, j), bytes_of(priv[i][j], LEN));
  }
  T_CHECK("the inputs are drawn first, as without private votes", inputs_ok);
  T_CHECK("then the private values, one fill each, by node and by index", private_ok);

  bool order_ok = true, zero_ok = true, proposal_last = true, any_moved = false;
  size_t k = 0;
  for (int dst = 0; dst < N; dst++) {
    int32_t codes[N + NP];
    for (int c = 0; c < N; c++) codes[c] = c;
    for (int j = 0; j < NP; j++) codes[N + j] = N + j;
    rng_shuffle(&r, codes, N + NP);
    for (int c = 0; c < N + NP; c++, k++) {
      bool shared = codes[c] < N;
      any_moved = any_moved || codes[c] != c;
      zero_ok = zero_ok && ev[k].time == 0 && ev[k].node == dst && ev[k].kind == V;
      order_ok = order_ok && ev[k].source == (shared ? codes[c] : dst) &&
                 bytes_eq(ev[k].value, shared ? bytes_of(in[codes[c]], LEN) : bytes_of(priv[dst][codes[c] - N], LEN));
    }
    proposal_last = proposal_last && ev[k].time == 0 && ev[k].node == dst && ev[k].kind == P && ev[k].source == dst &&
                    bytes_eq(ev[k].value, bytes_of(in[dst], LEN));
    k++;
  }
  T_CHECK("a node's votes of time 0 come first: for the inputs and its private votes alike", zero_ok);
  T_CHECK("in the order of one shuffle per node, each vote with its value and its source", order_ok);
  T_CHECK("the shuffles do move votes", any_moved);
  T_CHECK("then the node's proposal: it holds its whole set before it handles the proposal", proposal_last);

  bool spread_ok = true;
  for (int dst = 0; dst < N; dst++)
    for (int owner = 0; owner < N; owner++) {
      if (owner == dst) continue;
      for (int j = 0; j < NP; j++, k++)
        spread_ok = spread_ok && ev[k].time == spread && ev[k].node == dst && ev[k].kind == V && ev[k].source == owner &&
                    bytes_eq(ev[k].value, bytes_of(priv[owner][j], LEN));
    }
  T_CHECK("the spread: at private_spread every node receives the private votes of every other node, by receiver, owner and index", spread_ok);
  T_CHECK_INT("and the list ends there", k, n);

  bool sorted = true;
  for (size_t e = 1; e < n; e++) sorted = sorted && ev[e - 1].time <= ev[e].time;
  T_CHECK("the list is sorted by time", sorted);
  w.destroy(w.self);

  T_SECTION("workload: private votes are private, distinct and of the size of an input");
  enum { M = 7, MP = 25 };
  const bool faulty[M] = {false, false, true, false, false, true, false};
  static const enum workload_inputs modes[] = {INPUTS_DISTINCT, INPUTS_SAME, INPUTS_RANDOM};
  bool sizes = true, distinct = true, not_inputs = true, held_once = true, counts = true, no_faulty_input = true, own_proposal_held = true;
  for (size_t mi = 0; mi < 3; mi++) {
    w = make_private(modes[mi], 32, M, faulty, 5, MP, spread);
    n = w.initial(w.self, &ev);
    counts = counts && n == (size_t)M * (5 + MP + 1) + (size_t)M * (M - 1) * MP;
    for (int i = 0; i < M; i++)
      for (int j = 0; j < MP; j++) {
        struct bytes a = workload_private_value(&w, i, j);
        sizes = sizes && a.len == 32;
        for (int x = 0; x < M; x++) {
          not_inputs = not_inputs && !bytes_eq(a, workload_value(&w, x));
          for (int y = 0; y < MP; y++)
            if (x != i || y != j) distinct = distinct && !bytes_eq(a, workload_private_value(&w, x, y));
        }
      }
    /* at time 0 a node holds its own private votes and no other node's; after the spread, all of them once */
    for (int dst = 0; dst < M; dst++) {
      int at_zero[M][MP] = {{0}}, later[M][MP] = {{0}}, inputs_held[M] = {0};
      bool proposed = false;
      for (size_t e = 0; e < n; e++) {
        if (ev[e].node != dst) continue;
        if (ev[e].kind == P) {
          proposed = true;
          own_proposal_held = own_proposal_held && (faulty[dst] || modes[mi] == INPUTS_SAME || inputs_held[dst] == 1);
          continue;
        }
        bool is_input = false;
        for (int x = 0; x < M && !is_input; x++) is_input = bytes_eq(ev[e].value, workload_value(&w, x)) && ev[e].source == x && ev[e].time == 0;
        if (is_input && modes[mi] != INPUTS_SAME) {
          inputs_held[ev[e].source]++;
          no_faulty_input = no_faulty_input && !faulty[ev[e].source] && !proposed;
          continue;
        }
        if (is_input) continue; /* equal inputs: the votes for them cannot be told apart by value */
        for (int j = 0; j < MP; j++)
          if (bytes_eq(ev[e].value, workload_private_value(&w, ev[e].source, j))) (ev[e].time == 0 ? at_zero : later)[ev[e].source][j]++;
      }
      for (int x = 0; x < M; x++)
        for (int j = 0; j < MP; j++) held_once = held_once && at_zero[x][j] == (x == dst) && later[x][j] == (x != dst);
    }
    w.destroy(w.self);
  }
  T_CHECK("n * (non-faulty inputs + private votes + 1) events at time 0 and n * (n - 1) * private votes later, for every input mode", counts);
  T_CHECK("a private value has the size of an input", sizes);
  T_CHECK("no private value is an input", not_inputs);
  T_CHECK("no two private values are equal, within a node or across nodes", distinct);
  T_CHECK("at time 0 a node holds exactly its own private votes; the spread gives it every other one once", held_once);
  T_CHECK("the input of a faulty node is still valid nowhere, and the votes for inputs come before the proposal", no_faulty_input);
  T_CHECK("a non-faulty node holds the vote for its own input before it handles its proposal", own_proposal_held);

  T_SECTION("workload: private votes and determinism");
  struct workload a = make_private(INPUTS_RANDOM, 32, M, faulty, 5, MP, spread);
  struct workload b = make_private(INPUTS_RANDOM, 32, M, faulty, 5, MP, spread);
  struct workload c = make_private(INPUTS_RANDOM, 32, M, faulty, 6, MP, spread);
  struct workload d = make_private(INPUTS_RANDOM, 32, M, NULL, 5, MP, spread);
  struct workload plain = make(INPUTS_RANDOM, 32, M, faulty, 5);
  T_CHECK("the same seed gives the same list", same_lists(&a, &b));
  T_CHECK("another seed gives other private values and another list",
          !bytes_eq(workload_private_value(&a, 0, 0), workload_private_value(&c, 0, 0)) && !same_lists(&a, &c));
  bool same_private = true, same_inputs = true;
  for (int i = 0; i < M; i++) {
    same_inputs = same_inputs && bytes_eq(workload_value(&a, i), workload_value(&plain, i));
    for (int j = 0; j < MP; j++) same_private = same_private && bytes_eq(workload_private_value(&a, i, j), workload_private_value(&d, i, j));
  }
  T_CHECK("the faulty flags do not change the private values", same_private);
  T_CHECK("private votes do not change the inputs: they are drawn after them", same_inputs);
  a.destroy(a.self);
  b.destroy(b.self);
  c.destroy(c.self);
  d.destroy(d.self);
  plain.destroy(plain.self);

  T_SECTION("workload: private votes, edge cases");
  w = make_private(INPUTS_DISTINCT, 8, 1, NULL, 3, 2, spread);
  n = w.initial(w.self, &ev);
  T_CHECK("n = 1: its three votes and its proposal, and no spread", n == 4 && ev[3].kind == P && ev[0].kind == V && ev[1].kind == V && ev[2].kind == V);
  w.destroy(w.self);
  w = make_private(INPUTS_DISTINCT, 8, 3, NULL, 3, 2, 0);
  n = w.initial(w.self, &ev);
  bool all_zero = true;
  for (size_t e = 0; e < n; e++) all_zero = all_zero && ev[e].time == 0;
  T_CHECK("private_spread = 0: the spread follows the proposals at time 0", n == 3 * (3 + 2 + 1) + 3 * 2 * 2 && all_zero && ev[n - 1].kind == V);
  w.destroy(w.self);
  const bool everyone[3] = {true, true, true};
  w = make_private(INPUTS_DISTINCT, 8, 3, everyone, 3, 2, spread);
  T_CHECK_INT("all nodes faulty: no vote for an input, the private votes remain", w.initial(w.self, NULL), 3 * (2 + 1) + 3 * 2 * 2);
  w.destroy(w.self);
}

static void test_random_one_way(void) {
  rng_set_one_way(true);
  T_SECTION("one-way derivation: random inputs (seed 7)");
  struct workload w = make(INPUTS_RANDOM, 8, 4, NULL, 7);
  T_CHECK("value of node 0", value_is(&w, 0, "\x9e\x5a\x8c\x19\x53\xb0\x17\x62", 8));
  T_CHECK("value of node 1", value_is(&w, 1, "\xbd\xa6\x33\x17\xd5\xd6\xa5\x43", 8));
  T_CHECK("value of node 2", value_is(&w, 2, "\x72\xa0\x61\xd9\xc8\xbb\x6c\x8a", 8));
  T_CHECK("value of node 3", value_is(&w, 3, "\xeb\x1d\xdc\x2a\xb2\xfd\x02\xb0", 8));
  static const struct expect want[20] = {
      {0, P, 0}, {1, P, 1}, {2, P, 2}, {3, P, 3}, {0, V, 0}, {0, V, 1}, {0, V, 2}, {0, V, 3}, {1, V, 0}, {1, V, 1},
      {1, V, 2}, {1, V, 3}, {2, V, 0}, {2, V, 1}, {2, V, 2}, {2, V, 3}, {3, V, 0}, {3, V, 1}, {3, V, 2}, {3, V, 3},
  };
  T_CHECK("random values do not change the list: same order, time 0, every event with the value of its source", list_is(&w, want, 20));
  w.destroy(w.self);

  w = make(INPUTS_RANDOM, 5, 3, NULL, 7);
  T_CHECK("5-byte values: the first bytes of the 8-byte ones, a value does not depend on its length",
          value_is(&w, 0, "\x9e\x5a\x8c\x19\x53", 5) && value_is(&w, 1, "\xbd\xa6\x33\x17\xd5", 5) && value_is(&w, 2, "\x72\xa0\x61\xd9\xc8", 5));
  w.destroy(w.self);

  w = make(INPUTS_RANDOM, 12, 4, NULL, 3);
  T_CHECK("seed 3, 12-byte values",
          value_is(&w, 0, "\x15\xdf\x44\x25\x7c\x50\x6b\x84\x81\x15\x01\xb6", 12) && value_is(&w, 1, "\xd2\xac\x43\x5a\xbe\xdd\xfa\x92\x60\xd6\x56\x7b", 12) &&
              value_is(&w, 2, "\x43\xf3\x99\x01\x06\xa5\x1a\xfa\x1f\x91\xed\x3a", 12) && value_is(&w, 3, "\xcf\xb8\x1b\xea\xd6\x62\xc7\xc8\x96\xde\x38\x16", 12));
  w.destroy(w.self);

  T_SECTION("one-way derivation: the draw order against the generator (n = 16, 100-byte values)");
  enum { N = 16, LEN = 100 };
  w = make(INPUTS_RANDOM, LEN, N, NULL, 4242);
  bool values_ok = true, differ = true;
  uint8_t buf[N][LEN];
  for (sim_node i = 0; i < N; i++) {
    rng_value(4242, (uint64_t)i, buf[i], LEN);
    values_ok = values_ok && bytes_eq(workload_value(&w, i), bytes_of(buf[i], LEN));
  }
  for (sim_node i = 0; i < N; i++)
    for (sim_node j = i + 1; j < N; j++) differ = differ && !bytes_eq(workload_value(&w, i), workload_value(&w, j));
  T_CHECK("values: value i of the seed for node i", values_ok);
  T_CHECK("random values of different nodes differ", differ);
  w.destroy(w.self);

  /* the faulty flags take no draw: the values are the same with and without faulty nodes */
  const bool faulty[N] = {[1] = true, [5] = true, [15] = true};
  struct workload with = make(INPUTS_RANDOM, LEN, N, faulty, 4242), without = make(INPUTS_RANDOM, LEN, N, NULL, 4242);
  bool same = true;
  for (sim_node i = 0; i < N; i++) same = same && bytes_eq(workload_value(&with, i), workload_value(&without, i));
  T_CHECK("the faulty flags do not change the values", same);
  with.destroy(with.self);
  without.destroy(without.self);
  rng_set_one_way(false);
}

static void test_private_one_way(void) {
  rng_set_one_way(true);
  enum { N = 4, NP = 3, LEN = 16 };
  const sim_time spread = 10 * (sim_time)1000000000;

  T_SECTION("one-way derivation: private votes (n = 4, 3 private votes, random inputs)");
  struct workload w = make_private(INPUTS_RANDOM, LEN, N, NULL, 21, NP, spread);
  const struct input_event *ev = NULL;
  size_t n = w.initial(w.self, &ev);
  T_CHECK_INT("per node 4 + 3 votes and a proposal at time 0, then 4 * 3 * 3 votes of the spread", n, N * (N + NP + 1) + N * (N - 1) * NP);

  /* the list against the generator: inputs, private values by node and index, one shuffle per node */
  uint8_t in[N][LEN], priv[N][NP][LEN];
  for (int i = 0; i < N; i++) rng_value(21, (uint64_t)i, in[i], LEN);
  for (int i = 0; i < N; i++)
    for (int j = 0; j < NP; j++) rng_value(21, (uint64_t)(N + i * NP + j), priv[i][j], LEN);
  bool inputs_ok = true, private_ok = true;
  for (int i = 0; i < N; i++) {
    inputs_ok = inputs_ok && bytes_eq(workload_value(&w, i), bytes_of(in[i], LEN));
    for (int j = 0; j < NP; j++) private_ok = private_ok && bytes_eq(workload_private_value(&w, i, j), bytes_of(priv[i][j], LEN));
  }
  T_CHECK("the inputs are the values 0 .. n-1 of the seed, as without private votes", inputs_ok);
  T_CHECK("then the private values, numbered from n on, by node and by index", private_ok);

  bool order_ok = true, zero_ok = true, proposal_last = true, any_moved = false;
  size_t k = 0;
  for (int dst = 0; dst < N; dst++) {
    int32_t codes[N + NP];
    for (int c = 0; c < N; c++) codes[c] = c;
    for (int j = 0; j < NP; j++) codes[N + j] = N + j;
    struct rng r;
    rng_seed(&r, rng_derive(21, (uint64_t)dst, 200));
    rng_shuffle(&r, codes, N + NP);
    for (int c = 0; c < N + NP; c++, k++) {
      bool shared = codes[c] < N;
      any_moved = any_moved || codes[c] != c;
      zero_ok = zero_ok && ev[k].time == 0 && ev[k].node == dst && ev[k].kind == V;
      order_ok = order_ok && ev[k].source == (shared ? codes[c] : dst) &&
                 bytes_eq(ev[k].value, shared ? bytes_of(in[codes[c]], LEN) : bytes_of(priv[dst][codes[c] - N], LEN));
    }
    proposal_last = proposal_last && ev[k].time == 0 && ev[k].node == dst && ev[k].kind == P && ev[k].source == dst &&
                    bytes_eq(ev[k].value, bytes_of(in[dst], LEN));
    k++;
  }
  T_CHECK("a node's votes of time 0 come first: for the inputs and its private votes alike", zero_ok);
  T_CHECK("in the order of one shuffle per node, from a generator of its own, each vote with its value and its source", order_ok);
  T_CHECK("the shuffles do move votes", any_moved);
  T_CHECK("then the node's proposal: it holds its whole set before it handles the proposal", proposal_last);

  bool spread_ok = true;
  for (int dst = 0; dst < N; dst++)
    for (int owner = 0; owner < N; owner++) {
      if (owner == dst) continue;
      for (int j = 0; j < NP; j++, k++)
        spread_ok = spread_ok && ev[k].time == spread && ev[k].node == dst && ev[k].kind == V && ev[k].source == owner &&
                    bytes_eq(ev[k].value, bytes_of(priv[owner][j], LEN));
    }
  T_CHECK("the spread: at private_spread every node receives the private votes of every other node, by receiver, owner and index", spread_ok);
  T_CHECK_INT("and the list ends there", k, n);

  bool sorted = true;
  for (size_t e = 1; e < n; e++) sorted = sorted && ev[e - 1].time <= ev[e].time;
  T_CHECK("the list is sorted by time", sorted);
  w.destroy(w.self);

  T_SECTION("one-way derivation: private votes are private, distinct and of the size of an input");
  enum { M = 7, MP = 25 };
  const bool faulty[M] = {false, false, true, false, false, true, false};
  static const enum workload_inputs modes[] = {INPUTS_DISTINCT, INPUTS_SAME, INPUTS_RANDOM};
  bool sizes = true, distinct = true, not_inputs = true, held_once = true, counts = true, no_faulty_input = true, own_proposal_held = true;
  for (size_t mi = 0; mi < 3; mi++) {
    w = make_private(modes[mi], 32, M, faulty, 5, MP, spread);
    n = w.initial(w.self, &ev);
    counts = counts && n == (size_t)M * (5 + MP + 1) + (size_t)M * (M - 1) * MP;
    for (int i = 0; i < M; i++)
      for (int j = 0; j < MP; j++) {
        struct bytes a = workload_private_value(&w, i, j);
        sizes = sizes && a.len == 32;
        for (int x = 0; x < M; x++) {
          not_inputs = not_inputs && !bytes_eq(a, workload_value(&w, x));
          for (int y = 0; y < MP; y++)
            if (x != i || y != j) distinct = distinct && !bytes_eq(a, workload_private_value(&w, x, y));
        }
      }
    /* at time 0 a node holds its own private votes and no other node's; after the spread, all of them once */
    for (int dst = 0; dst < M; dst++) {
      int at_zero[M][MP] = {{0}}, later[M][MP] = {{0}}, inputs_held[M] = {0};
      bool proposed = false;
      for (size_t e = 0; e < n; e++) {
        if (ev[e].node != dst) continue;
        if (ev[e].kind == P) {
          proposed = true;
          own_proposal_held = own_proposal_held && (faulty[dst] || modes[mi] == INPUTS_SAME || inputs_held[dst] == 1);
          continue;
        }
        bool is_input = false;
        for (int x = 0; x < M && !is_input; x++) is_input = bytes_eq(ev[e].value, workload_value(&w, x)) && ev[e].source == x && ev[e].time == 0;
        if (is_input && modes[mi] != INPUTS_SAME) {
          inputs_held[ev[e].source]++;
          no_faulty_input = no_faulty_input && !faulty[ev[e].source] && !proposed;
          continue;
        }
        if (is_input) continue; /* equal inputs: the votes for them cannot be told apart by value */
        for (int j = 0; j < MP; j++)
          if (bytes_eq(ev[e].value, workload_private_value(&w, ev[e].source, j))) (ev[e].time == 0 ? at_zero : later)[ev[e].source][j]++;
      }
      for (int x = 0; x < M; x++)
        for (int j = 0; j < MP; j++) held_once = held_once && at_zero[x][j] == (x == dst) && later[x][j] == (x != dst);
    }
    w.destroy(w.self);
  }
  T_CHECK("n * (non-faulty inputs + private votes + 1) events at time 0 and n * (n - 1) * private votes later, for every input mode", counts);
  T_CHECK("a private value has the size of an input", sizes);
  T_CHECK("no private value is an input", not_inputs);
  T_CHECK("no two private values are equal, within a node or across nodes", distinct);
  T_CHECK("at time 0 a node holds exactly its own private votes; the spread gives it every other one once", held_once);
  T_CHECK("the input of a faulty node is still valid nowhere, and the votes for inputs come before the proposal", no_faulty_input);
  T_CHECK("a non-faulty node holds the vote for its own input before it handles its proposal", own_proposal_held);

  T_SECTION("one-way derivation: private votes and determinism");
  struct workload a = make_private(INPUTS_RANDOM, 32, M, faulty, 5, MP, spread);
  struct workload b = make_private(INPUTS_RANDOM, 32, M, faulty, 5, MP, spread);
  struct workload c = make_private(INPUTS_RANDOM, 32, M, faulty, 6, MP, spread);
  struct workload d = make_private(INPUTS_RANDOM, 32, M, NULL, 5, MP, spread);
  struct workload plain = make(INPUTS_RANDOM, 32, M, faulty, 5);
  T_CHECK("the same seed gives the same list", same_lists(&a, &b));
  T_CHECK("another seed gives other private values and another list",
          !bytes_eq(workload_private_value(&a, 0, 0), workload_private_value(&c, 0, 0)) && !same_lists(&a, &c));
  bool same_private = true, same_inputs = true;
  for (int i = 0; i < M; i++) {
    same_inputs = same_inputs && bytes_eq(workload_value(&a, i), workload_value(&plain, i));
    for (int j = 0; j < MP; j++) same_private = same_private && bytes_eq(workload_private_value(&a, i, j), workload_private_value(&d, i, j));
  }
  T_CHECK("the faulty flags do not change the private values", same_private);
  T_CHECK("private votes do not change the inputs: they are drawn after them", same_inputs);
  a.destroy(a.self);
  b.destroy(b.self);
  c.destroy(c.self);
  d.destroy(d.self);
  plain.destroy(plain.self);

  T_SECTION("one-way derivation: private votes, edge cases");
  w = make_private(INPUTS_DISTINCT, 8, 1, NULL, 3, 2, spread);
  n = w.initial(w.self, &ev);
  T_CHECK("n = 1: its three votes and its proposal, and no spread", n == 4 && ev[3].kind == P && ev[0].kind == V && ev[1].kind == V && ev[2].kind == V);
  w.destroy(w.self);
  w = make_private(INPUTS_DISTINCT, 8, 3, NULL, 3, 2, 0);
  n = w.initial(w.self, &ev);
  bool all_zero = true;
  for (size_t e = 0; e < n; e++) all_zero = all_zero && ev[e].time == 0;
  T_CHECK("private_spread = 0: the spread follows the proposals at time 0", n == 3 * (3 + 2 + 1) + 3 * 2 * 2 && all_zero && ev[n - 1].kind == V);
  w.destroy(w.self);
  const bool everyone[3] = {true, true, true};
  w = make_private(INPUTS_DISTINCT, 8, 3, everyone, 3, 2, spread);
  T_CHECK_INT("all nodes faulty: no vote for an input, the private votes remain", w.initial(w.self, NULL), 3 * (2 + 1) + 3 * 2 * 2);
  w.destroy(w.self);
  rng_set_one_way(false);
}

/* ---- the spread of the inputs ---- */

struct expect_at {
  sim_time time;
  sim_node node;
  enum input_kind kind;
  sim_node source;
};

/* The list of w is exactly `want`, and every event carries the value of its source. */
static bool list_is_at(const struct workload *w, const struct expect_at *want, size_t n_want) {
  const struct input_event *ev = NULL;
  size_t n = w->initial(w->self, &ev);
  if (n != n_want) {
    printf("    list has %zu events, want %zu\n", n, n_want);
    return false;
  }
  for (size_t k = 0; k < n; k++) {
    if (ev[k].time != want[k].time || ev[k].node != want[k].node || ev[k].kind != want[k].kind || ev[k].source != want[k].source) {
      printf("    event %zu is (%lld, node %d, %s, source %d), want (%lld, node %d, %s, source %d)\n", k, (long long)ev[k].time, ev[k].node,
             input_kind_names[ev[k].kind], ev[k].source, (long long)want[k].time, want[k].node, input_kind_names[want[k].kind],
             want[k].source);
      return false;
    }
    if (!bytes_eq(ev[k].value, workload_value(w, ev[k].source))) {
      printf("    event %zu does not carry the value of node %d\n", k, ev[k].source);
      return false;
    }
  }
  return true;
}

/* Whether lists a and b hold the same events when the times are left out: every (node, kind, source,
 * value) of a is in b as often as in a. Quadratic; the lists of the tests are short. */
static bool same_events_any_time(const struct workload *a, const struct workload *b) {
  const struct input_event *ea = NULL, *eb = NULL;
  size_t na = a->initial(a->self, &ea), nb = b->initial(b->self, &eb);
  if (na != nb) return false;
  for (size_t i = 0; i < na; i++) {
    size_t in_a = 0, in_b = 0;
    for (size_t j = 0; j < na; j++) {
      in_a += ea[j].node == ea[i].node && ea[j].kind == ea[i].kind && ea[j].source == ea[i].source && bytes_eq(ea[j].value, ea[i].value);
      in_b += eb[j].node == ea[i].node && eb[j].kind == ea[i].kind && eb[j].source == ea[i].source && bytes_eq(eb[j].value, ea[i].value);
    }
    if (in_a != in_b) return false;
  }
  return true;
}

/* What node `dst` holds: at time 0 nothing but its proposal and, unless its input is invalid, the valid
 * vote for its own input; at time `at` the valid vote for every other valid input once, and with
 * private votes each of its own private votes once; nothing of another node's private votes before
 * `spread`. `invalid` marks the nodes whose input is valid nowhere (NULL = none). */
static bool holds_own_input_first(const struct workload *w, int n, const bool *invalid, int np, sim_time at, sim_time spread, bool *later) {
  const struct input_event *ev = NULL;
  size_t len = w->initial(w->self, &ev);
  bool zero = true;
  *later = true;
  for (int dst = 0; dst < n; dst++) {
    int proposals = 0, own_at_zero = 0, other_at_zero = 0, private_at_zero = 0, wrong_time = 0, from_invalid = 0;
    int inputs_at[64] = {0}, private_at[64] = {0}, foreign_early = 0;
    for (size_t e = 0; e < len; e++) {
      if (ev[e].node != dst) continue;
      if (ev[e].kind == P) {
        proposals += ev[e].time == 0 && ev[e].source == dst && bytes_eq(ev[e].value, workload_value(w, dst));
        continue;
      }
      bool is_private = false;
      for (int j = 0; j < np && !is_private; j++) is_private = bytes_eq(ev[e].value, workload_private_value(w, ev[e].source, j));
      if (is_private) {
        if (ev[e].source != dst) {
          foreign_early += ev[e].time < spread;
          private_at_zero += ev[e].time == 0;
          continue;
        }
        private_at_zero += ev[e].time == 0;
        for (int j = 0; j < np; j++)
          if (bytes_eq(ev[e].value, workload_private_value(w, dst, j))) private_at[j] += ev[e].time == at;
        wrong_time += ev[e].time != at;
        continue;
      }
      from_invalid += invalid && invalid[ev[e].source];
      if (ev[e].time == 0) {
        own_at_zero += ev[e].source == dst;
        other_at_zero += ev[e].source != dst;
      } else if (ev[e].time == at) {
        inputs_at[ev[e].source]++;
      } else {
        wrong_time++;
      }
    }
    bool dst_invalid = invalid && invalid[dst];
    if (proposals != 1 || own_at_zero != (dst_invalid ? 0 : 1) || other_at_zero || private_at_zero || from_invalid) zero = false;
    if (wrong_time || foreign_early) *later = false;
    for (int src = 0; src < n; src++)
      if (inputs_at[src] != (src != dst && !(invalid && invalid[src]) ? 1 : 0)) *later = false;
    for (int j = 0; j < np; j++)
      if (private_at[j] != 1) *later = false;
  }
  return zero;
}

static bool sorted_by_time(const struct workload *w) {
  const struct input_event *ev = NULL;
  size_t n = w->initial(w->self, &ev);
  for (size_t e = 1; e < n; e++)
    if (ev[e - 1].time > ev[e].time) return false;
  return true;
}

static void test_input_spread(void) {
  const sim_time at = 50006000, spread = 10 * (sim_time)1000000000;

  T_SECTION("workload: spread of the inputs, without private votes");
  const bool one[4] = {false, true, false, false};
  struct workload_params p = {.inputs = INPUTS_DISTINCT, .input_size = 8, .input_spread = at};
  struct workload w = workload_create(&p, 4, one, 1);
  static const struct expect_at all[16] = {
      {0, 0, P, 0},        {0, 1, P, 1},        {0, 2, P, 2},        {0, 3, P, 3},        /* the proposals */
      {0, 0, V, 0},        {0, 2, V, 2},        {0, 3, V, 3},                             /* own inputs; none for the faulty node 1 */
      {50006000, 0, V, 2}, {50006000, 0, V, 3},                                           /* the other inputs, at input_spread */
      {50006000, 1, V, 0}, {50006000, 1, V, 2}, {50006000, 1, V, 3},                      /* the faulty node receives them too */
      {50006000, 2, V, 0}, {50006000, 2, V, 3}, {50006000, 3, V, 0}, {50006000, 3, V, 2},
  };
  T_CHECK("at time 0 the proposals and the valid vote of every non-faulty node for its own input; at input_spread the votes for the other "
          "non-faulty inputs, by receiver and by source",
          list_is_at(&w, all, 16));
  struct workload_params p0 = {.inputs = INPUTS_DISTINCT, .input_size = 8};
  struct workload w0 = workload_create(&p0, 4, one, 1);
  T_CHECK("the same events as with input_spread = 0, only at other times", same_events_any_time(&w, &w0));
  bool all_zero = true;
  const struct input_event *ev = NULL;
  size_t n = w0.initial(w0.self, &ev);
  for (size_t e = 0; e < n; e++) all_zero = all_zero && ev[e].time == 0;
  T_CHECK("input_spread = 0 is the default: every event at time 0", all_zero);
  w.destroy(w.self);
  w0.destroy(w0.self);

  static const enum workload_inputs modes[] = {INPUTS_DISTINCT, INPUTS_RANDOM};
  const bool two[7] = {false, false, true, false, false, true, false};
  bool holds = true, sorted = true, same = true, values = true;
  for (int derivation = 0; derivation < 2; derivation++) {
    rng_set_one_way(derivation == 1);
    for (size_t mi = 0; mi < 2; mi++)
      for (int with_faulty = 0; with_faulty < 2; with_faulty++) {
        struct workload_params q = {.inputs = modes[mi], .input_size = 32, .input_spread = at}, q0 = q;
        q0.input_spread = 0;
        struct workload a = workload_create(&q, 7, with_faulty ? two : NULL, 9), b = workload_create(&q0, 7, with_faulty ? two : NULL, 9);
        bool later = true;
        holds = holds && holds_own_input_first(&a, 7, with_faulty ? two : NULL, 0, at, spread, &later) && later;
        sorted = sorted && sorted_by_time(&a);
        same = same && same_events_any_time(&a, &b);
        for (int i = 0; i < 7; i++) values = values && bytes_eq(workload_value(&a, i), workload_value(&b, i));
        a.destroy(a.self);
        b.destroy(b.self);
      }
  }
  rng_set_one_way(false);
  T_CHECK("n = 7: at time 0 a node holds its proposal and the valid vote for its own input, and nothing else", holds);
  T_CHECK("the list is sorted by time", sorted);
  T_CHECK("the same events as without the spread, for both derivations, with and without faulty nodes", same);
  T_CHECK("the spread changes no input", values);

  T_SECTION("workload: spread of the inputs, with private votes (n = 4, 3 private votes, random inputs)");
  enum { N = 4, NP = 3, LEN = 16 };
  for (int derivation = 0; derivation < 2; derivation++) {
    rng_set_one_way(derivation == 1);
    struct workload_params q = {.inputs = INPUTS_RANDOM, .input_size = LEN, .private_votes = NP, .private_spread = spread, .input_spread = at};
    w = workload_create(&q, N, NULL, 21);
    n = w.initial(w.self, &ev);
    T_CHECK_INT(derivation ? "one-way derivation: as many events as without the spread of the inputs" : "as many events as without the spread of the inputs",
                n, N * (N + NP + 1) + N * (N - 1) * NP);
    /* the values against the generator, as without the spread */
    uint8_t in[N][LEN], priv[N][NP][LEN];
    struct rng r;
    rng_seed(&r, 21);
    for (int i = 0; i < N; i++) {
      if (derivation) rng_value(21, (uint64_t)i, in[i], LEN);
      else rng_fill(&r, in[i], LEN);
    }
    for (int i = 0; i < N; i++)
      for (int j = 0; j < NP; j++) {
        if (derivation) rng_value(21, (uint64_t)(N + i * NP + j), priv[i][j], LEN);
        else rng_fill(&r, priv[i][j], LEN);
      }
    bool values_ok = true;
    for (int i = 0; i < N; i++) {
      values_ok = values_ok && bytes_eq(workload_value(&w, i), bytes_of(in[i], LEN));
      for (int j = 0; j < NP; j++) values_ok = values_ok && bytes_eq(workload_private_value(&w, i, j), bytes_of(priv[i][j], LEN));
    }
    T_CHECK("the inputs and the private values are those of input_spread = 0", values_ok);

    bool zero_ok = true, batch_ok = true, any_moved = false, mixed = false;
    size_t k = 0;
    for (int dst = 0; dst < N; dst++, k += 2)
      zero_ok = zero_ok && ev[k].time == 0 && ev[k].node == dst && ev[k].kind == V && ev[k].source == dst &&
                bytes_eq(ev[k].value, bytes_of(in[dst], LEN)) && ev[k + 1].time == 0 && ev[k + 1].node == dst && ev[k + 1].kind == P &&
                ev[k + 1].source == dst && bytes_eq(ev[k + 1].value, bytes_of(in[dst], LEN));
    T_CHECK("at time 0, per node: the valid vote for its own input, then its proposal", zero_ok);
    for (int dst = 0; dst < N; dst++) {
      int32_t codes[N - 1 + NP];
      int m = 0;
      for (int c = 0; c < N; c++)
        if (c != dst) codes[m++] = c;
      for (int j = 0; j < NP; j++) codes[m++] = N + j;
      struct rng order;
      if (derivation) rng_seed(&order, rng_derive(21, (uint64_t)dst, 200));
      rng_shuffle(derivation ? &order : &r, codes, (size_t)m);
      bool private_seen = false;
      for (int c = 0; c < m; c++, k++) {
        bool shared = codes[c] < N;
        any_moved = any_moved || codes[c] != (c < N - 1 ? c + (c >= dst) : N + (c - (N - 1)));
        mixed = mixed || (shared && private_seen);
        private_seen = private_seen || !shared;
        batch_ok = batch_ok && ev[k].time == at && ev[k].node == dst && ev[k].kind == V && ev[k].source == (shared ? codes[c] : dst) &&
                   bytes_eq(ev[k].value, shared ? bytes_of(in[codes[c]], LEN) : bytes_of(priv[dst][codes[c] - N], LEN));
      }
    }
    T_CHECK("at input_spread, per node: the votes for the other inputs and its private votes, in the order of one shuffle per node", batch_ok);
    T_CHECK("the shuffles do move votes", any_moved);
    T_CHECK("an input follows a private vote somewhere: the position of a vote does not tell its kind", mixed);
    bool spread_ok = true;
    for (int dst = 0; dst < N; dst++)
      for (int owner = 0; owner < N; owner++) {
        if (owner == dst) continue;
        for (int j = 0; j < NP; j++, k++)
          spread_ok = spread_ok && ev[k].time == spread && ev[k].node == dst && ev[k].kind == V && ev[k].source == owner &&
                      bytes_eq(ev[k].value, bytes_of(priv[owner][j], LEN));
      }
    T_CHECK("then the spread of the private votes, unchanged", spread_ok);
    T_CHECK_INT("and the list ends there", k, n);
    T_CHECK("the list is sorted by time", sorted_by_time(&w));
    w.destroy(w.self);
  }
  rng_set_one_way(false);

  T_SECTION("workload: spread of the inputs, with private votes and faulty nodes (n = 7, 25 private votes)");
  enum { M = 7, MP = 25 };
  static const enum workload_inputs all_modes[] = {INPUTS_DISTINCT, INPUTS_RANDOM};
  bool holds_p = true, later_p = true, sorted_p = true, counts_p = true, same_p = true;
  for (int derivation = 0; derivation < 2; derivation++) {
    rng_set_one_way(derivation == 1);
    for (size_t mi = 0; mi < 2; mi++) {
      struct workload_params q = {.inputs = all_modes[mi], .input_size = 32, .private_votes = MP, .private_spread = spread, .input_spread = at};
      struct workload_params q0 = q;
      q0.input_spread = 0;
      struct workload a = workload_create(&q, M, two, 5), b = workload_create(&q0, M, two, 5);
      counts_p = counts_p && a.initial(a.self, NULL) == (size_t)M * (5 + MP + 1) + (size_t)M * (M - 1) * MP;
      bool later = true;
      holds_p = holds_own_input_first(&a, M, two, MP, at, spread, &later) && holds_p;
      later_p = later_p && later;
      sorted_p = sorted_p && sorted_by_time(&a);
      same_p = same_p && same_events_any_time(&a, &b);
      a.destroy(a.self);
      b.destroy(b.self);
    }
  }
  rng_set_one_way(false);
  T_CHECK("as many events as without the spread of the inputs", counts_p);
  T_CHECK("at time 0 a node holds its proposal and the valid vote for its own input: none of its private votes, no other input; a faulty "
          "node holds only its proposal",
          holds_p);
  T_CHECK("at input_spread it receives every other non-faulty input and each of its private votes once; no private vote of another node "
          "before private_spread",
          later_p);
  T_CHECK("the list is sorted by time", sorted_p);
  T_CHECK("the same events as without the spread of the inputs", same_p);

  struct workload_params late = {.inputs = INPUTS_RANDOM, .input_size = 32, .private_votes = 2, .private_spread = at, .input_spread = at};
  w = workload_create(&late, 4, NULL, 3);
  T_CHECK("input_spread = private_spread is allowed, and the list is still sorted", sorted_by_time(&w));
  w.destroy(w.self);
}

/* ---- valid inputs of faulty nodes ---- */

static bool same_lists_exactly(const struct workload *a, const struct workload *b) {
  const struct input_event *ea = NULL, *eb = NULL;
  size_t na = a->initial(a->self, &ea), nb = b->initial(b->self, &eb);
  if (na != nb) return false;
  for (size_t k = 0; k < na; k++)
    if (ea[k].time != eb[k].time || ea[k].node != eb[k].node || ea[k].kind != eb[k].kind || ea[k].source != eb[k].source ||
        !bytes_eq(ea[k].value, eb[k].value))
      return false;
  return true;
}

static void test_faulty_inputs_valid(void) {
  const sim_time at = 50006000, spread = 10 * (sim_time)1000000000;
  T_SECTION("workload: valid inputs of faulty nodes");
  const bool one[4] = {false, true, false, false};
  struct workload_params p = {.inputs = INPUTS_DISTINCT, .input_size = 8, .faulty_inputs_valid = true};
  struct workload w = workload_create(&p, 4, one, 1);
  const struct input_event *ev = NULL;
  size_t n = w.initial(w.self, &ev);
  T_CHECK_INT("n proposals and n * n votes: the input of the faulty node is a valid vote too", n, 4 + 16);
  int for_faulty = 0;
  for (size_t k = 0; k < n; k++) for_faulty += ev[k].kind == V && ev[k].source == 1;
  T_CHECK_INT("every node, the faulty one included, holds a valid vote for the input of the faulty node", for_faulty, 4);
  w.destroy(w.self);

  /* with the option the list does not depend on who is faulty: it is the list of an execution without faulty nodes */
  const bool two[7] = {false, false, true, false, false, true, false};
  bool shared = true, shared_spread = true, private_votes = true, private_spread = true;
  for (int derivation = 0; derivation < 2; derivation++) {
    rng_set_one_way(derivation == 1);
    struct workload_params base[4] = {
        {.inputs = INPUTS_RANDOM, .input_size = 32},
        {.inputs = INPUTS_RANDOM, .input_size = 32, .input_spread = at},
        {.inputs = INPUTS_RANDOM, .input_size = 32, .private_votes = 25, .private_spread = spread},
        {.inputs = INPUTS_RANDOM, .input_size = 32, .private_votes = 25, .private_spread = spread, .input_spread = at},
    };
    bool *flag[4] = {&shared, &shared_spread, &private_votes, &private_spread};
    for (int c = 0; c < 4; c++) {
      struct workload_params valid = base[c];
      valid.faulty_inputs_valid = true;
      struct workload a = workload_create(&valid, 7, two, 13), b = workload_create(&base[c], 7, NULL, 13);
      *flag[c] = *flag[c] && same_lists_exactly(&a, &b);
      a.destroy(a.self);
      b.destroy(b.self);
    }
  }
  rng_set_one_way(false);
  T_CHECK("without private votes: the list of an execution without faulty nodes", shared);
  T_CHECK("with input_spread: the same, so a faulty node holds the valid vote for its own input at time 0", shared_spread);
  T_CHECK("with private votes: the same", private_votes);
  T_CHECK("with private votes and input_spread: the same", private_spread);

  struct workload_params off = {.inputs = INPUTS_DISTINCT, .input_size = 8};
  struct workload a = workload_create(&off, 4, one, 1);
  T_CHECK_INT("the default is off: no vote for the input of the faulty node", a.initial(a.self, NULL), 4 + 12);
  a.destroy(a.self);
}

int main(void) {
  test_distinct();
  test_faulty();
  test_times();
  test_random();
  test_invariants();
  test_determinism();
  test_private();
  test_random_one_way();
  test_private_one_way();
  test_input_spread();
  test_faulty_inputs_valid();
  return T_DONE();
}
