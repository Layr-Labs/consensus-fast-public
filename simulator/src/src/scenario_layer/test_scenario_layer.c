/* The scenario layer as a whole (docs/architecture.md 3.5): the workload driver and the scenario
 * driver together are the environment of an execution: what the nodes are given and when, and what
 * happens to their messages and their CPUs on top of the resource models.
 *
 * Each driver has its own test in its directory. This one checks what the two promise together:
 *   - they are told the same faulty set and treat it consistently;
 *   - the environment of an execution is a function of (master seed, execution number), and each
 *     driver draws from its own stream: changing one driver's options never changes what the other
 *     one draws (contract 8);
 *   - the inputs are all given at time 0, every proposal before every valid vote, whatever the
 *     scenario does; the scenario only delays (contract 3): a datagram never arrives before its
 *     eligible time, and everything is released;
 *   - inputs are not messages: a partition delays datagrams, never proposals or valid votes. */
#include "common/rng.h"
#include "common/test_util.h"
#include "common/util.h"
#include "scenario_layer/scenario/scenario.h"
#include "scenario_layer/workload/workload.h"

#define MS 1000000LL

/* A summary of what a workload gives: enough to compare two instances. */
static uint64_t workload_fingerprint(const struct workload *w) {
  const struct input_event *in;
  size_t n = w->initial(w->self, &in);
  uint64_t h = 1469598103934665603ULL;
  for (size_t k = 0; k < n; k++) {
    uint64_t parts[4] = {(uint64_t)in[k].time, (uint64_t)in[k].node, (uint64_t)in[k].kind, (uint64_t)in[k].source};
    for (int p = 0; p < 4; p++) h = (h ^ parts[p]) * 1099511628211ULL;
    for (size_t b = 0; b < in[k].value.len; b++) h = (h ^ in[k].value.ptr[b]) * 1099511628211ULL;
  }
  return h;
}

static unsigned held_mask(const struct scenario *s, int n) {
  unsigned m = 0;
  for (sim_node i = 0; i < n; i++)
    if (scenario_holds(s, i)) m |= 1u << i;
  return m;
}

static void test_one_faulty_set(void) {
  T_SECTION("scenario layer: one faulty set for both drivers");
  enum { N = 7 };
  bool faulty[N] = {false, false, true, false, false, true, false};
  struct workload_params wp = {.inputs = INPUTS_RANDOM, .input_size = 64};
  struct scenario_params sp = {.hold = {.enabled = true, .frac = 1.0, .parity = HOLD_ANY, .delay = 1000 * MS}};
  struct workload w = workload_create(&wp, N, faulty, 11);
  struct scenario s = scenario_create(&sp, N, faulty, 12);
  const struct input_event *in;
  size_t n = w.initial(w.self, &in);
  int proposals = 0, votes_from_faulty = 0, votes_to_faulty = 0, votes = 0;
  for (size_t k = 0; k < n; k++) {
    if (in[k].kind == IN_PROPOSE) {
      proposals++;
    } else {
      votes++;
      votes_from_faulty += faulty[in[k].source];
      votes_to_faulty += faulty[in[k].node];
    }
  }
  T_CHECK_INT("every node is given an input, the faulty ones too", proposals, N);
  T_CHECK_INT("the inputs of the five non-faulty nodes are valid at all seven nodes", votes, 5 * N);
  T_CHECK_INT("the input of a faulty node is valid nowhere", votes_from_faulty, 0);
  T_CHECK_INT("faulty nodes receive the same valid votes", votes_to_faulty, 2 * 5);
  T_CHECK_INT("with a hold fraction of 1 exactly the non-faulty senders are held", held_mask(&s, N), 0x5b /* 1011011: all but 2 and 5 */);
  /* a held sender's datagram is delayed, a faulty sender's is not */
  T_CHECK_INT("a datagram of a non-faulty sender is held for the policy's delay", s.schedule(s.self, 0, 0, 1, 0, 50 * MS), 1050 * MS);
  T_CHECK_INT("a datagram of a faulty sender is not", s.schedule(s.self, 0, 2, 1, 1, 50 * MS), 50 * MS);
  w.destroy(w.self);
  s.destroy(s.self);
}

static void test_streams(void) {
  T_SECTION("scenario layer: the environment is a function of (seed, execution), one stream per driver");
  enum { N = 10 };
  struct workload_params wp = {.inputs = INPUTS_RANDOM, .input_size = 32};
  struct scenario_params hold = {.hold = {.enabled = true, .frac = 0.5, .parity = HOLD_ODD, .delay = 500 * MS}};
  struct scenario_params none = {0};
  uint64_t master = 42;
  uint64_t fp[4];
  unsigned held[4];
  for (int run = 0; run < 4; run++) {
    struct workload w = workload_create(&wp, N, NULL, rng_derive(master, (uint64_t)run, STREAM_WORKLOAD));
    struct scenario s = scenario_create(&hold, N, NULL, rng_derive(master, (uint64_t)run, STREAM_SCENARIO));
    fp[run] = workload_fingerprint(&w);
    held[run] = held_mask(&s, N);
    w.destroy(w.self);
    s.destroy(s.self);
  }
  /* the same execution again */
  struct workload w0 = workload_create(&wp, N, NULL, rng_derive(master, 0, STREAM_WORKLOAD));
  struct scenario s0 = scenario_create(&hold, N, NULL, rng_derive(master, 0, STREAM_SCENARIO));
  T_CHECK("the same seed and execution number give the same inputs and held senders", workload_fingerprint(&w0) == fp[0] && held_mask(&s0, N) == held[0]);
  T_CHECK("other executions have other inputs", fp[0] != fp[1] && fp[1] != fp[2] && fp[2] != fp[3]);
  T_CHECK("and other held senders", !(held[0] == held[1] && held[1] == held[2] && held[2] == held[3]));
  s0.destroy(s0.self);
  /* switching the hold policy off draws nothing from the scenario stream and cannot reach the workload's */
  struct scenario s1 = scenario_create(&none, N, NULL, rng_derive(master, 0, STREAM_SCENARIO));
  struct workload w1 = workload_create(&wp, N, NULL, rng_derive(master, 0, STREAM_WORKLOAD));
  T_CHECK("a scenario option does not change what the workload draws", workload_fingerprint(&w1) == fp[0] && held_mask(&s1, N) == 0);
  /* and a workload option does not change the held senders */
  struct workload_params wp2 = wp;
  wp2.inputs = INPUTS_DISTINCT;
  struct workload w2 = workload_create(&wp2, N, NULL, rng_derive(master, 0, STREAM_WORKLOAD));
  struct scenario s2 = scenario_create(&hold, N, NULL, rng_derive(master, 0, STREAM_SCENARIO));
  T_CHECK("a workload option does not change what the scenario draws", held_mask(&s2, N) == held[0] && workload_fingerprint(&w2) != fp[0]);
  T_CHECK("the two streams of one execution are different streams", rng_derive(master, 0, STREAM_WORKLOAD) != rng_derive(master, 0, STREAM_SCENARIO));
  w0.destroy(w0.self);
  w1.destroy(w1.self);
  w2.destroy(w2.self);
  s1.destroy(s1.self);
  s2.destroy(s2.self);
}

static void test_only_delays(void) {
  T_SECTION("scenario layer: the environment only delays, and releases everything");
  enum { N = 7 };
  bool faulty[N] = {false, false, false, false, false, false, true};
  int group[N] = {0, 0, 0, 1, 1, 1, 1};
  struct scenario_window win[3] = {
      {.kind = WIN_SPIKE, .from = 0, .to = 1000 * MS, .delta = 30 * MS, .links = LINKS_ALL},
      {.kind = WIN_PARTITION, .from = 200 * MS, .to = 600 * MS, .group = group},
      {.kind = WIN_SLOW, .from = 0, .to = 300 * MS, .node = 4, .factor = 0.25},
  };
  struct scenario_params sp = {.windows = win, .n_windows = 3, .fifo = true, .hold = {.enabled = true, .frac = 0.5, .parity = HOLD_ODD, .delay = 2000 * MS}};
  struct workload_params wp = {.inputs = INPUTS_DISTINCT, .input_size = 512};
  struct workload w = workload_create(&wp, N, faulty, 5);
  struct scenario s = scenario_create(&sp, N, faulty, 6);

  /* inputs: the spike, the partition, the slow node and the hold policy of this scenario touch none */
  const struct input_event *in;
  size_t n = w.initial(w.self, &in);
  bool at_zero = true, proposals_first = true;
  int proposals = 0, votes = 0;
  for (size_t k = 0; k < n; k++) {
    if (in[k].time != 0) at_zero = false;
    /* every proposal comes before every valid vote */
    if (k && in[k].kind == IN_PROPOSE && in[k - 1].kind == IN_VALID_VOTE) proposals_first = false;
    proposals += in[k].kind == IN_PROPOSE;
    votes += in[k].kind == IN_VALID_VOTE;
  }
  T_CHECK("every input is given at time 0, whatever windows and holds the scenario has", at_zero);
  T_CHECK("every proposal comes before every valid vote", proposals_first);
  T_CHECK("seven proposals, and the six non-faulty inputs valid at all seven nodes", proposals == N && votes == 6 * N);

  /* datagrams: 20000 sends at random times, in time order */
  struct rng g;
  rng_seed(&g, 99);
  sim_time last[N][N];
  memset(last, 0, sizeof last);
  bool not_early = true, released = true, fifo = true;
  sim_time now = 0;
  for (uint64_t seq = 0; seq < 20000; seq++) {
    now += (sim_time)rng_below(&g, 100000); /* up to 0.1 ms between sends: 1 s in all */
    sim_node src = (sim_node)rng_below(&g, N), dst = (sim_node)rng_below(&g, N);
    if (src == dst) continue;
    sim_time eligible = now + 50 * MS + (sim_time)rng_below(&g, 5 * MS);
    sim_time arrive = s.schedule(s.self, now, src, dst, seq, eligible);
    if (arrive < eligible) not_early = false;
    /* the latest this datagram may be: spike, then the end of the partition, then the hold; or right
     * behind the datagram in front of it on the same link */
    sim_time bound = eligible + 30 * MS;
    if (bound < 600 * MS) bound = 600 * MS;
    bound += 2000 * MS;
    if (bound < last[src][dst]) bound = last[src][dst];
    if (arrive > bound) released = false;
    if (arrive < last[src][dst]) fifo = false;
    last[src][dst] = arrive;
  }
  T_CHECK("no datagram arrives before its eligible time", not_early);
  T_CHECK("every datagram is released within the bound of the scenario's options", released);
  T_CHECK("with FIFO links arrivals on a link never go back", fifo);
  T_CHECK("the faulty sender is not held", !scenario_holds(&s, 6));
  T_CHECK("a slow window divides the speed only inside it", s.speed(s.self, 100 * MS, 4) == 0.25 && s.speed(s.self, 300 * MS, 4) == 1.0 && s.speed(s.self, 100 * MS, 3) == 1.0);
  w.destroy(w.self);
  s.destroy(s.self);
}

static void test_inputs_are_not_messages(void) {
  T_SECTION("scenario layer: inputs are not messages");
  enum { N = 4 };
  int group[N] = {0, 0, 1, 1};
  struct scenario_window win[1] = {{.kind = WIN_PARTITION, .from = 0, .to = 500 * MS, .group = group}};
  struct scenario_params sp = {.windows = win, .n_windows = 1};
  struct workload_params wp = {.inputs = INPUTS_DISTINCT, .input_size = 16};
  struct workload w = workload_create(&wp, N, NULL, 1);
  struct scenario s = scenario_create(&sp, N, NULL, 2);
  const struct input_event *in;
  size_t n = w.initial(w.self, &in);
  sim_time vote_0_at_2 = SIM_TIME_NEVER;
  int proposals_at_0 = 0;
  for (size_t k = 0; k < n; k++) {
    if (in[k].kind == IN_VALID_VOTE && in[k].node == 2 && in[k].source == 0) vote_0_at_2 = in[k].time;
    if (in[k].kind == IN_PROPOSE && in[k].time == 0) proposals_at_0++;
  }
  T_CHECK_INT("all four nodes propose at time 0, on both sides of the partition", proposals_at_0, 4);
  T_CHECK_INT("the valid vote for node 0's input reaches node 2 at time 0, across the partition", vote_0_at_2, 0);
  T_CHECK_INT("a datagram from node 0 to node 2 waits for the end of the partition", s.schedule(s.self, 0, 0, 2, 0, 50 * MS), 500 * MS);
  T_CHECK_INT("a datagram inside a group does not", s.schedule(s.self, 0, 0, 1, 1, 50 * MS), 50 * MS);
  T_CHECK_INT("a datagram sent after the partition does not either", s.schedule(s.self, 500 * MS, 0, 2, 2, 550 * MS), 550 * MS);
  struct bytes v0 = workload_value(&w, 0), v2 = workload_value(&w, 2);
  uint8_t want[16];
  sim_distinct_value(2, want, 16);
  T_CHECK("the values are the distinct values of the nodes", v0.len == 16 && v2.len == 16 && memcmp(v2.ptr, want, 16) == 0 && memcmp(v0.ptr, v2.ptr, 16) != 0);
  w.destroy(w.self);
  s.destroy(s.self);
}

int main(void) {
  test_one_faulty_set();
  test_streams();
  test_only_delays();
  test_inputs_are_not_messages();
  return T_DONE();
}
