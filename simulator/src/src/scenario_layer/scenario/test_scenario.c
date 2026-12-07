/* Tests of the scenario driver: delay spikes, partitions, the order of the windows, the hold policy,
 * per-link FIFO, CPU speed factors, and the contract that an arrival is never before the eligible time.
 *
 * The held senders written here as literals were computed with an independent implementation of the
 * generator of common/rng.h, following the documented rule: for node 0 .. n-1, one rng_unit per
 * non-faulty node, held iff the draw is below `frac`. */
#include "scenario_layer/scenario/scenario.h"

#include "common/rng.h"
#include "common/test_util.h"

static struct scenario_window spike(sim_time from, sim_time to, sim_time delta, enum scenario_links links, sim_node party,
                                    sim_node *pairs, size_t n_pairs) {
  struct scenario_window w = {.kind = WIN_SPIKE, .from = from, .to = to, .delta = delta, .links = links, .party = party, .pairs = pairs, .n_pairs = n_pairs};
  return w;
}

static struct scenario_window partition(sim_time from, sim_time to, int *group) {
  struct scenario_window w = {.kind = WIN_PARTITION, .from = from, .to = to, .group = group};
  return w;
}

static struct scenario_window slow(sim_time from, sim_time to, sim_node node, double factor) {
  struct scenario_window w = {.kind = WIN_SLOW, .from = from, .to = to, .node = node, .factor = factor};
  return w;
}

static struct scenario make(struct scenario_window *windows, size_t n_windows, bool fifo, const struct scenario_hold *hold,
                            double *cpu_speed, int n, const bool *faulty, uint64_t seed) {
  struct scenario_params p = {.windows = windows, .n_windows = n_windows, .fifo = fifo, .cpu_speed = cpu_speed};
  if (hold) p.hold = *hold;
  return scenario_create(&p, n, faulty, seed);
}

/* schedule with the arguments in reading order */
static sim_time at(struct scenario *s, sim_time now, sim_node src, sim_node dst, uint64_t seq, sim_time eligible) {
  return s->schedule(s->self, now, src, dst, seq, eligible);
}

/* The set of held senders as a bit mask. */
static uint64_t held_mask(const struct scenario *s, int n) {
  uint64_t m = 0;
  for (int i = 0; i < n; i++)
    if (scenario_holds(s, i)) m |= (uint64_t)1 << i;
  return m;
}

static void test_plain(void) {
  T_SECTION("scenario: no condition");
  struct scenario s = make(NULL, 0, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("arrival = eligible", at(&s, 0, 0, 1, 1, 500), 500);
  T_CHECK_INT("arrival = eligible, also at time 0", at(&s, 0, 2, 3, 2, 0), 0);
  T_CHECK_INT("without FIFO an earlier eligible time on the same link is kept", at(&s, 1, 0, 1, 3, 400), 400);
  T_CHECK_NEAR("speed factor 1", s.speed(s.self, 0, 0), 1.0, 0);
  T_CHECK_NEAR("speed factor 1 at any time, for any node", s.speed(s.self, 5 * SIM_NS_PER_S, 3), 1.0, 0);
  T_CHECK("no sender is held", held_mask(&s, 4) == 0);
  s.destroy(s.self);
}

static void test_spike(void) {
  T_SECTION("scenario: delay spike on the links of one node");
  struct scenario_window w1[1] = {spike(100, 200, 50, LINKS_PARTY, 2, NULL, 0)};
  struct scenario s = make(w1, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("inside the window, to the node: + delta", at(&s, 150, 0, 2, 1, 300), 350);
  T_CHECK_INT("inside the window, from the node: + delta", at(&s, 150, 2, 1, 2, 300), 350);
  T_CHECK_INT("inside the window, another link: unchanged", at(&s, 150, 0, 1, 3, 300), 300);
  T_CHECK_INT("the window starts at `from` (inclusive)", at(&s, 100, 0, 2, 4, 300), 350);
  T_CHECK_INT("last instant of the window", at(&s, 199, 0, 2, 5, 300), 350);
  T_CHECK_INT("the window ends at `to` (exclusive)", at(&s, 200, 0, 2, 6, 300), 300);
  T_CHECK_INT("before the window", at(&s, 99, 0, 2, 7, 300), 300);
  T_CHECK_INT("after the window", at(&s, 250, 0, 2, 8, 300), 300);
  T_CHECK_INT("the send time decides, not the eligible time: sent inside, eligible after", at(&s, 150, 0, 2, 9, 1000), 1050);
  T_CHECK_INT("the send time decides: sent before, eligible inside", at(&s, 50, 0, 2, 10, 150), 150);
  s.destroy(s.self);

  T_SECTION("scenario: delay spike on all links and on listed pairs");
  struct scenario_window w2[1] = {spike(0, 1000, 7, LINKS_ALL, 0, NULL, 0)};
  s = make(w2, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK("all: every link gets the delay", at(&s, 5, 0, 1, 1, 100) == 107 && at(&s, 5, 3, 2, 2, 100) == 107 && at(&s, 5, 1, 3, 3, 100) == 107);
  s.destroy(s.self);
  sim_node pairs[4] = {0, 1, 3, 2};
  struct scenario_window w3[1] = {spike(0, 1000, 7, LINKS_PAIRS, 0, pairs, 2)};
  s = make(w3, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("pairs: 0 -> 1", at(&s, 5, 0, 1, 1, 100), 107);
  T_CHECK_INT("pairs: 1 -> 0, both directions of a pair", at(&s, 5, 1, 0, 2, 100), 107);
  T_CHECK_INT("pairs: 2 -> 3, the pair was written 3-2", at(&s, 5, 2, 3, 3, 100), 107);
  T_CHECK_INT("pairs: 3 -> 2", at(&s, 5, 3, 2, 4, 100), 107);
  T_CHECK_INT("pairs: 0 -> 2 is not listed", at(&s, 5, 0, 2, 5, 100), 100);
  T_CHECK_INT("pairs: 1 -> 3 is not listed", at(&s, 5, 1, 3, 6, 100), 100);
  T_CHECK_INT("pairs: 3 -> 0 is not listed", at(&s, 5, 3, 0, 7, 100), 100);
  s.destroy(s.self);
  struct scenario_window w4[1] = {spike(0, 1000, 7, LINKS_PAIRS, 0, NULL, 0)};
  s = make(w4, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("an empty pair list selects no link", at(&s, 5, 0, 1, 1, 100), 100);
  s.destroy(s.self);

  T_SECTION("scenario: overlapping spikes add up");
  struct scenario_window w5[2] = {spike(100, 200, 50, LINKS_ALL, 0, NULL, 0), spike(150, 300, 20, LINKS_PARTY, 1, NULL, 0)};
  s = make(w5, 2, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("both windows active, link selected by both", at(&s, 160, 0, 1, 1, 1000), 1070);
  T_CHECK_INT("only the first window active", at(&s, 120, 0, 1, 2, 1000), 1050);
  T_CHECK_INT("only the second window active", at(&s, 250, 0, 1, 3, 1000), 1020);
  T_CHECK_INT("both active, link selected by the first only", at(&s, 160, 2, 3, 4, 1000), 1050);
  T_CHECK_INT("no window active", at(&s, 300, 0, 1, 5, 1000), 1000);
  s.destroy(s.self);
}

static void test_partition(void) {
  T_SECTION("scenario: partition");
  int two[4] = {0, 0, 1, 1};
  struct scenario_window w1[1] = {partition(100, 1000, two)};
  struct scenario s = make(w1, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("across the groups: held until the window ends", at(&s, 150, 0, 2, 1, 300), 1000);
  T_CHECK_INT("across the groups, other direction", at(&s, 150, 3, 1, 2, 300), 1000);
  T_CHECK_INT("inside group 0: unchanged", at(&s, 150, 0, 1, 3, 300), 300);
  T_CHECK_INT("inside group 1: unchanged", at(&s, 150, 2, 3, 4, 300), 300);
  T_CHECK_INT("already eligible after the end: unchanged", at(&s, 150, 0, 2, 5, 1500), 1500);
  T_CHECK_INT("eligible exactly at the end: unchanged", at(&s, 150, 0, 2, 6, 1000), 1000);
  T_CHECK_INT("sent before the window: unchanged", at(&s, 99, 0, 2, 7, 300), 300);
  T_CHECK_INT("sent when the window has ended: unchanged", at(&s, 1000, 0, 2, 8, 1100), 1100);
  T_CHECK_INT("sent at the first instant of the window: held", at(&s, 100, 1, 3, 9, 300), 1000);
  s.destroy(s.self);

  int three[4] = {0, 1, 2, 0};
  struct scenario_window w2[1] = {partition(0, 500, three)};
  s = make(w2, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("three groups: 0 and 3 are together", at(&s, 10, 0, 3, 1, 20), 20);
  T_CHECK_INT("three groups: 0 -> 1 is cut", at(&s, 10, 0, 1, 2, 20), 500);
  T_CHECK_INT("three groups: 1 -> 2 is cut", at(&s, 10, 1, 2, 3, 20), 500);
  T_CHECK_INT("three groups: 2 -> 3 is cut", at(&s, 10, 2, 3, 4, 20), 500);
  s.destroy(s.self);

  T_SECTION("scenario: the windows are applied in the order of the list");
  struct scenario_window sp[2] = {spike(0, 1000, 50, LINKS_ALL, 0, NULL, 0), partition(0, 1000, two)};
  s = make(sp, 2, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("spike, then partition: max(300 + 50, 1000)", at(&s, 10, 0, 2, 1, 300), 1000);
  T_CHECK_INT("spike, then partition: max(980 + 50, 1000)", at(&s, 10, 0, 2, 2, 980), 1030);
  T_CHECK_INT("spike, then partition, same group: 300 + 50", at(&s, 10, 0, 1, 3, 300), 350);
  s.destroy(s.self);
  struct scenario_window ps[2] = {partition(0, 1000, two), spike(0, 1000, 50, LINKS_ALL, 0, NULL, 0)};
  s = make(ps, 2, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("partition, then spike: max(300, 1000) + 50", at(&s, 10, 0, 2, 1, 300), 1050);
  T_CHECK_INT("partition, then spike: max(980, 1000) + 50", at(&s, 10, 0, 2, 2, 980), 1050);
  s.destroy(s.self);

  /* two partitions in a row: the later end wins */
  int other[4] = {0, 1, 0, 1};
  struct scenario_window pp[2] = {partition(0, 1000, two), partition(0, 3000, other)};
  s = make(pp, 2, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("cut by both partitions: the later end", at(&s, 10, 0, 3, 1, 300), 3000);
  T_CHECK_INT("cut by the first only", at(&s, 10, 0, 2, 2, 300), 1000);
  T_CHECK_INT("cut by the second only", at(&s, 10, 0, 1, 3, 300), 3000);
  s.destroy(s.self);
}

static void test_hold(void) {
  T_SECTION("scenario: hold policy");
  const bool faulty[4] = {false, false, false, true};
  struct scenario_hold odd = {.enabled = true, .frac = 1.0, .parity = HOLD_ODD, .delay = 5000};
  struct scenario s = make(NULL, 0, false, &odd, NULL, 4, faulty, 1);
  T_CHECK("frac = 1: every non-faulty sender is held, the faulty one is not", held_mask(&s, 4) == 0x7);
  T_CHECK_INT("odd: datagram 1 of a held sender is delayed", at(&s, 0, 0, 1, 1, 100), 5100);
  T_CHECK_INT("odd: datagram 2 is not", at(&s, 0, 0, 1, 2, 100), 100);
  T_CHECK_INT("odd: a faulty sender is exempt", at(&s, 0, 3, 1, 3, 100), 100);
  T_CHECK_INT("odd: another held sender", at(&s, 0, 1, 0, 7, 100), 5100);
  T_CHECK_INT("odd: the largest counter value is odd", at(&s, 0, 2, 0, UINT64_MAX, 100), 5100);
  T_CHECK_INT("odd: 2^63 is even", at(&s, 0, 2, 0, (uint64_t)1 << 63, 100), 100);
  s.destroy(s.self);

  struct scenario_hold even = {.enabled = true, .frac = 1.0, .parity = HOLD_EVEN, .delay = 5000};
  s = make(NULL, 0, false, &even, NULL, 4, faulty, 1);
  T_CHECK_INT("even: datagram 2 is delayed", at(&s, 0, 0, 1, 2, 100), 5100);
  T_CHECK_INT("even: datagram 0 is delayed", at(&s, 0, 0, 1, 0, 100), 5100);
  T_CHECK_INT("even: datagram 1 is not", at(&s, 0, 0, 1, 1, 100), 100);
  s.destroy(s.self);

  struct scenario_hold any = {.enabled = true, .frac = 1.0, .parity = HOLD_ANY, .delay = 5000};
  s = make(NULL, 0, false, &any, NULL, 4, faulty, 1);
  T_CHECK("any: every datagram of a held sender is delayed", at(&s, 0, 0, 1, 1, 100) == 5100 && at(&s, 0, 0, 1, 2, 100) == 5100);
  T_CHECK_INT("any: a faulty sender is still exempt", at(&s, 0, 3, 1, 3, 100), 100);
  s.destroy(s.self);

  struct scenario_hold off = {.enabled = false, .frac = 1.0, .parity = HOLD_ANY, .delay = 5000};
  s = make(NULL, 0, false, &off, NULL, 4, NULL, 1);
  T_CHECK("disabled: nobody is held, whatever frac says", held_mask(&s, 4) == 0);
  T_CHECK_INT("disabled: no delay", at(&s, 0, 0, 1, 1, 100), 100);
  s.destroy(s.self);

  struct scenario_hold nobody = {.enabled = true, .frac = 0.0, .parity = HOLD_ANY, .delay = 5000};
  s = make(NULL, 0, false, &nobody, NULL, 4, NULL, 1);
  T_CHECK("frac = 0: nobody is held", held_mask(&s, 4) == 0 && at(&s, 0, 0, 1, 1, 100) == 100);
  s.destroy(s.self);

  struct scenario_hold free_hold = {.enabled = true, .frac = 1.0, .parity = HOLD_ANY, .delay = 0};
  s = make(NULL, 0, false, &free_hold, NULL, 4, NULL, 1);
  T_CHECK("delay = 0: held senders are selected but nothing is delayed", held_mask(&s, 4) == 0xf && at(&s, 0, 0, 1, 1, 100) == 100);
  s.destroy(s.self);

  T_SECTION("scenario: the held senders are drawn from the scenario stream");
  struct scenario_hold half = {.enabled = true, .frac = 0.5, .parity = HOLD_ANY, .delay = 1000};
  s = make(NULL, 0, false, &half, NULL, 8, NULL, 1);
  T_CHECK("seed 1, n = 8, frac 0.5: nodes 3, 5, 6, 7", held_mask(&s, 8) == 0xe8);
  T_CHECK("a held sender is delayed, another is not", at(&s, 0, 3, 0, 1, 100) == 1100 && at(&s, 0, 0, 3, 2, 100) == 100);
  s.destroy(s.self);
  const bool f03[8] = {true, false, false, true, false, false, false, false};
  s = make(NULL, 0, false, &half, NULL, 8, f03, 1);
  T_CHECK("same seed with nodes 0 and 3 faulty: they take no draw, nodes 5 and 7 are held", held_mask(&s, 8) == 0xa0);
  s.destroy(s.self);
  const bool f27[10] = {false, false, true, false, false, false, false, true, false, false};
  struct scenario_hold third = {.enabled = true, .frac = 0.3, .parity = HOLD_ODD, .delay = 1000};
  s = make(NULL, 0, false, &third, NULL, 10, f27, 9);
  T_CHECK("seed 9, n = 10, frac 0.3, nodes 2 and 7 faulty: nodes 0, 1, 3", held_mask(&s, 10) == 0x0b);
  s.destroy(s.self);
  struct scenario_hold quarter = {.enabled = true, .frac = 0.25, .parity = HOLD_ODD, .delay = 1000};
  s = make(NULL, 0, false, &quarter, NULL, 16, NULL, 42);
  T_CHECK("seed 42, n = 16, frac 0.25: node 0 only", held_mask(&s, 16) == 0x1);
  s.destroy(s.self);

  /* the same rule replayed with the generator, on a larger instance */
  enum { N = 64 };
  bool fl[N] = {false};
  for (int i = 0; i < N; i += 5) fl[i] = true;
  s = make(NULL, 0, false, &half, NULL, N, fl, 777);
  struct rng r;
  rng_seed(&r, 777);
  bool rule = true;
  int n_held = 0;
  for (int i = 0; i < N; i++) {
    bool want = fl[i] ? false : rng_unit(&r) < 0.5;
    rule = rule && scenario_holds(&s, i) == want;
    n_held += scenario_holds(&s, i);
  }
  T_CHECK("n = 64: one draw per non-faulty node in node order, none for faulty nodes", rule);
  T_CHECK("n = 64, frac 0.5: some senders are held and some are not", n_held > 10 && n_held < 41);
  struct scenario s2 = make(NULL, 0, false, &half, NULL, N, fl, 777), s3 = make(NULL, 0, false, &half, NULL, N, fl, 778);
  T_CHECK("the same seed selects the same senders", held_mask(&s, N) == held_mask(&s2, N));
  T_CHECK("another seed selects other senders", held_mask(&s, N) != held_mask(&s3, N));
  s.destroy(s.self);
  s2.destroy(s2.self);
  s3.destroy(s3.self);

  T_SECTION("scenario: the hold delay is added after the windows");
  int two[4] = {0, 0, 1, 1};
  struct scenario_window w[2] = {spike(0, 2000, 50, LINKS_ALL, 0, NULL, 0), partition(100, 1000, two)};
  s = make(w, 2, false, &odd, NULL, 4, NULL, 1);
  T_CHECK_INT("spike, partition, hold: max(300 + 50, 1000) + 5000", at(&s, 150, 0, 2, 1, 300), 6000);
  T_CHECK_INT("same datagram with an even counter: no hold", at(&s, 150, 0, 2, 2, 300), 1000);
  T_CHECK_INT("spike and hold, no partition: 300 + 50 + 5000", at(&s, 150, 0, 1, 3, 300), 5350);
  s.destroy(s.self);
}

static void test_fifo(void) {
  T_SECTION("scenario: per-link FIFO");
  struct scenario s = make(NULL, 0, true, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("first datagram on 0 -> 1", at(&s, 0, 0, 1, 1, 900), 900);
  T_CHECK_INT("a later datagram never overtakes it", at(&s, 1, 0, 1, 2, 500), 900);
  T_CHECK_INT("another destination is another link", at(&s, 2, 0, 2, 3, 500), 500);
  T_CHECK_INT("the reverse direction is another link", at(&s, 3, 1, 0, 4, 100), 100);
  T_CHECK_INT("a datagram that is eligible later keeps its time", at(&s, 4, 0, 1, 5, 950), 950);
  T_CHECK_INT("and becomes the new floor of the link", at(&s, 5, 0, 1, 6, 940), 950);
  s.destroy(s.self);

  s = make(NULL, 0, false, NULL, NULL, 4, NULL, 1);
  T_CHECK("without FIFO a later datagram may overtake", at(&s, 0, 0, 1, 1, 900) == 900 && at(&s, 1, 0, 1, 2, 500) == 500);
  s.destroy(s.self);

  T_SECTION("scenario: FIFO is applied last");
  struct scenario_hold odd = {.enabled = true, .frac = 1.0, .parity = HOLD_ODD, .delay = 5000};
  s = make(NULL, 0, true, &odd, NULL, 4, NULL, 1);
  T_CHECK_INT("a held datagram", at(&s, 0, 0, 1, 1, 100), 5100);
  T_CHECK_INT("the next datagram of the link is not held but waits behind it", at(&s, 1, 0, 1, 2, 200), 5100);
  T_CHECK_INT("a datagram on another link of the same sender does not wait", at(&s, 2, 0, 2, 4, 200), 200);
  s.destroy(s.self);

  int two[4] = {0, 0, 1, 1};
  struct scenario_window w[1] = {partition(100, 1000, two)};
  s = make(w, 1, true, NULL, NULL, 4, NULL, 1);
  T_CHECK_INT("partition: first held datagram released at the end", at(&s, 150, 0, 2, 1, 300), 1000);
  T_CHECK_INT("partition: second held datagram released at the end, in order", at(&s, 160, 0, 2, 2, 400), 1000);
  T_CHECK_INT("partition: a datagram already eligible after the end keeps its time", at(&s, 170, 0, 2, 3, 1200), 1200);
  T_CHECK_INT("partition: the next held datagram waits behind it instead of leaving at the end", at(&s, 180, 0, 2, 4, 500), 1200);
  T_CHECK_INT("after the partition: normal arrival", at(&s, 1001, 0, 2, 5, 1210), 1210);
  s.destroy(s.self);
}

static void test_speed(void) {
  T_SECTION("scenario: CPU speed factors");
  double cpu[4] = {1.0, 0.25, 2.0, 1.0};
  struct scenario_window w1[1] = {slow(100, 200, 2, 0.5)};
  struct scenario s = make(w1, 1, false, NULL, cpu, 4, NULL, 1);
  T_CHECK_NEAR("inside the window: static factor * window factor", s.speed(s.self, 150, 2), 1.0, 1e-12);
  T_CHECK_NEAR("before the window: static factor", s.speed(s.self, 50, 2), 2.0, 1e-12);
  T_CHECK_NEAR("at `from`: inside", s.speed(s.self, 100, 2), 1.0, 1e-12);
  T_CHECK_NEAR("at `to`: outside", s.speed(s.self, 200, 2), 2.0, 1e-12);
  T_CHECK_NEAR("a static factor below 1", s.speed(s.self, 0, 1), 0.25, 1e-12);
  T_CHECK_NEAR("the window of node 2 does not slow node 1", s.speed(s.self, 150, 1), 0.25, 1e-12);
  T_CHECK_NEAR("a node without any factor", s.speed(s.self, 150, 0), 1.0, 1e-12);
  T_CHECK_INT("a slow window does not touch the network", at(&s, 150, 2, 0, 1, 300), 300);
  s.destroy(s.self);

  struct scenario_window w2[3] = {slow(100, 200, 2, 0.5), slow(150, 300, 2, 0.5), slow(0, 1000, 3, 3.0)};
  s = make(w2, 3, false, NULL, cpu, 4, NULL, 1);
  T_CHECK_NEAR("two active windows multiply: 2.0 * 0.5 * 0.5", s.speed(s.self, 160, 2), 0.5, 1e-12);
  T_CHECK_NEAR("only the first: 2.0 * 0.5", s.speed(s.self, 120, 2), 1.0, 1e-12);
  T_CHECK_NEAR("only the second: 2.0 * 0.5", s.speed(s.self, 250, 2), 1.0, 1e-12);
  T_CHECK_NEAR("none: 2.0", s.speed(s.self, 300, 2), 2.0, 1e-12);
  T_CHECK_NEAR("a window may also speed a node up", s.speed(s.self, 500, 3), 3.0, 1e-12);
  s.destroy(s.self);

  s = make(w1, 1, false, NULL, NULL, 4, NULL, 1);
  T_CHECK_NEAR("no static factors: the window factor alone", s.speed(s.self, 150, 2), 0.5, 1e-12);
  T_CHECK_NEAR("no static factors, outside the window", s.speed(s.self, 250, 2), 1.0, 1e-12);
  s.destroy(s.self);

  int two[4] = {0, 0, 1, 1};
  struct scenario_window w3[2] = {spike(0, 1000, 50, LINKS_ALL, 0, NULL, 0), partition(0, 1000, two)};
  s = make(w3, 2, true, NULL, cpu, 4, NULL, 1);
  T_CHECK_NEAR("spikes and partitions do not change the speed", s.speed(s.self, 10, 2), 2.0, 1e-12);
  s.destroy(s.self);
}

/* The magnitudes of a real profile: seconds are beyond 32 bits of nanoseconds. */
static void test_magnitudes(void) {
  T_SECTION("scenario: windows and delays of seconds");
  int two[4] = {0, 0, 1, 1};
  struct scenario_window w[3] = {
      spike(10 * SIM_NS_PER_S, 20 * SIM_NS_PER_S, 3 * SIM_NS_PER_S, LINKS_PARTY, 3, NULL, 0),
      partition(15 * SIM_NS_PER_S, 30 * SIM_NS_PER_S, two),
      slow(10 * SIM_NS_PER_S, 30 * SIM_NS_PER_S, 1, 0.5),
  };
  struct scenario_hold hold = {.enabled = true, .frac = 1.0, .parity = HOLD_ODD, .delay = 5 * SIM_NS_PER_S};
  struct scenario s = make(w, 3, true, &hold, NULL, 4, NULL, 1);
  T_CHECK_INT("before every window, not held: eligible", at(&s, 9 * SIM_NS_PER_S, 0, 3, 2, 9050000000LL), 9050000000LL);
  T_CHECK_INT("spike of 3 s at 10 s", at(&s, 10 * SIM_NS_PER_S, 0, 3, 4, 10050000000LL), 13050000000LL);
  T_CHECK_INT("hold of 5 s at 12 s on another link", at(&s, 12 * SIM_NS_PER_S, 0, 1, 5, 12050000000LL), 17050000000LL);
  T_CHECK_INT("partition until 30 s, sent at 16 s", at(&s, 16 * SIM_NS_PER_S, 1, 2, 6, 16050000000LL), 30000000000LL);
  T_CHECK_INT("spike, partition and hold: max(16.05 s + 3 s, 30 s) + 5 s", at(&s, 16 * SIM_NS_PER_S, 1, 3, 7, 16050000000LL), 35000000000LL);
  T_CHECK_INT("spike and hold inside one group: 17.05 s + 3 s + 5 s", at(&s, 17 * SIM_NS_PER_S, 2, 3, 9, 17050000000LL), 25050000000LL);
  T_CHECK_INT("FIFO behind that datagram, after the windows", at(&s, 31 * SIM_NS_PER_S, 1, 3, 8, 31050000000LL), 35000000000LL);
  T_CHECK_INT("after the windows on a free link", at(&s, 31 * SIM_NS_PER_S, 2, 0, 10, 31050000000LL), 31050000000LL);
  T_CHECK_NEAR("slow window at 20 s", s.speed(s.self, 20 * SIM_NS_PER_S, 1), 0.5, 1e-12);
  T_CHECK_NEAR("slow window over at 30 s", s.speed(s.self, 30 * SIM_NS_PER_S, 1), 1.0, 1e-12);
  s.destroy(s.self);
}

/* Random traffic through every feature at once. */
static void test_contract(void) {
  T_SECTION("scenario: arrival >= eligible, held messages released, FIFO kept (random traffic)");
  enum { N = 6 };
  int g[N] = {0, 0, 0, 1, 1, 1};
  sim_node pairs[4] = {0, 4, 1, 2};
  struct scenario_window w[4] = {
      spike(1000, 400000, 700, LINKS_ALL, 0, NULL, 0),
      partition(200000, 600000, g),
      spike(300000, 900000, 1300, LINKS_PAIRS, 0, pairs, 2),
      slow(0, 500000, 1, 0.1),
  };
  const bool faulty[N] = {false, false, false, false, false, true};
  struct scenario_hold hold = {.enabled = true, .frac = 0.5, .parity = HOLD_ODD, .delay = 250000};
  struct scenario s = make(w, 4, true, &hold, NULL, N, faulty, 31);
  struct rng r;
  rng_seed(&r, 8);
  static sim_time last[N][N];
  bool causal = true, fifo = true, released = true, delayed = false, plain = false;
  sim_time now = 0;
  for (uint64_t seq = 1; seq <= 20000; seq++) {
    now += (sim_time)rng_below(&r, 100);
    sim_node src = (sim_node)rng_below(&r, N), dst = (sim_node)rng_below(&r, N);
    sim_time eligible = now + (sim_time)rng_below(&r, 5000);
    sim_time arrive = at(&s, now, src, dst, seq, eligible);
    causal = causal && arrive >= eligible;
    fifo = fifo && arrive >= last[src][dst];
    /* the longest a datagram can be kept: both spikes, the end of the partition, the hold delay, or
     * the datagram in front of it on its link */
    sim_time bound = eligible + 700 + 1300;
    if (bound < 600000) bound = 600000;
    bound += 250000;
    if (bound < last[src][dst]) bound = last[src][dst];
    released = released && arrive <= bound;
    delayed = delayed || arrive > eligible;
    plain = plain || arrive == eligible;
    last[src][dst] = arrive;
  }
  T_CHECK("no datagram arrives before its eligible time", causal);
  T_CHECK("no datagram overtakes an earlier one on its link", fifo);
  T_CHECK("every datagram is released within the bound of the active conditions", released);
  T_CHECK("the traffic contained delayed and undelayed datagrams", delayed && plain);
  T_CHECK("the scenario ran until the windows had ended", now > 900000);
  s.destroy(s.self);
}

static void test_params_copied(void) {
  T_SECTION("scenario: the params are copied at creation");
  struct scenario_params *p = malloc(sizeof *p);
  memset(p, 0, sizeof *p);
  p->n_windows = 3;
  p->windows = calloc(3, sizeof *p->windows);
  sim_node *pairs = malloc(2 * sizeof *pairs);
  pairs[0] = 0, pairs[1] = 1;
  int *group = malloc(4 * sizeof *group);
  group[0] = group[1] = 0, group[2] = group[3] = 1;
  p->windows[0] = spike(0, 1000, 50, LINKS_PAIRS, 0, pairs, 1);
  p->windows[1] = partition(0, 1000, group);
  p->windows[2] = slow(0, 1000, 2, 0.5);
  p->cpu_speed = malloc(4 * sizeof *p->cpu_speed);
  for (int i = 0; i < 4; i++) p->cpu_speed[i] = 2.0;
  p->fifo = true;
  p->hold = (struct scenario_hold){.enabled = true, .frac = 1.0, .parity = HOLD_ANY, .delay = 10000};
  struct scenario s = scenario_create(p, 4, NULL, 1);
  /* overwrite and release everything the caller owns */
  pairs[0] = 2, pairs[1] = 3;
  group[0] = 5, group[1] = 6, group[2] = 7, group[3] = 8;
  for (int i = 0; i < 4; i++) p->cpu_speed[i] = 9.0;
  p->windows[0].delta = 1, p->windows[1].to = 5, p->windows[2].factor = 4.0;
  p->hold.delay = 1, p->fifo = false, p->n_windows = 0;
  free(pairs);
  free(group);
  free(p->cpu_speed);
  free(p->windows);
  free(p);
  T_CHECK_INT("spike on the copied pair, then hold: 300 + 50 + 10000", at(&s, 10, 0, 1, 1, 300), 10350);
  T_CHECK_INT("copied partition, then hold: 1000 + 10000", at(&s, 10, 1, 2, 2, 300), 11000);
  T_CHECK_INT("copied FIFO flag", at(&s, 11, 1, 2, 3, 20000), 30000);
  T_CHECK_INT("copied FIFO flag: the next one waits", at(&s, 2000, 1, 2, 4, 2500), 30000);
  T_CHECK_NEAR("copied speed factors: 2.0 * 0.5", s.speed(s.self, 10, 2), 1.0, 1e-12);
  T_CHECK_NEAR("copied static factor", s.speed(s.self, 10, 3), 2.0, 1e-12);
  s.destroy(s.self);
}

int main(void) {
  test_plain();
  test_spike();
  test_partition();
  test_hold();
  test_fifo();
  test_speed();
  test_magnitudes();
  test_contract();
  test_params_copied();
  return T_DONE();
}
