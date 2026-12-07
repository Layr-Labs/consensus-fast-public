/* Tests of the computation model: every term of the table formula, the base cost of every step kind,
 * the zero and measured models. All costs are in nanoseconds. */
#include "resource_models/compute/compute.h"

#include "common/test_util.h"

/* A table with a different value in every cell, so that a swapped index shows. */
static const struct compute_params TABLE = {
    .model = COMPUTE_TABLE,
    .c_msg = 10000,
    .c_poll = 7000,
    .c_out = 2000,
    .c_prim = {[PRIM_HASH] = 500, [PRIM_ASKS_EVAL] = 700, [PRIM_ASKS_SHARE] = 50000, [PRIM_ASKS_RECON] = 30000, [PRIM_ASKS_ACTIVATE] = 11},
};

static struct prim_calls calls(int hash, int eval, int share, int recon, int activate) {
  struct prim_calls c = {{0}};
  c.n[PRIM_HASH] = hash, c.n[PRIM_ASKS_EVAL] = eval, c.n[PRIM_ASKS_SHARE] = share;
  c.n[PRIM_ASKS_RECON] = recon, c.n[PRIM_ASKS_ACTIVATE] = activate;
  return c;
}

static void test_table(void) {
  struct compute c = compute_create(&TABLE);
  struct prim_calls none = calls(0, 0, 0, 0, 0);

  T_SECTION("compute: table, base cost by step kind");
  T_CHECK_INT("a delivered message costs c_msg", c.cost(c.self, STEP_MSG, &none, 0, 0), 10000);
  T_CHECK_INT("an input costs c_msg", c.cost(c.self, STEP_INPUT, &none, 0, 0), 10000);
  T_CHECK_INT("a functionality callback costs c_poll", c.cost(c.self, STEP_CALLBACK, &none, 0, 0), 7000);
  T_CHECK_INT("a bare poll costs c_poll", c.cost(c.self, STEP_POLL, &none, 0, 0), 7000);

  T_SECTION("compute: table, c_out per released payload");
  T_CHECK_INT("a message step with 3 payloads", c.cost(c.self, STEP_MSG, &none, 3, 0), 16000);
  T_CHECK_INT("a poll with 1 payload", c.cost(c.self, STEP_POLL, &none, 1, 0), 9000);

  T_SECTION("compute: table, c_prim per functionality request");
  struct prim_calls p;
  p = calls(4, 0, 0, 0, 0);
  T_CHECK_INT("4 hash requests in a poll", c.cost(c.self, STEP_POLL, &p, 0, 0), 9000);
  p = calls(0, 2, 0, 0, 0);
  T_CHECK_INT("2 evaluation requests", c.cost(c.self, STEP_POLL, &p, 0, 0), 8400);
  p = calls(0, 0, 1, 0, 0);
  T_CHECK_INT("1 sharing", c.cost(c.self, STEP_POLL, &p, 0, 0), 57000);
  p = calls(0, 0, 0, 3, 0);
  T_CHECK_INT("3 reconstruction requests", c.cost(c.self, STEP_POLL, &p, 0, 0), 97000);
  p = calls(0, 0, 0, 0, 5);
  T_CHECK_INT("5 activations", c.cost(c.self, STEP_POLL, &p, 0, 0), 7055);

  T_SECTION("compute: table, the whole formula");
  p = calls(4, 0, 0, 0, 0);
  T_CHECK_INT("c_msg + 4 * hash + 3 * c_out", c.cost(c.self, STEP_MSG, &p, 3, 0), 18000);
  p = calls(1, 2, 3, 4, 5);
  /* 7000 + 500 + 1400 + 150000 + 120000 + 55 + 12000 */
  T_CHECK_INT("a callback step with every kind of request and 6 payloads", c.cost(c.self, STEP_CALLBACK, &p, 6, 0), 290955);
  T_CHECK_INT("the same step triggered by a message: base c_msg instead of c_poll", c.cost(c.self, STEP_MSG, &p, 6, 0), 293955);
  T_CHECK_INT("the same step triggered by an input", c.cost(c.self, STEP_INPUT, &p, 6, 0), 293955);
  T_CHECK_INT("the same step as a bare poll", c.cost(c.self, STEP_POLL, &p, 6, 0), 290955);
  T_CHECK_INT("the host time of the handlers is ignored by the table", c.cost(c.self, STEP_MSG, &none, 0, 999999999), 10000);
  T_CHECK_INT("no request record means no request", c.cost(c.self, STEP_MSG, NULL, 2, 0), 14000);
  T_CHECK_INT("the model is a pure function: asked again, same answer", c.cost(c.self, STEP_CALLBACK, &p, 6, 0), 290955);

  T_SECTION("compute: table, large counts stay exact in 64 bits");
  p = calls(1000000, 0, 0, 0, 0);
  T_CHECK_INT("a million hash requests", c.cost(c.self, STEP_POLL, &p, 0, 0), 500007000);
  p = calls(0, 0, 2000000000, 0, 0);
  T_CHECK_INT("two billion sharings", c.cost(c.self, STEP_POLL, &p, 0, 0), 100000000007000LL);
  T_CHECK_INT("two billion payloads", c.cost(c.self, STEP_MSG, &none, 2000000000, 0), 4000000010000LL);
  c.destroy(c.self);
}

static void test_profile(void) {
  T_SECTION("compute: the benchmark profile (10 us per message and per poll, c_prim table)");
  struct compute_params prof = {
      .model = COMPUTE_TABLE,
      .c_msg = 10 * SIM_NS_PER_US,
      .c_poll = 10 * SIM_NS_PER_US,
      .c_out = 0,
      .c_prim = {[PRIM_HASH] = 500, [PRIM_ASKS_EVAL] = 500, [PRIM_ASKS_SHARE] = 50 * SIM_NS_PER_US, [PRIM_ASKS_RECON] = 50 * SIM_NS_PER_US},
  };
  struct compute c = compute_create(&prof);
  struct prim_calls p = calls(0, 0, 0, 0, 0);
  T_CHECK_INT("a bare poll: 10 us", c.cost(c.self, STEP_POLL, &p, 0, 0), 10000);
  p = calls(2, 0, 0, 0, 0);
  T_CHECK_INT("a message step with 2 hash requests and 3 payloads: 11 us", c.cost(c.self, STEP_MSG, &p, 3, 0), 11000);
  p = calls(0, 0, 1, 0, 0);
  T_CHECK_INT("a poll that deals one sharing: 60 us", c.cost(c.self, STEP_POLL, &p, 0, 0), 60000);
  p = calls(0, 2, 0, 1, 0);
  T_CHECK_INT("a callback step with one reconstruction and 2 evaluations: 61 us", c.cost(c.self, STEP_CALLBACK, &p, 0, 0), 61000);
  p = calls(0, 0, 0, 0, 9);
  T_CHECK_INT("activations are free in this profile", c.cost(c.self, STEP_POLL, &p, 0, 0), 10000);
  c.destroy(c.self);
}

static void test_zero_and_measured(void) {
  T_SECTION("compute: zero");
  struct compute_params zp = TABLE;
  zp.model = COMPUTE_ZERO;
  struct compute z = compute_create(&zp);
  struct prim_calls p = calls(1, 2, 3, 4, 5);
  bool all_zero = true;
  for (int kind = 0; kind < STEP_KINDS; kind++)
    all_zero = all_zero && z.cost(z.self, (enum step_kind)kind, &p, 6, 999) == 0 && z.cost(z.self, (enum step_kind)kind, NULL, 0, 0) == 0;
  T_CHECK("every step kind is free, whatever it requested, released or measured", all_zero);
  z.destroy(z.self);

  T_SECTION("compute: measured");
  struct compute_params mp = TABLE;
  mp.model = COMPUTE_MEASURED;
  struct compute m = compute_create(&mp);
  T_CHECK_INT("the host time of the handlers is the cost", m.cost(m.self, STEP_MSG, &p, 6, 999), 999);
  T_CHECK_INT("nothing measured, nothing charged", m.cost(m.self, STEP_POLL, &p, 6, 0), 0);
  T_CHECK_INT("a negative measurement is clipped to 0", m.cost(m.self, STEP_POLL, &p, 6, -5), 0);
  T_CHECK_INT("the most negative measurement is clipped to 0", m.cost(m.self, STEP_POLL, NULL, 0, INT64_MIN), 0);
  bool kind_free = true;
  for (int kind = 0; kind < STEP_KINDS; kind++) kind_free = kind_free && m.cost(m.self, (enum step_kind)kind, NULL, 0, 123456789) == 123456789;
  T_CHECK("the step kind, the requests and the payloads do not matter", kind_free);
  m.destroy(m.self);
}

static void test_instances(void) {
  T_SECTION("compute: instances and params");
  struct compute_params *heap = malloc(sizeof *heap);
  *heap = TABLE;
  struct compute a = compute_create(heap);
  heap->c_msg = 1, heap->c_poll = 1, heap->model = COMPUTE_ZERO; /* the params were copied at creation */
  free(heap);
  struct compute_params other = TABLE;
  other.c_msg = 25000;
  struct compute b = compute_create(&other);
  T_CHECK_INT("an instance keeps the params it was created from", a.cost(a.self, STEP_MSG, NULL, 0, 0), 10000);
  T_CHECK_INT("a second instance has its own table", b.cost(b.self, STEP_MSG, NULL, 0, 0), 25000);
  T_CHECK_INT("the rest of the second table is as given: c_poll + c_out", b.cost(b.self, STEP_POLL, NULL, 1, 0), 9000);
  a.destroy(a.self);
  b.destroy(b.self);
}

int main(void) {
  test_table();
  test_profile();
  test_zero_and_measured();
  test_instances();
  return T_DONE();
}
