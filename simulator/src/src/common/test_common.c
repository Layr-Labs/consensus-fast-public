/* Tests of src/common: units, byte strings and arenas, random streams, hashes, step results, the
 * execution record and its binary transfer, string and file helpers. */
#include <string.h>
#include "bytes.h"
#include "hash.h"
#include "observer.h"
#include "protocol.h"
#include "result.h"
#include "rng.h"
#include "sigs.h"
#include "test_util.h"
#include "units.h"
#include "util.h"

static void test_units(void) {
  T_SECTION("units: time");
  sim_time t = 0;
  T_CHECK("100ms", units_parse_time("100ms", &t) == 0 && t == 100 * SIM_NS_PER_MS);
  T_CHECK("1.5s", units_parse_time("1.5s", &t) == 0 && t == 1500 * SIM_NS_PER_MS);
  T_CHECK("250us", units_parse_time(" 250us ", &t) == 0 && t == 250000);
  T_CHECK("3ns and a bare number", units_parse_time("3ns", &t) == 0 && t == 3 && units_parse_time("7", &t) == 0 && t == 7);
  T_CHECK("2min, 1h", units_parse_time("2min", &t) == 0 && t == 120 * SIM_NS_PER_S && units_parse_time("1h", &t) == 0 && t == 3600 * SIM_NS_PER_S);
  T_CHECK("underscores are ignored", units_parse_time("1_000ms", &t) == 0 && t == SIM_NS_PER_S);
  t = 42;
  T_CHECK("bad unit and empty input are rejected, *out untouched",
          units_parse_time("5 parsecs", &t) == -1 && units_parse_time("", &t) == -1 && units_parse_time("ms", &t) == -1 && t == 42);

  T_SECTION("units: bandwidth");
  int64_t bw = -1;
  T_CHECK("100Mbit", units_parse_bw("100Mbit", &bw) == 0 && bw == 100000000);
  T_CHECK("50Mbit/s and 50Mbps", units_parse_bw("50Mbit/s", &bw) == 0 && bw == 50000000 && units_parse_bw("50Mbps", &bw) == 0 && bw == 50000000);
  T_CHECK("100MB/s is bytes", units_parse_bw("100MB/s", &bw) == 0 && bw == 800000000);
  T_CHECK("1Gbit, 64kbit, bare bits", units_parse_bw("1Gbit", &bw) == 0 && bw == 1000000000 && units_parse_bw("64kbit", &bw) == 0 && bw == 64000 && units_parse_bw("1200", &bw) == 0 && bw == 1200);
  T_CHECK("0, inf, unlimited, none and empty mean unlimited",
          units_parse_bw("0", &bw) == 0 && bw == 0 && units_parse_bw("inf", &bw) == 0 && bw == 0 &&
              units_parse_bw("unlimited", &bw) == 0 && bw == 0 && units_parse_bw("none", &bw) == 0 && bw == 0 &&
              units_parse_bw("", &bw) == 0 && bw == 0);
  T_CHECK("nonsense is rejected", units_parse_bw("fast", &bw) == -1 && units_parse_bw("10Mfurlongs", &bw) == -1 && units_parse_bw("-5Mbit", &bw) == -1);

  T_SECTION("units: bytes, booleans, numbers");
  sim_bytes by = 0;
  T_CHECK("28, 512B, 1KB, 2MB, 1KiB, 1MiB",
          units_parse_bytes("28", &by) == 0 && by == 28 && units_parse_bytes("512B", &by) == 0 && by == 512 &&
              units_parse_bytes("1KB", &by) == 0 && by == 1000 && units_parse_bytes("2MB", &by) == 0 && by == 2000000 &&
              units_parse_bytes("1KiB", &by) == 0 && by == 1024 && units_parse_bytes("1MiB", &by) == 0 && by == 1048576);
  T_CHECK("bad size", units_parse_bytes("12 apples", &by) == -1 && units_parse_bytes("", &by) == -1);
  bool b = false;
  T_CHECK("true forms", units_parse_bool("TRUE", &b) == 0 && b && units_parse_bool("on", &b) == 0 && b && units_parse_bool("1", &b) == 0 && b);
  T_CHECK("false forms", units_parse_bool("no", &b) == 0 && !b && units_parse_bool("", &b) == 0 && !b && units_parse_bool("Off", &b) == 0 && !b);
  T_CHECK("bad boolean", units_parse_bool("maybe", &b) == -1);
  int64_t i = 0;
  uint64_t u = 0;
  double d = 0;
  T_CHECK("integers", units_parse_int("-17", &i) == 0 && i == -17 && units_parse_int("1_000", &i) == 0 && i == 1000 && units_parse_int("1.5", &i) == -1 && units_parse_int("", &i) == -1);
  T_CHECK("u64 up to 2^64-1", units_parse_u64("18446744073709551615", &u) == 0 && u == UINT64_MAX && units_parse_u64("-1", &u) == -1 && units_parse_u64("18446744073709551616", &u) == -1);
  T_CHECK("doubles", units_parse_double("0.05", &d) == 0 && d > 0.0499 && d < 0.0501 && units_parse_double("x", &d) == -1);

  T_SECTION("units: transmission time and formatting");
  T_CHECK_INT("1250 bytes at 100 Mbit/s take 100 us", units_tx_time(1250, 100000000), 100000);
  T_CHECK_INT("unlimited bandwidth costs nothing", units_tx_time(1250, 0), 0);
  T_CHECK_INT("rounded down", units_tx_time(1, 3), 2666666666LL);
  char buf[64];
  T_CHECK_STR("fmt_time", units_fmt_time(1600 * SIM_NS_PER_MS, buf, sizeof buf), "1.600000");
  T_CHECK_STR("fmt_dur ms", units_fmt_dur(50 * SIM_NS_PER_MS, buf, sizeof buf), "50ms");
  T_CHECK_STR("fmt_dur us", units_fmt_dur(10000, buf, sizeof buf), "10us");
  T_CHECK_STR("fmt_dur zero", units_fmt_dur(0, buf, sizeof buf), "0");
  T_CHECK_STR("fmt_bw", units_fmt_bw(100000000, buf, sizeof buf), "100Mbit/s");
  T_CHECK_STR("fmt_bw unlimited", units_fmt_bw(0, buf, sizeof buf), "unlimited");
  sim_time back = 0;
  T_CHECK("fmt_dur round-trips through parse_time", units_parse_time(units_fmt_dur(1234567, buf, sizeof buf), &back) == 0 && back == 1234567);
}

static void test_bytes(void) {
  T_SECTION("bytes, arena, blob");
  struct bytes a = bytes_of("abc", 3), b = bytes_of("abd", 3), c = bytes_of("ab", 2), e = bytes_of("", 0);
  T_CHECK("equality", bytes_eq(a, a) && !bytes_eq(a, b) && !bytes_eq(a, c) && bytes_eq(e, e));
  T_CHECK("order: lexicographic, shorter first", bytes_cmp(a, b) < 0 && bytes_cmp(b, a) > 0 && bytes_cmp(c, a) < 0 && bytes_cmp(a, a) == 0);
  struct bytes d = bytes_dup(a);
  T_CHECK("dup copies", bytes_eq(d, a) && d.ptr != a.ptr);
  bytes_free(&d);
  T_CHECK("free resets", d.ptr == NULL && d.len == 0);
  char hex[16];
  T_CHECK_STR("hex", bytes_hex(bytes_of("\x01\xab\xff", 3), 8, hex, sizeof hex), "01abff");
  T_CHECK_STR("hex truncates", bytes_hex(bytes_of("\x01\xab\xff", 3), 2, hex, sizeof hex), "01ab");
  T_CHECK("fnv differs on different input", bytes_fnv(BYTES_FNV_INIT, "a", 1) != bytes_fnv(BYTES_FNV_INIT, "b", 1));

  struct arena ar;
  arena_init(&ar);
  uint8_t *p1 = arena_alloc(&ar, 10), *p2 = arena_alloc(&ar, 100000);
  bool zero = true;
  for (int k = 0; k < 10; k++) zero = zero && p1[k] == 0;
  for (int k = 0; k < 100000; k += 997) zero = zero && p2[k] == 0;
  T_CHECK("arena memory is zeroed and aligned", zero && ((uintptr_t)p1 & 15) == 0 && ((uintptr_t)p2 & 15) == 0);
  struct bytes kept = arena_bytes(&ar, a);
  struct arena other;
  arena_init(&other);
  struct bytes kept2 = arena_bytes(&other, b);
  arena_adopt(&ar, &other);
  T_CHECK("adopted bytes stay valid, source arena is empty", bytes_eq(kept, a) && bytes_eq(kept2, b) && other.head == NULL);
  uint8_t *p3 = arena_alloc(&ar, 32);
  T_CHECK("allocation continues after adopt", p3 != NULL);
  arena_free(&ar);
  T_CHECK("arena_free empties", ar.head == NULL && ar.used == 0);

  struct blob *bl = blob_new(a);
  blob_ref(bl);
  T_CHECK("blob holds a copy with two references", bl->refs == 2 && bytes_eq(blob_bytes(bl), a));
  blob_unref(bl);
  T_CHECK("one reference left", bl->refs == 1);
  blob_unref(bl);
  blob_unref(NULL);
}

static void test_rng(void) {
  T_SECTION("rng");
  T_CHECK("derive is a function of its inputs", rng_derive(1, 2, 3) == rng_derive(1, 2, 3));
  uint64_t legacy = rng_derive(1, 2, 3);
  rng_set_one_way(true);
  T_CHECK("one-way derivation: the first eight bytes of SHA-256(\"sim-stream-v2\" || 1 || 2 || 3)", rng_derive(1, 2, 3) == 5159990962769357666ULL);
  T_CHECK("one-way derivation: another value than the legacy one", rng_derive(1, 2, 3) != legacy);
  uint8_t one[40], two[40];
  rng_value(5, 0, one, 40);
  rng_value(5, 1, two, 40);
  T_CHECK("values of two numbers differ, in the first block and in the second", memcmp(one, two, 32) != 0 && memcmp(one + 32, two + 32, 8) != 0);
  rng_set_one_way(false);
  T_CHECK("the legacy derivation is the default again", rng_derive(1, 2, 3) == legacy);
  T_CHECK("streams, executions and masters are independent",
          rng_derive(1, 2, 3) != rng_derive(1, 2, 4) && rng_derive(1, 2, 3) != rng_derive(1, 3, 3) && rng_derive(1, 2, 3) != rng_derive(2, 2, 3));
  bool distinct = true;
  for (int s = 0; s < SIM_STREAMS; s++)
    for (int s2 = s + 1; s2 < SIM_STREAMS; s2++) distinct = distinct && rng_derive(7, 0, s) != rng_derive(7, 0, s2);
  T_CHECK("the seven streams of an execution differ", distinct);
  struct rng r1, r2;
  rng_seed(&r1, 99);
  rng_seed(&r2, 99);
  bool same = true;
  for (int k = 0; k < 100; k++) same = same && rng_u64(&r1) == rng_u64(&r2);
  T_CHECK("same seed, same sequence", same);
  rng_seed(&r2, 100);
  T_CHECK("different seed, different sequence", rng_u64(&r1) != rng_u64(&r2));
  bool in_range = true;
  int hist[5] = {0};
  for (int k = 0; k < 50000; k++) {
    uint64_t x = rng_below(&r1, 5);
    in_range = in_range && x < 5;
    hist[x]++;
    double u = rng_unit(&r1);
    in_range = in_range && u >= 0.0 && u < 1.0;
  }
  bool flat = true;
  for (int k = 0; k < 5; k++) flat = flat && hist[k] > 9500 && hist[k] < 10500;
  T_CHECK("below() and unit() stay in range", in_range);
  T_CHECK("below() is close to uniform", flat);
  T_CHECK_INT("below(0) is 0", rng_below(&r1, 0), 0);
  int32_t perm[10];
  for (int k = 0; k < 10; k++) perm[k] = k;
  rng_shuffle(&r1, perm, 10);
  int seen = 0;
  for (int k = 0; k < 10; k++) seen |= 1 << perm[k];
  T_CHECK("shuffle gives a permutation", seen == 1023);
  int32_t pool[7] = {1, 3, 4, 6, 7, 8, 9}, out[7];
  size_t k = rng_subset(&r1, pool, 7, 3, out);
  T_CHECK("subset: k distinct elements of the pool, increasing", k == 3 && out[0] < out[1] && out[1] < out[2]);
  T_CHECK_INT("subset clips k to the pool", rng_subset(&r1, pool, 7, 20, out), 7);
  int counts[7] = {0};
  for (int rep = 0; rep < 21000; rep++) {
    size_t kk = rng_subset(&r1, pool, 7, 2, out);
    for (size_t j = 0; j < kk; j++)
      for (int m = 0; m < 7; m++)
        if (pool[m] == out[j]) counts[m]++;
  }
  bool uniform = true;
  for (int m = 0; m < 7; m++) uniform = uniform && counts[m] > 5600 && counts[m] < 6400;
  T_CHECK("subset draws every element equally often", uniform);
  uint8_t fill[13] = {0};
  rng_fill(&r1, fill, sizeof fill);
  int nonzero = 0;
  for (size_t j = 0; j < sizeof fill; j++) nonzero += fill[j] != 0;
  T_CHECK("fill writes random bytes", nonzero > 6);
}

static void test_hash(void) {
  T_SECTION("hash: SHA-256 and MD5 known answers");
  uint8_t d[32];
  char hex[65];
  sha256("", 0, d);
  hash_hex(d, 32, hex);
  T_CHECK_STR("sha256(\"\")", hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  sha256("abc", 3, d);
  hash_hex(d, 32, hex);
  T_CHECK_STR("sha256(\"abc\")", hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  const char *two = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
  sha256(two, strlen(two), d);
  hash_hex(d, 32, hex);
  T_CHECK_STR("sha256 of a two-block message", hex, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
  struct sha256 c;
  sha256_init(&c);
  for (int k = 0; k < 1000000; k++) sha256_update(&c, "a", 1);
  sha256_final(&c, d);
  hash_hex(d, 32, hex);
  T_CHECK_STR("sha256 of a million 'a', fed byte by byte", hex, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
  uint8_t m[16];
  struct md5 mc;
  md5_init(&mc);
  md5_final(&mc, m);
  hash_hex(m, 16, hex);
  T_CHECK_STR("md5(\"\")", hex, "d41d8cd98f00b204e9800998ecf8427e");
  md5_init(&mc);
  md5_update(&mc, "The quick brown fox jumps over the lazy dog", 43);
  md5_final(&mc, m);
  hash_hex(m, 16, hex);
  T_CHECK_STR("md5 of the fox", hex, "9e107d9d372bb6826bd81d3542a419d6");
  md5_init(&mc);
  const char *digits = "12345678901234567890123456789012345678901234567890123456789012345678901234567890";
  md5_update(&mc, digits, 40);
  md5_update(&mc, digits + 40, 40);
  md5_final(&mc, m);
  hash_hex(m, 16, hex);
  T_CHECK_STR("md5 of 80 digits in two updates", hex, "57edf4a22be3c955ac49da2e2107b67a");
  const char *dir = t_temp_dir("simc-common");
  char *path = path_join(dir, "f.txt");
  T_CHECK("file_write", file_write(path, "abc") == 0);
  T_CHECK("sha256_file_hex", sha256_file_hex(path, hex) == 0 && strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0);
  T_CHECK("sha256_file_hex on a missing file", sha256_file_hex("/nonexistent/x", hex) == -1);
  free(path);
}

static void test_step_result(void) {
  T_SECTION("step_result");
  struct step_result a, b;
  step_result_init(&a);
  step_result_init(&b);
  uint8_t allow[4] = {1, 0, 1, 1};
  char payload[] = "hello";
  step_result_add_payload(&a, bytes_of(payload, 5), NULL, 4);
  payload[0] = 'X'; /* the result holds a copy */
  struct deal_id d1 = {2, bytes_of("t1", 2)};
  step_result_add_activate(&a, d1);
  step_result_add_deal(&a, bytes_of("t1", 2));
  a.abi_calls = 3, a.measured_ns = 100;
  step_result_add_payload(&b, bytes_of("world", 5), allow, 4);
  step_result_add_reconstruct(&b, d1);
  struct eval_id e1 = {d1, bytes_of("data", 4)};
  step_result_add_call_eval(&b, e1);
  step_result_add_crh(&b, bytes_of("str", 3));
  step_result_set_committed(&b, bytes_of("value", 5));
  step_result_set_committed(&b, bytes_of("other", 5));
  b.abi_calls = 8, b.measured_ns = 50;
  T_CHECK("builders copy their input", bytes_eq(a.payloads[0].data, bytes_of("hello", 5)));
  T_CHECK("requests count as primitive calls",
          a.prims.n[PRIM_ASKS_ACTIVATE] == 1 && a.prims.n[PRIM_ASKS_SHARE] == 1 && b.prims.n[PRIM_ASKS_RECON] == 1 &&
              b.prims.n[PRIM_ASKS_EVAL] == 1 && b.prims.n[PRIM_HASH] == 1);
  T_CHECK("the first commit is kept", b.committed && bytes_eq(b.value, bytes_of("value", 5)));
  uint64_t fa = step_result_fingerprint(&a), fb = step_result_fingerprint(&b);
  T_CHECK("fingerprints differ", fa != fb);
  step_result_absorb(&a, &b);
  T_CHECK("absorb concatenates payloads in order",
          a.n_payloads == 2 && bytes_eq(a.payloads[0].data, bytes_of("hello", 5)) && bytes_eq(a.payloads[1].data, bytes_of("world", 5)));
  T_CHECK("absorb keeps the destination mask", a.payloads[0].allow == NULL && a.payloads[1].allow && a.payloads[1].allow[1] == 0 && a.payloads[1].allow[2] == 1);
  T_CHECK("absorb concatenates requests",
          a.reqs.n_activate == 1 && a.reqs.n_deal == 1 && a.reqs.n_reconstruct == 1 && a.reqs.n_call_eval == 1 && a.reqs.n_crh == 1 &&
              a.reqs.call_eval[0].deal.dealer == 2 && bytes_eq(a.reqs.call_eval[0].data, bytes_of("data", 4)));
  T_CHECK("absorb adds counters and carries the commit", a.abi_calls == 11 && a.measured_ns == 150 && a.committed && bytes_eq(a.value, bytes_of("value", 5)));
  T_CHECK("the absorbed result is empty", b.n_payloads == 0 && b.mem.head == NULL);
  struct step_result c;
  step_result_init(&c);
  for (int k = 0; k < 100; k++) step_result_add_payload(&c, bytes_of(&k, sizeof k), NULL, 0);
  step_result_absorb(&a, &c);
  int last;
  memcpy(&last, a.payloads[101].data.ptr, sizeof last);
  T_CHECK("absorb of many payloads onto a non-empty result", a.n_payloads == 102 && last == 99);
  step_result_fail(&a, "handler took %d ms", 1500);
  step_result_fail(&a, "second reason");
  T_CHECK_STR("the first failure reason is kept", a.fail_reason, "handler took 1500 ms");
  step_result_free(&a);
  T_CHECK("free resets", a.n_payloads == 0 && !a.failed);
  T_CHECK_STR("prim names", prim_names[PRIM_ASKS_SHARE], "asks_share");
  T_CHECK_STR("step kind names", step_kind_names[STEP_CALLBACK], "callback");
}

static void test_func_out(void) {
  T_SECTION("func_out");
  struct func_out o;
  func_out_init(&o);
  char tag[] = "tag";
  struct callback cb = {.kind = CB_EVAL, .node = 3, .deal = {1, bytes_of(tag, 3)}, .data = bytes_of("d", 1), .value = 77};
  func_out_add_cb(&o, &cb);
  tag[0] = 'X';
  struct datagram dg = {.cls = DG_ASKS_SHARE, .src = 0, .dst = 2, .payload_len = 64, .ref = 9};
  for (int k = 0; k < 40; k++) func_out_add_dg(&o, &dg);
  T_CHECK("callbacks are copied", o.n_cbs == 1 && bytes_eq(o.cbs[0].deal.tag, bytes_of("tag", 3)) && o.cbs[0].value == 77 && o.cbs[0].node == 3);
  T_CHECK("datagrams are appended", o.n_dgs == 40 && o.dgs[39].ref == 9);
  func_out_reset(&o);
  T_CHECK("reset empties the lists", o.n_cbs == 0 && o.n_dgs == 0);
  func_out_free(&o);
  T_CHECK_STR("class names", datagram_class_names[DG_ASKS_RECON], "asks_recon");
  T_CHECK_STR("event names", event_kind_names[EV_FUNC_DELIVERED], "func_delivered");
  T_CHECK_STR("last event name", event_kind_names[EV_CRASHED], "crashed");
  struct event ev = event_make(EV_SENT, 4);
  T_CHECK("event_make", ev.kind == EV_SENT && ev.node == 4 && ev.peer == -1 && ev.id == 0 && ev.value.len == 0);
}

static void test_result(void) {
  T_SECTION("result_run: record and binary transfer");
  uint64_t seeds[SIM_STREAMS] = {1, 2, 3, 4, 5, 6, 7};
  struct result_run r;
  result_run_init(&r, 5, seeds, 4, 1, 3, 2);
  T_CHECK("init", r.run_id == 5 && r.n == 4 && r.parties[3].id == 3 && r.parties[0].commit == SIM_TIME_NEVER && r.compliant == -1 &&
                      r.agreement && strcmp(r.adversary.behaviour, "none") == 0 && r.fairness.big_step == SIM_TIME_NEVER);
  r.completed = true;
  snprintf(r.reason, sizeof r.reason, "done");
  r.t_end = 650000000, r.events = 1234, r.wall = 0.25;
  snprintf(r.trace_hash, sizeof r.trace_hash, "0123456789abcdef0123456789abcdef");
  for (int i = 0; i < 4; i++) {
    uint8_t v[8];
    memset(v, i, sizeof v);
    result_set_bytes(&r.parties[i].input, bytes_of(v, sizeof v));
    r.parties[i].commit = 600000000 + i;
    r.parties[i].steps[STEP_MSG] = 10 * i;
  }
  r.parties[2].faulty = true;
  r.parties[1].crashed = true;
  result_set_bytes(&r.parties[0].commit_value, bytes_of("\0\0\0\0\0\0\0\0", 8));
  result_set_bytes(&r.decided_value, bytes_of("\0\0\0\0\0\0\0\0", 8));
  r.decided = true;
  sim_node prop[1] = {0}, faulty[1] = {2}, targets[2] = {0, 3};
  result_set_nodes(&r.proposers, &r.n_proposers, prop, 1);
  snprintf(r.adversary.behaviour, sizeof r.adversary.behaviour, "withhold");
  result_set_nodes(&r.adversary.faulty, &r.adversary.n_faulty, faulty, 1);
  result_set_nodes(&r.adversary.targets, &r.adversary.n_targets, targets, 2);
  result_set_nodes(&r.adversary.targets, &r.adversary.n_targets, targets, 2); /* replacing frees the old list */
  r.fairness.big_step = 51000000;
  T_CHECK("party_counts excludes faulty and crashed nodes",
          party_counts(&r.parties[0]) && !party_counts(&r.parties[1]) && !party_counts(&r.parties[2]) && party_counts(&r.parties[3]));

  const char *dir = t_temp_dir("simc-result");
  char *path = path_join(dir, "r.bin");
  FILE *f = fopen(path, "wb");
  T_CHECK("write two records", f && result_run_write(&r, f) == 0 && result_run_write(&r, f) == 0);
  fclose(f);
  f = fopen(path, "rb");
  struct result_run g;
  int rc = result_run_read(&g, f);
  T_CHECK("read back", rc == 0);
  T_CHECK("scalars survive", g.run_id == 5 && g.n == 4 && g.completed && strcmp(g.reason, "done") == 0 && g.t_end == 650000000 && g.events == 1234 &&
                                 strcmp(g.trace_hash, r.trace_hash) == 0 && g.seeds[6] == 7 && g.fairness.big_step == 51000000);
  T_CHECK("parties survive", g.parties[3].commit == 600000003 && g.parties[3].steps[STEP_MSG] == 30 && g.parties[2].faulty && g.parties[1].crashed &&
                                 g.parties[3].input.len == 8 && g.parties[3].input.ptr[0] == 3 && g.parties[0].commit_value.len == 8 && g.parties[1].commit_value.len == 0);
  T_CHECK("lists survive, in fresh memory",
          g.n_proposers == 1 && g.proposers[0] == 0 && g.proposers != r.proposers && g.adversary.n_targets == 2 && g.adversary.targets[1] == 3 &&
              strcmp(g.adversary.behaviour, "withhold") == 0 && g.decided && g.decided_value.len == 8 && g.decided_value.ptr != r.decided_value.ptr);
  result_run_free(&g);
  T_CHECK("second record", result_run_read(&g, f) == 0 && g.run_id == 5);
  result_run_free(&g);
  T_CHECK("clean end of file", result_run_read(&g, f) == 1);
  fclose(f);
  /* a truncated record is an error, not a crash */
  char *all;
  size_t len;
  all = file_read(path, &len);
  char *tpath = path_join(dir, "t.bin");
  f = fopen(tpath, "wb");
  fwrite(all, 1, len / 2 - 100, f);
  fclose(f);
  f = fopen(tpath, "rb");
  T_CHECK("a truncated record is rejected", result_run_read(&g, f) == -1);
  fclose(f);
  f = fopen(tpath, "wb");
  fwrite("garbage!garbage!", 1, 16, f);
  fclose(f);
  f = fopen(tpath, "rb");
  T_CHECK("a record without the magic word is rejected", result_run_read(&g, f) == -1);
  fclose(f);
  free(all);
  free(path);
  free(tpath);
  result_run_free(&r);
  T_CHECK("free resets", r.parties == NULL && r.n == 0);
}

static void test_util(void) {
  T_SECTION("util: strings and files");
  char s1[] = "  a b  ";
  T_CHECK_STR("trim", str_trim(s1), "a b");
  T_CHECK("starts, ends, eq, ieq", str_starts("protocol_c", "proto") && !str_starts("p", "proto") && str_ends("x.cfg", ".cfg") && !str_ends("cfg", "x.cfg") &&
                                       str_eq("a", "a") && str_ieq("Same", "sAME") && !str_ieq("a", "b"));
  char s2[] = "a,b,,c";
  char *parts[8];
  size_t n = str_split(s2, ',', parts, 8);
  T_CHECK("split keeps empty fields", n == 4 && !strcmp(parts[0], "a") && !strcmp(parts[1], "b") && !strcmp(parts[2], "") && !strcmp(parts[3], "c"));
  char s3[] = "k=v=w";
  n = str_split(s3, '=', parts, 2);
  T_CHECK("split with a limit leaves the rest in the last field", n == 2 && !strcmp(parts[0], "k") && !strcmp(parts[1], "v=w"));
  char s4[] = "";
  T_CHECK("split of the empty string is one empty field", str_split(s4, ',', parts, 8) == 1 && !strcmp(parts[0], ""));
  struct strbuf sb = {0};
  strbuf_add(&sb, "x=");
  strbuf_addf(&sb, "%d", 42);
  strbuf_add_json(&sb, "a\"b\\c\n\x01");
  T_CHECK_STR("strbuf and JSON escaping", sb.s, "x=42\"a\\\"b\\\\c\\n\\u0001\"");
  strbuf_free(&sb);
  char *x = xasprintf("%s-%03d", "run", 7);
  T_CHECK_STR("xasprintf", x, "run-007");
  free(x);
  const char *dir = t_temp_dir("simc-util");
  char *deep = path_join(dir, "a/b/c");
  T_CHECK("mkdir_p creates parents and accepts an existing directory", mkdir_p(deep) == 0 && dir_exists(deep) && mkdir_p(deep) == 0);
  char *file = path_join(deep, "f");
  T_CHECK("file_write and file_read", file_write(file, "line\n") == 0 && file_exists(file) && !dir_exists(file));
  size_t len = 0;
  char *text = file_read(file, &len);
  T_CHECK("file_read returns the content", text && len == 5 && !strcmp(text, "line\n"));
  T_CHECK("file_read of a missing file", file_read("/nonexistent/file", NULL) == NULL);
  char *under = xasprintf("%s/sub", file);
  T_CHECK("mkdir_p under a file fails", mkdir_p(under) == -1);
  free(under);
  free(text);
  free(file);
  free(deep);
  int64_t t0 = wall_ns();
  T_CHECK("the host clock does not go backwards", wall_ns() >= t0 && wall_seconds() > 0);
  int *v = NULL;
  size_t vn = 0, vcap = 0;
  for (int k = 0; k < 1000; k++) {
    VEC_RESERVE(v, vn, vcap);
    v[vn++] = k;
  }
  T_CHECK("VEC_RESERVE grows", vn == 1000 && v[999] == 999 && vcap >= 1000);
  free(v);
}

int main(void) {
  test_units();
  test_bytes();
  test_rng();
  test_hash();
  test_step_result();
  test_func_out();
  test_result();
  test_util();
  return T_DONE();
}
