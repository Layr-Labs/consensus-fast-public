/* Tests of the scheduler: time order, insertion order of simultaneous events, payload integrity,
 * growth, interleaved pushes and pops against a reference sort. */
#include "common/rng.h"
#include "common/test_util.h"
#include "simulator_core/scheduler/heap.h"

struct ev {
  int id;
  char pad[20]; /* an odd-sized payload */
};

static int cmp_ref(const void *a, const void *b) {
  const int64_t *x = a, *y = b; /* (time, seq) pairs */
  if (x[0] != y[0]) return x[0] < y[0] ? -1 : 1;
  return x[1] < y[1] ? -1 : x[1] > y[1];
}

static void count_cb(void *payload, void *ctx) {
  (void)payload;
  ++*(int *)ctx;
}

int main(void) {
  T_SECTION("scheduler: order");
  struct heap *h = heap_create(sizeof(struct ev));
  sim_time t;
  struct ev e = {0};
  T_CHECK("an empty heap pops nothing", !heap_pop(h, &t, &e) && !heap_peek(h, &t) && heap_size(h) == 0);
  const sim_time times[] = {50, 10, 30, 10, 20, 10};
  for (int i = 0; i < 6; i++) {
    struct ev x = {.id = i};
    uint64_t seq = heap_push(h, times[i], &x);
    if (i == 3) T_CHECK_INT("push returns the sequence number", seq, 3);
  }
  T_CHECK("peek shows the earliest time", heap_peek(h, &t) && t == 10 && heap_size(h) == 6);
  int order[6];
  sim_time otimes[6];
  for (int i = 0; i < 6; i++) {
    heap_pop(h, &otimes[i], &e);
    order[i] = e.id;
  }
  T_CHECK("events come out by time", otimes[0] == 10 && otimes[1] == 10 && otimes[2] == 10 && otimes[3] == 20 && otimes[4] == 30 && otimes[5] == 50);
  T_CHECK("simultaneous events come out in insertion order", order[0] == 1 && order[1] == 3 && order[2] == 5 && order[3] == 4 && order[4] == 2 && order[5] == 0);
  T_CHECK("the heap is empty again", heap_size(h) == 0 && !heap_pop(h, NULL, NULL));

  T_SECTION("scheduler: 20000 random events against a reference sort");
  struct rng r;
  rng_seed(&r, 7);
  enum { N = 20000 };
  int64_t (*ref)[2] = malloc(sizeof(int64_t[2]) * N);
  for (int i = 0; i < N; i++) {
    struct ev x = {.id = i};
    sim_time tt = (sim_time)rng_below(&r, 500); /* many ties */
    ref[i][0] = tt;
    ref[i][1] = (int64_t)heap_push(h, tt, &x) - 6; /* sequence numbers continue from the first part */
    if (ref[i][1] != i) ref[i][1] = -1;
  }
  qsort(ref, N, sizeof ref[0], cmp_ref);
  bool ok = true;
  for (int i = 0; i < N; i++) {
    ok = ok && heap_pop(h, &t, &e) && t == ref[i][0] && e.id == ref[i][1];
  }
  T_CHECK("same order as sorting by (time, insertion)", ok);
  free(ref);

  T_SECTION("scheduler: interleaved use");
  int popped = 0;
  bool mono = true;
  sim_time now = 0;
  for (int i = 0; i < 5000; i++) {
    struct ev x = {.id = i};
    heap_push(h, now + (sim_time)rng_below(&r, 100), &x);
    heap_push(h, now + (sim_time)rng_below(&r, 100), &x);
    if (heap_pop(h, &t, &e)) {
      mono = mono && t >= now; /* an event loop never goes back in time */
      now = t;
      popped++;
    }
  }
  T_CHECK("time never goes backwards when events are scheduled at or after now", mono && popped == 5000 && heap_size(h) == 5000);
  int left = 0;
  heap_each(h, count_cb, &left);
  T_CHECK_INT("heap_each visits what is left", left, 5000);
  heap_destroy(h);

  T_SECTION("scheduler: payload sizes");
  struct heap *h0 = heap_create(0);
  heap_push(h0, 5, NULL);
  heap_push(h0, 3, NULL);
  T_CHECK("an empty payload works", heap_pop(h0, &t, NULL) && t == 3 && heap_pop(h0, &t, NULL) && t == 5);
  heap_destroy(h0);
  struct heap *h1 = heap_create(1);
  for (int i = 0; i < 1000; i++) {
    unsigned char c = (unsigned char)(i % 251);
    heap_push(h1, 1000 - i, &c);
  }
  bool bytes_ok = true;
  for (int i = 999; i >= 0; i--) {
    unsigned char c;
    bytes_ok = bytes_ok && heap_pop(h1, &t, &c) && t == 1000 - i && c == (unsigned char)(i % 251);
  }
  T_CHECK("one-byte payloads stay with their entries through growth", bytes_ok);
  heap_destroy(h1);
  heap_destroy(NULL);
  return T_DONE();
}
