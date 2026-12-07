#include "simulator_core/scheduler/heap.h"

#include <stdlib.h>
#include <string.h>

#include "common/util.h"

/* Entries are stored in one array: a fixed header (time, sequence number) followed by the payload. */
struct heap_entry {
  sim_time t;
  uint64_t seq;
};

struct heap {
  size_t payload_size;
  size_t stride; /* bytes of one entry, header and payload, aligned to 8 */
  unsigned char *a;
  size_t n, cap;
  uint64_t seq;
  unsigned char *tmp; /* one entry, for swaps */
};

struct heap *heap_create(size_t payload_size) {
  struct heap *h = xcalloc(1, sizeof *h);
  h->payload_size = payload_size;
  h->stride = (sizeof(struct heap_entry) + payload_size + 7) & ~(size_t)7;
  h->tmp = xmalloc(h->stride);
  return h;
}

void heap_destroy(struct heap *h) {
  if (!h) return;
  free(h->a);
  free(h->tmp);
  free(h);
}

static inline struct heap_entry *at(const struct heap *h, size_t i) { return (struct heap_entry *)(h->a + i * h->stride); }

static inline bool less(const struct heap *h, size_t i, size_t j) {
  const struct heap_entry *a = at(h, i), *b = at(h, j);
  return a->t < b->t || (a->t == b->t && a->seq < b->seq);
}

static inline void swap(struct heap *h, size_t i, size_t j) {
  memcpy(h->tmp, at(h, i), h->stride);
  memcpy(at(h, i), at(h, j), h->stride);
  memcpy(at(h, j), h->tmp, h->stride);
}

uint64_t heap_push(struct heap *h, sim_time t, const void *payload) {
  if (h->n == h->cap) {
    h->cap = h->cap ? 2 * h->cap : 256;
    h->a = xrealloc(h->a, h->cap * h->stride);
  }
  struct heap_entry *e = at(h, h->n);
  uint64_t seq = h->seq++;
  e->t = t;
  e->seq = seq;
  if (h->payload_size) memcpy(e + 1, payload, h->payload_size);
  size_t i = h->n++;
  while (i > 0) {
    size_t p = (i - 1) / 2;
    if (!less(h, i, p)) break;
    swap(h, i, p);
    i = p;
  }
  return seq;
}

bool heap_pop(struct heap *h, sim_time *t, void *payload) {
  if (h->n == 0) return false;
  struct heap_entry *top = at(h, 0);
  if (t) *t = top->t;
  if (payload && h->payload_size) memcpy(payload, top + 1, h->payload_size);
  h->n--;
  if (h->n > 0) {
    memcpy(at(h, 0), at(h, h->n), h->stride);
    size_t i = 0;
    for (;;) {
      size_t l = 2 * i + 1, r = l + 1, m = i;
      if (l < h->n && less(h, l, m)) m = l;
      if (r < h->n && less(h, r, m)) m = r;
      if (m == i) break;
      swap(h, i, m);
      i = m;
    }
  }
  return true;
}

bool heap_peek(const struct heap *h, sim_time *t) {
  if (h->n == 0) return false;
  if (t) *t = at(h, 0)->t;
  return true;
}

size_t heap_size(const struct heap *h) { return h->n; }

void heap_each(struct heap *h, void (*fn)(void *payload, void *ctx), void *ctx) {
  for (size_t i = 0; i < h->n; i++) fn(at(h, i) + 1, ctx);
}
