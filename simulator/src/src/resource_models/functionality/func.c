#include "resource_models/functionality/func.h"

#include <stdlib.h>
#include <string.h>

#include "common/hash.h"
#include "common/util.h"
#include "resource_models/functionality/func_internal.h"

/* ---- bmap ---- */

struct bmap_slot {
  uint64_t hash;
  const uint8_t *key;
  size_t len;
  int64_t index; /* -1 = empty */
};

void bmap_init(struct bmap *m) {
  memset(m, 0, sizeof *m);
  arena_init(&m->keys);
}

void bmap_free(struct bmap *m) {
  free(m->slots);
  arena_free(&m->keys);
  memset(m, 0, sizeof *m);
}

static struct bmap_slot *bmap_probe(const struct bmap *m, uint64_t hash, struct bytes key) {
  size_t mask = m->cap - 1;
  for (size_t i = (size_t)hash & mask;; i = (i + 1) & mask) {
    struct bmap_slot *s = &m->slots[i];
    if (s->index < 0) return s;
    if (s->hash == hash && s->len == key.len && (key.len == 0 || memcmp(s->key, key.ptr, key.len) == 0)) return s;
  }
}

int64_t bmap_find(const struct bmap *m, struct bytes key) {
  if (m->cap == 0) return -1;
  return bmap_probe(m, bytes_fnv(BYTES_FNV_INIT, key.ptr, key.len), key)->index;
}

static void bmap_grow(struct bmap *m) {
  size_t ncap = m->cap ? 2 * m->cap : 64;
  struct bmap old = *m;
  m->slots = xmalloc(ncap * sizeof *m->slots);
  m->cap = ncap;
  for (size_t i = 0; i < ncap; i++) m->slots[i].index = -1;
  for (size_t i = 0; i < old.cap; i++) {
    struct bmap_slot *s = &old.slots[i];
    if (s->index >= 0) *bmap_probe(m, s->hash, bytes_of(s->key, s->len)) = *s;
  }
  free(old.slots);
}

int64_t bmap_put(struct bmap *m, struct bytes key, bool *added) {
  if (2 * (m->count + 1) > m->cap) bmap_grow(m);
  uint64_t hash = bytes_fnv(BYTES_FNV_INIT, key.ptr, key.len);
  struct bmap_slot *s = bmap_probe(m, hash, key);
  if (s->index >= 0) {
    if (added) *added = false;
    return s->index;
  }
  struct bytes copy = arena_bytes(&m->keys, key);
  s->hash = hash;
  s->key = copy.ptr;
  s->len = copy.len;
  s->index = (int64_t)m->count++;
  if (added) *added = true;
  return s->index;
}

/* ---- the FUNC signature over the two servers ---- */

struct func_self {
  struct asks *asks;
  struct crh *crh;
  struct func_stats stats;
};

static int f_activate(void *self, sim_time now, sim_node i, struct deal_id d, struct func_out *out) {
  return asks_activate(((struct func_self *)self)->asks, now, i, d, out);
}
static int f_deal(void *self, sim_time now, sim_node i, struct bytes tag, struct func_out *out) {
  return asks_deal(((struct func_self *)self)->asks, now, i, tag, out);
}
static int f_reconstruct(void *self, sim_time now, sim_node i, struct deal_id d, struct func_out *out) {
  return asks_reconstruct(((struct func_self *)self)->asks, now, i, d, out);
}
static int f_call_eval(void *self, sim_time now, sim_node i, struct eval_id e, struct func_out *out) {
  return asks_call_eval(((struct func_self *)self)->asks, now, i, e, out);
}
static int f_crh(void *self, sim_time now, sim_node i, struct bytes str, struct func_out *out) {
  return crh_call_eval(((struct func_self *)self)->crh, now, i, str, out);
}
static void f_arrived(void *self, sim_time now, const struct datagram *d, struct func_out *out) {
  asks_datagram_arrived(((struct func_self *)self)->asks, now, d, out);
}
static void f_destroy(void *self) {
  struct func_self *s = self;
  asks_destroy(s->asks);
  crh_destroy(s->crh);
  free(s);
}

struct func_servers func_create(const struct func_params *p, int n, int q, int w, const bool *faulty, uint64_t seed) {
  struct func_self *s = xcalloc(1, sizeof *s);
  s->asks = asks_create(p, n, q, w, faulty, seed, &s->stats);
  s->crh = crh_create(n, &s->stats);
  struct func_servers f = {.self = s,
                           .asks_activate = f_activate,
                           .asks_deal = f_deal,
                           .asks_reconstruct = f_reconstruct,
                           .asks_call_eval = f_call_eval,
                           .crh_call_eval = f_crh,
                           .datagram_arrived = f_arrived,
                           .destroy = f_destroy};
  return f;
}

void func_get_stats(const struct func_servers *f, struct func_stats *out) { *out = ((const struct func_self *)f->self)->stats; }

uint64_t func_asks_value(uint64_t seed, uint64_t asks_int_max, uint64_t dealer, struct bytes tag, struct bytes data) {
  if (asks_int_max <= 1) return 0;
  /* the largest multiple of asks_int_max that fits 64 bits bounds the accepted samples, so that the
   * reduction is exactly uniform; a counter gives fresh samples for the rare rejections */
  uint64_t limit = UINT64_MAX - (UINT64_MAX % asks_int_max + 1) % asks_int_max;
  for (uint64_t counter = 0;; counter++) {
    struct sha256 c;
    uint64_t head[3] = {seed, dealer, tag.len}, dlen = data.len;
    uint8_t digest[32];
    sha256_init(&c);
    sha256_update(&c, "asks", 4);
    sha256_update(&c, head, sizeof head);
    sha256_update(&c, tag.ptr, tag.len);
    sha256_update(&c, &dlen, sizeof dlen);
    sha256_update(&c, data.ptr, data.len);
    sha256_update(&c, &counter, sizeof counter);
    sha256_final(&c, digest);
    uint64_t x = 0;
    for (int k = 0; k < 8; k++) x |= (uint64_t)digest[k] << (8 * k);
    if (x <= limit) return x % asks_int_max;
  }
}
