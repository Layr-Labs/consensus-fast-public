#include "rng.h"

#include "hash.h"

const char *const sim_stream_names[SIM_STREAMS] = {"protocol", "functionality", "workload", "network",
                                                   "scenario", "adversary",     "compute"};

static uint64_t splitmix64(uint64_t *x) {
  uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static bool one_way;

void rng_set_one_way(bool on) { one_way = on; }
bool rng_one_way(void) { return one_way; }

static uint64_t derive_legacy(uint64_t master, uint64_t run, uint64_t stream) {
  /* three rounds of splitmix64, absorbing one input per round */
  uint64_t x = master ^ 0x2545f4914f6cdd1dULL;
  uint64_t a = splitmix64(&x);
  x = a ^ (run * 0x9e3779b97f4a7c15ULL + 0x632be59bd9b4e019ULL);
  uint64_t b = splitmix64(&x);
  x = b ^ (stream * 0xd1342543de82ef95ULL + 0x2545f4914f6cdd1dULL);
  return splitmix64(&x);
}

uint64_t rng_derive(uint64_t master, uint64_t run, uint64_t stream) {
  if (!one_way) return derive_legacy(master, run, stream);
  /* The first eight bytes, big-endian, of SHA-256("sim-stream-v2" || master || run || stream), the three
   * numbers as eight big-endian bytes each. One-way on purpose: a protocol sees the output of some
   * streams (its inputs, the number of a local step) and can compute their seeds back from it, because
   * the generator below is invertible. The seed of one stream must tell nothing about the master seed or
   * about another stream, such as the one the secret-sharing functionality draws from. */
  static const char label[] = "sim-stream-v2";
  uint8_t in[24], out[32];
  const uint64_t v[3] = {master, run, stream};
  for (int i = 0; i < 3; i++)
    for (int b = 0; b < 8; b++) in[8 * i + b] = (uint8_t)(v[i] >> (56 - 8 * b));
  struct sha256 c;
  sha256_init(&c);
  sha256_update(&c, label, sizeof label - 1);
  sha256_update(&c, in, sizeof in);
  sha256_final(&c, out);
  uint64_t r = 0;
  for (int b = 0; b < 8; b++) r = (r << 8) | out[b];
  return r;
}

void rng_value(uint64_t seed, uint64_t index, uint8_t *buf, size_t n) {
  /* SHA-256 in counter mode: block c is SHA-256("sim-value-v1" || seed || index || c) */
  static const char label[] = "sim-value-v1";
  uint8_t in[24], out[32];
  for (uint64_t c = 0; n > 0; c++) {
    const uint64_t v[3] = {seed, index, c};
    for (int i = 0; i < 3; i++)
      for (int b = 0; b < 8; b++) in[8 * i + b] = (uint8_t)(v[i] >> (56 - 8 * b));
    struct sha256 h;
    sha256_init(&h);
    sha256_update(&h, label, sizeof label - 1);
    sha256_update(&h, in, sizeof in);
    sha256_final(&h, out);
    size_t take = n < 32 ? n : 32;
    for (size_t i = 0; i < take; i++) buf[i] = out[i];
    buf += take;
    n -= take;
  }
}

void rng_seed(struct rng *r, uint64_t seed) {
  uint64_t x = seed;
  for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
  if (!(r->s[0] | r->s[1] | r->s[2] | r->s[3])) r->s[0] = 1; /* the all-zero state is a fixed point */
}

static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

uint64_t rng_u64(struct rng *r) {
  uint64_t *s = r->s;
  uint64_t result = rotl(s[1] * 5, 7) * 9;
  uint64_t t = s[1] << 17;
  s[2] ^= s[0];
  s[3] ^= s[1];
  s[1] ^= s[2];
  s[0] ^= s[3];
  s[2] ^= t;
  s[3] = rotl(s[3], 45);
  return result;
}

uint64_t rng_below(struct rng *r, uint64_t n) {
  if (n == 0) return 0;
  /* rejection of the incomplete top interval */
  uint64_t limit = UINT64_MAX - (UINT64_MAX % n + 1) % n;
  uint64_t x;
  do x = rng_u64(r);
  while (x > limit);
  return x % n;
}

double rng_unit(struct rng *r) { return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }

void rng_shuffle(struct rng *r, int32_t *a, size_t n) {
  for (size_t i = n; i > 1; i--) {
    size_t j = (size_t)rng_below(r, i);
    int32_t t = a[i - 1];
    a[i - 1] = a[j];
    a[j] = t;
  }
}

size_t rng_subset(struct rng *r, const int32_t *pool, size_t m, size_t k, int32_t *out) {
  if (k > m) k = m;
  /* selection sampling: scan the pool in order, keeping each element with the right probability; the
   * output is in pool order, which is increasing when the pool is */
  size_t chosen = 0;
  for (size_t i = 0; i < m && chosen < k; i++) {
    if (rng_below(r, m - i) < k - chosen) out[chosen++] = pool[i];
  }
  return chosen;
}

void rng_fill(struct rng *r, uint8_t *buf, size_t n) {
  size_t i = 0;
  while (i < n) {
    uint64_t x = rng_u64(r);
    for (int b = 0; b < 8 && i < n; b++, i++) buf[i] = (uint8_t)(x >> (8 * b));
  }
}
