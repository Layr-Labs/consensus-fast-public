/* Seeded random streams (principle P2, contract 8 of docs/architecture.md).
 *
 * Every random source of every execution has its own stream. The seed of a stream is derived from the
 * master seed, the execution number and the stream number, so the streams are independent of each
 * other and of the number of executions run before. The seed of a stream is a SHA-256 value, so that
 * what a protocol sees of one stream tells nothing about the master seed or another stream. The
 * generator is xoshiro256**, seeded through splitmix64; all three are fixed here so that results are
 * reproducible on every platform. */
#ifndef SIM_COMMON_RNG_H
#define SIM_COMMON_RNG_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The seven streams of an execution, in the order of `result_run.seeds`. */
enum sim_stream {
  STREAM_PROTOCOL = 0, /* the number passed to sim_local_step at every poll */
  STREAM_FUNCTIONALITY, /* hash values of the secret-sharing server */
  STREAM_WORKLOAD,      /* random inputs */
  STREAM_NETWORK,       /* unused by the constant-delay model; reserved for random delay models */
  STREAM_SCENARIO,      /* the senders selected by the hold policy */
  STREAM_ADVERSARY,     /* behaviour, faulty set, targets, bisection, garbage */
  STREAM_COMPUTE,       /* reserved */
  SIM_STREAMS
};

/* Not a stream of an execution: the seed of the sets of a sampled committee, derived once per scenario
 * from the master seed (run 0), so that every execution and every protocol gets the same lists. */
#define STREAM_COMMITTEE 100

extern const char *const sim_stream_names[SIM_STREAMS];

struct rng {
  uint64_t s[4];
};

/* Which derivation is in use (key `seed_derivation`), for the whole process. Off, the default: the
 * derivation of the first releases, three rounds of splitmix64, and all random values of the workload
 * out of one generator; kept so that existing profiles give the results they gave. On: seeds and
 * values are SHA-256 values, see rng_derive and rng_value. Set before the first execution. */
void rng_set_one_way(bool on);
bool rng_one_way(void);

/* Seed of stream `stream` of execution `run` under master seed `master`. */
uint64_t rng_derive(uint64_t master, uint64_t run, uint64_t stream);

/* Value number `index` under `seed`: n bytes that tell nothing about the seed or about the value of
 * another index. For bytes that are handed to a protocol, which could compute the state of a generator
 * back from its output. */
void rng_value(uint64_t seed, uint64_t index, uint8_t *buf, size_t n);

void rng_seed(struct rng *r, uint64_t seed);
uint64_t rng_u64(struct rng *r);
/* Uniform in [0, n), without modulo bias; 0 when n is 0. */
uint64_t rng_below(struct rng *r, uint64_t n);
/* Uniform in [0, 1). */
double rng_unit(struct rng *r);
/* Fisher-Yates shuffle of a[0 .. n-1]. */
void rng_shuffle(struct rng *r, int32_t *a, size_t n);
/* k distinct elements of pool[0 .. m-1], drawn uniformly, written to out in the order of the pool
 * (increasing when the pool is). k is clipped to m. Returns the number written. */
size_t rng_subset(struct rng *r, const int32_t *pool, size_t m, size_t k, int32_t *out);
/* Fills buf with random bytes. */
void rng_fill(struct rng *r, uint8_t *buf, size_t n);

#endif
