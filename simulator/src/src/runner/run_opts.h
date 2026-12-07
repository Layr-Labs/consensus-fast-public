/* The runner's own parameters (docs/architecture.md 3.8), as the configuration loader hands them over. */
#ifndef SIM_RUN_OPTS_H
#define SIM_RUN_OPTS_H

#include <stdbool.h>

#include "common/units.h"

/* Where the code of the protocol runs (key `isolation`). */
enum run_isolation {
  ISOLATION_NONE,    /* in the process of the engine: the fastest, for protocol code that is trusted */
  ISOLATION_PROCESS, /* every node in a process of its own, which the engine starts for each execution */
  ISOLATION_CONFINED /* the same, and these processes cannot reach anything but the engine */
};

struct run_opts {
  char *protocol_c;   /* directory of the protocol's extracted C package; "toy" = the built-in toy protocol */
  char *lean_prefix;  /* Lean toolchain directory (include/, lib/lean/); "" = $LEAN_PREFIX, else `lean --print-prefix` */
  char *cc;           /* C compiler that builds the package */
  char *cache;        /* directory of the object and library cache */
  char *memoize;      /* C symbols of the package to cache, separated by commas; "" = none */
  bool one_way;       /* seed_derivation = one_way: seeds and random values are SHA-256 values */
  int runs;           /* executions in the first batch of a scenario */
  int max_runs;       /* upper bound on executions per scenario */
  uint64_t seed;      /* master seed; execution k derives its streams from (seed, k) */
  int *seeds;         /* explicit execution indices (replays); empty = 0 .. runs-1 */
  size_t n_seeds;
  double until_ci;    /* add executions until CI95 half-width / mean of ci_metric is below this; 0 = off */
  int jobs;           /* worker processes */
  sim_time t_max;     /* simulated-time limit per execution */
  int64_t e_max;      /* event limit per execution */
  sim_time poll_period; /* periodic poll of every live node */
  sim_time call_budget; /* host time allowed for one handler call */
  sim_bytes max_payload; /* longest payload a protocol may send */
  enum run_isolation isolation;
  char *out;          /* output directory */
  char *label;        /* scenario label in summary rows */
};

#endif
