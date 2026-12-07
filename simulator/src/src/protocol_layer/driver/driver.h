/* Protocol driver (docs/architecture.md 3.2.4): presents a protocol library to the engine as the
 * PROTOCOL signature of src/common/protocol.h.
 *
 *   protocol library   one shared object exporting the glue interface (glue.h): an extracted C package
 *                      built by src/protocol_layer/package, or the built-in toy protocol ("toy")
 *   session            the configuration of a scenario bound in the library (sim_session_new)
 *   driver             one state per node, the poll cycle, counting, the runtime limits
 *
 * The driver never inspects a state or a payload. It keeps exactly one state per node and hands the
 * previous one to the library with every call. A handler call that takes longer than `call_budget`,
 * or a payload longer than `max_payload`, marks the step result as failed; the engine then ends the
 * execution with reason protocol_failure. Two things cannot be reported that way and end the process
 * instead: a Lean panic (the runtime exits with status 1) and a handler that does not return (the
 * watchdog exits with DRIVER_EXIT_BUDGET). The runner runs executions in worker processes and reports
 * both as protocol failures. */
#ifndef SIM_DRIVER_H
#define SIM_DRIVER_H

#include "common/protocol.h"

/* Exit status of a process whose handler call was stopped by the watchdog. */
#define DRIVER_EXIT_BUDGET 86

struct driver_opts {
  int64_t call_budget_ns; /* host time allowed for one call into the protocol; 0 = no limit */
  sim_bytes max_payload;  /* longest payload accepted from `send`; 0 = no limit */
};

struct protocol_lib;
struct protocol_session;

/* Loads a protocol library and runs its start-up. `path` is a shared object, or "toy" for the toy
 * protocol linked into the simulator. Returns NULL with a message in err on failure. A library stays
 * loaded for the life of the process; protocol_lib_close only releases the handle. */
struct protocol_lib *protocol_lib_open(const char *path, char *err, size_t errlen);
/* The same; `before_protocol` is called when the library's runtime is up and before the first line of
 * the protocol's own code runs (glue.h). */
struct protocol_lib *protocol_lib_open_hooked(const char *path, void (*before_protocol)(void), char *err, size_t errlen);
void protocol_lib_close(struct protocol_lib *lib);
/* One line about the library. */
const char *protocol_lib_describe(const struct protocol_lib *lib);
/* Node states alive in the library: 0 once every driver is destroyed (the reference-count audit). */
int64_t protocol_lib_live_states(const struct protocol_lib *lib);

/* The session of a scenario: participants 0 .. n-1, quorums of q and weak quorums of w nodes, hash
 * values of secret sharing below asks_int_max. Several drivers may share one session. */
struct protocol_session *protocol_session_new(struct protocol_lib *lib, int n, int q, int w, uint64_t asks_int_max);
/* The same with a sampled committee: `samples` random quorums and as many random weak quorums, drawn
 * from `seed`; samples = 0 is the committee above, which lists every subset. */
struct protocol_session *protocol_session_new_sampled(struct protocol_lib *lib, int n, int q, int w, uint64_t asks_int_max, int samples,
                                                      uint64_t seed);
void protocol_session_free(struct protocol_session *s);

/* A driver over the session, with no node initialised. Its `destroy` releases the node states and the
 * driver, not the session. `func_allow` is NULL: every node is honest for the driver. */
struct protocol driver_create(struct protocol_session *s, const struct driver_opts *o);

/* Arms the watchdog of this process: from now on a call into a protocol library that runs for more
 * than four times `call_budget_ns` prints a message and exits with DRIVER_EXIT_BUDGET. */
void driver_watchdog_install(int64_t call_budget_ns);

#endif
