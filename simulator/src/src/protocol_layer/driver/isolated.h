/* Isolated driver (docs/architecture.md 3.2.4): the PROTOCOL signature of src/common/protocol.h, with
 * every node in a process of its own.
 *
 *   node host   a process that serves one node: it loads the protocol library, opens the session,
 *               creates the node's state and runs the handlers it is asked for (`sim protocol-host`)
 *   stub        what the engine calls: it starts a host per node and exchanges one request and one
 *               result with it per call
 *
 * The driver of driver.h runs the protocol code inside the process that calls it. That process is then
 * also where the clock, the random streams, the adversary's draw and the result record live, and every
 * node shares whatever the library keeps outside the node states: a variable of the library is a
 * channel between nodes that costs no simulated time. Here the process of the engine never loads the
 * library. A node host is started by exec, so it holds no memory of the engine and none of its open
 * files, and it is given only what a node is given: the public parameters of the session, its node id,
 * and the arguments of each handler. What it prints goes into a pipe of its own, which the engine
 * copies to its standard error when the execution is over. Two nodes share nothing but the bytes the
 * engine carries between them.
 *
 * What a host reports is checked before it is used. The stub counts the calls and measures the time
 * itself. A result that is malformed or too large, a host that does not answer in time, and a host
 * that exits (a Lean panic exits with status 1, the watchdog of a host with DRIVER_EXIT_BUDGET) each
 * end the execution as a protocol failure; the process of the engine survives all of them.
 *
 * With `confine`, a host gives up the system calls a handler does not need (confine.h): before the
 * library is loaded, everything that changes a file or reaches a process or a network; before the
 * first line of the protocol's own code, files altogether. It can then compute, and exchange bytes
 * with the engine, and nothing else. Without it the isolation is that of separate processes of one
 * user. */
#ifndef SIM_ISOLATED_H
#define SIM_ISOLATED_H

#include "protocol_layer/driver/driver.h"

struct isolated_opts {
  const char *host_program; /* the program that serves a node; NULL = the running executable */
  const char *library;      /* what a host loads: a shared object, or "toy" */
  int n, q, w;              /* the session, as for protocol_session_new_sampled */
  uint64_t asks_int_max;
  int samples;
  uint64_t committee_seed;
  struct driver_opts driver; /* the limits every host applies */
  bool confine;              /* hosts run the protocol code without access to the system */
};

/* A driver over one session, with no node started. `node_init` starts the host of a node; `destroy`
 * stops every host. The strings of `o` are copied. `func_allow` is NULL: every node is honest for the
 * driver. */
struct protocol driver_isolated_create(const struct isolated_opts *o);

/* The first failure to start a host that was not the protocol's doing (the host program cannot be
 * run, the library cannot be loaded, the confinement is not available) since the last call, or NULL.
 * The calls of such a node are reported as failed steps, and no further host is started until the
 * error is taken; the caller should treat the run as broken, not the protocol. */
const char *driver_isolated_take_setup_error(void);

/* Node states that hosts reported as still alive when they were stopped, since the last call. 0 after
 * executions that released every state (the reference-count audit of driver.h, per host). */
int64_t driver_isolated_take_leaks(void);

/* The node host. `argv` are the arguments after `protocol-host`. It serves the node until the engine
 * stops it or goes away, then ends the process; it returns (the exit status) only when it could not
 * start. Only the simulator starts a host. */
int driver_host_main(int argc, char **argv);

#endif
