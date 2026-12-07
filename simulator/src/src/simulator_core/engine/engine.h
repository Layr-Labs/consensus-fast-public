/* Engine (docs/architecture.md 3.7.3): the only event loop. It connects the scheduler, the node
 * runtimes, the protocol, the resource and scenario models, the functionality servers and the
 * observers. It contains no model logic and takes no measurement: models come in as instantiated
 * signatures, and every semantic event is broadcast to the observers, which fill the execution record.
 *
 * Events:
 *   Input(i)      a proposal or a valid vote becomes available at node i
 *   Arrive(env)   a datagram reached the receiver's link
 *   Deliver(env)  it passed the downlink and enters the inbox (protocol payload) or is handed to the
 *                 functionality servers (functionality datagram)
 *   CpuDone(i)    node i finished its current step: its outputs are released
 *   Tick          the periodic timer: every idle live node runs a bare poll cycle
 *   Crash(i)      node i stops
 *
 * One step of a node (see node_runtime): the inbox head's handler and one poll cycle run when the
 * step begins; the compute model prices the step; when that time has elapsed the payloads are
 * broadcast (one datagram per destination through the network model and the scenario, plus the
 * self-delivery), the functionality requests are passed to the servers in the order of the poll
 * cycle, and a commit is observed. Callbacks the servers hand back go to the front queue of the
 * target node's inbox; datagrams they hand back are sent like protocol datagrams.
 *
 * The execution ends when every non-faulty node has returned (done), when no event is left
 * (starved), at the first event beyond t_max (t_max), after e_max events (e_max), or at the first
 * step whose result is marked failed (protocol_failure). */
#ifndef SIM_ENGINE_H
#define SIM_ENGINE_H

#include "common/observer.h"
#include "common/protocol.h"
#include "common/result.h"
#include "common/sigs.h"

struct engine_deps {
  struct protocol *protocol; /* the driver, already wrapped by the adversary */
  struct network *network;
  struct size *size;
  struct compute *compute;
  struct func_servers *func;
  struct workload *workload;
  struct scenario *scenario;
  struct observer *observers;
  size_t n_observers;
  const struct crash_event *crashes; /* from the adversary */
  size_t n_crashes;
  const bool *faulty; /* n flags, NULL = no faulty node */
  sim_time *clock;    /* if not NULL, the engine keeps the current simulated time there (read by the
                         adversary's garbage behaviour) */
};

struct engine_limits {
  sim_time t_max;       /* simulated-time limit */
  int64_t e_max;        /* event limit */
  sim_time poll_period; /* period of the timer poll; 0 = no timer */
  /* The two runtime limits of the protocol code. The driver enforces them and marks the step result
   * as failed; they are part of the limits of an execution, and the engine re-checks the payload
   * length of what non-faulty nodes release. 0 = no limit. */
  int64_t call_budget_ns;
  sim_bytes max_payload;
};

/* Runs one execution with n nodes. `seeds` are the SIM_STREAMS stream seeds of the execution; the
 * engine itself draws only from the protocol stream (the number passed to every poll cycle). `f` is
 * recorded in the result. The caller owns the returned record (result_run_free), and still owns every
 * dependency. q and w of the record are left 0 for the caller to fill. */
struct result_run engine_run(const struct engine_deps *d, int run_id, const uint64_t *seeds, int n, int f,
                             const struct engine_limits *lim);

#endif
