/* Observers (docs/architecture.md 3.6). Each consumes the events of src/common/observer.h read-only
 * and writes one kind of measurement into the execution record when the execution ends.
 *
 *   metrics    per node: proposal, commit and return times, input and committed value, step counts,
 *              payloads, datagrams and bytes per class, functionality requests and callbacks, CPU time;
 *              per execution: t1, the decided value and its proposers
 *   safety     agreement, validity, external validity
 *   hashchain  MD5 chain over Delivered / Polled / Committed / Returned / Crashed events: trace_hash
 *   trace      one JSON object (or one text line) per event, optionally one more file per node
 *   fairness   realized constants of the fair-trace conditions
 *   ledger     retained bytes per node against memory_cap
 *
 * `faulty` always has n flags (NULL = no faulty node). */
#ifndef SIM_OBSERVERS_H
#define SIM_OBSERVERS_H

#include "common/observer.h"
#include "common/result.h"

struct observer_params {
  bool trace;           /* write a full event trace per execution */
  bool trace_text;      /* text lines instead of JSON lines */
  bool trace_split;     /* also one trace file per node */
  sim_bytes memory_cap; /* ledger: retained bytes above which a node is reported; 0 = off */
};

struct observer obs_metrics_create(int n, const bool *faulty);
struct observer obs_safety_create(int n, const bool *faulty);
struct observer obs_hashchain_create(void);
/* Writes to `path`; with `split`, also to "<path without extension>-node-<i>.<ext>". Returns an
 * observer whose `self` is NULL if the file cannot be created. */
struct observer obs_trace_create(const char *path, bool text, bool split);
struct observer obs_fairness_create(int n, const bool *faulty);
struct observer obs_ledger_create(int n, sim_bytes cap);

#endif
