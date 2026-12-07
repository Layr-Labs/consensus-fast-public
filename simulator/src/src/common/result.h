/* The raw observation record of one execution, `struct result_run` (docs/architecture.md 2.2, 3.7).
 *
 * The engine fills the structural fields (completion, reason, event count, host wall time). The
 * observers fill the rest: per-node timestamps and counts, trace hash, safety flags, fairness
 * constants, ledger. The runner adds the adversary draw; statistics adds the compliance verdict.
 * Statistics and reporting read only this record. No latency is stored here: the definition of
 * latency lives in src/statistics. */
#ifndef SIM_COMMON_RESULT_H
#define SIM_COMMON_RESULT_H

#include <stdio.h>

#include "bytes.h"
#include "protocol.h"
#include "rng.h"
#include "sigs.h"
#include "units.h"

struct party_result {
  sim_node id;
  bool faulty;   /* member of the adversary's faulty set */
  bool crashed;  /* crashed during the execution (or never started) */
  sim_time proposed; /* time its propose handler ran; SIM_TIME_NEVER if it never did */
  sim_time commit;   /* end of the step in which tryReturn first returned a value */
  sim_time returned; /* end of the step in which markReturned ran (the same step in this design) */
  struct bytes input;        /* its proposal (owned by the record) */
  struct bytes commit_value; /* the value it committed (owned by the record) */
  bool commit_vote;          /* it had received a valid vote for that value when it committed */
  int64_t steps[STEP_KINDS]; /* steps by kind; every step contains one poll cycle */
  int64_t payloads;          /* payloads released */
  int64_t payload_bytes;     /* their total length, without headers */
  int64_t dg_sent[DG_CLASSES], bytes_sent[DG_CLASSES]; /* datagrams put on the network, wire bytes */
  int64_t dg_recv[DG_CLASSES], bytes_recv[DG_CLASSES]; /* datagrams that entered its inbox */
  int64_t dg_dropped;                                  /* datagrams that reached it after it crashed */
  int64_t func_requests[FOP_COUNT]; /* requests passed to the functionality servers, by operation */
  int64_t func_dropped;             /* of those, requests whose precondition did not hold */
  int64_t callbacks[CB_KINDS];      /* functionality callbacks handled */
  int64_t cpu_ns;                   /* simulated processing time, the sum of its step costs */
  int64_t measured_ns;              /* host time spent in its handlers (diagnostics) */
  int64_t retained_bytes;           /* resource ledger: wire bytes of everything delivered to it */
};

/* What the adversary drew for the execution (src/adversary). Lists are owned by the record. */
struct adversary_draw {
  char behaviour[16]; /* none | crash | withhold | split_brain */
  bool garbage;       /* faulty nodes also broadcast random payloads */
  int n_faulty;
  sim_node *faulty;   /* increasing order */
  sim_time crash_at;  /* crash: time the faulty nodes stop, 0 = never started */
  int n_targets;
  sim_node *targets;  /* withhold: honest nodes that receive nothing from the faulty nodes */
  int n_group_a, n_group_b;
  sim_node *group_a, *group_b; /* split_brain: the two groups of honest nodes */
  struct bytes split_input;    /* split_brain: input of the second instance */
};

/* Realized constants of the fair-trace conditions (3.6, P8). SIM_TIME_NEVER means "no sample". */
struct fairness_result {
  sim_time big_step;      /* largest delay of a protocol message between non-faulty nodes */
  sim_time poll_gap;      /* largest gap between two poll cycles of a live non-faulty node */
  sim_time callback_wait; /* largest wait between a callback becoming due and its handler running */
  sim_time small_step;    /* max(poll_gap, callback_wait) */
  sim_time deal_delay;    /* largest delay between a deal (or its later activation) and learning it */
  int64_t late_evals;     /* evaluation results not delivered before the node's next other step */
  bool evals_prompt;      /* late_evals == 0 */
};

struct result_run {
  int run_id;
  uint64_t seeds[SIM_STREAMS];
  int n, f; /* participants; fault bound of the profile ((n-1)/3 unless given) */
  int q, w; /* quorum and weak-quorum sizes of the session */
  bool completed;   /* every non-faulty node returned */
  char reason[24];  /* done | starved | t_max | e_max | protocol_failure */
  char detail[200]; /* more about a failure; "" otherwise */
  sim_time t_end;   /* simulated time of the last event */
  int64_t events;   /* events executed */
  double wall;      /* host seconds */
  char trace_hash[33];
  struct party_result *parties; /* n records */
  sim_time t1;                  /* start of the latency clock: every non-faulty node has proposed */
  bool decided;                 /* some non-faulty node committed */
  struct bytes decided_value;   /* the value of the first such node (owned) */
  int n_proposers;
  sim_node *proposers; /* nodes whose input equals the decided value */
  bool agreement;         /* all values committed by non-faulty nodes are equal */
  bool validity;          /* the decided value is some node's proposal */
  bool validity_honest;   /* ... and a non-faulty node proposed it */
  bool faulty_origin_allowed; /* set by the runner: the inputs of faulty nodes are valid, so a decided value that only
                                 faulty nodes proposed is not a violation */
  bool external_validity; /* every non-faulty node that committed held a valid vote for its value */
  struct adversary_draw adversary;
  struct fairness_result fairness;
  int n_ledger_violations;
  sim_node *ledger_violations; /* nodes whose retained bytes exceeded memory_cap */
  int compliant;               /* -1 not evaluated, 0 no, 1 yes */
  char compliance_reason[120];
};

/* A record with the identity fields set, n zeroed parties with their ids, every timestamp at
 * SIM_TIME_NEVER, behaviour "none", the safety flags true and compliant = -1. */
void result_run_init(struct result_run *r, int run_id, const uint64_t seeds[SIM_STREAMS], int n, int f, int q, int w);
void result_run_free(struct result_run *r);

/* Replaces an owned node list / byte string of a record by a copy of the argument. */
void result_set_nodes(sim_node **list, int *count, const sim_node *src, int n);
void result_set_bytes(struct bytes *dst, struct bytes src);

/* The population of every latency metric: neither faulty nor crashed. */
static inline bool party_counts(const struct party_result *p) { return !p->faulty && !p->crashed; }

/* Binary transfer between a worker process and the runner. result_run_write returns 0 or -1.
 * result_run_read returns 0 on success, 1 on a clean end of file and -1 on a truncated or malformed
 * record; on success the record must be released with result_run_free. */
int result_run_write(const struct result_run *r, FILE *f);
int result_run_read(struct result_run *r, FILE *f);

#endif
