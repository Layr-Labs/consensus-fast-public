/* Scenario driver (docs/architecture.md 3.5.2): environment conditions applied on top of the resource
 * models. It decides the CPU speed factor of every node over time and the actual arrival time of
 * every datagram, never earlier than the eligible time the network model computed.
 *
 *   spike      extra one-way delay on selected links during a window
 *   partition  datagrams between different groups sent during a window are held until it ends
 *   slow       a node's CPU speed factor during a window
 *   cpu_speed  static speed factor per node
 *   fifo       per-link FIFO: a datagram never arrives before an earlier one on the same link
 *   hold       a public policy that delays honest messages: a seeded fraction of the non-faulty
 *              senders has its datagrams with the selected parity of the send counter delayed by a
 *              fixed time. Every held message is released: `schedule` always returns a finite time.
 *
 * A window is active for a datagram when from <= now < to, `now` being its send time. Decisions use
 * only the scenario's own stream (to select the held senders) and public history.
 *
 * Preconditions on the params (the configuration loader enforces them): speed factors are > 0; the
 * delay of a spike and of the hold policy is >= 0. A node id outside 0 .. n-1 in a window matches
 * nothing. */
#ifndef SIM_SCENARIO_H
#define SIM_SCENARIO_H

#include "common/sigs.h"

enum scenario_window_kind { WIN_SPIKE, WIN_PARTITION, WIN_SLOW };
enum scenario_links { LINKS_ALL, LINKS_PARTY, LINKS_PAIRS };
enum scenario_parity { HOLD_ANY, HOLD_ODD, HOLD_EVEN };

struct scenario_window {
  enum scenario_window_kind kind;
  sim_time from, to;
  /* WIN_SPIKE: `delta` more delay on the selected links */
  sim_time delta;
  enum scenario_links links;
  sim_node party;   /* LINKS_PARTY: every link from or to this node */
  sim_node *pairs;  /* LINKS_PAIRS: 2 * n_pairs node ids, both directions of each pair */
  size_t n_pairs;
  /* WIN_PARTITION: group id of every node (n entries) */
  int *group;
  /* WIN_SLOW: speed factor of `node` during the window */
  sim_node node;
  double factor;
};

struct scenario_hold {
  bool enabled;
  double frac; /* fraction of the non-faulty senders that are held, each selected independently */
  enum scenario_parity parity;
  sim_time delay;
};

struct scenario_params {
  struct scenario_window *windows; /* applied in this order */
  size_t n_windows;
  bool fifo;
  struct scenario_hold hold;
  double *cpu_speed; /* n static factors, or NULL for 1.0 everywhere */
};

/* `faulty` has n flags (NULL = none); faulty senders are exempt from the hold policy. The params are
 * copied: the caller may release them after the call. */
struct scenario scenario_create(const struct scenario_params *p, int n, const bool *faulty, uint64_t seed);

/* Whether the hold policy selected `node` in this instance (for tests and reports). */
bool scenario_holds(const struct scenario *s, sim_node node);

#endif
