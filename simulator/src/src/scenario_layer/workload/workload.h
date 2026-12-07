/* Workload driver (docs/architecture.md 3.5.1): the inputs (proposals), the valid votes and their
 * times. All knowledge of "when is which input available and valid where" lives here.
 *
 * one_shot: every node proposes one value of `input_size` bytes at time 0. Values:
 *   distinct  node i proposes sim_distinct_value(i)
 *   same      every node proposes sim_distinct_value(0)
 *   random    every node proposes independent random bytes
 * Valid votes, the realisation of the MvaSpreadM assumption with voteDelay = 0: the input of every
 * non-faulty node becomes a valid vote at every node at time 0. The input of a faulty node is valid
 * nowhere. Faulty nodes receive the same valid votes as the others: a Byzantine node may follow the
 * protocol, and the adversary decides what it does with them.
 *
 * Inputs of faulty nodes (`faulty_inputs_valid`). By default the input of a faulty node is valid
 * nowhere, so a node that holds a valid vote for a value knows that a non-faulty node proposed it.
 * With faulty_inputs_valid the input of a faulty node is a valid vote at every node, like any other
 * input, and holding a valid vote says nothing about who proposed the value. Only the inputs of the
 * workload are meant: the second input of a split-brain node is the adversary's and stays valid
 * nowhere. In what follows "non-faulty input" then reads "input".
 *
 * Private votes (`private_votes` > 0). When every node holds the same valid votes at time 0, that set
 * is common knowledge before any message is exchanged, and a protocol can agree by applying one rule
 * to it. With private votes every node also holds `private_votes` valid values of its own at time 0:
 * random values of `input_size` bytes that no node proposes and no other node holds. At
 * `private_spread` the private votes of every node become valid votes at every other node, which
 * keeps the execution inside the MvaSpreadM assumption (voteDelay = private_spread). A protocol that
 * only checks the proposals it receives against its valid votes is not affected; a protocol that
 * picks a value out of its valid votes picks one the others do not hold until the spread.
 *
 * Spread of the inputs (`input_spread` > 0). With input_spread = 0 every node holds the valid votes
 * for all non-faulty inputs at time 0: the inputs are distributed before the execution starts, and no
 * node pays for learning another node's value. With input_spread = T > 0 a node starts with its own
 * input only. At time 0 it receives its proposal and, unless it is faulty, the valid vote for its own
 * input. At time T it receives the valid votes for the inputs of the other non-faulty nodes, and with
 * private votes its own private votes in the same batch, so that neither the time nor the order of a
 * vote tells whether another node holds it. T is counted from time 0. The latency clock t1 (every
 * non-faulty node has proposed) starts there without private votes, and one input step later with
 * them, because the vote for a node's own input precedes its proposal. T is meant to be the time one
 * node needs to send its input to another: one propagation delay plus the transfer of the value. It
 * keeps the execution inside the MvaSpreadM assumption (voteDelay = T, or private_spread with private
 * votes). input_spread must not be later than private_spread.
 *
 * Order of the returned list.
 *   Without private votes: every proposal comes before every valid vote, proposals by node, valid
 *   votes by receiving node and then by source node. A node therefore handles its proposal first.
 *   With private votes: for every node in turn, its valid votes of time 0 (the inputs of the
 *   non-faulty nodes and its private votes) in a random order of its own, then its proposal; after
 *   these, the spread, by receiving node, then by owner, then by index. A node therefore holds its
 *   whole set of time 0 before it handles its proposal, and neither the order nor the position of a
 *   vote tells whether another node holds it.
 *   With input_spread > 0, without private votes: the proposals by node, then the valid vote of
 *   every non-faulty node for its own input, all at time 0; then, at input_spread, the valid votes
 *   for the other non-faulty inputs, by receiving node and then by source node.
 *   With input_spread > 0 and private votes: for every node in turn, at time 0, the valid vote for
 *   its own input (a non-faulty node) and then its proposal; then, at input_spread, for every node in
 *   turn, the valid votes for the other non-faulty inputs and its private votes in a random order of
 *   its own; after these, the spread of the private votes as above.
 *
 * The `source` of a valid vote for an input is the node that proposes it; the `source` of a private
 * vote is the node that owns it.
 *
 * Random draws, all from the workload stream, in this order: the n values of `random` inputs, in
 * node order; with private votes, the private values in node order and then by index (a value that
 * equals an input or an earlier private value is drawn again), then one shuffle per node, in node
 * order. Without private votes nothing else is drawn. input_spread changes no value; with private votes
 * the shuffle of a node then covers the votes of time input_spread, one fewer for a non-faulty node. */
#ifndef SIM_WORKLOAD_H
#define SIM_WORKLOAD_H

#include "common/sigs.h"

enum workload_inputs { INPUTS_DISTINCT, INPUTS_SAME, INPUTS_RANDOM };

/* Private votes need room for distinct values: input_size must be at least this many bytes. */
#define WORKLOAD_PRIVATE_MIN_SIZE 8

struct workload_params {
  enum workload_inputs inputs;
  sim_bytes input_size;
  int private_votes;       /* valid values that only one node holds at time 0; 0 = none */
  sim_time private_spread; /* when the private votes become valid at every node; read if private_votes > 0 */
  sim_time input_spread;   /* when a node receives the valid votes for the other nodes' inputs and its own private
                              votes; 0 = at time 0 */
  bool faulty_inputs_valid; /* the input of a faulty node is a valid vote at every node, like any other input */
};

/* `faulty` has n flags (NULL = no faulty node). */
struct workload workload_create(const struct workload_params *p, int n, const bool *faulty, uint64_t seed);

/* The value node i proposes (for reports and tests). */
struct bytes workload_value(const struct workload *w, sim_node i);

/* Private vote j of node i, 0 <= j < private_votes (for tests). */
struct bytes workload_private_value(const struct workload *w, sim_node i, int j);

#endif
