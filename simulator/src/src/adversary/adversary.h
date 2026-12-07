/* Adversary (docs/architecture.md 3.3): which nodes are faulty and how they behave.
 *
 * adversary_create draws, from the adversary's own stream and in a fixed order, one behaviour from the
 * allowed list, the faulty set and the parameters of the behaviour. adversary_wrap returns a protocol
 * with the same interface as the one it is given: calls of non-faulty nodes are delegated unchanged,
 * calls of faulty nodes produce the drawn behaviour. With behaviour none it is the identity.
 *
 *   none         no faulty node
 *   crash        the faulty nodes stop at crash_at (0 = never started); realised by the engine from
 *                adversary_crashes, the wrapper changes nothing
 *   withhold     the faulty nodes run the protocol, but their payloads and the datagrams the
 *                functionality servers send on their behalf never reach the target set of honest nodes
 *   split_brain  each faulty node holds two states with different inputs; the payloads of the first
 *                reach only group A of the honest nodes, those of the second only group B; both reach
 *                the faulty nodes. Messages and callbacks delivered to the node go to both states.
 *   garbage      (in addition to any behaviour with running faulty nodes) every garbage_period the
 *                faulty nodes broadcast one payload of garbage_bytes random bytes
 *
 * No behaviour needs protocol knowledge, and a behaviour reads nothing but the faulty node's own
 * (opaque) state, the messages it received and the adversary's stream. Faulty traffic is charged like
 * honest traffic: the wrapper only restricts destinations.
 *
 * Sets given as party lists (faulty_set, withhold_set, split) are normalised: sorted, without
 * duplicates, and for targets and group A restricted to honest nodes. `func_allow` of a node the
 * wrapper does not restrict is that of the wrapped protocol (NULL for the driver). */
#ifndef SIM_ADVERSARY_H
#define SIM_ADVERSARY_H

#include "common/protocol.h"
#include "common/result.h"
#include "common/sigs.h"

enum adv_behaviour { ADV_NONE, ADV_CRASH, ADV_WITHHOLD, ADV_SPLIT_BRAIN, ADV_BEHAVIOURS };
/* "none", "crash", "withhold", "split_brain" */
extern const char *const adv_behaviour_names[ADV_BEHAVIOURS];

enum adv_count { ADV_COUNT_F, ADV_COUNT_K, ADV_COUNT_RANDOM };
enum adv_subset_kind { ADV_SUBSET_RANDOM, ADV_SUBSET_SIZE, ADV_SUBSET_PARTIES };

/* A set of honest nodes: drawn with a random size in [1, honest-1], drawn with a given size (clipped
 * to that range), or given. */
struct adv_subset {
  enum adv_subset_kind kind;
  int size;
  sim_node *parties;
  int n_parties;
};

struct adversary_params {
  enum adv_behaviour allowed[ADV_BEHAVIOURS]; /* one is drawn per execution, uniformly */
  int n_allowed;                              /* 0 means none */
  enum adv_count count;                       /* how many faulty nodes: f, a number, or random in [1, f] */
  int count_k;
  bool set_given;                             /* faulty_set = parties=...: placement instead of a draw */
  sim_node *faulty_set;
  int n_faulty_set;
  sim_node **run_sets;                        /* faulty_set = runs=...: the set of execution k is run_sets[k] */
  int *n_run_sets;
  int n_runs_given;                           /* 0: one rule for every execution */
  bool crash_random;                          /* crash time uniform in [0, t_max] instead of crash_at */
  sim_time crash_at;
  struct adv_subset withhold_set;             /* withhold: the targets */
  struct adv_subset split;                    /* split_brain: group A; group B is the rest */
  bool split_input_random;                    /* second input: random bytes, or ... */
  uint64_t split_input_id;                    /* ... sim_distinct_value(split_input_id) */
  sim_bytes input_size;                       /* length of that input */
  sim_bytes garbage_bytes;                    /* garbage: payload length, 0 = off */
  sim_time garbage_period;                    /* garbage: period, 0 = off */
};

struct adversary;

/* The draw of one execution. f is the fault bound of the profile; with f == 0 the behaviour is none. */
struct adversary *adversary_create(const struct adversary_params *p, int n, int f, sim_time t_max, uint64_t seed);

/* The parameters of execution k: `p` itself, or, when every execution has a set of its own
 * (faulty_set = runs=...), a copy of `p` whose placement is the set of execution k. The copy shares the
 * memory of `p` and must not be freed. k must be below n_runs_given in that case. */
static inline struct adversary_params adversary_params_of_run(const struct adversary_params *p, int k) {
  struct adversary_params q = *p;
  if (p->n_runs_given > 0) {
    q.set_given = true;
    q.faulty_set = p->run_sets[k];
    q.n_faulty_set = p->n_run_sets[k];
  }
  return q;
}

void adversary_destroy(struct adversary *a);

enum adv_behaviour adversary_behaviour(const struct adversary *a);
/* n flags: member of the faulty set. */
const bool *adversary_faulty(const struct adversary *a);
/* The crash events the engine must schedule; empty unless the behaviour is crash. */
size_t adversary_crashes(const struct adversary *a, const struct crash_event **out);
/* Whether adversary_wrap needs a second protocol instance (behaviour split_brain). */
bool adversary_needs_shadow(const struct adversary *a);
/* Copies the draw into the record (the lists are owned by the record afterwards). */
void adversary_record(const struct adversary *a, struct adversary_draw *out);

/* The wrapper. `inner` drives every node. `shadow` is a second, independent instance of the same
 * protocol; it holds the second state of the split-brain nodes and is NULL unless
 * adversary_needs_shadow. `now` points to the simulated clock (read-only); it may be NULL when the
 * garbage behaviour is off. The returned protocol owns `inner` and `shadow`: its destroy destroys
 * them. The adversary must outlive it. */
struct protocol adversary_wrap(struct adversary *a, struct protocol inner, const struct protocol *shadow, const sim_time *now);

#endif
