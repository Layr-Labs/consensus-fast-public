/* The glue interface: the plain-C functions every protocol library exports.
 *
 * A protocol library is one shared object. For an extracted C package it is the package's C files, the
 * Lean runtime and lean_glue.c, which implements this interface on top of the seventeen `sim_*`
 * functions of the export module (sim_abi.h). The simulator binary itself contains no Lean header and
 * links against no Lean library: the driver (driver.c) loads the library and calls only what is
 * declared here. toy_glue.c implements the same interface for a small protocol written in C, so that
 * everything above the glue can be built and tested without a Lean toolchain.
 *
 * Handles (`void *`) are opaque. Ownership:
 *   - a session handle lives from glue_session_new to glue_session_free;
 *   - a state handle is owned by the caller; a handler consumes the handle it is given and returns
 *     the new one; glue_try_return only reads it; glue_state_free releases it;
 *   - byte strings passed in are copied or used only during the call;
 *   - a list returned by glue_request, and the byte strings read from it, live until glue_list_free;
 *     the value returned by glue_try_return lives until glue_value_free. */
#ifndef SIM_GLUE_H
#define SIM_GLUE_H

#include <stddef.h>
#include <stdint.h>

#define SIM_GLUE_ABI 2

/* The functions carry the prefix `glue_` in a shared library. The toy protocol is also linked into
 * the simulator itself, under another prefix. */
#ifndef GLUE
#define GLUE(name) glue_##name
#endif

struct glue_bytes {
  const uint8_t *ptr;
  size_t len;
};

struct glue_list {
  void *obj;
  size_t count;
};

/* The request handlers of the poll cycle, in its order. */
enum glue_req {
  GLUE_SEND,             /* list of payloads */
  GLUE_ASKS_ACTIVATE,    /* list of deals */
  GLUE_ASKS_DEAL,        /* list of tags */
  GLUE_ASKS_RECONSTRUCT, /* list of deals */
  GLUE_ASKS_CALL_EVAL,   /* list of evaluations */
  GLUE_CRH_CALL_EVAL,    /* list of strings */
  GLUE_REQS
};

/* SIM_GLUE_ABI of the library. */
int GLUE(abi)(void);
/* One-time start-up of the library. First its runtime, which is not code of the protocol; then
 * `before_protocol` is called, if it is not NULL; then the protocol's own start-up code runs (the
 * initializers of its modules). Whoever loads the library can therefore change what the process may
 * do between the two. Returns 0, or -1 with a message in err. */
int GLUE(init)(void (*before_protocol)(void), char *err, size_t errlen);
/* One line about the library, for logs. */
const char *GLUE(describe)(void);
/* State handles alive (created and not yet consumed or freed): the reference-count audit. */
int64_t GLUE(live_states)(void);

/* samples = 0: the committee lists every q-subset and every w-subset; otherwise `samples` random
 * subsets of each size, drawn from `seed`. */
void *GLUE(session_new)(uint64_t n, uint64_t q, uint64_t w, uint64_t asks_int_max, uint64_t samples, uint64_t seed);
void GLUE(session_free)(void *session);

void *GLUE(node_init)(void *session, uint64_t nid);
void GLUE(state_free)(void *state);

void *GLUE(add_valid_vote)(void *session, uint64_t nid, struct glue_bytes value, void *state);
void *GLUE(propose)(void *session, uint64_t nid, struct glue_bytes value, void *state);
void *GLUE(handle_msg)(void *session, uint64_t nid, uint64_t sender, struct glue_bytes payload, void *state);
void *GLUE(local_step)(void *session, uint64_t nid, void *state, uint64_t rand);
void *GLUE(asks_deliv_deal)(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, void *state);
void *GLUE(asks_deliv_eval)(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, struct glue_bytes data,
                            uint64_t value, void *state);
void *GLUE(crh_deliv_eval)(void *session, uint64_t nid, struct glue_bytes str, struct glue_bytes digest, void *state);
void *GLUE(mark_returned)(void *session, uint64_t nid, void *state);

/* One request handler (`which` is an enum glue_req): returns the new state and fills *out. */
void *GLUE(request)(int which, void *session, uint64_t nid, void *state, struct glue_list *out);
/* Element i of a list of payloads, tags or strings. */
struct glue_bytes GLUE(list_bytes)(const struct glue_list *l, size_t i);
/* Element i of a list of deals. */
void GLUE(list_deal)(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag);
/* Element i of a list of evaluations. */
void GLUE(list_eval)(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag, struct glue_bytes *data);
void GLUE(list_free)(struct glue_list *l);

/* tryReturn. Returns 0 for `none`. For `some v` returns 1, the bytes of v in *value and a handle in
 * *keep that keeps them alive. */
int GLUE(try_return)(void *session, uint64_t nid, void *state, struct glue_bytes *value, void **keep);
void GLUE(value_free)(void *keep);

#endif
