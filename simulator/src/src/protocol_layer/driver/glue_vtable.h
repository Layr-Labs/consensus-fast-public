/* The glue interface as a table of function pointers: what the driver holds for a loaded library. */
#ifndef SIM_GLUE_VTABLE_H
#define SIM_GLUE_VTABLE_H

#include <stddef.h>
#include <stdint.h>

/* glue.h declares the functions under the prefix chosen by GLUE; here only its types are needed. */
#include "protocol_layer/driver/glue.h"

struct glue_vtable {
  int (*abi)(void);
  int (*init)(void (*before_protocol)(void), char *err, size_t errlen);
  const char *(*describe)(void);
  int64_t (*live_states)(void);
  void *(*session_new)(uint64_t n, uint64_t q, uint64_t w, uint64_t asks_int_max, uint64_t samples, uint64_t seed);
  void (*session_free)(void *session);
  void *(*node_init)(void *session, uint64_t nid);
  void (*state_free)(void *state);
  void *(*add_valid_vote)(void *session, uint64_t nid, struct glue_bytes value, void *state);
  void *(*propose)(void *session, uint64_t nid, struct glue_bytes value, void *state);
  void *(*handle_msg)(void *session, uint64_t nid, uint64_t sender, struct glue_bytes payload, void *state);
  void *(*local_step)(void *session, uint64_t nid, void *state, uint64_t rand);
  void *(*asks_deliv_deal)(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, void *state);
  void *(*asks_deliv_eval)(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, struct glue_bytes data,
                           uint64_t value, void *state);
  void *(*crh_deliv_eval)(void *session, uint64_t nid, struct glue_bytes str, struct glue_bytes digest, void *state);
  void *(*mark_returned)(void *session, uint64_t nid, void *state);
  void *(*request)(int which, void *session, uint64_t nid, void *state, struct glue_list *out);
  struct glue_bytes (*list_bytes)(const struct glue_list *l, size_t i);
  void (*list_deal)(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag);
  void (*list_eval)(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag, struct glue_bytes *data);
  void (*list_free)(struct glue_list *l);
  int (*try_return)(void *session, uint64_t nid, void *state, struct glue_bytes *value, void **keep);
  void (*value_free)(void *keep);
};

/* The toy protocol linked into the simulator (toy_builtin.c). */
extern const struct glue_vtable toy_builtin_vtable;

#endif
