/* The toy protocol of toy_glue.c, linked into the simulator itself under the prefix `toybuiltin_`, so
 * that `protocol_c = toy` works without any shared library. */
#define GLUE(name) toybuiltin_##name
#include "toy_glue.c"

#include "protocol_layer/driver/glue_vtable.h"

const struct glue_vtable toy_builtin_vtable = {
    .abi = toybuiltin_abi,
    .init = toybuiltin_init,
    .describe = toybuiltin_describe,
    .live_states = toybuiltin_live_states,
    .session_new = toybuiltin_session_new,
    .session_free = toybuiltin_session_free,
    .node_init = toybuiltin_node_init,
    .state_free = toybuiltin_state_free,
    .add_valid_vote = toybuiltin_add_valid_vote,
    .propose = toybuiltin_propose,
    .handle_msg = toybuiltin_handle_msg,
    .local_step = toybuiltin_local_step,
    .asks_deliv_deal = toybuiltin_asks_deliv_deal,
    .asks_deliv_eval = toybuiltin_asks_deliv_eval,
    .crh_deliv_eval = toybuiltin_crh_deliv_eval,
    .mark_returned = toybuiltin_mark_returned,
    .request = toybuiltin_request,
    .list_bytes = toybuiltin_list_bytes,
    .list_deal = toybuiltin_list_deal,
    .list_eval = toybuiltin_list_eval,
    .list_free = toybuiltin_list_free,
    .try_return = toybuiltin_try_return,
    .value_free = toybuiltin_value_free,
};
