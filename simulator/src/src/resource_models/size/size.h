/* Message size model (docs/architecture.md 3.4.2): bytes on the wire = header + payload length, for
 * every datagram class. A protocol payload has its real encoded length; a functionality datagram has
 * the fixed payload length the functionality servers give it (asks_share_bytes, asks_recon_bytes). */
#ifndef SIM_SIZE_H
#define SIM_SIZE_H

#include "common/sigs.h"

struct size_params {
  sim_bytes header; /* bytes added to every datagram */
};

struct size size_create(const struct size_params *p);

#endif
