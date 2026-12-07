/* Network model (docs/architecture.md 3.4.1): constant propagation delay, one shared uplink FIFO queue
 * and one shared downlink FIFO queue per node, the same bandwidth for every node.
 *
 *   tx_start = max(now, uplink_free[src])          queueing at the sender
 *   tx_end   = tx_start + bytes*8 / bw_up          transmission
 *   eligible = tx_end + delta                      propagation            (send)
 *   deliver  = max(arrive, downlink_free[dst]) + bytes*8 / bw_down        (receive)
 *
 * A bandwidth of 0 is unlimited: no transmission time and no queueing in that direction. */
#ifndef SIM_NETWORK_H
#define SIM_NETWORK_H

#include "common/sigs.h"

struct network_params {
  sim_time delta;  /* one-way propagation delay of every link */
  int64_t bw_up;   /* bits per second, 0 = unlimited */
  int64_t bw_down; /* bits per second, 0 = unlimited */
  sim_bytes packet_header; /* bytes of the header of a packet; 0 = datagrams travel without packets */
};

/* The most datagram bytes one packet carries (the payload of a TCP segment on Ethernet). */
#define NETWORK_PACKET_ROOM 1448

struct network network_create(const struct network_params *p, int n, uint64_t seed);

#endif
