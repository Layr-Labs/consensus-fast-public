/* Network model: constant delay, shared uplink and downlink FIFO queues (see network.h). */
#include "resource_models/network/network.h"

#include <assert.h>
#include <stdlib.h>

#include "common/util.h"

struct net {
  struct network_params p;
  int n;
  sim_time *uplink_free;   /* per node: time its uplink finishes the last datagram queued so far */
  sim_time *downlink_free; /* per node: idem for its downlink */
  sim_time *pkt_start;     /* per ordered pair: when the transmission of the last packet to dst starts */
  sim_time *pkt_prev;      /* per ordered pair: idem for the packet before it */
  sim_bytes *pkt_room;     /* per ordered pair: datagram bytes that packet can still take */
  sim_bytes last;          /* bytes charged by the last send */
};

static sim_time net_send(void *self, sim_time now, sim_node src, sim_node dst, sim_bytes bytes) {
  struct net *t = self;
  assert(src >= 0 && src < t->n && dst >= 0 && dst < t->n);
  assert(now >= 0 && bytes >= 0);
  /* Packets. A datagram joins the last packet to the same destination while that packet still waits
   * for the uplink and has room; otherwise it starts a packet and pays its header. */
  if (t->p.packet_header > 0) {
    size_t at = (size_t)src * (size_t)t->n + (size_t)dst;
    sim_time free_at = now > t->uplink_free[src] ? now : t->uplink_free[src];
    if (t->p.bw_up != 0 && t->pkt_prev[at] > now && t->pkt_room[at] >= bytes) {
      t->pkt_room[at] -= bytes;
    } else {
      t->pkt_prev[at] = t->pkt_start[at];
      t->pkt_start[at] = free_at;
      t->pkt_room[at] = bytes >= NETWORK_PACKET_ROOM ? 0 : NETWORK_PACKET_ROOM - bytes;
      bytes += t->p.packet_header * (1 + bytes / (NETWORK_PACKET_ROOM + 1));
    }
  }
  t->last = bytes;
  if (t->p.bw_up == 0) return now + t->p.delta;
  sim_time start = now > t->uplink_free[src] ? now : t->uplink_free[src];
  sim_time end = start + units_tx_time(bytes, t->p.bw_up);
  t->uplink_free[src] = end;
  return end + t->p.delta;
}

static sim_time net_receive(void *self, sim_time arrive, sim_node dst, sim_bytes bytes) {
  struct net *t = self;
  assert(dst >= 0 && dst < t->n);
  assert(arrive >= 0 && bytes >= 0);
  if (t->p.bw_down == 0) return arrive;
  sim_time start = arrive > t->downlink_free[dst] ? arrive : t->downlink_free[dst];
  sim_time done = start + units_tx_time(bytes, t->p.bw_down);
  t->downlink_free[dst] = done;
  return done;
}

static sim_bytes net_charged(void *self) { return ((struct net *)self)->last; }

static void net_destroy(void *self) {
  struct net *t = self;
  if (!t) return;
  free(t->uplink_free);
  free(t->downlink_free);
  free(t->pkt_start);
  free(t->pkt_prev);
  free(t->pkt_room);
  free(t);
}

struct network network_create(const struct network_params *p, int n, uint64_t seed) {
  assert(p && n > 0);
  assert(p->delta >= 0 && p->bw_up >= 0 && p->bw_down >= 0 && p->packet_header >= 0);
  (void)seed; /* the constant-delay model has no randomness */
  struct net *t = xcalloc(1, sizeof *t);
  t->p = *p;
  t->n = n;
  t->uplink_free = xcalloc((size_t)n, sizeof *t->uplink_free);
  t->downlink_free = xcalloc((size_t)n, sizeof *t->downlink_free);
  t->pkt_start = xcalloc((size_t)n * (size_t)n, sizeof *t->pkt_start);
  t->pkt_prev = xcalloc((size_t)n * (size_t)n, sizeof *t->pkt_prev);
  t->pkt_room = xcalloc((size_t)n * (size_t)n, sizeof *t->pkt_room);
  struct network net = {.self = t, .send = net_send, .receive = net_receive, .charged = net_charged, .destroy = net_destroy};
  return net;
}
