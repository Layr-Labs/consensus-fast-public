/* Tests of the network model: constant delay, FIFO spacing on the shared uplink, independent senders,
 * downlink queueing, unlimited bandwidth, rounding, causality and determinism.
 *
 * Reference numbers: 1250 bytes are 10 000 bits, which take 100 us = 100 000 ns at 100 Mbit/s. */
#include "resource_models/network/network.h"

#include "common/rng.h"
#include "common/test_util.h"

#define MS SIM_NS_PER_MS
#define MBIT 1000000

static struct network make(sim_time delta, int64_t bw_up, int64_t bw_down, int n) {
  struct network_params p = {.delta = delta, .bw_up = bw_up, .bw_down = bw_down};
  return network_create(&p, n, 1);
}

static void test_constant_delay(void) {
  T_SECTION("network: constant delay, unlimited bandwidth");
  struct network net = make(50 * MS, 0, 0, 4);
  T_CHECK_INT("a datagram sent at 0 is eligible at delta", net.send(net.self, 0, 0, 1, 1000), 50000000);
  T_CHECK_INT("the delay is added to the send time", net.send(net.self, 7, 2, 3, 123456), 50000007);
  T_CHECK_INT("every link has the same delay", net.send(net.self, 7, 3, 0, 1), 50000007);
  bool flat = true;
  for (int k = 0; k < 100; k++) flat = flat && net.send(net.self, 1000, 0, 1 + k % 3, 1000000) == 50001000;
  T_CHECK("unlimited uplink: no transmission time and no queueing, whatever the size", flat);
  T_CHECK_INT("unlimited downlink: into the inbox at arrival", net.receive(net.self, 50000000, 1, 1000), 50000000);
  bool flat_down = true;
  for (int k = 0; k < 100; k++) flat_down = flat_down && net.receive(net.self, 50000000, 1, 1000000) == 50000000;
  T_CHECK("unlimited downlink: datagrams arriving together do not queue", flat_down);
  /* an unlimited direction keeps no queue at all: an answer never depends on the calls before it */
  T_CHECK_INT("unlimited uplink is stateless: an earlier send time asked afterwards", net.send(net.self, 500, 0, 1, 1000000), 50000500);
  T_CHECK_INT("unlimited downlink is stateless: an earlier arrival asked afterwards", net.receive(net.self, 40000000, 1, 1000000), 40000000);
  net.destroy(net.self);

  struct network zero = make(0, 0, 0, 2);
  T_CHECK_INT("delta = 0 and unlimited bandwidth: eligible at the send time", zero.send(zero.self, 123, 0, 1, 99999), 123);
  T_CHECK_INT("delta = 0 and unlimited bandwidth: delivered at arrival", zero.receive(zero.self, 123, 1, 99999), 123);
  zero.destroy(zero.self);
}

static void test_uplink(void) {
  T_SECTION("network: FIFO spacing on the shared uplink");
  struct network net = make(50 * MS, 100 * MBIT, 0, 4);
  /* sender 0 hands five datagrams to its uplink at time 0 */
  T_CHECK_INT("first datagram: 100 us of transmission, then delta", net.send(net.self, 0, 0, 1, 1250), 50100000);
  T_CHECK_INT("second datagram waits for the first", net.send(net.self, 0, 0, 2, 1250), 50200000);
  T_CHECK_INT("third datagram waits for both", net.send(net.self, 0, 0, 3, 1250), 50300000);
  T_CHECK_INT("a datagram twice as long takes twice as long", net.send(net.self, 0, 0, 1, 2500), 50500000);
  T_CHECK_INT("an empty datagram queues but takes no transmission time", net.send(net.self, 0, 0, 2, 0), 50500000);

  T_SECTION("network: senders do not queue behind each other");
  T_CHECK_INT("sender 1 starts at once although sender 0 is busy", net.send(net.self, 0, 1, 0, 1250), 50100000);
  T_CHECK_INT("sender 2 starts at its own send time", net.send(net.self, 250000, 2, 0, 1250), 50350000);
  T_CHECK_INT("sender 1 again, its queue has drained", net.send(net.self, 250000, 1, 3, 1250), 50350000);
  T_CHECK_INT("one uplink per node, not per link: a copy to another destination queues behind",
              net.send(net.self, 250000, 1, 0, 1250), 50450000);

  T_SECTION("network: a send after the queue drained starts at now");
  /* the uplink of sender 0 is free from 500 us on */
  T_CHECK_INT("late send starts at now, not at the old queue end", net.send(net.self, 1000000, 0, 1, 1250), 51100000);
  T_CHECK_INT("a send while the uplink is busy waits for it", net.send(net.self, 1050000, 0, 2, 1250), 51200000);
  T_CHECK_INT("a send exactly when the uplink becomes free starts at once", net.send(net.self, 1200000, 0, 3, 1250), 51300000);
  T_CHECK_INT("the uplink queue does not delay the receiver side", net.receive(net.self, 51300000, 3, 1250), 51300000);
  net.destroy(net.self);

  T_SECTION("network: a broadcast is n-1 sends, each charged");
  struct network b = make(50 * MS, 100 * MBIT, 0, 4);
  /* 12 500 bytes = 100 000 bits = 1 ms each */
  T_CHECK_INT("copy to node 0", b.send(b.self, 5 * MS, 3, 0, 12500), 56000000);
  T_CHECK_INT("copy to node 1", b.send(b.self, 5 * MS, 3, 1, 12500), 57000000);
  T_CHECK_INT("copy to node 2", b.send(b.self, 5 * MS, 3, 2, 12500), 58000000);
  b.destroy(b.self);
}

static void test_downlink(void) {
  T_SECTION("network: downlink queueing");
  struct network net = make(50 * MS, 0, 100 * MBIT, 4);
  T_CHECK_INT("the uplink is unlimited here", net.send(net.self, 0, 0, 2, 1250), 50000000);
  /* three datagrams reach the link of node 2 together */
  T_CHECK_INT("first arrival: 100 us of transmission", net.receive(net.self, 50000000, 2, 1250), 50100000);
  T_CHECK_INT("second arrival waits for the first", net.receive(net.self, 50000000, 2, 1250), 50200000);
  T_CHECK_INT("third arrival waits for both", net.receive(net.self, 50000000, 2, 1250), 50300000);
  T_CHECK_INT("another receiver has its own downlink", net.receive(net.self, 50000000, 3, 1250), 50100000);
  T_CHECK_INT("an arrival while the downlink is busy waits for it", net.receive(net.self, 50250000, 2, 1250), 50400000);
  T_CHECK_INT("an arrival after the queue drained starts at its arrival", net.receive(net.self, 60000000, 2, 1250), 60100000);
  T_CHECK_INT("an empty datagram queues but takes no transmission time", net.receive(net.self, 60050000, 2, 0), 60100000);
  T_CHECK_INT("a datagram twice as long takes twice as long", net.receive(net.self, 70000000, 2, 2500), 70200000);
  net.destroy(net.self);
}

static void test_both_directions(void) {
  T_SECTION("network: both directions, different bandwidths");
  /* 1000 bytes = 8000 bits: 1 ms at 8 Mbit/s, 2 ms at 4 Mbit/s */
  struct network net = make(10 * MS, 8 * MBIT, 4 * MBIT, 4);
  sim_time e1 = net.send(net.self, 0, 0, 1, 1000);
  sim_time e2 = net.send(net.self, 0, 0, 1, 1000);
  T_CHECK_INT("eligible 1: 1 ms + 10 ms", e1, 11000000);
  T_CHECK_INT("eligible 2: 2 ms + 10 ms", e2, 12000000);
  T_CHECK_INT("delivery 1: 2 ms on the downlink", net.receive(net.self, e1, 1, 1000), 13000000);
  T_CHECK_INT("delivery 2 waits for delivery 1", net.receive(net.self, e2, 1, 1000), 15000000);
  net.destroy(net.self);

  T_SECTION("network: the uplink and the downlink of one node are separate queues");
  /* node 1 sends and receives at the same time: 1000 bytes take 1 ms up and 2 ms down */
  struct network duplex = make(10 * MS, 8 * MBIT, 4 * MBIT, 3);
  T_CHECK_INT("node 1 sends: 1 ms + 10 ms", duplex.send(duplex.self, 0, 1, 0, 1000), 11000000);
  T_CHECK_INT("node 1 receives meanwhile: its busy uplink does not delay the downlink", duplex.receive(duplex.self, 0, 1, 3000), 6000000);
  T_CHECK_INT("node 1 sends again: its busy downlink does not delay the uplink", duplex.send(duplex.self, 0, 1, 2, 1000), 12000000);
  T_CHECK_INT("node 1 receives again: behind the first arrival only", duplex.receive(duplex.self, 0, 1, 1000), 8000000);
  duplex.destroy(duplex.self);

  T_SECTION("network: the benchmark profile (50 ms, 100 Mbit/s both ways)");
  /* a 512-byte input, which is 512 bytes on the wire: 4096 bits = 40 960 ns */
  struct network prof = make(50 * MS, 100 * MBIT, 100 * MBIT, 4);
  sim_time e = prof.send(prof.self, 0, 0, 1, 512);
  T_CHECK_INT("eligible", e, 50040960);
  T_CHECK_INT("into the inbox", prof.receive(prof.self, e, 1, 512), 50081920);
  prof.destroy(prof.self);

  T_SECTION("network: transmission times are rounded down to whole nanoseconds");
  struct network slow = make(0, 3, 7, 2);
  T_CHECK_INT("1 byte at 3 bit/s: 8e9 / 3 ns", slow.send(slow.self, 0, 0, 1, 1), 2666666666LL);
  T_CHECK_INT("each datagram is rounded on its own", slow.send(slow.self, 0, 0, 1, 1), 5333333332LL);
  T_CHECK_INT("1 byte at 7 bit/s: 8e9 / 7 ns", slow.receive(slow.self, 0, 1, 1), 1142857142LL);
  slow.destroy(slow.self);

  T_SECTION("network: times and sizes beyond 32 bits");
  struct network late = make(50 * MS, 100 * MBIT, 100 * MBIT, 4);
  /* 100 s into an execution: 1e11 ns */
  T_CHECK_INT("a send at 100 s", late.send(late.self, 100 * SIM_NS_PER_S, 0, 1, 1250), 100050100000LL);
  T_CHECK_INT("a receive at 100 s", late.receive(late.self, 100050100000LL, 1, 1250), 100050200000LL);
  /* 1 GB = 8e9 bits = 80 s at 100 Mbit/s */
  T_CHECK_INT("a 1 GB datagram takes 80 s on the uplink", late.send(late.self, 200 * SIM_NS_PER_S, 2, 3, 1000000000), 280050000000LL);
  T_CHECK_INT("and 80 s on the downlink", late.receive(late.self, 280050000000LL, 3, 1000000000), 360050000000LL);
  T_CHECK_INT("the uplink stays busy for those 80 s", late.send(late.self, 201 * SIM_NS_PER_S, 2, 0, 1250), 280050100000LL);
  late.destroy(late.self);

  T_SECTION("network: one direction limited, the other unlimited");
  struct network up = make(1 * MS, 8 * MBIT, 0, 3);
  T_CHECK_INT("limited uplink", up.send(up.self, 0, 0, 1, 1000), 2000000);
  T_CHECK_INT("unlimited downlink", up.receive(up.self, 2000000, 1, 1000), 2000000);
  up.destroy(up.self);
  struct network down = make(1 * MS, 0, 8 * MBIT, 3);
  T_CHECK_INT("unlimited uplink", down.send(down.self, 0, 0, 1, 1000), 1000000);
  T_CHECK_INT("unlimited uplink again: no queue was built", down.send(down.self, 0, 0, 2, 1000), 1000000);
  T_CHECK_INT("limited downlink", down.receive(down.self, 1000000, 1, 1000), 2000000);
  down.destroy(down.self);
}

/* Random traffic with non-decreasing times, as the engine produces it. */
static void test_causality(void) {
  T_SECTION("network: causality under random traffic");
  enum { N = 5 };
  const sim_time delta = 3 * MS;
  const int64_t bw_up = 20 * MBIT, bw_down = 10 * MBIT;
  struct network net = make(delta, bw_up, bw_down, N);
  struct rng r;
  rng_seed(&r, 2024);
  bool send_ok = true, send_fifo = true, recv_ok = true, recv_fifo = true, queued = false, idle = false;
  sim_time last_eligible[N] = {0}, last_deliver[N] = {0};
  sim_time now = 0, arrive = 0;
  for (int k = 0; k < 5000; k++) {
    now += (sim_time)rng_below(&r, 400000);
    sim_node src = (sim_node)rng_below(&r, N);
    sim_node dst = (sim_node)((src + 1 + (sim_node)rng_below(&r, N - 1)) % N);
    sim_bytes bytes = (sim_bytes)rng_below(&r, 3000);
    sim_time e = net.send(net.self, now, src, dst, bytes);
    sim_time earliest = now + units_tx_time(bytes, bw_up) + delta;
    send_ok = send_ok && e >= earliest && e >= now + delta;
    send_fifo = send_fifo && e >= last_eligible[src];
    queued = queued || e > earliest;
    idle = idle || e == earliest;
    last_eligible[src] = e;

    arrive += (sim_time)rng_below(&r, 400000);
    sim_node to = (sim_node)rng_below(&r, N);
    sim_bytes len = (sim_bytes)rng_below(&r, 3000);
    sim_time d = net.receive(net.self, arrive, to, len);
    recv_ok = recv_ok && d >= arrive + units_tx_time(len, bw_down) && d >= arrive;
    recv_fifo = recv_fifo && d >= last_deliver[to];
    last_deliver[to] = d;
  }
  T_CHECK("eligible >= now + transmission + delta", send_ok);
  T_CHECK("datagrams of one sender leave in the order they were sent", send_fifo);
  T_CHECK("the traffic exercised both a busy and an idle uplink", queued && idle);
  T_CHECK("delivery >= arrival + transmission", recv_ok);
  T_CHECK("datagrams of one receiver enter the inbox in arrival order", recv_fifo);
  net.destroy(net.self);
}

static void test_instances(void) {
  T_SECTION("network: instances are independent and deterministic");
  struct network_params *p = malloc(sizeof *p);
  p->delta = 50 * MS, p->bw_up = 100 * MBIT, p->bw_down = 100 * MBIT, p->packet_header = 0;
  struct network a = network_create(p, 4, 1), b = network_create(p, 4, 987654321);
  /* the params are copied: the caller may overwrite and release them */
  p->delta = 1, p->bw_up = 1, p->bw_down = 1;
  free(p);
  T_CHECK_INT("instance a, first send", a.send(a.self, 0, 0, 1, 1250), 50100000);
  T_CHECK_INT("instance a, second send", a.send(a.self, 0, 0, 2, 1250), 50200000);
  T_CHECK_INT("instance b has its own queues", b.send(b.self, 0, 0, 1, 1250), 50100000);
  T_CHECK_INT("instance a, receive", a.receive(a.self, 50100000, 1, 1250), 50200000);
  T_CHECK_INT("instance a, second receive queues", a.receive(a.self, 50100000, 1, 1250), 50300000);
  T_CHECK_INT("instance b has its own downlink", b.receive(b.self, 50100000, 1, 1250), 50200000);
  a.destroy(a.self);
  b.destroy(b.self);

  /* the constant-delay model draws nothing: the seed changes no result */
  struct network x = make(7 * MS, 30 * MBIT, 20 * MBIT, 6), y;
  struct network_params q = {.delta = 7 * MS, .bw_up = 30 * MBIT, .bw_down = 20 * MBIT};
  y = network_create(&q, 6, 0xdeadbeefULL);
  struct rng r;
  rng_seed(&r, 5);
  bool same = true;
  sim_time now = 0;
  for (int k = 0; k < 2000; k++) {
    now += (sim_time)rng_below(&r, 200000);
    sim_node src = (sim_node)rng_below(&r, 6), dst = (sim_node)rng_below(&r, 6);
    sim_bytes bytes = (sim_bytes)rng_below(&r, 5000);
    sim_time ex = x.send(x.self, now, src, dst, bytes), ey = y.send(y.self, now, src, dst, bytes);
    same = same && ex == ey && x.receive(x.self, now, dst, bytes) == y.receive(y.self, now, dst, bytes);
  }
  T_CHECK("two instances with different seeds give the same times", same);
  x.destroy(x.self);
  y.destroy(y.self);

  struct network one = make(2 * MS, 8 * MBIT, 8 * MBIT, 1);
  T_CHECK_INT("a single node can be modelled (n = 1)", one.send(one.self, 0, 0, 0, 1000), 3000000);
  one.destroy(one.self);
}

static void test_packets(void) {
  T_SECTION("network: packets");
  /* 100 Mbit/s: 1 byte takes 80 ns. A packet has a header of 66 bytes. */
  struct network_params p = {.delta = 50 * MS, .bw_up = 100 * MBIT, .bw_down = 100 * MBIT, .packet_header = 66};
  struct network net = network_create(&p, 4, 1);
  T_CHECK_INT("a datagram on an idle uplink is a packet of its own: 1250 + 66 bytes", net.send(net.self, 0, 0, 1, 1250), 50105280);
  T_CHECK_INT("... and that is what was charged", net.charged(net.self), 1316);
  T_CHECK_INT("a second datagram to the same node is a second packet, behind the first", net.send(net.self, 0, 0, 1, 1250), 50210560);
  T_CHECK_INT("a third one too: a connection may have two packets waiting", net.send(net.self, 0, 0, 1, 100), 50223840);
  T_CHECK_INT("... 100 + 66 bytes", net.charged(net.self), 166);
  T_CHECK_INT("the fourth joins the packet that waits: it adds its own 100 bytes and no header", net.send(net.self, 0, 0, 1, 100), 50231840);
  T_CHECK_INT("... 100 bytes", net.charged(net.self), 100);
  T_CHECK_INT("a datagram to another node starts a packet of its own", net.send(net.self, 0, 0, 2, 100), 50245120);
  T_CHECK_INT("... 166 bytes", net.charged(net.self), 166);
  T_CHECK_INT("the receiver is given the charged bytes: 166 bytes take 13280 ns on its downlink", net.receive(net.self, 50245120, 2, 166), 50258400);
  /* a packet has room for 1448 bytes of datagrams: 100 + 100 are in the waiting packet to node 1 */
  T_CHECK_INT("a datagram that fits the rest of the waiting packet joins it", (net.send(net.self, 0, 0, 1, 1248), net.charged(net.self)), 1248);
  T_CHECK_INT("the next one does not fit and starts a packet", (net.send(net.self, 0, 0, 1, 1), net.charged(net.self)), 67);
  T_CHECK_INT("a datagram of 3000 bytes is three packets", (net.send(net.self, 0, 3, 1, 3000), net.charged(net.self)), 3198);
  T_CHECK_INT("... of 1448 bytes exactly, one", (net.send(net.self, 0, 2, 1, 1448), net.charged(net.self)), 1514);
  /* after the uplink drained, a packet is not waiting any more */
  T_CHECK_INT("once the uplink is idle again a datagram starts a packet", (net.send(net.self, 1000 * MS, 0, 1, 100), net.charged(net.self)), 166);
  net.destroy(net.self);

  p.bw_up = 0, p.bw_down = 0;
  net = network_create(&p, 4, 1);
  T_CHECK_INT("unlimited bandwidth: nothing waits, so every datagram is a packet", (net.send(net.self, 0, 0, 1, 100), net.send(net.self, 0, 0, 1, 100), net.charged(net.self)), 166);
  T_CHECK_INT("... and the time is the delay", net.send(net.self, 0, 0, 1, 100), 50 * MS);
  net.destroy(net.self);

  p.bw_up = 100 * MBIT, p.packet_header = 0;
  net = network_create(&p, 4, 1);
  T_CHECK_INT("without a packet header a datagram is charged its own bytes", (net.send(net.self, 0, 0, 1, 1250), net.charged(net.self)), 1250);
  T_CHECK_INT("... and takes 100 us and the delay", net.send(net.self, 1000 * MS, 0, 1, 1250), 1050100000);
  net.destroy(net.self);
}

int main(void) {
  test_constant_delay();
  test_uplink();
  test_downlink();
  test_both_directions();
  test_causality();
  test_instances();
  test_packets();
  return T_DONE();
}
