/* Tests of the message size model: header + payload length for every datagram class. */
#include "resource_models/size/size.h"

#include "common/test_util.h"

int main(void) {
  T_SECTION("size: header + payload length");
  struct size_params p = {.header = 28};
  struct size s = size_create(&p);
  T_CHECK_INT("a 512-byte protocol payload with the 28-byte header", s.bytes(s.self, DG_PROTOCOL, 512), 540);
  T_CHECK_INT("an empty payload still pays the header", s.bytes(s.self, DG_PROTOCOL, 0), 28);
  T_CHECK_INT("a one-byte payload", s.bytes(s.self, DG_PROTOCOL, 1), 29);
  T_CHECK_INT("a sharing datagram of 64 bytes", s.bytes(s.self, DG_ASKS_SHARE, 64), 92);
  T_CHECK_INT("a reconstruction datagram of 48 bytes", s.bytes(s.self, DG_ASKS_RECON, 48), 76);
  T_CHECK_INT("a 1 GiB payload", s.bytes(s.self, DG_PROTOCOL, 1073741824LL), 1073741852LL);
  T_CHECK_INT("a payload beyond 32 bits", s.bytes(s.self, DG_PROTOCOL, 5000000000LL), 5000000028LL);

  T_SECTION("size: the class does not change the size");
  bool same = true;
  for (sim_bytes len = 0; len <= 4096; len += 64) {
    sim_bytes want = 28 + len;
    for (int cls = 0; cls < DG_CLASSES; cls++) same = same && s.bytes(s.self, (enum datagram_class)cls, len) == want;
  }
  T_CHECK("all three classes cost header + payload for lengths 0 .. 4096", same);
  T_CHECK_INT("the model is a pure function: the same question has the same answer", s.bytes(s.self, DG_PROTOCOL, 512), 540);

  T_SECTION("size: instances and params");
  p.header = 1000; /* the params were copied at creation */
  T_CHECK_INT("changing the caller's params does not change the instance", s.bytes(s.self, DG_PROTOCOL, 512), 540);
  struct size big = size_create(&p);
  T_CHECK_INT("a second instance with its own header", big.bytes(big.self, DG_PROTOCOL, 512), 1512);
  T_CHECK_INT("the first instance keeps its header", s.bytes(s.self, DG_ASKS_SHARE, 512), 540);
  struct size_params none = {.header = 0};
  struct size bare = size_create(&none);
  T_CHECK_INT("header = 0: the payload length itself", bare.bytes(bare.self, DG_PROTOCOL, 512), 512);
  T_CHECK_INT("header = 0 and an empty payload: nothing on the wire", bare.bytes(bare.self, DG_ASKS_RECON, 0), 0);
  s.destroy(s.self);
  big.destroy(big.self);
  bare.destroy(bare.self);
  return T_DONE();
}
