#include <lean/lean.h>

extern lean_object *initialize_Init(uint8_t);
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_ReplayCandidate(uint8_t);
extern lean_object *l_sample(lean_object *);
int main(void) {
  lean_initialize_runtime_module();
  lean_object *r = initialize_ReplayCandidate(1); if (lean_io_result_is_error(r)) return 2; lean_dec(r);
  lean_io_mark_end_initialization();
  for (unsigned i = 0; i < 100; ++i) {
    lean_object *v = l_sample(lean_unsigned_to_nat(i));
    if (!lean_nat_dec_eq(v, lean_unsigned_to_nat(i * 2 + 7))) return 3; lean_dec(v);
  }
  return 0;
}
