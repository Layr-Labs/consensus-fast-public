/* Independent deterministic work counter: constructors are evaluated once per
 * captured instance, while every callback must still return the same value. */
#include <lean/lean.h>
#include <stdint.h>
// The pinned bundled C sysroot exposes Lean headers but omits stdio.h.
extern int printf(const char *, ...);

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_SharingRebuilt(uint8_t);
extern lean_object *l_sharingFactory(lean_object *);
extern lean_object *__real_l_List_range(lean_object *);
static uint64_t range_calls;
lean_object *__wrap_l_List_range(lean_object *n) {
    ++range_calls;
    return __real_l_List_range(n);
}

int main(int argc, char **argv) {
    if (argc != 2 || (argv[1][0] != '0' && argv[1][0] != '1')) return 2;
    const int policy = argv[1][0] == '1';
    lean_initialize_runtime_module();
    lean_object *init = initialize_SharingRebuilt(1);
    if (lean_io_result_is_error(init)) return 3;
    lean_dec(init);
    lean_io_mark_end_initialization();
    range_calls = 0;
    const unsigned size = 512, calls = 4096;
    /* Returning a list fixes the C factory arity at one; a bare arrow result
     * would be eta-expanded into extra C arguments by the Lean compiler. */
    lean_object *callbacks = l_sharingFactory(lean_unsigned_to_nat(size));
    if (lean_is_scalar(callbacks) || lean_obj_tag(callbacks) != 1) return 6;
    lean_object *callback = lean_ctor_get(callbacks, 0);
    lean_inc(callback);
    lean_dec(callbacks);
    uint64_t construction_calls = range_calls, checksum = 0;
    for (unsigned i = 0; i < calls; ++i) {
        unsigned offset = i % (size + 1);
        lean_inc(callback);
        lean_object *v = lean_apply_1(callback, lean_unsigned_to_nat(offset));
        unsigned expected = size - offset;
        if (!lean_nat_dec_eq(v, lean_unsigned_to_nat(expected))) {
            printf("mismatch at %u: expected %u, got %llu\n", i, expected,
                   (unsigned long long)lean_unbox(v));
            return 4;
        }
        checksum += expected;
        lean_dec(v);
    }
    lean_dec(callback);
    printf("{\"policy\":%d,\"calls\":%u,\"checksum\":%llu,\"construction_calls\":%llu,\"range_calls\":%llu}\n",
           policy, calls, (unsigned long long)checksum, (unsigned long long)construction_calls,
           (unsigned long long)range_calls);
    return (policy ? range_calls != 1 : range_calls != calls) ? 5 : 0;
}
