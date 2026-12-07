/* Independent output assertions and a direct work counter. The GNU wrapper
 * forwards the real pinned small-object allocator, covering generated code and
 * linked trusted runtime code. Inputs are built before each counter reset. */
#include <lean/lean.h>
#include <stdint.h>
extern int printf(const char *, ...);
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_SemanticRebuilt(uint8_t);
extern uint8_t l_fixtureEqual(lean_object *, lean_object *);
extern lean_object *l_fixtureFilter(lean_object *, lean_object *);
static uint64_t allocations;
extern lean_object *__real_lean_alloc_small_object_core(unsigned);
lean_object *__wrap_lean_alloc_small_object_core(unsigned size) {
    ++allocations;
    return __real_lean_alloc_small_object_core(size);
}
static lean_object *list(unsigned n, unsigned head) {
    lean_object *r = lean_box(0);
    for (unsigned i=n; i>0; --i) {
        lean_object *s = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(s, 0, lean_unsigned_to_nat(i == 1 ? head : i));
        lean_ctor_set(s, 1, r); r=s;
    }
    return r;
}
static lean_object *even(lean_object *x) {
    uint8_t result = !(lean_unbox(x) & 1);
    lean_dec(x);
    return lean_box(result);
}
int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_SemanticRebuilt(1);
    if (lean_io_result_is_error(init)) return 2;
    lean_dec(init); lean_io_mark_end_initialization();
    uint64_t mismatch_allocations=0, equal_allocations=0, filter_allocations=0;
    unsigned checks=0;
    for (unsigned n=0; n<=512; ++n) {
        lean_object *xs=list(n,1), *ys=list(n,9);
        allocations=0;
        uint8_t eq=l_fixtureEqual(xs,ys);
        if (eq != (n==0)) return 3;
        mismatch_allocations+=allocations; ++checks;
        xs=list(n,1); ys=list(n,1); allocations=0;
        eq=l_fixtureEqual(xs,ys);
        if (!eq) return 4;
        equal_allocations+=allocations; ++checks;
        xs=list(n,1); ys=list(n+1,1);
        if (l_fixtureEqual(xs,ys)) return 5;
        ++checks;
        xs=list(n,1);
        lean_object *pred=lean_alloc_closure((void*)even,1,0);
        allocations=0;
        lean_object *filtered=l_fixtureFilter(pred,xs);
        filter_allocations+=allocations;
        unsigned expected=2;
        for (lean_object *cur=filtered; !lean_is_scalar(cur); cur=lean_ctor_get(cur,1)) {
            if (!lean_nat_dec_eq(lean_ctor_get(cur,0),lean_unsigned_to_nat(expected))) return 6;
            expected+=2; ++checks;
        }
        if (expected!=2*(n/2+1)) return 7;
        lean_dec(filtered); ++checks;
    }
    printf("{\"checks\":%u,\"mismatch_small_allocations\":%llu,\"equal_small_allocations\":%llu,\"filter_small_allocations\":%llu}\n",
      checks,(unsigned long long)mismatch_allocations,(unsigned long long)equal_allocations,(unsigned long long)filter_allocations);
    return 0;
}
