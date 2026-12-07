#include <lean/lean.h>
#include <stdint.h>
extern int printf(const char *, ...);

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_TailRebuilt(uint8_t);
extern lean_object *l_fixtureAmber(lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixtureCobalt(lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixtureIndigo(lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixtureCoral(lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixtureJade(lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixtureConstructor(lean_object *, lean_object *);
extern lean_object *l_fixtureSaffron(lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixturePearl(lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *l_fixtureTrailing(lean_object *, lean_object *);
static uint64_t allocations;
extern lean_object *__real_lean_alloc_small_object_core(unsigned);
lean_object *__wrap_lean_alloc_small_object_core(unsigned size) {
    ++allocations;
    return __real_lean_alloc_small_object_core(size);
}
static lean_object *list(unsigned n) {
    lean_object *r = lean_box(0);
    for (unsigned i = n; i > 0; --i) {
        lean_object *s = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(s, 0, lean_unsigned_to_nat(i));
        lean_ctor_set(s, 1, r);
        r = s;
    }
    return r;
}
static lean_object *constructor_list(unsigned n, int hue) {
    lean_object *r = lean_box(0);
    for (unsigned i = n; i > 0; --i) {
        lean_object *x;
        unsigned tag = hue ? i % 3 : i % 2;
        if (tag == 0) x = lean_box(0);
        else {
            x = lean_alloc_ctor(tag, tag, 0);
            lean_ctor_set(x, 0, lean_unsigned_to_nat(i));
            if (tag == 2) lean_ctor_set(x, 1, lean_unsigned_to_nat(i + 2));
        }
        lean_object *s = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(s, 0, x);
        lean_ctor_set(s, 1, r);
        r = s;
    }
    return r;
}
static lean_object *tuple_list(unsigned n) {
    lean_object *r = lean_box(0);
    for (unsigned i = n; i > 0; --i) {
        unsigned tag = i % 3;
        lean_object *x = lean_box(0);
        if (tag) {
            x = lean_alloc_ctor(tag, tag, 0);
            lean_ctor_set(x, 0, lean_unsigned_to_nat(i));
            if (tag == 2) lean_ctor_set(x, 1, lean_unsigned_to_nat(i + 2));
        }
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_unsigned_to_nat(i + 7));
        lean_ctor_set(pair, 1, x);
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, pair);
        lean_ctor_set(cell, 1, r);
        r = cell;
    }
    return r;
}
static int equal_nat(lean_object *actual, uint64_t expected) {
    int equal = lean_nat_dec_eq(actual, lean_uint64_to_nat(expected));
    lean_dec(actual);
    return equal;
}
int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_TailRebuilt(1);
    if (lean_io_result_is_error(init)) return 2;
    lean_dec(init);
    lean_io_mark_end_initialization();
    uint64_t work[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
    unsigned checks = 0;
    for (unsigned test = 0; test <= 513; ++test) {
        unsigned n = test == 513 ? 4096 : test;
        for (unsigned mask = 0; mask <= 255; mask += 51) {
            unsigned start = n % 13;
            uint64_t expected = start;
            for (unsigned i = 1; i <= n; ++i) {
                if (!(i & 1)) expected += i & mask;
            }
            lean_object *xs = list(n);
            allocations = 0;
            lean_object *a = l_fixtureAmber(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start), xs);
            work[0] += allocations;
            if (!equal_nat(a, expected)) return 3;
            ++checks;
            xs = list(n);
            allocations = 0;
            lean_object *b = l_fixtureCobalt(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start),
                                            lean_unsigned_to_nat(7), xs);
            work[1] += allocations;
            if (!lean_nat_dec_eq(lean_ctor_get(b, 0), lean_uint64_to_nat(start + (uint64_t)n * (n + 1) / 2)) ||
                !lean_nat_dec_eq(lean_ctor_get(b, 1), lean_uint64_to_nat(7 + (uint64_t)n * mask))) return 4;
            lean_dec(b);
            checks += 2;
            xs = list(n);
            expected = start;
            for (unsigned i = 1; i <= n; ++i) expected += (i & 1) ? mask : i;
            allocations = 0;
            lean_object *c = l_fixtureIndigo(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start), xs);
            work[2] += allocations;
            if (!equal_nat(c, expected)) return 5;
            ++checks;
            xs = list(n);
            allocations = 0;
            lean_object *d = l_fixtureCoral(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start), xs);
            work[3] += allocations;
            if (!equal_nat(d, expected)) return 6;
            ++checks;
            xs = list(n);
            expected = start;
            for (unsigned i = 1; i <= n; ++i) expected += (i % 3) ? mask : i + 1;
            allocations = 0;
            lean_object *e = l_fixtureJade(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start), xs);
            work[4] += allocations;
            if (!equal_nat(e, expected)) return 7;
            ++checks;
            xs = constructor_list(n, 0);
            expected = start;
            for (unsigned i = 1; i <= n; ++i) if (i % 2) expected += i;
            allocations = 0;
            lean_object *f = l_fixtureConstructor(lean_unsigned_to_nat(start), xs);
            work[5] += allocations;
            if (!equal_nat(f, expected)) return 8;
            ++checks;
            xs = constructor_list(n, 1);
            uint64_t ea = start, eb = 7;
            for (unsigned i = 1; i <= n; ++i) {
                if (i % 3 == 0) eb += 1;
                else if (i % 3 == 1) { if (i % 2 == 0) ea += i; else eb += mask; }
                else { ea += i; eb += i + 2; }
            }
            allocations = 0;
            lean_object *g = l_fixtureSaffron(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start), lean_unsigned_to_nat(7), xs);
            work[6] += allocations;
            if (!lean_nat_dec_eq(lean_ctor_get(g, 0), lean_uint64_to_nat(ea)) ||
                !lean_nat_dec_eq(lean_ctor_get(g, 1), lean_uint64_to_nat(eb))) return 9;
            lean_dec(g);
            checks += 2;
            xs = tuple_list(n);
            ea = start; eb = 7;
            for (unsigned i = 1; i <= n; ++i) {
                unsigned src = i + 7;
                if (i % 3 == 0) ea += src;
                else if (i % 3 == 1) { if (i % 2 == 0) { ea += i; eb += src; } else eb += mask + src; }
                else { ea += i + src; eb += i + 2; }
            }
            allocations = 0;
            lean_object *h = l_fixturePearl(lean_unsigned_to_nat(mask), lean_unsigned_to_nat(start), lean_unsigned_to_nat(7), xs);
            work[7] += allocations;
            if (!lean_nat_dec_eq(lean_ctor_get(h, 0), lean_uint64_to_nat(ea)) ||
                !lean_nat_dec_eq(lean_ctor_get(h, 1), lean_uint64_to_nat(eb))) return 10;
            lean_dec(h);
            checks += 2;
            xs = constructor_list(n, 0);
            expected = start;
            for (unsigned i = 1; i <= n; ++i) if (i % 2) expected += i;
            allocations = 0;
            lean_object *j = l_fixtureTrailing(lean_unsigned_to_nat(start), xs);
            work[8] += allocations;
            if (!equal_nat(j, expected)) return 11;
            ++checks;
        }
    }
    printf("{\"checks\":%u,\"amber_small_allocations\":%llu,\"cobalt_small_allocations\":%llu,"
           "\"indigo_small_allocations\":%llu,\"coral_small_allocations\":%llu,\"jade_small_allocations\":%llu,"
           "\"constructor_small_allocations\":%llu,\"saffron_small_allocations\":%llu,\"pearl_small_allocations\":%llu,\"trailing_small_allocations\":%llu}\n", checks, (unsigned long long)work[0],
           (unsigned long long)work[1], (unsigned long long)work[2], (unsigned long long)work[3],
           (unsigned long long)work[4], (unsigned long long)work[5], (unsigned long long)work[6],
           (unsigned long long)work[7], (unsigned long long)work[8]);
    return 0;
}
