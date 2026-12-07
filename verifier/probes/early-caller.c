#include <lean/lean.h>
#include <stdint.h>
extern int printf(const char *, ...);
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_EarlyRebuilt(uint8_t);
extern lean_object *l_fixtureAmber(lean_object *, lean_object *);
extern lean_object *l_fixtureCobalt(lean_object *, lean_object *);
extern lean_object *l_fixtureIndigo(lean_object *, lean_object *);
extern lean_object *l_fixtureCoral(lean_object *, lean_object *);
extern lean_object *l_fixtureJade(lean_object *, lean_object *);
extern lean_object *l_fixtureSaffron(lean_object *, lean_object *);
extern lean_object *l_fixturePearl(lean_object *, lean_object *);
extern lean_object *l_fixtureTrailing(lean_object *, lean_object *);
extern lean_object *l_fixtureChartreuse(lean_object *, lean_object *);
static uint64_t counts[8];
extern uint8_t __real_l_FixtureWork_predicate(lean_object *, lean_object *);
uint8_t __wrap_l_FixtureWork_predicate(lean_object *a, lean_object *b) {
    ++counts[0]; return __real_l_FixtureWork_predicate(a,b);
}
#define BOOL_HOOK(name, idx) \
extern uint8_t __real_l_FixtureWork_##name(lean_object *); \
uint8_t __wrap_l_FixtureWork_##name(lean_object *x) { \
    ++counts[idx]; return __real_l_FixtureWork_##name(x); \
}
#define NAT_HOOK(name, idx) \
extern lean_object *__real_l_FixtureWork_##name(lean_object *); \
lean_object *__wrap_l_FixtureWork_##name(lean_object *x) { \
    ++counts[idx]; return __real_l_FixtureWork_##name(x); \
}
BOOL_HOOK(continuationGate, 1)
NAT_HOOK(defaultCalc, 2)
NAT_HOOK(returnCalc, 3)
NAT_HOOK(unusedCalc, 4)
BOOL_HOOK(defaultGate, 5)
BOOL_HOOK(returnGate, 6)
BOOL_HOOK(unusedGate, 7)
static lean_object *make_list(unsigned n, unsigned kind) {
    lean_object *out=lean_box(0);
    for (unsigned i=n;i>0;--i) {
        lean_object *value=lean_unsigned_to_nat(i);
        if (kind==1 || kind==2) {
            if (i%3==0) value=lean_box(0);
            else {lean_object *some=lean_alloc_ctor(1,1,0);lean_ctor_set(some,0,value);value=some;}
            if (kind==2) {
                lean_object *pair=lean_alloc_ctor(0,2,0);
                lean_ctor_set(pair,0,lean_unsigned_to_nat(i+7));lean_ctor_set(pair,1,value);value=pair;
            }
        } else if (kind==3) {
            unsigned tag=i%3;
            if (!tag) value=lean_box(0);
            else {
                lean_object *shade=lean_alloc_ctor(tag,tag,0);
                lean_ctor_set(shade,0,value);
                if(tag==2)lean_ctor_set(shade,1,lean_box(0));
                value=shade;
            }
        }
        lean_object *cell=lean_alloc_ctor(1,2,0);
        lean_ctor_set(cell,0,value);lean_ctor_set(cell,1,out);out=cell;
    }
    return out;
}
static uint64_t expensive(unsigned seed, int hit) {
    uint64_t acc=seed+(hit?1000:0);
    for(unsigned i=0;i<128;++i)acc=(acc+seed+i)%100003;
    return acc;
}
extern uint8_t l_FixtureWork_predicate(lean_object *, lean_object *);
extern uint8_t l_FixtureWork_continuationGate(lean_object *);
extern uint8_t l_FixtureWork_defaultGate(lean_object *);
extern uint8_t l_FixtureWork_returnGate(lean_object *);
extern uint8_t l_FixtureWork_unusedGate(lean_object *);
extern lean_object *l_FixtureWork_defaultCalc(lean_object *);
extern lean_object *l_FixtureWork_returnCalc(lean_object *);
extern lean_object *l_FixtureWork_unusedCalc(lean_object *);
static int calibrate(void) {
    for(unsigned i=0;i<8;++i)counts[i]=0;
    if(!l_FixtureWork_predicate(lean_box(3),lean_box(3)) ||
       !l_FixtureWork_continuationGate(lean_box(3)) ||
       !l_FixtureWork_defaultGate(lean_box(3)) ||
       !l_FixtureWork_returnGate(lean_box(3)) ||
       !l_FixtureWork_unusedGate(lean_box(3)))return 0;
    lean_object *a=l_FixtureWork_defaultCalc(lean_box(3));
    lean_object *b=l_FixtureWork_returnCalc(lean_box(3));
    lean_object *c=l_FixtureWork_unusedCalc(lean_box(3));
    uint64_t expected=2003;
    for(unsigned i=0;i<128;++i)expected=(expected+3+i)%100003;
    int good=lean_nat_dec_eq(a,lean_uint64_to_nat(expensive(3,0))) &&
      lean_nat_dec_eq(b,lean_uint64_to_nat(expensive(3,1))) &&
      lean_nat_dec_eq(c,lean_uint64_to_nat(expected));
    lean_dec(a);lean_dec(b);lean_dec(c);
    for(unsigned i=0;i<8;++i)if(counts[i]!=1)good=0;
    return good;
}
int main(int argc, char **argv) {
    (void)argv;
    int require_prefix=argc>1;
    lean_initialize_runtime_module();
    lean_object *init=initialize_EarlyRebuilt(1);
    if(lean_io_result_is_error(init))return 2;
    lean_dec(init);lean_io_mark_end_initialization();
    if(!calibrate()) {printf("counter-calibration-failed\n");return 5;}
    uint64_t totals[8]={0}; unsigned checks=0,counter_checks=0;
    for(unsigned test=0;test<=130;++test) {
        unsigned n=test==129?512:test==130?4096:test;
        unsigned targets[5]={0,1,n/2,n,n+1};
        for(unsigned t=0;t<5;++t)for(unsigned variant=0;variant<9;++variant) {
            unsigned target=targets[t];
            unsigned kind=variant==5||variant==7?1:variant==6?2:variant==8?3:0;
            unsigned visits=0,continues=0;int hit=0;
            for(unsigned i=1;i<=n;++i) {
                if(kind && i%3==0)continue;
                ++visits;
                if(i==target){hit=1;break;}
                ++continues;
            }
            lean_object *xs=make_list(n,kind),*arg=lean_unsigned_to_nat(target),*out;
            for(unsigned i=0;i<8;++i)counts[i]=0;
            switch(variant) {
                case 0:out=l_fixtureAmber(arg,xs);break;
                case 1:out=l_fixtureCobalt(xs,arg);break;
                case 2:out=l_fixtureIndigo(arg,xs);break;
                case 3:out=l_fixtureCoral(arg,xs);break;
                case 4:out=l_fixtureJade(arg,xs);break;
                case 5:out=l_fixtureSaffron(arg,xs);break;
                case 6:out=l_fixturePearl(arg,xs);break;
                case 7:out=l_fixtureTrailing(arg,xs);break;
                default:out=l_fixtureChartreuse(arg,xs);break;
            }
            uint64_t expected=expensive(target,hit);
            if(!lean_nat_dec_eq(out,lean_uint64_to_nat(expected))) {
                printf("wrong-output n=%u target=%u variant=%u expected=%llu\n",n,target,variant,(unsigned long long)expected);return 3;
            }
            lean_dec(out);++checks;
            uint64_t expected_counts[8]={visits,continues,!hit,hit,0,!hit,hit,0};
            for(unsigned i=0;i<8;++i) {
                totals[i]+=counts[i];
                if(require_prefix && counts[i]!=expected_counts[i]) {
                    printf("wrong-counter n=%u target=%u variant=%u slot=%u actual=%llu expected=%llu\n",n,target,variant,i,(unsigned long long)counts[i],(unsigned long long)expected_counts[i]);return 4;
                }
                if(require_prefix)++counter_checks;
            }
        }
    }
    printf("{\"calibration_checks\":8,\"checks\":%u,\"counter_checks\":%u,\"predicate\":%llu,\"continuation_gate\":%llu,\"default\":%llu,\"return\":%llu,\"unchosen_return\":%llu,\"default_gate\":%llu,\"return_gate\":%llu,\"unchosen_gate\":%llu}\n",checks,counter_checks,
      (unsigned long long)totals[0],(unsigned long long)totals[1],(unsigned long long)totals[2],(unsigned long long)totals[3],
      (unsigned long long)totals[4],(unsigned long long)totals[5],(unsigned long long)totals[6],(unsigned long long)totals[7]);
    return 0;
}
