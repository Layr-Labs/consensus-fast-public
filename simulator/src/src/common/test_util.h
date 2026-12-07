/* Test harness shared by every component test. Header-only: each test_*.c is its own program.
 *
 *   T_SECTION("network: FIFO spacing");
 *   T_CHECK("two datagrams leave one after the other", t2 - t1 == tx);
 *   T_CHECK_INT("eligible time", got, want);      prints both values on failure
 *   return T_DONE();                               prints the totals, exit status 0 or 1
 */
#ifndef SIM_COMMON_TEST_UTIL_H
#define SIM_COMMON_TEST_UTIL_H

#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int t_total = 0;
static int t_failed = 0;

/* With T_QUIET set in the environment only failures, sections and the totals are printed. */
static inline int t_show_ok(void) {
  static int show = -1;
  if (show < 0) {
    const char *q = getenv("T_QUIET");
    show = !(q && *q);
  }
  return show;
}

#define T_SECTION(name) printf("%s\n", (name))

#define T_CHECK(name, cond)                                                   \
  do {                                                                        \
    t_total++;                                                                \
    if (cond) {                                                               \
      if (t_show_ok()) printf("  ok   %s\n", (name));                         \
    } else {                                                                  \
      t_failed++;                                                             \
      printf("  FAIL %s   (%s:%d: %s)\n", (name), __FILE__, __LINE__, #cond); \
    }                                                                         \
    fflush(stdout);                                                           \
  } while (0)

#define T_CHECK_INT(name, got, want)                                                         \
  do {                                                                                       \
    long long t_g = (long long)(got), t_w = (long long)(want);                               \
    t_total++;                                                                               \
    if (t_g == t_w) {                                                                        \
      if (t_show_ok()) printf("  ok   %s\n", (name));                                        \
    } else {                                                                                 \
      t_failed++;                                                                            \
      printf("  FAIL %s   (%s:%d: got %lld, want %lld)\n", (name), __FILE__, __LINE__, t_g, t_w); \
    }                                                                                        \
    fflush(stdout);                                                                          \
  } while (0)

#define T_CHECK_STR(name, got, want)                                                           \
  do {                                                                                         \
    const char *t_g = (got), *t_w = (want);                                                    \
    t_total++;                                                                                 \
    if (t_g && t_w && strcmp(t_g, t_w) == 0) {                                                 \
      if (t_show_ok()) printf("  ok   %s\n", (name));                                          \
    } else {                                                                                   \
      t_failed++;                                                                              \
      printf("  FAIL %s   (%s:%d: got \"%s\", want \"%s\")\n", (name), __FILE__, __LINE__,     \
             t_g ? t_g : "(null)", t_w ? t_w : "(null)");                                      \
    }                                                                                          \
    fflush(stdout);                                                                            \
  } while (0)

#define T_CHECK_NEAR(name, got, want, eps)                                                    \
  do {                                                                                        \
    double t_g = (double)(got), t_w = (double)(want), t_d = t_g - t_w;                        \
    t_total++;                                                                                \
    if ((t_d < 0 ? -t_d : t_d) <= (eps)) {                                                    \
      if (t_show_ok()) printf("  ok   %s\n", (name));                                         \
    } else {                                                                                  \
      t_failed++;                                                                             \
      printf("  FAIL %s   (%s:%d: got %.9g, want %.9g)\n", (name), __FILE__, __LINE__, t_g, t_w); \
    }                                                                                         \
    fflush(stdout);                                                                           \
  } while (0)

/* Prints the totals and gives the exit status of the test program. */
static inline int t_done(void) {
  printf("%d checks, %d failed\n", t_total, t_failed);
  return t_failed == 0 ? 0 : 1;
}
#define T_DONE() t_done()

/* A fresh directory under $TMPDIR (default /tmp); the name is in a static buffer. */
static inline const char *t_temp_dir(const char *prefix) {
  static char path[512];
  const char *base = getenv("TMPDIR");
  if (!base || !*base) base = "/tmp";
  snprintf(path, sizeof path, "%s/%s-XXXXXX", base, prefix);
  if (!mkdtemp(path)) {
    perror("mkdtemp");
    exit(2);
  }
  return path;
}

#endif
