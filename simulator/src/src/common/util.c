#include "util.h"

#include <ctype.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <time.h>

void sim_die(const char *fmt, ...) {
  va_list ap;
  fflush(stdout);
  fputs("error: ", stderr);
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc('\n', stderr);
  exit(1);
}

static void oom(void) {
  fputs("error: out of memory\n", stderr);
  abort();
}

void *xmalloc(size_t size) {
  void *p = malloc(size ? size : 1);
  if (!p) oom();
  return p;
}

void *xcalloc(size_t count, size_t size) {
  void *p = calloc(count ? count : 1, size ? size : 1);
  if (!p) oom();
  return p;
}

void *xrealloc(void *ptr, size_t size) {
  void *p = realloc(ptr, size ? size : 1);
  if (!p) oom();
  return p;
}

char *xstrdup(const char *s) {
  size_t n = strlen(s) + 1;
  char *p = xmalloc(n);
  memcpy(p, s, n);
  return p;
}

char *xasprintf(const char *fmt, ...) {
  if (!fmt) return xstrdup("");
  va_list ap, ap2;
  va_start(ap, fmt);
  va_copy(ap2, ap);
  char probe[1];
  int n = vsnprintf(probe, 0, fmt, ap);
  va_end(ap);
  char *p = xmalloc((size_t)n + 1);
  vsnprintf(p, (size_t)n + 1, fmt, ap2);
  va_end(ap2);
  return p;
}

static void strbuf_room(struct strbuf *b, size_t extra) {
  if (b->len + extra + 1 > b->cap) {
    size_t cap = b->cap ? b->cap : 64;
    while (b->len + extra + 1 > cap) cap *= 2;
    b->s = xrealloc(b->s, cap);
    b->cap = cap;
  }
}

void strbuf_addn(struct strbuf *b, const char *s, size_t n) {
  strbuf_room(b, n);
  memcpy(b->s + b->len, s, n);
  b->len += n;
  b->s[b->len] = 0;
}

void strbuf_add(struct strbuf *b, const char *s) { strbuf_addn(b, s, strlen(s)); }

void strbuf_addf(struct strbuf *b, const char *fmt, ...) {
  if (!fmt) return;
  va_list ap, ap2;
  va_start(ap, fmt);
  va_copy(ap2, ap);
  char probe[1];
  int n = vsnprintf(probe, 0, fmt, ap);
  va_end(ap);
  strbuf_room(b, (size_t)n);
  vsnprintf(b->s + b->len, (size_t)n + 1, fmt, ap2);
  va_end(ap2);
  b->len += (size_t)n;
}

void strbuf_add_json(struct strbuf *b, const char *s) {
  strbuf_addn(b, "\"", 1);
  for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
    switch (*p) {
      case '"': strbuf_addn(b, "\\\"", 2); break;
      case '\\': strbuf_addn(b, "\\\\", 2); break;
      case '\n': strbuf_addn(b, "\\n", 2); break;
      case '\r': strbuf_addn(b, "\\r", 2); break;
      case '\t': strbuf_addn(b, "\\t", 2); break;
      default:
        if (*p < 0x20) strbuf_addf(b, "\\u%04x", *p);
        else strbuf_addn(b, (const char *)p, 1);
    }
  }
  strbuf_addn(b, "\"", 1);
}

void strbuf_free(struct strbuf *b) {
  free(b->s);
  b->s = NULL;
  b->len = b->cap = 0;
}

char *str_trim(char *s) {
  while (*s && isspace((unsigned char)*s)) s++;
  size_t n = strlen(s);
  while (n > 0 && isspace((unsigned char)s[n - 1])) n--;
  s[n] = 0;
  return s;
}

bool str_starts(const char *s, const char *prefix) { return strncmp(s, prefix, strlen(prefix)) == 0; }

bool str_ends(const char *s, const char *suffix) {
  size_t a = strlen(s), b = strlen(suffix);
  return a >= b && strcmp(s + a - b, suffix) == 0;
}

bool str_eq(const char *a, const char *b) { return strcmp(a, b) == 0; }
bool str_ieq(const char *a, const char *b) { return strcasecmp(a, b) == 0; }

size_t str_split(char *s, char sep, char **parts, size_t max) {
  if (max == 0) return 0;
  size_t n = 0;
  parts[n++] = s;
  for (char *p = s; *p; p++) {
    if (*p == sep && n < max) {
      *p = 0;
      parts[n++] = p + 1;
    }
  }
  return n;
}

int mkdir_p(const char *path) {
  if (!path || !*path) return 0;
  char *copy = xstrdup(path);
  size_t len = strlen(copy);
  while (len > 1 && copy[len - 1] == '/') copy[--len] = 0;
  for (char *p = copy + 1; *p; p++) {
    if (*p == '/') {
      *p = 0;
      if (mkdir(copy, 0755) != 0 && errno != EEXIST) {
        free(copy);
        return -1;
      }
      *p = '/';
    }
  }
  int rc = mkdir(copy, 0755);
  int ok = rc == 0 || errno == EEXIST;
  free(copy);
  return ok && dir_exists(path) ? 0 : -1;
}

bool file_exists(const char *path) {
  struct stat st;
  return stat(path, &st) == 0;
}

bool dir_exists(const char *path) {
  struct stat st;
  return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

char *file_read(const char *path, size_t *len) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  struct strbuf b = {0};
  char buf[1 << 14];
  size_t got;
  while ((got = fread(buf, 1, sizeof buf, f)) > 0) strbuf_addn(&b, buf, got);
  int err = ferror(f);
  fclose(f);
  if (err) {
    strbuf_free(&b);
    return NULL;
  }
  if (!b.s) b.s = xcalloc(1, 1);
  if (len) *len = b.len;
  return b.s;
}

int file_write(const char *path, const char *text) {
  FILE *f = fopen(path, "wb");
  if (!f) return -1;
  size_t n = strlen(text);
  int ok = fwrite(text, 1, n, f) == n;
  if (fclose(f) != 0) ok = 0;
  return ok ? 0 : -1;
}

char *path_join(const char *a, const char *b) {
  size_t la = strlen(a);
  if (la == 0) return xstrdup(b);
  return xasprintf("%s%s%s", a, a[la - 1] == '/' ? "" : "/", b);
}

int64_t wall_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

double wall_seconds(void) { return (double)wall_ns() / 1e9; }
