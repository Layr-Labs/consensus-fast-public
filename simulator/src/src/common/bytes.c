#include "bytes.h"

#include <stdlib.h>
#include <string.h>

#include "util.h"

bool bytes_eq(struct bytes a, struct bytes b) {
  return a.len == b.len && (a.len == 0 || memcmp(a.ptr, b.ptr, a.len) == 0);
}

int bytes_cmp(struct bytes a, struct bytes b) {
  size_t m = a.len < b.len ? a.len : b.len;
  int c = m ? memcmp(a.ptr, b.ptr, m) : 0;
  if (c) return c;
  return a.len < b.len ? -1 : a.len > b.len ? 1 : 0;
}

struct bytes bytes_dup(struct bytes b) {
  struct bytes r = {NULL, b.len};
  if (b.len) {
    uint8_t *p = xmalloc(b.len);
    memcpy(p, b.ptr, b.len);
    r.ptr = p;
  }
  return r;
}

void bytes_free(struct bytes *b) {
  free((void *)b->ptr);
  b->ptr = NULL;
  b->len = 0;
}

uint64_t bytes_fnv(uint64_t h, const void *ptr, size_t len) {
  const uint8_t *p = ptr;
  for (size_t i = 0; i < len; i++) {
    h ^= p[i];
    h *= 0x100000001b3ULL;
  }
  return h;
}

char *bytes_hex(struct bytes b, size_t max_bytes, char *buf, size_t n) {
  static const char digits[] = "0123456789abcdef";
  size_t k = b.len < max_bytes ? b.len : max_bytes;
  if (n == 0) return buf;
  if (2 * k + 1 > n) k = (n - 1) / 2;
  for (size_t i = 0; i < k; i++) {
    buf[2 * i] = digits[b.ptr[i] >> 4];
    buf[2 * i + 1] = digits[b.ptr[i] & 15];
  }
  buf[2 * k] = 0;
  return buf;
}

/* ---- arena ---- */

struct arena_chunk {
  struct arena_chunk *next;
  size_t cap, used;
  /* the data follows, aligned to 16 bytes */
};

#define ARENA_HEADER ((sizeof(struct arena_chunk) + 15) & ~(size_t)15)
#define ARENA_MIN_CHUNK 4096

void arena_init(struct arena *a) {
  a->head = NULL;
  a->used = 0;
}

void *arena_alloc(struct arena *a, size_t size) {
  size = (size + 15) & ~(size_t)15;
  if (size == 0) size = 16;
  struct arena_chunk *c = a->head;
  if (!c || c->cap - c->used < size) {
    size_t cap = size > ARENA_MIN_CHUNK ? size : ARENA_MIN_CHUNK;
    c = xmalloc(ARENA_HEADER + cap);
    c->next = a->head;
    c->cap = cap;
    c->used = 0;
    a->head = c;
  }
  void *p = (char *)c + ARENA_HEADER + c->used;
  c->used += size;
  a->used += size;
  memset(p, 0, size);
  return p;
}

struct bytes arena_bytes(struct arena *a, struct bytes b) {
  struct bytes r = {NULL, b.len};
  if (b.len) {
    uint8_t *p = arena_alloc(a, b.len);
    memcpy(p, b.ptr, b.len);
    r.ptr = p;
  }
  return r;
}

void arena_adopt(struct arena *into, struct arena *from) {
  if (!from->head) return;
  /* the current chunk of `into` stays first, so that it keeps filling it */
  struct arena_chunk *tail = from->head;
  while (tail->next) tail = tail->next;
  if (into->head) {
    tail->next = into->head->next;
    into->head->next = from->head;
  } else {
    into->head = from->head;
  }
  into->used += from->used;
  from->head = NULL;
  from->used = 0;
}

void arena_free(struct arena *a) {
  struct arena_chunk *c = a->head;
  while (c) {
    struct arena_chunk *next = c->next;
    free(c);
    c = next;
  }
  a->head = NULL;
  a->used = 0;
}

/* ---- blob ---- */

struct blob *blob_new(struct bytes b) {
  struct blob *x = xmalloc(sizeof *x + b.len);
  x->refs = 1;
  x->len = b.len;
  if (b.len) memcpy(x->data, b.ptr, b.len);
  return x;
}

struct blob *blob_ref(struct blob *b) {
  b->refs++;
  return b;
}

void blob_unref(struct blob *b) {
  if (b && --b->refs == 0) free(b);
}
