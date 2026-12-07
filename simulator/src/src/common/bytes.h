/* Byte strings, a bump allocator and a reference-counted blob.
 *
 * `struct bytes` is a view: it never owns the memory it points to. The documentation of every structure
 * that contains one says who owns the bytes. Three owners exist in the simulator:
 *   - an arena (`struct arena`): everything a step result or a callback list points to;
 *   - a blob (`struct blob`): a payload in flight, shared by the datagrams of one broadcast;
 *   - malloc (`bytes_dup` / `bytes_free`): long-lived values in result records. */
#ifndef SIM_COMMON_BYTES_H
#define SIM_COMMON_BYTES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct bytes {
  const uint8_t *ptr;
  size_t len;
};

static inline struct bytes bytes_of(const void *ptr, size_t len) {
  struct bytes b = {(const uint8_t *)ptr, len};
  return b;
}

/* Equality of contents. */
bool bytes_eq(struct bytes a, struct bytes b);

/* Lexicographic order, shorter first on a common prefix: <0, 0, >0. */
int bytes_cmp(struct bytes a, struct bytes b);

/* A malloc'ed copy (ptr is NULL when len is 0); release with bytes_free. */
struct bytes bytes_dup(struct bytes b);
void bytes_free(struct bytes *b);

/* FNV-1a, 64 bits, continuing from `h` (start with BYTES_FNV_INIT). Used for cheap fingerprints in
 * traces and hash tables, never as a cryptographic hash. */
#define BYTES_FNV_INIT 0xcbf29ce484222325ULL
uint64_t bytes_fnv(uint64_t h, const void *ptr, size_t len);

/* Lower-case hexadecimal of at most `max_bytes` bytes of b into buf (always NUL-terminated); returns
 * buf. buf must hold 2 * min(len, max_bytes) + 1 characters. */
char *bytes_hex(struct bytes b, size_t max_bytes, char *buf, size_t n);

/* ---- arena: a bump allocator; memory is released all at once ---- */

struct arena_chunk;
struct arena {
  struct arena_chunk *head; /* most recent chunk */
  size_t used;              /* bytes handed out, for diagnostics */
};

void arena_init(struct arena *a);
/* Zero-initialised, 16-byte aligned memory that lives until arena_free. Never returns NULL (aborts
 * when memory is exhausted). */
void *arena_alloc(struct arena *a, size_t size);
/* A copy of b owned by the arena. */
struct bytes arena_bytes(struct arena *a, struct bytes b);
/* Moves every chunk of `from` into `into`; `from` becomes empty. Pointers into `from` stay valid. */
void arena_adopt(struct arena *into, struct arena *from);
void arena_free(struct arena *a);

/* ---- blob: an immutable, reference-counted byte string ---- */

struct blob {
  uint32_t refs;
  size_t len;
  uint8_t data[];
};

/* A blob with one reference holding a copy of b. */
struct blob *blob_new(struct bytes b);
struct blob *blob_ref(struct blob *b);
/* Drops one reference; frees the blob with the last one. NULL is ignored. */
void blob_unref(struct blob *b);
static inline struct bytes blob_bytes(const struct blob *b) {
  struct bytes v = {b->data, b->len};
  return v;
}

#endif
