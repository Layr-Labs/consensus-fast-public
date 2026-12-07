/* SHA-256 and MD5.
 *
 * SHA-256 is the collision-resistant hash of the CRH server (docs/architecture.md 3.4.4), the hash of
 * the files of a C package (3.2.3) and the pseudo-random function of the secret-sharing server.
 * MD5 is only the fingerprint of the hash-chain observer (3.6), as in the earlier simulator. */
#ifndef SIM_COMMON_HASH_H
#define SIM_COMMON_HASH_H

#include <stddef.h>
#include <stdint.h>

struct sha256 {
  uint32_t h[8];
  uint64_t len;      /* bytes absorbed */
  uint8_t block[64]; /* partial block */
  size_t fill;
};

void sha256_init(struct sha256 *c);
void sha256_update(struct sha256 *c, const void *data, size_t len);
void sha256_final(struct sha256 *c, uint8_t out[32]);
/* One call for a whole buffer. */
void sha256(const void *data, size_t len, uint8_t out[32]);
/* SHA-256 of a file, as 64 lower-case hex characters plus NUL. Returns 0, or -1 if the file cannot be
 * read. */
int sha256_file_hex(const char *path, char out[65]);

struct md5 {
  uint32_t h[4];
  uint64_t len;
  uint8_t block[64];
  size_t fill;
};

void md5_init(struct md5 *c);
void md5_update(struct md5 *c, const void *data, size_t len);
void md5_final(struct md5 *c, uint8_t out[16]);

/* Lower-case hexadecimal of `len` bytes into out (2 * len + 1 characters). */
void hash_hex(const uint8_t *digest, size_t len, char *out);

#endif
