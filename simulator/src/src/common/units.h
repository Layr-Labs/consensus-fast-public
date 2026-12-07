/* Base types and unit conversion (docs/architecture.md section 3).
 *
 * Simulated time is an integer number of nanoseconds. Bandwidth is an integer number of bits per second,
 * 0 meaning unlimited. Sizes are bytes. No component uses floating point for time. */
#ifndef SIM_COMMON_UNITS_H
#define SIM_COMMON_UNITS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef int64_t sim_time;   /* simulated time in nanoseconds */
typedef int32_t sim_node;   /* node id 0 .. n-1 */
typedef int64_t sim_bytes;

#define SIM_TIME_NEVER ((sim_time)-1)   /* "did not happen" in result records */
#define SIM_NS_PER_US ((sim_time)1000)
#define SIM_NS_PER_MS ((sim_time)1000000)
#define SIM_NS_PER_S ((sim_time)1000000000)

/* Parsers return 0 on success and -1 on malformed input; *out is untouched on failure.
 * Underscores inside numbers are ignored ("1_000ms"). Leading and trailing blanks are ignored. */

/* "100ms", "1.5s", "250us", "3ns", "0", "2min", "1h"; a bare number is nanoseconds. */
int units_parse_time(const char *s, sim_time *out);

/* "50Mbit", "50Mbit/s", "50Mbps", "100MB/s" (bytes), "1Gbit", "64kbit"; "", "0", "inf", "unlimited"
 * and "none" give 0 (unlimited). A bare number is bits per second. */
int units_parse_bw(const char *s, int64_t *bps);

/* "28", "512B", "1KB" (1000), "2MB", "1KiB" (1024), "1MiB", "8GiB". */
int units_parse_bytes(const char *s, sim_bytes *out);

/* "1", "true", "yes", "on", "y" / "0", "false", "no", "off", "n", "" (case-insensitive). */
int units_parse_bool(const char *s, bool *out);

/* Decimal integer, optional sign. */
int units_parse_int(const char *s, int64_t *out);

/* Unsigned decimal integer up to 2^64 - 1. */
int units_parse_u64(const char *s, uint64_t *out);

/* Finite decimal number. */
int units_parse_double(const char *s, double *out);

/* Seconds as a double, for reports only. */
double units_sec(sim_time t);

/* Transmission time of `bytes` bytes at `bps` bits per second, rounded down; 0 when bps <= 0. */
sim_time units_tx_time(sim_bytes bytes, int64_t bps);

/* Formatting into a caller buffer; each returns buf.
 * units_fmt_time: seconds with six decimals, "1.600000".
 * units_fmt_dur:  shortest exact unit, "0", "50ms", "10us", "1s", "1500ns".
 * units_fmt_bw:   "unlimited", "100Mbit/s", "1Gbit/s", "64kbit/s", "1234bit/s". */
char *units_fmt_time(sim_time t, char *buf, size_t n);
char *units_fmt_dur(sim_time t, char *buf, size_t n);
char *units_fmt_bw(int64_t bps, char *buf, size_t n);

#endif
