#include "units.h"

#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>

/* Copies s without blanks at both ends and without underscores into buf; -1 if it does not fit. */
static int clean(const char *s, char *buf, size_t n) {
  if (!s) return -1;
  while (*s && isspace((unsigned char)*s)) s++;
  size_t len = strlen(s);
  while (len > 0 && isspace((unsigned char)s[len - 1])) len--;
  size_t k = 0;
  for (size_t i = 0; i < len; i++) {
    if (s[i] == '_') continue;
    if (k + 1 >= n) return -1;
    buf[k++] = s[i];
  }
  buf[k] = 0;
  return 0;
}

/* Splits "12.5ms" into the number and the unit suffix (letters, '/', and inner blanks are allowed
 * between them). Returns -1 if there is no number. */
static int split_number(char *buf, double *num, char **unit) {
  char *end;
  errno = 0;
  double v = strtod(buf, &end);
  if (end == buf || errno == ERANGE || !isfinite(v)) return -1;
  while (*end && isspace((unsigned char)*end)) end++;
  *num = v;
  *unit = end;
  return 0;
}

int units_parse_time(const char *s, sim_time *out) {
  char buf[64], *unit;
  double v;
  if (clean(s, buf, sizeof buf) < 0 || split_number(buf, &v, &unit) < 0) return -1;
  double mult;
  if (!*unit || !strcasecmp(unit, "ns")) mult = 1;
  else if (!strcasecmp(unit, "us")) mult = 1e3;
  else if (!strcasecmp(unit, "ms")) mult = 1e6;
  else if (!strcasecmp(unit, "s") || !strcasecmp(unit, "sec")) mult = 1e9;
  else if (!strcasecmp(unit, "min")) mult = 60e9;
  else if (!strcasecmp(unit, "h")) mult = 3600e9;
  else return -1;
  double ns = round(v * mult);
  if (ns < -9.2e18 || ns > 9.2e18) return -1;
  *out = (sim_time)ns;
  return 0;
}

int units_parse_bw(const char *s, int64_t *bps) {
  char buf[64], *unit;
  double v;
  if (clean(s, buf, sizeof buf) < 0) return -1;
  if (!*buf || !strcasecmp(buf, "0") || !strcasecmp(buf, "inf") || !strcasecmp(buf, "unlimited") ||
      !strcasecmp(buf, "none")) {
    *bps = 0;
    return 0;
  }
  if (split_number(buf, &v, &unit) < 0 || v < 0) return -1;
  /* drop "/s" and a trailing "ps" ("Mbps") */
  char *slash = strchr(unit, '/');
  if (slash) {
    if (strcasecmp(slash, "/s") != 0) return -1;
    *slash = 0;
  }
  size_t ul = strlen(unit);
  if (ul > 2 && !strcasecmp(unit + ul - 2, "ps")) unit[ul - 2] = 0, ul -= 2;
  double mult = 1;
  const char *rest = unit;
  if (*rest == 'k' || *rest == 'K') mult = 1e3, rest++;
  else if (*rest == 'm' || *rest == 'M') mult = 1e6, rest++;
  else if (*rest == 'g' || *rest == 'G') mult = 1e9, rest++;
  /* what remains names bits or bytes: "", "b", "bit" are bits; "B" is bytes */
  if (!strcmp(rest, "B")) mult *= 8;
  else if (*rest && strcmp(rest, "b") != 0 && strcasecmp(rest, "bit") != 0 && strcasecmp(rest, "bits") != 0)
    return -1;
  double r = round(v * mult);
  if (r > 9.2e18) return -1;
  *bps = (int64_t)r;
  return 0;
}

int units_parse_bytes(const char *s, sim_bytes *out) {
  char buf[64], *unit;
  double v;
  if (clean(s, buf, sizeof buf) < 0 || split_number(buf, &v, &unit) < 0 || v < 0) return -1;
  double mult;
  if (!*unit || !strcasecmp(unit, "b")) mult = 1;
  else if (!strcasecmp(unit, "kb") || !strcasecmp(unit, "k")) mult = 1e3;
  else if (!strcasecmp(unit, "mb") || !strcasecmp(unit, "m")) mult = 1e6;
  else if (!strcasecmp(unit, "gb") || !strcasecmp(unit, "g")) mult = 1e9;
  else if (!strcasecmp(unit, "kib")) mult = 1024.0;
  else if (!strcasecmp(unit, "mib")) mult = 1024.0 * 1024.0;
  else if (!strcasecmp(unit, "gib")) mult = 1024.0 * 1024.0 * 1024.0;
  else return -1;
  double r = round(v * mult);
  if (r > 9.2e18) return -1;
  *out = (sim_bytes)r;
  return 0;
}

int units_parse_bool(const char *s, bool *out) {
  char buf[16];
  if (clean(s, buf, sizeof buf) < 0) return -1;
  static const char *const yes[] = {"1", "true", "yes", "on", "y"};
  static const char *const no[] = {"0", "false", "no", "off", "n", ""};
  for (size_t i = 0; i < sizeof yes / sizeof *yes; i++)
    if (!strcasecmp(buf, yes[i])) return *out = true, 0;
  for (size_t i = 0; i < sizeof no / sizeof *no; i++)
    if (!strcasecmp(buf, no[i])) return *out = false, 0;
  return -1;
}

int units_parse_int(const char *s, int64_t *out) {
  char buf[64], *end;
  if (clean(s, buf, sizeof buf) < 0 || !*buf) return -1;
  errno = 0;
  long long v = strtoll(buf, &end, 10);
  if (*end || errno == ERANGE) return -1;
  *out = (int64_t)v;
  return 0;
}

int units_parse_u64(const char *s, uint64_t *out) {
  char buf[64], *end;
  if (clean(s, buf, sizeof buf) < 0 || !*buf || buf[0] == '-') return -1;
  errno = 0;
  unsigned long long v = strtoull(buf, &end, 10);
  if (*end || errno == ERANGE) return -1;
  *out = (uint64_t)v;
  return 0;
}

int units_parse_double(const char *s, double *out) {
  char buf[64], *end;
  if (clean(s, buf, sizeof buf) < 0 || !*buf) return -1;
  errno = 0;
  double v = strtod(buf, &end);
  if (*end || errno == ERANGE || !isfinite(v)) return -1;
  *out = v;
  return 0;
}

double units_sec(sim_time t) { return (double)t / 1e9; }

sim_time units_tx_time(sim_bytes bytes, int64_t bps) {
  if (bps <= 0 || bytes <= 0) return 0;
  /* bytes * 8e9 / bps without overflow for any realistic size */
  __int128 v = (__int128)bytes * 8 * SIM_NS_PER_S / bps;
  return (sim_time)v;
}

char *units_fmt_time(sim_time t, char *buf, size_t n) {
  snprintf(buf, n, "%.6f", units_sec(t));
  return buf;
}

char *units_fmt_dur(sim_time t, char *buf, size_t n) {
  if (t == 0) snprintf(buf, n, "0");
  else if (t % SIM_NS_PER_S == 0) snprintf(buf, n, "%llds", (long long)(t / SIM_NS_PER_S));
  else if (t % SIM_NS_PER_MS == 0) snprintf(buf, n, "%lldms", (long long)(t / SIM_NS_PER_MS));
  else if (t % SIM_NS_PER_US == 0) snprintf(buf, n, "%lldus", (long long)(t / SIM_NS_PER_US));
  else snprintf(buf, n, "%lldns", (long long)t);
  return buf;
}

char *units_fmt_bw(int64_t bps, char *buf, size_t n) {
  if (bps <= 0) snprintf(buf, n, "unlimited");
  else if (bps % 1000000000 == 0) snprintf(buf, n, "%lldGbit/s", (long long)(bps / 1000000000));
  else if (bps % 1000000 == 0) snprintf(buf, n, "%lldMbit/s", (long long)(bps / 1000000));
  else if (bps % 1000 == 0) snprintf(buf, n, "%lldkbit/s", (long long)(bps / 1000));
  else snprintf(buf, n, "%lldbit/s", (long long)bps);
  return buf;
}
