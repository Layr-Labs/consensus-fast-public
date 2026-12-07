/* Reporting (docs/architecture.md 3.10): writes execution records and aggregates to files. Nothing is
 * computed here beyond formatting; the numbers come from the records and from src/statistics.
 *
 * Files of one scenario, written by report_write_scenario into its output directory:
 *   runs.jsonl      one JSON object per execution: identity, completion, metrics, compliance verdict,
 *                   safety flags, adversary draw, fairness constants, totals and per-node records
 *   summary.csv     one row per metric, for all executions and, when more than one behaviour was
 *                   drawn, per behaviour: label,metric,count,completed,mean,std,ci95,p50,p90,p95,p99,min,max
 *   summary.txt     the same for people, with unfinished, unsafe and non-compliant executions listed
 *   compliance.csv  per execution: label,run,behaviour,completed,reason,agreement,validity,
 *                   external_validity,compliant,compliance_reason,ledger_violations
 *   fairness.csv    per execution: label,run,big_step,poll_gap,callback_wait,small_step,deal_delay,
 *                   evals_prompt  (seconds; empty where there is no sample)
 * Only compliant executions enter the aggregates; the others are reported with their reason. */
#ifndef SIM_REPORT_H
#define SIM_REPORT_H

#include "common/result.h"
#include "common/util.h"
#include "statistics/stats.h"

/* One execution as a JSON object on one line, without the newline (malloc'ed). */
char *report_run_json(const struct result_run *r, const struct run_metrics *m);

/* "label,metric,count,completed,mean,std,ci95,p50,p90,p95,p99,min,max" */
extern const char *const report_summary_header;

/* Appends one text cell of a CSV file to `out`, as every file of this component writes it: quoted,
 * with inner quotes doubled, when it is empty or contains a comma or a quote; control characters
 * become blanks. The runner uses it for the leading columns it adds to sweep and experiment files. */
void report_csv_cell(struct strbuf *out, const char *text);

/* The summary rows of a scenario, one line each with a trailing newline, each prefixed with `prefix`
 * (cells written with report_csv_cell, each followed by a comma, such as "das,lockstep," for
 * experiment-level files; or ""), appended to `out`. */
void report_summary_rows(struct strbuf *out, const char *prefix, const char *label, const struct result_run *runs,
                         const struct run_metrics *metrics, size_t n);

/* The text summary of a scenario (malloc'ed). */
char *report_summary_text(const char *label, const struct stats_profile *profile, const struct result_run *runs,
                          const struct run_metrics *metrics, size_t n);

/* Writes the five files above into `out_dir` (created if needed). Returns 0, or -1 if a file cannot
 * be written. If `summary` is not NULL it receives the text summary (malloc'ed). */
int report_write_scenario(const char *out_dir, const char *label, const struct stats_profile *profile,
                          const struct result_run *runs, const struct run_metrics *metrics, size_t n, char **summary);

#endif
