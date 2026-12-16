# Residual prime age far away, wider windows

*Charles, 16 December 2026. Empirical note. This does not prove RH.*

## Question

The residual age effect, age at least 3 against age 2 among primes that
stayed at the previous step, was positive but not individually
significant far away in windows of width 2,000,000. Does it survive in
much wider far windows?

## Method

Windows of width 50,000,000 starting at 10^12 and 10^14, segmented
sieve. Prime counts: 1,808,833 and 1,551,591. Same stratified estimand
as `prime_age_conditional.md`: previous stay type, 1->1 or 5->5, crossed
with previous normalized gap bucket. Each window is also split into
five equal subwindows by prime count.

## Result

| address | width | primes | residual difference | SE | 95% CI | z |
|---:|---:|---:|---:|---:|---:|---:|
| 10^12 | 50,000,000 | 1,808,833 | +0.00988 | 0.00110 | [0.00773, 0.01203] | 9.00 |
| 10^14 | 50,000,000 | 1,551,591 | +0.00671 | 0.00118 | [0.00440, 0.00902] | 5.69 |

All ten subwindows are positive. At 10^12, subwindow differences range
from +0.0060 to +0.0151. At 10^14, they are tightly grouped from
+0.0063 to +0.0073. Chronological one-parameter age offset log-loss
gain remains tiny but positive: 2.65e-5 at 10^12 and 2.44e-5 at 10^14.

## Verdict

The residual age effect far away is real in these windows, not a small
window fluctuation. It relaxes with address, from about +0.99 point at
10^12 to +0.67 point at 10^14 in exit probability, while remaining
clearly positive. The clock is mainly one-step memory, with a weak but
now firmly measured residual age component far away.

Files: `prime_age_residual_far_wide.py`,
`prime_age_residual_far_wide_results.json`.
