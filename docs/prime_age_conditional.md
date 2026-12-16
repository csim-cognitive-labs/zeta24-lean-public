# Prime grammar age after previous transition and previous gap

*Charles, 15 December 2026. Empirical note. This does not prove RH.*

## Methodological point

Age 1 means exactly that the previous transition switched state. Age at
least 2 means that the previous transition stayed. Comparing age 1 with
age at least 3 after adding the previous transition therefore mixes the
same information twice. The clean residual-age test is, among primes
that stayed at the previous step, age 2 against age at least 3, within
strata defined by previous stay type, 1->1 or 5->5, and previous
normalized gap bucket.

## Result

Stratified difference in exit probability, age at least 3 minus age 2:

| address | difference | approx. SE | permutation p |
|---:|---:|---:|---:|
| 10^6 | +0.0224 | 0.0041 | 0.002 |
| 10^8 | +0.0182 | 0.0045 | 0.002 |
| 10^10 | +0.0092 | 0.0050 | 0.062 |
| 10^12 | +0.0081 | 0.0055 | 0.15 |
| 10^14 | +0.0082 | 0.0059 | 0.17 |

The residual is positive at all five addresses, significant near, and
not individually significant far in these windows. A one-parameter
chronological out-of-sample age offset gives a tiny positive log-loss
gain at four of five addresses. A fully categorical age-by-stratum model
overfits and should not be used.

## Verdict

Most of the age clock is one-step memory: did the grammar just switch
or stay? A smaller residual age signal remains beyond that, decaying
with address without disappearing in these windows. Honest formulation:
a mainly one-step clock with a weak residual age effect. Not a strong
predictor and not an RH constraint.

Files: `prime_age_conditional.py`,
`prime_age_conditional_results.json`.
