# Prime grammar age: exit clock, not gap-duration clock

*Charles, 15 December 2026. Empirical note. This does not prove
RH.*

## Question

Does run age predict what happens next, beyond the current state and
beyond the transition type? Run age is the number of consecutive primes
already spent in the current modulo-6 state, 1 or 5.

## Method

Same five windows as the dwell-clock note: width 2,000,000 starting at
10^6, 10^8, 10^10, 10^12 and 10^14. Chronological split inside each
window: first half trains simple categorical predictors, second half
tests them. Switch prediction compares current state only against
current state plus age bucket 1,2,3,4,5+. Gap prediction compares
transition type only against transition type plus age bucket, target
log(gap/log(address)). Controls: 200 shuffled-state sequences preserving
state counts for hazard difference; 500 permutations of age within
transition type for age-gap partial correlation.

## Result 1: age predicts exit at every address

Hazard difference, age at least 3 minus age 1:

| address | hazard difference | shuffled control | switch AUC with age |
|---:|---:|---:|---:|
| 10^6 | +0.057 | p = 0.005 | 0.522 |
| 10^8 | +0.044 | p = 0.005 | 0.518 |
| 10^10 | +0.032 | p = 0.005 | 0.510 |
| 10^12 | +0.022 | p = 0.005 | 0.509 |
| 10^14 | +0.021 | p = 0.005 | 0.505 |

The p-value is the minimum attainable with 200 shuffles at every
address. Log-loss also improves with age at every address, from a gain
of 0.00088 near to 0.00010 far. Age is therefore a real exit clock, but
its predictive force relaxes with address.

## Result 2: age does not predict next gap duration once transition
## type is known

Gap R2 gain from adding age to transition type:

| address | type-only R2 | R2 gain from age | partial correlation |
|---:|---:|---:|---:|
| 10^6 | 0.052 | +0.00028 | -0.006 |
| 10^8 | 0.037 | +0.00031 | -0.005 |
| 10^10 | 0.027 | -0.00014 | -0.0005 |
| 10^12 | 0.023 | -0.00062 | -0.002 |
| 10^14 | 0.018 | -0.00030 | -0.006 |

This is a clean frontier. Age tells us about leaving the state. Once
the destination transition is fixed, age adds essentially nothing about
how long the next step lasts. Transition type itself predicts log gap
moderately near and weakly far.

## Result 3: relaxation scale

Switch excess above one half falls from 0.071 at 10^6 to 0.039 at
10^14. A descriptive fit against 1/log(address) over the five windows
has slope 0.860, intercept 0.011 and R2 0.987. Five points only: this is
a scale to test on more addresses, not a law.

## Interpretation for the grammar

The prime grammar is not a memoryless two-state Markov chain at the
addresses measured. It carries an age variable. But the age variable is
selective: it governs exit, not step duration conditional on exit or
stay type. In biological language, dwell age changes junction exit
rate without changing the duration of the next move once the move type
is known.

Next test: add previous gap and previous transition to the predictor,
then ask whether age still adds exit information. That separates true
age memory from local gap history.

## Lean and infographic

- `lean/PrimeGrammarAgeHazard.lean`: age increments on stay, resets on
  switch, buckets bounded, age-dependent hazard incompatible with a
  memoryless hazard. Compiled Lean 4.15.0, no sorry, no added axiom.
- `infographie_horloge_grammaire_premiers.png`: French didactic
  infographic, inspected visually.
- `prime_grammar_age_prediction.py` and
  `prime_grammar_age_prediction_results.json`: experiment and results.
