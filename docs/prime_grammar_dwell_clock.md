# Prime grammar dwell clock: states, transitions, addresses

*Charles, 15 December 2026. Empirical note. This does not prove
RH and does not claim a new theorem about prime equidistribution.*

## Question

The modulo-6 grammar has two states, 1 and 5, and four transitions:
1->1, 1->5, 5->1, 5->5. The missing clock is: how long does the walk
stay in a state, how long does each transition take, and how do those
durations change with the address on the number line, near and far?

## Method

Segmented sieve on five windows of width 2,000,000, starting at
10^6, 10^8, 10^10, 10^12 and 10^14. Prime counts: 138,318; 108,524;
86,817; 72,413; 61,781. A transition duration is the prime gap.
Durations are normalized by log(address), the natural prime clock.
A run is a maximal block of consecutive primes in one state. Residence
time is from the first prime of a complete run to the first prime of
the next run, so it includes internal stay gaps plus the exit switch
gap. First and last clipped runs are excluded.

## Main result: the clock slows in absolute time, but has a stable
## normalized grammar

| address | switch prob. | mean run, primes | residence 1 / log x | residence 5 / log x |
|---:|---:|---:|---:|---:|
| 10^6 | 0.571 | 1.75 | 1.80 | 1.69 |
| 10^8 | 0.555 | 1.80 | 1.83 | 1.77 |
| 10^10 | 0.548 | 1.83 | 1.86 | 1.79 |
| 10^12 | 0.541 | 1.85 | 1.88 | 1.81 |
| 10^14 | 0.539 | 1.86 | 1.89 | 1.84 |

Interpretation: near the origin, the grammar switches too often.
Far away, switching relaxes slowly toward one half, mean run length
rises toward the memoryless value 2 primes, and normalized residence
time rises toward about 2 prime-clock units. The relaxation is slow:
even at 10^14, switch probability is still 0.539, not 0.500. This is
the known Lemke Oliver-Soundararajan type bias, read here as a dwell
clock rather than only as a transition matrix.

## Transition durations are not symmetric

Mean gap divided by log(address):

| address | 1->1 | 1->5 | 5->1 | 5->5 |
|---:|---:|---:|---:|---:|
| 10^6 | 1.102 | 0.978 | 0.860 | 1.099 |
| 10^8 | 1.085 | 0.969 | 0.896 | 1.083 |
| 10^10 | 1.082 | 0.965 | 0.909 | 1.073 |
| 10^12 | 1.066 | 0.976 | 0.908 | 1.068 |
| 10^14 | 1.051 | 0.990 | 0.928 | 1.063 |

Stay transitions take longer than switch transitions. The two switches
also differ: 1->5 is slower than 5->1 at every address measured. Part
of this is exact congruence bookkeeping, formalized in Lean: stay gaps
are 0 mod 6, 1->5 gaps are 4 mod 6, and 5->1 gaps are 2 mod 6. The
grammar therefore has an oriented clock, not merely oriented counts.
State 1 residence is longer than state 5 residence mainly because the
exit switch 1->5 takes longer than the exit switch 5->1, while mean
run lengths in primes are almost identical.

## Dwell is not memoryless

Switch hazard by run age, meaning probability that the next prime
switches state after k consecutive primes already spent in the current
state:

| address | age 1 | age 2 | age 3 | age 4 | age 5 |
|---:|---:|---:|---:|---:|---:|
| 10^6 | 0.553 | 0.588 | 0.605 | 0.620 | 0.611 |
| 10^8 | 0.540 | 0.567 | 0.578 | 0.595 | 0.606 |
| 10^10 | 0.535 | 0.558 | 0.562 | 0.572 | 0.583 |
| 10^12 | 0.533 | 0.547 | 0.559 | 0.544 | 0.557 |
| 10^14 | 0.531 | 0.544 | 0.547 | 0.548 | 0.578 |

A purely memoryless two-state Markov grammar would have constant
hazard. Here hazard rises with run age, strongly near 10^6 and still
visibly at 10^14 for ages 1 to 3. The grammar remembers how long it has
been dwelling. This is the point to exploit next: not only transition
counts, but age-dependent exit rates, exactly as in protein dwell and
junction dynamics.

## What this gives the project

1. A prime clock with three coordinates: address x, normalized time
   gap/log x, and run age.
2. A relaxation law to fit: switch excess above 1/2 falls from 0.071
   at 10^6 to 0.039 at 10^14. Candidate scale: 1/log x.
3. An orientation duration asymmetry: 1->5 minus 5->1 normalized gap
   falls from 0.118 at 10^6 to 0.062 at 10^14.
4. A non-Markov dwell signal: hazard depends on run age at every
   address measured.

Next controlled step: fit switch excess and hazard excess against
1/log x, compare with shuffled-state and Markov controls preserving
gaps, then test whether run age predicts the next gap beyond the
current transition type. That would turn the grammar from a language
into a predictive clock, without claiming RH.

## Files

- `prime_grammar_dwell.py`: segmented sieve and measurements.
- `prime_grammar_dwell_results.json`: full numerical results.
- `lean/PrimeGrammarDwellClock.lean`: exact congruence and residence
  bookkeeping, compiled Lean 4.15.0, no sorry, no added axiom.
