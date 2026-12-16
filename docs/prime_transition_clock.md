# Prime transition clock

*Charles, 15-16 December 2026. Empirical and formal notes. Nothing here
proves RH.*

The modulo-6 prime grammar has two states, 1 and 5, and four
transitions. This package measures its clock near and far: dwell time,
transition duration, run age, exit hazard, residual age after the
previous transition and gap, and the distinction between a local jump
and a window ceiling.

## Documents

- `docs/prime_grammar_dwell_clock.md`: dwell and transition durations
  at addresses 10^6 to 10^14.
- `docs/prime_grammar_age_prediction.md`: age predicts exit, not next
  gap duration once transition type is known; shuffled and permutation
  controls.
- `docs/prime_age_conditional.md`: residual age 2 against age at least
  3 after previous transition and previous gap.
- `docs/prime_age_residual_far_wide.md`: residual age in width
  50,000,000 windows at 10^12 and 10^14.
- `docs/infinite_sum_local_vs_window.md`: exact infinite sum, finite
  local non-reproduction, local absorption, conditional window ceiling.

## Lean

- `lean/PrimeGrammarDwellClock.lean`
- `lean/PrimeGrammarAgeHazard.lean`
- `lean/InfiniteSumLocalVsWindow.lean`

Compiled individually with Lean 4.15.0, no sorry, no added axiom. The
Lean files formalize bookkeeping, congruences and logical distinctions;
they do not prove prime equidistribution, transition biases or RH.

## Scripts and results

- `prime_grammar_dwell.py`, `prime_grammar_dwell_results.json`
- `prime_grammar_age_prediction.py`,
  `prime_grammar_age_prediction_results.json`
- `prime_age_conditional.py`, `prime_age_conditional_results.json`
- `prime_age_residual_far_wide.py`,
  `prime_age_residual_far_wide_results.json`
- `make_infographic.py`

## Honest scope

The switch bias and its slow relaxation are consistent with known
prime-race / consecutive-prime bias phenomena. The contribution claimed
here is the transition-clock reading: dwell age, oriented duration,
residual age and explicit controls, in a form comparable with protein
and gene transition grammars.
