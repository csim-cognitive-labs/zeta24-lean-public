# Tour 10I-pre Preregistration

Objective: decide whether a single positive quadratic form can plausibly connect finite-height labelled zero modes and the canonical prime-side smoothed channel before starting K3 finite-height quantitative unsmoothing.

`K3_FINITE_HEIGHT_UNSMOOTHING_STARTED = false`

## Inputs

- Zeros: `validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json`.
- Zero provenance: `validation/riemann_zeta_alignment_p4/ZETA_ZERO_PROVENANCE.md`.
- Primes/gaps: `validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json`.
- Active Lean formula source: `nontrivialZeroResidueTerm`, `Perron.f`, `zetaZeroMultiplicity`, `smoothedVonMangoldtSum`, `windowedPairing`.

The experiment reads these files directly and never rewrites them.

## Fixed Normalization

The labelled finite zero mode is:

```text
phi_rho(U) = -multiplicity * exp(rho * U) / (rho * (rho + 1))
```

This is the `nontrivialZeroResidueTerm` normalization in variable `U = log x`, not a simplified `A exp((rho - 1/2) U)` surrogate. The script may record centered diagnostics, but the Gram and scale-defect matrices use the expression above.

Each row remains an individual complex labelled row. Conjugate and reflection labels are explicit. No individual line is replaced by `2*Re`.

## Windows

Primary window: Fejer/triangular, chosen before results because its transform is a squared-sinc type envelope and it is positive.

Controls:

- Hann.
- Rectangular.

The same windows are used on zero-side and prime-side observables.

## Stages

Stage 0:

- 10 positive zero heights.
- primes up to `2e4`.
- windows: Fejer, Hann, rectangular.
- deltas: `0`, `0.01`, `0.05`.
- grid: `(A,L) = (4,4), (5,6)`.

Stage 1:

- 25, 50, and 100 positive zero heights.
- canonical census up to `1e6`.
- deltas: `0`, `0.005`, `0.01`, `0.02`, `0.05`, `0.10`.
- grid: `(A,L) = (4,4), (5,6), (6,8)`.

Stage 2 is not launched unless Stage 1 gives a stable non-circular candidate.

## Metrics

- Gram Hermitian residual and independent integral cross-check.
- Minimum Gram eigenvalue and condition number.
- Orbit isolation margin by least squares/Schur complement.
- Cluster margin for labelled zero, conjugate pair, reflection-conjugation orbit, and local clusters of sizes 2, 3, 5, 10.
- True scale-four defect matrix, including all cross terms.
- Historical diagonal pair defect comparison.
- Prime-side smoothed coefficient and observed finite-height residual.
- Prime controls C0 through C9.
- Two-block energy bridge ratios and missing pipeline-output placeholders.

## Decision Rule

The final report must choose exactly one option among A-H from the campaign prompt.

The default failure verdict is `G. NO_NONCIRCULAR_TERMINAL_MECHANISM_FOUND` unless the same positive form gives both a stable zero-side lower bound and a distinguishable, independently bounded prime-side upper/identity candidate.

`RIEMANN_HYPOTHESIS_PROVED = false`
