# X17–X20 — Quartet assembly priority audit

Date: 2026-08-25

## Scope

The OFF objects are counterfactual quartet interventions using the same fifteen numerical absolute heights as the E44 reference table:

- `0.6 + i gamma`,
- `0.4 + i gamma`,
- `0.6 - i gamma`,
- `0.4 - i gamma`.

The ON control is multiplicity-matched: the reflected simple supports collapse to the critical support at each signed height, so the critical contribution is taken twice at `+gamma` and twice at `-gamma`.

No claim is made that the OFF points are actual zeta zeros.

The canonical prime edges used in X17–X18 are the first fifteen edges:

`2->3, 3->5, ..., 47->53`.

## X17 — Is conjugation compensation internal to the quartet?

For every tested edge and height, the negative-height member contribution was compared directly with the complex conjugate of the corresponding positive-height member contribution.

Result:

```text
TESTED_EDGES = 15
MAX_MEMBER_CONJUGATION_ERROR = 0.0
MAX_FULL_QUARTET_IMAGINARY_RESIDUAL = 8.23609214315e-84
```

The numerical result matches the direct algebra: for positive real prime endpoints, replacing the zero by its conjugate conjugates the Perron step. Hence the lower half-quartet cancels the imaginary part of the upper half-quartet internally.

Verdict:

```text
QUARTET_INTERNAL_CONJUGATION_REALITY = CONFIRMED
EXTERNAL_REST_NEEDED_TO_CANCEL_QUARTET_IMAGINARY_PART = false
```

This does not imply radial collapse. It only removes the former possibility of treating the two conjugate members of the same quartet as arbitrary external compensation.

## X18 — Does full quartet aggregation erase the OFF/ON difference?

For each of the fifteen canonical prime edges we compared:

```text
OFF = four distinct quartet members
ON  = critical collapse with matched multiplicity
```

Result:

```text
NONZERO_DIFFERENCES = 15/15
MIN_ABS_DIFFERENCE = 7.85703198455864344e-5
MAX_ABS_DIFFERENCE = 1.00157829928110012e-3
SIGN_POSITIVE = 6
SIGN_NEGATIVE = 9
```

So the full conjugation-closed quartet is real, but it is not numerically equal to the multiplicity-matched critical control on any of the fifteen tested canonical edges.

Verdict:

```text
FULL_QUARTET_REALITY_ERASES_RADIAL_SPLIT = REFUTED_ON_15_CANONICAL_EDGES
```

This is a discriminator, not a contradiction theorem.

## X19 — Can a grammatical return or shared pivot cancel the quartet defect?

We tested every two-edge return among the first twenty prime states, for all fifteen heights. Nine return blocks were found, giving 135 quartet-height cases.

Result:

```text
RETURN_BLOCKS = 9
CASES = 135
ZERO_BLOCK_DIFFERENCES = 0
MIN_ABS_BLOCK_DIFFERENCE = 5.142929778639752e-7
MAX_NUMERICAL_TELESCOPING_ERROR = 2.22374487865e-82
```

More importantly, the repository already proves the exact structural identity `row_telescoping`: the sum of individual prime-edge contributions along a consecutive block is exactly the boundary block contribution. The shared pivot cancels algebraically, but this does not force the boundary contribution to vanish.

Verdict:

```text
SIMPLE_GRAMMATICAL_RETURN_FORCES_ZERO_DEFECT = REFUTED
SHARED_PIVOT_FORCES_ZERO_DEFECT = REFUTED
RETURN_ONLY_TELESCOPES_TO_BOUNDARY = LEAN_PROVED
```

Therefore a terminal rigidity cannot be merely `return => cancellation` or `shared pivot => cancellation`.

## X20 — Do the two radial OFF displacements center exactly on the critical cell?

For all fifteen heights and stages `1..35`, using the same ON-selected branch as X16, we measured the logarithmic midpoint defect between the two OFF cells and the critical cell.

Result:

```text
CELLS_TESTED = 525
STRICT_POSITIVE_LOG_MIDPOINT_DEFECT = 525/525
MIN = 5.56274436025568278e-10
MAX = 8.74602515584471999e-6
```

Thus the two OFF cells are not an exact multiplicative centering around the critical cell, even though one lies to the left and the other to the right. The same defect is obtained from the left endpoints and right endpoints.

The corresponding symmetric arithmetic cancellation test was:

```text
DeltaPi(.6) + DeltaPi(.4) - 2 DeltaPi(.5)
DeltaPsi(.6) + DeltaPsi(.4) - 2 DeltaPsi(.5)
```

Results on the same 525 cells:

```text
SYMMETRIC_DELTA_PI_NONZERO_CELLS = 20
SYMMETRIC_DELTA_PSI_NONZERO_CELLS = 25
ROWS_WITH_SOME_DELTA_PI_NONZERO = 10/15
ROWS_WITH_SOME_DELTA_PSI_NONZERO = 11/15
```

Therefore symmetric arithmetic cancellation is not an identity. It can hold on many finite cells because no arithmetic threshold lies in the small boundary slivers, but it fails whenever a prime or prime power is crossed asymmetrically.

Verdict:

```text
EXACT_GEOMETRIC_CENTERING_ON_CRITICAL_CELL = REFUTED
SYMMETRIC_ARITHMETIC_CANCELLATION_IDENTITY = REFUTED
```

## Scientific consequence

The following candidate closures are now eliminated:

1. conjugation reality alone;
2. arbitrary external imaginary compensation by the other two members of the same quartet;
3. full-quartet summation as an automatic collapse to the critical control;
4. a two-edge grammatical return as automatic cancellation;
5. a shared prime pivot as automatic cancellation;
6. exact mirror centering of the two OFF E44 cells around the critical cell;
7. exact pairwise cancellation of `DeltaPi` or `DeltaPsi`.

The remaining lock is narrower:

```text
find a canonical, non-aggregate assembly rigidity on the same quartet x prime-edge object
that is stronger than conjugation reality and stronger than block telescoping,
but weaker than directly assuming equality of the two radial rows.
```

The strongest existing ingredients to reuse are:

- quartet identity and multiplicity preservation;
- exact zero x prime-edge table;
- exact row telescoping;
- exact canonical prime/gap/grammar reconstruction;
- multi-stage prime and prime-power threshold events;
- cofinite reflected row defect;
- ordered patterns/families and incidence provenance.

`RIEMANN_HYPOTHESIS_PROVED = false`.
