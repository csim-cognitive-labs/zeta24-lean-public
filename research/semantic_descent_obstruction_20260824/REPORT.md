# Semantic descent obstruction — finite anti-smoothing campaign

Date: 2026-08-24

## Scientific rule

This campaign does **not** promote a detector to a premise.  It asks a different question:

> under OFF, after preserving distinct support, exact row order, raw carrier data and a common calibration, **which semantic law actually fails**, and where does the current architecture absorb that failure?

No `tsum`, no asymptotic compensation and no terminal Lean field are used as closure mechanisms.

## Objects audited

Primary objects:

- `orderedPositiveRepresentatives` and the same-height mirror segment;
- `sourceRowDifference` / ordered prefix steps;
- `Transform6` and `GrammarRigid`;
- `TransformedZeroGrammarVertex`;
- `transformedZeroScaleCocycle` / `transformedZeroEdgeCocycle`;
- `CanonicalTrueZeroTransformedGrammarCarrier`;
- `FullyAlignedSameEventContext` / `FullyAlignedRigidityClosure`;
- `BlockCrossOperator` and the common-height normalization;
- `Round27GTwoBaseReflectedLaurentTDD`.

## E-D1 — consecutive-prime edge-ratio injectivity

For the first 200,000 primes, all 199,997 consecutive ratios

```text
p[n+1] / p[n], n >= 2
```

were distinct.

This is not merely numerical: if two distinct consecutive-prime ratios were equal, cross multiplication would give equality of two products of prime factors.  Unique factorization forces the two ordered prime pairs to coincide; distinct edge indices make that impossible (including the adjacent-edge case `p[n+1]^2 = p[n] p[n+2]`).

**Consequence:** for `d != 0`, the radial magnitude

```text
kappa_d(n) = (p[n+1]/p[n])^(-d)
```

is occurrence-sensitive on every prime edge.

## E-D2 — state-maintain edges carry a nontrivial OFF action

Census on the same range:

```text
tau11 = 42,371
tau55 = 42,486
maintain/state-loop edges = 84,857
```

For every tested `d != 0`, all 84,857 such edges have `kappa_d(n) != 1` exactly because `p[n+1] > p[n]`.

This is a **consequence of OFF** after the common height phase is removed: a transition whose primitive grammar state is unchanged still changes the normalized radial carrier.

This is not yet a contradiction because `tau11/tau55` are loop edges of the grammar graph, not proved categorical identity morphisms of the enriched carrier.

## E-D3 — no context-free lift through `Transform6` under OFF

For each primitive label, every occurrence had a distinct prime-edge ratio:

```text
tau11: 42,371 occurrences / 42,371 distinct ratios
tau15: 57,570 / 57,570
tau51: 57,570 / 57,570
tau55: 42,486 / 42,486
```

Therefore, for `d != 0`, no function

```text
G : Transform6 -> positive radial gain
```

can reproduce the normalized radial gain on all occurrences of a label.

For `d = 0`, the constant map `G(tau)=1` does reproduce the radial part.

Destructive control: on a geometric scale sequence with constant consecutive ratio, OFF can factor through the label.  The obstruction is therefore not a tautology of the four-label alphabet.

### Semantic consequence

OFF prevents the normalized carrier from **descending to the finite transition label alone**.

## E-D4 — inverse grammar directions do not lift to inverse endpoint actions on a first return

`FullyAlignedSameEventContext` proves that the two change edges bounding a first return have opposite orientations `tau15/tau51` and carry the same mirror pair defect.

On 115,139 first returns in the 200,000-prime sample, the two endpoint prime ratios were never equal.  Hence for every tested `d != 0`, the oriented endpoint cancellation defect

```text
| d * (log r_start - log r_last) |
```

was nonzero in 115,139 / 115,139 cases.

For `d=0` it is identically zero.

### Consequence

The two inverse **grammar labels** do not become inverse normalized radial actions when they occur at different prime scales.

Again this is not yet a contradiction: the current enriched object remembers the scale of each occurrence.

## E-D5 — a state return is not an enriched-carrier return

For a first return, the primitive state at `start` and `finish` is equal, while

```text
p[finish] > p[start].
```

Therefore OFF gives a nontrivial normalized block factor

```text
(p[finish]/p[start])^(-d) != 1.
```

This is the already-known nonreturn, now classified as a **descent failure** rather than a failure of the grammar itself.

Destructive control: arbitrary strictly increasing scale sequences have the same phenomenon.  State return alone is not a prime-specific exclusion law.

## E-D6 — exact gauge audit: the radial cocycle is a coboundary on the prime-index line

There is an exact identity

```text
kappa_d(n) = h(n) / h(n+1)
h(n) = p[n]^d.
```

Thus an arbitrary **index-dependent vertex gauge** can trivialize every OFF radial edge simultaneously.

This is stronger than the previous constant-gauge audit.  It explains why the tower can carry OFF indefinitely without contradiction: on the full prime-index path, the radial deformation is an exact multiplicative coboundary.

### Anti-smoothing consequence

A future closure argument may not declare success merely because it chooses a position-dependent normalization that erases `kappa_d`.  Such a normalization depends on the very radial defect being tracked.

## E-D7 — exact location of the absorber: `M ⋉ kappa`

`TransformedZeroGrammarVertex` is not the primitive grammar state alone.  It is

```text
(state, character).
```

The edge object carries `transformedZeroEdgeCocycle`, and the cocycle composes exactly along prime scales.

Therefore:

```text
same primitive grammar state
!=
same transformed vertex
```

whenever the prime scale changed.

This is where the apparent contradiction is absorbed.

- `GrammarRigid` governs the canonical grammar data and remains true.
- the OFF deformation lives in the additional `character/edgeCocycle` coordinate;
- a grammatical return closes only after projecting away this coordinate;
- the enriched object therefore has no reason to return.

### Central semantic finding

The structure that OFF would break is **descent/factorization of the member-sensitive normalized carrier through the canonical grammar quotient**.

The current repository does **not** prove such descent.  It deliberately represents the zero-side object as the enriched extension `M ⋉ kappa`, so OFF is admissible.

## E-D8 — a second anti-smoothing loss: `RowContributionDefect` forgets orientation

The strongest same-event context keeps a fixed ordered mirror pair and proves defects at the two opposite endpoint orientations of one first return.

But the commonly consumed predicate is only

```text
RowContributionDefect = (row value 1 != row value 2).
```

This is symmetric.  It forgets:

- the signed/complex difference;
- which ordered row is on which side of the difference;
- phase/direction information needed to compare the same pair against `tau15` and `tau51`.

The raw object `sourceRowDifference` and the ordered prefix steps retain this information and must remain load-bearing in all new experiments.

## E-D9 — fixed row orientation versus opposite prime orientations

Under OFF the mirror pair has one fixed order in the zero list because equal height is tie-broken by real part.  `FullyAlignedSameEventContext` places that same ordered pair on two endpoint edges whose prime orientations are opposite.

Therefore any **column-independent** rule identifying pair orientation with prime orientation would fail at one endpoint.

The current architecture avoids contradiction by allowing row orientation and prime-edge orientation to remain independent coordinates.  No theorem currently forces a fixed orientation identification.

This is a second precise cross-layer compatibility gap.

# What is genuinely broken by OFF?

Not the following objects individually:

- `GrammarRigid`;
- the pivot;
- the four `Transform6` labels;
- the first return as a state return;
- the cocycle composition law;
- reflection covariance;
- the carrier bundle itself.

OFF instead breaks the following **stronger descent properties**:

1. occurrence-independent radial action for a primitive grammar transition;
2. return of a member-sensitive value when only the primitive state returns;
3. inverse-lift cancellation of opposite transition labels at distinct prime scales;
4. a column-independent identification of fixed zero-row orientation with prime-edge orientation.

These four failures are consequences, not assumptions.

# Why this is not yet RH

None of the four descent properties above is currently an independently proved prime-side law.  Assuming any sufficiently strong version would be terminal or nearly terminal.

The current object was specifically designed to avoid them: the prime scale and the character remain present in `M ⋉ kappa`.

Hence no unconditional contradiction has yet been extracted from the existing certified prefix.

# New search target

Do **not** search for another detector of `d`.

Search for a theorem already justified by the semantics of reconstruction/partnership saying that some member-sensitive datum must **descend through**, **be natural with respect to**, or **be occurrence-independent under** a part of the canonical grammar.

The strongest useful forms, in increasing strength, are:

```text
D1  repeated occurrence of the same full semantic edge -> same calibrated member-sensitive action
D2  first return -> calibrated pair datum depends only on return endpoints in grammar
D3  opposite inverse transitions -> inverse calibrated pair actions
D4  fixed ordered mirror-pair orientation -> compatible fixed rule across opposite prime orientations
D5  full normalized carrier descends from M ⋉ kappa to M
```

Each candidate must pass target-strength and destructive-control audits before promotion.

# Immediate verdict

```text
NEW_UNCONDITIONAL_RH_CONTRADICTION = false
NEW_EXACT_OFF_CONSEQUENCE = true
OFF_CONSEQUENCE = FAILURE_OF_DESCENT_TO_GRAMMAR_QUOTIENT
PRIMARY_ABSORBER = PRIME_SCALE_CHARACTER_COORDINATE_IN_M_SEMIDIRECT_KAPPA
SECONDARY_SMOOTHING = ROW_CONTRIBUTION_DEFECT_REDUCES_ORDERED_DIFFERENCE_TO_NEQ
ROUND27G_ANTI_SMOOTHING_RELEVANCE = confirmed
```
