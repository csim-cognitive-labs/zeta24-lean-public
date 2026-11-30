# Pattern occurrence lift obstruction

Date: 2026-08-24

## Question

`PatternShape` is explicitly the identity of a prime pattern **independent of absolute position**. It keeps the exact ordered prime gaps and transition labels, but forgets the starting index.

Does an OFF member-sensitive height-normalized carrier assign the same action to two occurrences of the same exact canonical `PatternShape`?

## Exact answer

No, unless `d = 0`.

Let an exact pattern of length `k` have gap word

```text
g_0, ..., g_{k-1}
```

with total

```text
G = g_0 + ... + g_{k-1} > 0.
```

At an occurrence starting at prime `P`, the block endpoint is exactly `P+G`, so its scale ratio is

```text
R(P) = (P+G)/P = 1 + G/P.
```

If the same exact pattern occurs at another starting prime `Q != P`, then

```text
R(P) != R(Q)
```

because `G>0` and `P != Q`.

The height-normalized radial action is

```text
A_d(P) = R(P)^(-d).
```

For `d != 0`, `x -> x^(-d)` is injective on positive reals. Hence

```text
same exact PatternShape at P and Q
+ P != Q
+ OFF d != 0
=> A_d(P) != A_d(Q).
```

For `d=0`, both actions equal `1`.

This is an exact finite OFF consequence.

## Replay on first 200,000 primes

`PatternShape` was represented by its exact gap word plus its exact transition word. Results:

| length | distinct shapes | repeated shapes | occurrences belonging to repeated shapes | repeated-pair count | maximum multiplicity | block-ratio collisions inside repeated shapes |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 82 | 72 | 199,986 | 1,184,021,011 | 19,460 | 0 |
| 2 | 1,260 | 990 | 199,725 | 139,727,796 | 3,966 | 0 |
| 3 | 10,174 | 6,766 | 196,586 | 16,886,506 | 791 | 0 |
| 4 | 45,486 | 22,652 | 177,159 | 2,139,970 | 153 | 0 |
| 5 | 113,791 | 33,418 | 119,619 | 285,603 | 42 | 0 |
| 6 | 172,640 | 19,366 | 46,717 | 40,313 | 11 | 0 |

The zero-collision statement in a fixed repeated exact-gap word is already explained by the exact formula `1+G/P`; the numerical table is only a corpus census.

## Semantic consequence

OFF causes **occurrence dependence of the lift even at the exact canonical pattern level**.

This is stronger than the four-label observation:

```text
same Transform6 label -> different OFF action
```

because `PatternShape` retains the exact gaps and exact ordered transition word. What it intentionally forgets is only the absolute starting position.

Thus the hierarchy splits again:

```text
canonical pattern identity (position-independent)
vs
member-sensitive carrier action (position-dependent OFF).
```

## Does this contradict the current repository?

No.

`CompleteGrammarBlock` retains absolute positions, while `PatternShape` is only one projection of that block. The canonical carrier uses actual prime scales. Therefore the repository does not assert that the carrier factors through `PatternShape`.

The exact absorption point is:

```text
PatternShape forgets absolute position
but canonicalCarrier.character / edgeCocycle keeps absolute prime scale.
```

## New possible exclusion question

A genuine contradiction would follow from an independent semantic law proving that the **particular member-sensitive datum used by the zero-prime partnership** depends only on pattern identity (or pattern family/meta-pattern identity) and not on occurrence.

No such law is currently known. A free occurrence-invariance premise would be terminal or false for the present carrier and must not be introduced.

## Status

```text
SAME_PATTERN_SAME_OFF_ACTION = false
PATTERN_OCCURRENCE_DEPENDENCE_OFF = exact
PATTERN_OCCURRENCE_DEPENDENCE_ON_AFTER_HEIGHT_NORMALIZATION = false
COMPLETE_GRAMMAR_CONTRADICTION = false
ABSORBER = absolute prime position retained outside PatternShape
NEW_RH_CONTRADICTION = false
```
