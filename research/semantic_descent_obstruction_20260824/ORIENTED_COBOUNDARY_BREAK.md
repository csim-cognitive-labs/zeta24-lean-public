# Finite oriented coboundary break on a genuine first return

Date: 2026-08-24

## Purpose

Preserve the orientation information that was lost whenever the pair defect was reduced to the symmetric proposition `RowContributionDefect`.

This note derives an exact OFF consequence. It does **not** claim an exclusion law.

## 1. Base grammatical law

The signed cross orientation of the prime grammar is already an exact finite-state coboundary:

```text
grammarTransformIndicator tau15 n
- grammarTransformIndicator tau51 n
=
phi(state_{n+1}) - phi(state_n).
```

This is the law consumed by `Round26EPTransformedZeroGrammar.transformedZero_tau15_sub_tau51`.

On a closed state return, the unlifted signed sum telescopes to zero.

## 2. Same-event first return

`FullyAlignedSameEventContext` / `FullyAlignedRigidityClosure` provide, on one actual event:

- a first change edge `start`;
- the first later return `finish` to the same prime residue/state;
- the last edge `last = finish - 1`;
- the two endpoint changes are opposite `tau15/tau51`;
- every strict interior edge is a maintain edge, hence has signed orientation difference zero;
- the same ordered mirror pair is defective at both endpoint columns.

Thus the signed grammatical circulation has only two nonzero endpoint incidences, with weights `+1` and `-1` in some order.

## 3. Height-normalized member-sensitive lift

After removing the common height phase, the radial gain of a prime edge `n` is

```text
kappa_d(n) = (p[n+1] / p[n])^(-d),
```

where `d = Re(rho)-1/2`.

The lifted signed circulation of the first return is therefore exactly

```text
Omega_d
  = +/- kappa_d(start) -/+ kappa_d(last)
  = +/- (kappa_d(start) - kappa_d(last)).
```

## 4. Prime-edge ratio inequality

For two distinct consecutive-prime edges,

```text
p[a+1]/p[a] != p[b+1]/p[b].
```

Reason: equality would give

```text
p[a+1] * p[b] = p[b+1] * p[a].
```

Unique factorization forces equality of the unordered prime multisets, hence equality of the ordered consecutive pairs; distinct edge indices make that impossible. The adjacent-edge case would force a prime square to equal a product of two distinct primes and is likewise impossible.

Because `x -> x^(-d)` is injective on positive `x` for `d != 0`, the endpoint gains differ under OFF.

Hence:

```text
OFF d != 0 -> Omega_d != 0.
ON  d = 0 -> Omega_d = 0.
```

## 5. Numerical replay

On the first 200,000 primes:

```text
first returns between consecutive change edges = 115,139
tau51 -> tau15 = 57,570
tau15 -> tau51 = 57,569
endpoint prime-edge ratio equalities = 0
```

For every one of

```text
d = 1e-6, 1e-3, 1e-2, 1e-1, 0.25, 0.49
```

all `115,139 / 115,139` first returns had nonzero `Omega_d` at tolerance `1e-15`; the theoretical nonzero statement follows from the exact argument above, not from tolerance.

## 6. Where the repository absorbs the break

`Round26EPTransformedZeroGrammar` states exactly:

```text
transformed signed oriented edge
  = grammatical potential difference
    * transformedZeroEdgeCocycle.
```

Thus the lift does **not** claim that the signed channel remains a coboundary of a state-only potential.  The occurrence-dependent cocycle is an additional coordinate.

Equivalently, the base grammar has zero signed circulation on a first return while the member-sensitive lifted 1-cochain has nonzero circulation OFF.

The structure is consistent because it is an enriched/twisted grammar, not a state-only representation.

## 7. Exact missing exclusion

A contradiction would follow from an independently justified naturality law of the form:

```text
TRUE PRIME/ZERO PARTNERSHIP
+ SAME ordered mirror pair
+ canonical height normalization
+ genuine first return
=> the member-sensitive signed orientation lift preserves the exact coboundary/return law.
```

But on the present first-return object such a law would force `Omega_d = 0`, hence `d=0`. Therefore it is terminal-strength unless it can be derived from an independent structural principle already present in the project.

It must never be added as a free field.

## 8. Relation to field 33

This consequence explains why orientation was the last TDD field.

The 32 nonterminal surfaces allow a twisted, occurrence-sensitive orientation lift.  The missing field 33 removes precisely the residual relative orientation/radial freedom.  The finite first-return coboundary break is another view of that residual freedom, but it is not yet an independent producer of field 33.

```text
ORIENTED_COBOUNDARY_BASE_LAW = PROVED
FIRST_RETURN_OPPOSITE_ENDPOINTS = PROVED
OFF_LIFTED_CIRCULATION_NONZERO = EXACT_CONSEQUENCE
LIFT_PRESERVES_COBBOUNDARY = NOT_PROVED
CONTRADICTION = NOT_YET
```
