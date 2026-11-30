# Mission Codex — ZERO/TOWER contradiction only

## Governing correction

The canonical prime grammar is immutable. Do not search for any ON/OFF change of `CompleteGrammarBlock`, prime gaps, prime transitions, patterns, families, entry/exit, or assembly. Any finite difference caused by an E44 window is only a different projection/window over the same canonical prime history.

## Goal

Find and compile an actual contradiction from the ZERO-side internal structure and existing tower/return projections. Do not invent a new admissibility rule.

## Mandatory first replay

Compile:

```text
RhGapCriterion/MemberwiseHeightInverseContradiction.lean
```

Audit `#print axioms`; allowed only `propext`, `Classical.choice`, `Quot.sound` if inherited.

## Exact contradiction already isolated

For one and the same concrete map `Phi` from true zero members to prime positions, OFF is impossible if both are derived:

```text
HeightDetermined Phi
left inverse Psi on the actual zero constellation
```

The left inverse supplies injectivity; `Round26B4HeightDeterminedPlacementConstraint` then contradicts an off-critical same-height reflected pair.

DO NOT assume either property. The mission is to instantiate them from existing ZERO + TOWER objects or report that the repository does not contain the required map.

## Inputs to audit exhaustively

ZERO-side objects:

```text
positiveRepresentatives
orderedPositiveRepresentatives
constellationHeights
constellationGaps
zeroConstellationWindowGaps
zeroMemberState
zeroMemberTransition
ZeroPatternShape
ZeroConstellationGrammarBlock
```

Known exact OFF zero-side defect:

```text
off_critical_line_gives_height_collision
off_critical_line_gives_zero_constellation_gap
exists_position_with_zero_internal_gap_of_off_critical_line
constellation_gaps_pos_iff_critical_line
```

TOWER/return objects:

```text
towerCharacter
twistedTowerCharacter
centeredTrueZeroRow
trueZeroReturnTransport
trueZeroQReturn
CanonicalTrueZeroTransformedGrammarCarrier
BlockCrossOperator
trueZeroLevelReturn
```

Prime-to-zero exact/global objects:

```text
primeDeterminedZeroSource_eq_canonical
prime_determined_any_zero_source_object_eq
prime_determined_zero_window_eq_canonical_any_length
```

Numerical inverse artifacts are controls only:

```text
research/e44_memberwise_inverse_lock_20260826/
research/tour10t_prime_to_zero_recovery_20260806/
research/tour10be_inverse_prime_interval_to_zero_gaps_20260811/
```

## Required audit questions

1. Is there already a concrete function `Phi : zeroMember -> Nat` or equivalent prime-position carrier whose value is determined by `zeroHeight`?
2. Is that SAME `Phi` proved injective, or does an existing concrete `Psi` satisfy `Psi (Phi rho) = rho` memberwise?
3. Does any existing tower return choose a branch/index from the zero alone? Distinguish a genuine chooser from a theorem that receives `M,N,k,p_n` as inputs.
4. Does any existing map consume `zeroConstellationWindowGaps` / a same-height zero edge and produce a tower return, floor, branch, or finite prime index?
5. If yes, instantiate the OFF zero-gap and attempt a contradiction from the existing codomain rigidity. If no, report the missing arrow exactly; do not invent it.
6. Audit the E44 branch family algebraically: for fixed zero and stage, cells tile the positive axis, so target-conditioned recovery of a supplied prime is not a zero->prime inverse. Formalize this if useful.
7. Audit the prime-only numerical recovery: it recovers heights/frequencies, not full complex members. Do not promote it to a memberwise left inverse.

## Forbidden moves

- no prime-grammar mutation hypothesis;
- no equality of internal zero gaps with prime gaps;
- no invented non-compensation;
- no assumed oriented balance/normality/unit modulus;
- no statement equivalent to criticality introduced as a premise;
- no use of a supplied prime to claim that E44 recovered that prime;
- no finite numerical tolerance promoted to exact inversion;
- no aggregation that erases the two same-height OFF members.

## Success condition

Only one of these outcomes is acceptable:

### A — closure candidate
A compiled theorem instantiating `MemberwiseHeightInverseContradiction` with an EXISTING concrete zero/tower map, with all premises independently derived.

### B — exact obstruction
A source-level report proving that no current map supplies the missing `zero member -> prime index` or memberwise left inverse, naming the precise missing arrow and every smoothing point where member identity is lost.

In both cases update the five master documents and mark:

```text
PRIME_GRAMMAR_IMMUTABLE = true
ZERO_INTERNAL_GRAMMAR_IS_DISTINCT = true
CONTRADICTION_FOUND = true/false
RIEMANN_HYPOTHESIS_PROVED = true only if an unconditional compiled theorem actually follows
```

Do not stop at a list of observations. Produce the proof attempt on the exact contradiction theorem.
