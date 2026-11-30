# TOUR 10AK — POST-REVIEW CORRECTION

Status: authoritative correction of strategic interpretation. The Lean theorems and preregistered experiment remain unchanged.

## 1. Formal results retained

The following remain valid and acquired:

```text
reflectedPairRatio_exponent_eq_ofReal
reflectedPairRatio_scale_rpow
reflectedPairRatio_eq_rpow_mul_one
reflectedPairRatio_eq_at_distinct_positive_scales_forces_critical_line
reflectedPairRatio_eq_at_distinct_positive_scales_iff_critical_line
reflectedPairRatio_eq_at_distinct_primes_forces_critical_line
primeForcedTwoScaleRatioRecurrence_iff_riemannHypothesis
primeScaleForcedRatioRecurrence_iff_riemannHypothesis
```

In particular:

```text
reflectedPairRatio ρ x = x^(1-2*Re ρ) * reflectedPairRatio ρ 1
```

and the two-scale recurrence formulation is RH-equivalent.

## 2. RETRACTED inference A — predicate blindness does not imply grammar non-implication

Original overclaim:

```text
MATH_F11_PRIME_CONTENT_IS_DECORATIVE = true
MATH_F11_GRAMMAR_CONTENT_IS_DECORATIVE = true
```

as a general statement about possible proofs.

Correction:

```text
TERMINAL_TWO_SCALE_LEMMA_DOES_NOT_USE_PRIMALITY = PROVED
TERMINAL_TWO_SCALE_PREDICATE_FACTORS_THROUGH_RE = PROVED
GRAMMAR_CANNOT_FORCE_CRITICAL_LINE = NOT_PROVED
PRIME_STRUCTURE_CANNOT_FORCE_CRITICAL_LINE = NOT_PROVED
```

Reason: a predicate may depend only on `Re ρ` while a richer prime/grammar structure still implies that predicate. The compiled blindness theorems are not theorems of non-implication.

## 3. RETRACTED inference B — local H1 failure is not rejection of all grammar equivariance

The preregistered holdout correctly refutes the exact frozen local context implication tested in 10AK.

Correct scope:

```text
H1_LOCAL_CONTEXT_RECURRENCE = REFUTED_EXPERIMENTALLY
H1_FULL_GRAMMAR_VALUE_EQUIVARIANCE = NOT_REFUTED
```

Likewise:

```text
H2_SHARED_TERM_TELESCOPING = OBSTRUCTED_IN_THAT_FORM
H2_GENERAL_VALUE_LEVEL_COCYCLE = NOT_REFUTED
```

No universal impossibility theorem was compiled.

## 4. RETRACTED inference C — scale-four subexponential is not proved necessary/minimal

10AK composes:

```text
Subexponential thetaScaleFourMellinEnergy
→ RiemannHypothesis
→ PrimeForcedTwoScaleRatioRecurrence
```

Therefore it proves a sufficient route only.

Correction:

```text
SCALE_FOUR_SUBEXPONENTIAL_SUFFICIENT_FOR_RH = PROVED
SCALE_FOUR_SUBEXPONENTIAL_NECESSARY = NOT_PROVED
SCALE_FOUR_SUBEXPONENTIAL_MINIMAL = NOT_PROVED
SCALE_FOUR_SUBEXPONENTIAL_FIRST_EXACT_UNPROVED_EDGE = NOT_PROVED
```

The line in the original report:

```text
FIRST_EXACT_UNPROVED_EDGE = Subexponential thetaScaleFourMellinEnergy
```

is RETRACTED as a strategic necessity/minimality claim.

## 5. Ratio phase wording correction

Correct wording:

```text
SCALE_EVOLUTION_HAS_NO_PHASE = true
RAW_RATIO_HAS_NO_PHASE = false
```

The factor `x^(1-2*Re ρ)` is real positive, while the constant `reflectedPairRatio ρ 1` can be complex.

## 6. Correct scientific conclusion of 10AK

```text
LOSSLESS_RIGIDITY_SPINE = INTACT
RATIO_TERMINAL_CARRIER = COMPRESSED
TWO_SCALE_RATIO_RECURRENCE = RH_EQUIVALENT
LOCAL_CONTEXT_H1 = REFUTED
ALL_GRAMMAR_ROUTES = NOT_REFUTED
ENERGY_NECESSITY = NOT_PROVED
```

The ratio remains a terminal diagnostic but is no longer the foundational carrier on which to search for the missing rigidity.

## 7. Current next research node

Return to the pre-quotient object:

```text
lossless_offline_rigidity_spine
```

and search for:

```text
LOSSLESS_RIGIDITY_SPINE
→ EXACT ARITHMETIC INCOMPATIBILITY OF AN OFF-LINE REFLECTED PAIR
→ reflectConjZero ρ = ρ
→ Re ρ = 1/2
→ RH
```

The active node is documented as `MATH-F14` / `SEM-9` in the masters.

## 8. Refutation discipline from now on

A general assertion such as `impossible`, `cannot`, `only route`, `necessary`, `insufficient` or `all mechanisms rejected` requires a formal countermodel, non-implication/independence theorem, or complete exclusion theorem for the exact class.

Otherwise use:

```text
NOT_PROVED
NOT_FOUND
LOCAL_VARIANT_REFUTED
SPECIFIC_MECHANISM_OBSTRUCTED
```
