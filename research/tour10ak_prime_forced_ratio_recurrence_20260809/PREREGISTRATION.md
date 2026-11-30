# TOUR 10AK — PREREGISTRATION

Frozen BEFORE any numerical computation. Date 2026-08-09. HEAD `f2b2cc39`.

```text
PROOF_PREMISE = false
```

Nothing below is admissible as a premise of a Lean theorem. Experiments rank hypotheses and
falsify mechanisms; they never close an edge.

## 0. Object under test

Compiled in `RhGapCriterion/Round26B4LosslessRigiditySpine.lean`:

```text
reflectedPairRatio ρ x
  = nontrivialZeroResidueTerm x (reflectConjZero ρ) / nontrivialZeroResidueTerm x ρ

reflectedPairRatio_scale :
  reflectedPairRatio ρ (lam*x)
    = (lam:ℂ) ^ ((reflectConjZero ρ : ℂ) - (ρ:ℂ)) * reflectedPairRatio ρ x
```

with `reflectConjZero ρ = 1 - conj ρ`.

## 1. Hypotheses under test

```text
H1  PRIME-GRAMMAR EQUIVARIANCE
H2  LABELLED REFINEMENT COCYCLE
H3a two distinct positive/prime scales + ratio equality → Re = 1/2   (terminal bridge)
H3b prime/grammar law → that ratio equality                          (the science)
H4  ANALYTIC UNIQUENESS + GRAMMAR
H5  ZERO-ORDER / PRIME-ORDER RIGIDITY
H6  SCALE-FOUR PHASE-CARRYING INTERTWINING
```

## 2. Pre-registered structural prediction (P0) — decides the ranking of H1/H2/H6

Derived by hand from the compiled `reflectedPairRatio_scale` before computation:

```text
(1 - conj ρ) - ρ = 1 - (conj ρ + ρ) = 1 - 2·Re ρ  ∈ ℝ
```

**P0**: the scale exponent of `reflectedPairRatio` is a REAL number depending on `ρ`
only through `Re ρ`. Consequently:

```text
P0.a  reflectedPairRatio ρ x = K(ρ) · x^(1-2·Re ρ),  K(ρ) = reflectedPairRatio ρ 1
P0.b  |reflectedPairRatio ρ (lam*x) / reflectedPairRatio ρ x| = lam^(1-2·Re ρ)
P0.c  arg(reflectedPairRatio ρ (lam*x)) = arg(reflectedPairRatio ρ x)   (phase is scale-frozen)
P0.d  the two-scale equality is TRUE for a zero iff Re ρ = 1/2, and its truth value is
      a function of Re ρ ALONE — independent of Im ρ (height), of the multiplicity,
      and of every prime/grammar label attached to the row.
```

### Why P0 is decisive for the ranking

H1, H2 and H6 all propose that a *prime/grammar* relation transports the individual
complex row between two scales and thereby forces the ratio equality. If P0.d holds, the
target proposition itself cannot distinguish two zeros that share a real part but carry
different heights, multiplicities and prime labels. A grammar-equivariance mechanism would
then be *decorative* with respect to this lock: it could not be load-bearing, because the
conclusion it is supposed to produce is blind to the data it consumes.

### PASS / FAIL for P0

```text
PASS  if measured |ratio(lam·x)/ratio(x)| = lam^(1-2β) to precision ≤ 1e-10 relative,
      AND measured arg difference ≤ 1e-10 rad, for every tested (ρ, lam, x)
FAIL  if any tested triple deviates beyond that precision
```

FAIL would refute the hand derivation and force a re-read of `nontrivialZeroResidueTerm_scale`.

## 3. Datasets (frozen)

```text
D1  first 50 true nontrivial zeta zeros (Odlyzko/mpmath zetazero), β = 1/2 exactly
D2  synthetic OFF-line pairs, β ∈ {0.30, 0.40, 0.45, 0.49, 0.51, 0.55, 0.60, 0.70},
    γ taken from the D1 heights
D3  synthetic ON-line controls, β = 1/2, γ arbitrary (incl. γ not a real zero height)
D4  generic complex ρ with NO zeta relation at all (β,γ drawn from a fixed grid)
D5  scales: x ∈ {2, 3, 5, 7, 11, 13, ..., first 25 primes} and x ∈ {1.5, e, 10, 4x}
```

D4 is the §20 GENERIC_RHO control: if the phenomenon is identical on D4, the lemma is
algebraic and carries no prime content.

## 4. Formulas

```text
term(x, ρ)      = -mult(ρ) · Perron.f x ρ         (mult cancels in the ratio; set mult = 1)
ratio(ρ, x)     = x^(1-conj ρ)/(1-conj ρ)  ÷  x^ρ/ρ
                = (ρ/(1-conj ρ)) · x^(1-2β)
E1(ρ,lam,x)     = |ratio(ρ,lam·x)/ratio(ρ,x)| − lam^(1-2β)
E2(ρ,lam,x)     = arg(ratio(ρ,lam·x)) − arg(ratio(ρ,x))       (mod 2π, wrapped)
E3(ρ,x,y)       = |ratio(ρ,x) − ratio(ρ,y)|                    (two-scale defect)
```

`PRECISION = mpmath mp.dps = 40`, comparisons at `1e-10` relative.

## 5. Controls (mandatory)

```text
C1  ON-line reflected fixed-point control          (D1, D3)  → expect E3 = 0
C2  OFF-line synthetic reflected pair              (D2)      → expect E3 ≠ 0, growing in |β-1/2|
C3  generic complex ρ, no zeta relation            (D4)      → expect IDENTICAL behaviour to D2/D3
C4  height scramble: same β, permuted γ                      → expect E3 unchanged
C5  multiplicity scramble: mult ∈ {1,2,3}                    → expect E3 unchanged (cancels)
C6  prime-label destruction: replace the prime scale grid by
    a non-prime grid of the same cardinality and range       → expect E3 unchanged
C7  column permutation of the crosswalk labels               → expect E3 unchanged
```

C3–C7 are the §19 LOAD-BEARING SUPPRESSION tests. Their pre-registered reading:

```text
if C4,C5,C6,C7 leave E3 unchanged  →  GRAMMAR_CONTENT_IS_DECORATIVE = true for this lock
if C3 matches D2/D3                →  PRIME_CONTENT_IS_DECORATIVE  = true for this lock
```

## 6. Hypothesis-specific pre-registered criteria

### EXP-H1 — grammatical context repetition on the true primes

Context definition, FROZEN before computation: the context of index `m` is the tuple

```text
ctx(m) = (gap(m), gap(m+1), gap(m-1), patternBlockClass(m), grammarWeightClass(m))
```

Progression `PILOT = 10_000 primes`, `RANKING = 100_000`, `HOLDOUT = 1_000_000`.

```text
REPORT  EXACT_CONTEXT_REPETITIONS
        NONTRIVIAL_DISTINCT_SCALE_REPETITIONS
        DEGENERATE_SAME_BLOCKS
PASS-H1 a repeated context at two indices m ≠ n forces
        ratio(ρ, p m) = ratio(ρ, p n) for OFF-line ρ
FAIL-H1 a repeated context exists at m ≠ n and ratio(ρ,p m) ≠ ratio(ρ,p n) for some OFF-line ρ
```

Note the asymmetry: context repetitions are *expected* to be abundant (the gap alphabet is
small). Abundance is therefore not evidence FOR H1; only PASS-H1 would be.

### EXP-H2 — refinement loops

```text
PATH_A, PATH_B from two start scales to a common refined object.
Measure the VALUE-level closure residual, not the domain equality.
If the loop closes for arbitrary complex ρ  →  GENERIC_TELESCOPING = true  →  deprioritise.
```

### EXP-H6 — scale four

```text
Test ratio(ρ, 4x) = ratio(ρ, x) against the canonical scale relation and against
the broken-scale / permuted-column / grammar-destroyed controls.
If the same result survives grammar destruction  →  GRAMMAR_IS_NOT_CAUSAL.
```

## 7. Falsifiers

```text
F-P0   any (ρ,lam,x) with E1 or E2 beyond 1e-10  → P0 refuted, H1/H2/H6 ranking reopened
F-H1   PASS-H1 realised on the holdout            → H1 promoted, Lean attack mandatory
F-H2   value-level loop closes ONLY for true zeros → H2 promoted
F-H6   scale-four equality holds for OFF-line ρ    → H6 promoted
F-GEN  D4 behaves differently from D2/D3           → prime content is NOT decorative
```

## 8. Holdout policy

The holdout (1,000,000 primes for EXP-H1) is read ONCE, after PILOT and RANKING are
complete and after this file is committed. No formula, context definition, threshold or
criterion may be modified after the holdout is read.

## 9. Circularity contract for anything promoted out of these experiments

```text
USES_RE_EQ_HALF = false
USES_REFLECT_FIXED_AS_HYPOTHESIS = false
USES_ReflectedPairRatioScaleInvariant_AS_HYPOTHESIS = false
USES_RH_EQUIVALENT_BOUND = false
USES_zeroMemberState = false
```
