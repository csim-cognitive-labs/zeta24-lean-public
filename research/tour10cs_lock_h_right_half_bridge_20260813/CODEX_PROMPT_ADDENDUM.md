# Mandatory addendum to Tour10CS CODEX_PROMPT.md

Read after `CODEX_PROMPT.md` and before editing Lean.

Also read:

```text
research/tour10cs_lock_h_right_half_bridge_20260813/MATHLIB_NONLOCAL_BOUNDARY_AUDIT.md
```

## CM source is already present

Do **not** create CM from scratch. The candidate source has now been written on `main`:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CMRightHalfDefectBridge.lean
```

First compile/audit this exact source. You may correct elaboration, imports, coercions and tactics while preserving the mathematical statements. Do not weaken any statement merely to compile.

The candidate already targets:

```text
right-half rectangle finiteness;
strictly positive zero order;
finite-sum representation of N'(1/2,T);
N'(1/2,T) >= 0;
N'(1/2,T)=0 iff right-half support empty;
off-line positive-height zero => right-half representative via reflectConjZero;
right-half empty iff bounded positive-height critical-line property;
N'(1/2,T)=0 iff that bounded critical-line property.
```

If a proposed theorem is mathematically false because of an endpoint/boundary convention, correct the convention explicitly and document the change; never silently weaken it.

## Sharpened Part C

Do not stop at the phrase `argument principle is missing`.

Against the pinned Mathlib `v4.31.0`, explicitly test availability/importability of the relevant primitives corresponding to:

```text
Mathlib.Analysis.Meromorphic.Divisor
Mathlib.Analysis.Complex.CanonicalDecomposition
Mathlib.Analysis.Complex.CauchyIntegral
Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
Mathlib.MeasureTheory.Integral.CircleIntegral
```

Public documentation indicates that current Mathlib has divisor infrastructure, canonical decomposition, circle integrability of `log ‖f‖`, Cauchy-Goursat and rectangle boundary integration. The pinned version may differ; repository-local `#check` is authoritative.

After RIG-171 compiles, attempt the first general non-zeta lemma:

```text
rectangle log-derivative/divisor identity
```

Mathematical target:

```text
boundary integral of f'/f around a zero-free/pole-free rectangle boundary
  = 2*pi*i * signed sum of interior meromorphic orders.
```

This is a general complex-analysis identity and therefore is admissible: it is not an RH assumption.

Prefer an entire completed-zeta specialization only after the general identity, if that eliminates the pole at `s=1` cleanly.

If the unweighted identity compiles, investigate the weighted Littlewood rectangle specialization whose interior term is an exact `riemannZeta.zeroes_sum` with weight

```text
Re rho - 1/2
```

on the right-half rectangle. Do not define an unrelated new functional.

## Failure reporting standard

If the general rectangle identity cannot be compiled, report the **first failed Lean obligation**, not a broad statement. Examples of acceptable terminal dependency reports:

```text
missing theorem: integral over rectangle boundary of (z-rho)^(-1) equals 2*pi*i for rho in interior;
missing theorem: meromorphic divisor factorization on a rectangle with boundary avoidance;
missing theorem: log-derivative decomposition after finite extraction of interior divisor;
missing theorem: boundary log-norm/argument integration by parts required for weighted Littlewood identity.
```

For the first missing obligation include:

```text
exact desired Lean type,
imports tried,
existing closest theorem names in pinned Mathlib,
why the obligation is non-terminal,
why adding it as an axiom is forbidden.
```

## Status discipline

Even if the rectangle identity and weighted Littlewood identity compile:

```text
LOCK-H remains OPEN
```

unless a further **independently proved** boundary rigidity result forces the positive right-half defect to vanish.

Do not assume such boundary vanishing, sublinearity, boundedness, or zero winding.
