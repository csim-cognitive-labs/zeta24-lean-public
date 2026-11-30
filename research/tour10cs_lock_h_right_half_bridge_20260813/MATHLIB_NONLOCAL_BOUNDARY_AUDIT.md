# Tour 10CS — Mathlib/non-local boundary audit for LOCK-H

Date: 2026-08-13

## Scope

This is an implementation-oriented audit for the sole remaining terminal lock.

No new observable is introduced. The target interior quantity is the already-existing

```lean
riemannZeta.N' (1 / 2) T
```

or an existing `riemannZeta.zeroes_sum` exact specialization.

## Repository search result

The current repository contains no file/theorem discoverable under the names or phrases:

```text
Littlewood
Jensen
argument principle
winding
```

The existing project-level analytic material instead consists of:

```text
meromorphic/analytic order infrastructure,
Hadamard/log-derivative infrastructure,
explicit zero residue series,
smoothed explicit formula,
reflection/conjugation/multiplicity symmetry,
Kadiri zero counting.
```

`KadiriZeroCounting.lean` does not contain a proved `sigma=1/2` zero-density estimate forcing the right-half count to vanish. Its concrete `N'` comparison is a total-strip `N' 0 T` comparison.

## Public Mathlib capability audit

Public Mathlib documentation currently exposes the following relevant primitives:

1. `Mathlib.Analysis.Meromorphic.Divisor`
   - `MeromorphicOn.divisor`;
   - multiplicative/additive divisor identities.

2. `Mathlib.Analysis.Complex.CanonicalDecomposition`
   - finite canonical decomposition / extraction of zeros and poles on disks;
   - canonical factors with unit norm on circle boundaries.

3. `Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic`
   - `MeromorphicOn.circleIntegrable_log_norm`.

4. `Mathlib.Analysis.Complex.CauchyIntegral`
   - Cauchy-Goursat machinery;
   - boundary integrals of rectangles for holomorphic functions.

5. `Mathlib.MeasureTheory.Integral.CircleIntegral`
   - circle integral infrastructure.

Important version warning: the project pins Mathlib `v4.31.0`. Public generated documentation may be newer than the pinned checkout. Exact theorem names/import availability MUST be checked by Codex against `.lake/packages/mathlib` before relying on them.

## What is still not found as a ready-made theorem

No ready-made theorem has been identified that directly states either

```text
∮_{∂R} f'(z)/f(z) dz = 2πi * Σ_{ρ in R} ord_ρ(f)
```

for a meromorphic function on a rectangle, or the weighted Littlewood/Jensen rectangle identity

```text
Σ_{ρ in R} (Re ρ - σ0) * ord_ρ(f)
  = exact boundary integrals of log|f| and arg f.
```

The project itself also does not contain such an assembly.

## First missing non-local lemma

The first missing reusable lemma should therefore be formulated as a **rectangle log-derivative/divisor identity**, not as a new zeta-specific hypothesis.

Candidate interface (mathematical shape, Lean signature to be chosen after inspecting pinned Mathlib):

```text
RECTANGLE_LOG_DERIVATIVE_DIVISOR_IDENTITY
```

Inputs:

```text
f meromorphic/analytic on a neighbourhood of a closed rectangle,
no zeros/poles on the boundary,
finite interior divisor (derived, not assumed freely if already available).
```

Output:

```text
boundary integral of deriv f / f
=
2π i times the signed multiplicity sum of the interior divisor.
```

This lemma is non-terminal and independent of RH. It is a general complex-analysis identity.

For LOCK-H, specialize `f` to an entire completion (`xi`) if this avoids the zeta pole at `1`; otherwise use a rectangle lying strictly inside the critical strip where zeta is analytic.

## Second layer required for the actual right-half defect

The unweighted argument-principle identity only counts interior zeros. To connect to the CL/H architecture without circularity, the useful stronger specialization is a Littlewood-type weighted identity on

```text
σ0 = 1/2,
σ1 > 1/2,
0 < Im z < T,
```

with boundary conventions that avoid zeros on the contour.

The interior weighted sum

```text
Σ (Re ρ - 1/2) * multiplicity(ρ)
```

is an exact specialization of the existing `zeroes_sum` API and is strictly positive whenever the right-half rectangle is nonempty.

That positivity is useful because it removes cancellation. But the identity alone does **not** prove the sum vanishes. A subsequent boundary cancellation/rigidity theorem would still be required.

## Anti-circularity gate

Forbidden:

```text
assume the boundary integral is zero;
assume it is o(1) / sublinear in exactly the strength needed;
assume N'(1/2,T)=0;
assume the weighted right-half sum vanishes;
assume Hardy-Z accounts for all total argument variation.
```

Any such result must be derived independently from existing zeta/xi/prime identities.

## Practical Codex order

1. Compile RIG-171 first: exact `N'(1/2,T)` support/reflection bridge.
2. Inspect pinned Mathlib v4.31 for divisor, canonical-decomposition, Cauchy rectangle and log-norm primitives.
3. Attempt the general rectangle log-derivative/divisor lemma in a separate source file.
4. Only after it compiles, specialize to zeta/xi.
5. If step 3 cannot be completed, report the exact first missing pinned-Mathlib sublemma, with its desired Lean type. Do not introduce it as an axiom.

## Status

```text
LOCK-Q = CLOSED_AS_INDEPENDENT_LOCK / DERIVED_NONTERMINAL
LOCK-H = SOLE_TERMINAL_LOCK / OPEN
RIG-171 = pending compilation
FIRST_NONLOCAL_MISSING_LAYER = rectangle log-derivative/divisor identity
LITTLEWOOD_WEIGHTED_SPECIALIZATION = subsequent exact target
BOUNDARY_VANISHING_OR_RIGIDITY = not proved
RIEMANN_HYPOTHESIS_PROVED = false
```
