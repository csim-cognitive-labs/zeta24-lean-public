# CODEX — Tour 10CS — sole LOCK-H right-half defect bridge

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only.

Start from the current remote `main`. Do not reopen LOCK-Q. Do not introduce a new semantic observable.

Read first:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_EXPERIMENTS.md
docs/experiments/E071_LOCK_H_RIGHT_HALF_DEFECT_AUDIT.md
formalization/rh_gap_criterion/RhGapCriterion/Round26CLMonotoneDefectGate.lean
formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/ZetaDefinitions.lean
formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/KadiriZeroCounting.lean
formalization/rh_gap_criterion/RhGapCriterion/ZetaZeroHeightTruncation.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26B4ConstellationReflectionInvolution.lean
formalization/rh_gap_criterion/RhGapCriterion/ZetaZeroHeightSummability.lean
formalization/rh_gap_criterion/RhGapCriterion/ZetaXiHadamardP4_4aExactContract.lean
formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/HadamardLogDerivative.lean
```

## Non-negotiable scientific rule

No new quantity unless it is immediately proved to be an exact rewrite of an already existing compiled object.

Forbidden as premises, directly or disguised:

```text
W=0
N=N0
N'(1/2,T)=0
N'(1/2,T)<1 uniformly
W bounded
cumulative W sublinear
cofinal resets
total lift = line lift
all intrinsic zero-height gaps positive
any equivalent critical-line statement
```

Zero `sorry`, zero `admit`, no new axioms. Only the usual `propext`, `Classical.choice`, `Quot.sound` profile is allowed.

## Part A — RIG-171: identify the abstract defect with existing `riemannZeta.N'`

Create:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CMRightHalfDefectBridge.lean
```

Use the existing object

```lean
riemannZeta.N' (1 / 2) T
```

Do not replace it by an unrelated new counter.

Required compiled statements, names may be adjusted only if necessary but report exact names:

### A1. Finiteness

Prove the existing subtype

```lean
riemannZeta.zeroes_rect (Set.Ioo (1/2 : ℝ) 1) (Set.Ioo 0 T)
```

is finite, by restriction from the already compiled finite critical-strip rectangle.

### A2. Positive multiplicity/order

For every member of that right-half rectangle, prove

```text
0 < riemannZeta.order rho
```

by transporting to `Kadiri.NontrivialZeros` / using existing positive-order theorems.

### A3. `N'(1/2,T)` is a finite positive sum

Prove an exact finite-sum expansion and

```lean
0 ≤ riemannZeta.N' (1/2) T
```

with no analytic assumption.

### A4. Zero iff empty support

Prove

```lean
riemannZeta.N' (1/2) T = 0
  ↔ IsEmpty (riemannZeta.zeroes_rect (Set.Ioo (1/2 : ℝ) 1) (Set.Ioo 0 T))
```

or a propositionally equivalent theorem. Positivity of every multiplicity is essential; do not prove this by assuming RH_up_to.

### A5. Right-half emptiness iff bounded critical-line property

Using `isNontrivialZetaZero_re_mem_Ioo` and the compiled reflection-conjugation involution, prove:

```lean
IsEmpty (riemannZeta.zeroes_rect (Set.Ioo (1/2 : ℝ) 1) (Set.Ioo 0 T))
↔
∀ ρ, IsNontrivialZetaZero ρ → 0 < ρ.im → ρ.im < T → ρ.re = 1/2
```

The nontrivial direction must treat:

```text
Re ρ > 1/2 : ρ itself is in the right rectangle;
Re ρ < 1/2 : 1-conj ρ is in the right rectangle,
              same positive height,
              same multiplicity,
              Re > 1/2.
```

No rank pairing and no prime-position pairing.

### A6. Natural-valued exact wrapper only if needed for CL

If CL integration requires a natural counter, define a finite multiplicity sum over exactly the same right-half rectangle and immediately prove:

```text
((right-half Nat multiplicity sum : ℕ) : ℝ) = riemannZeta.N' (1/2) T.
```

The wrapper is forbidden unless this equality compiles.

Then prove monotonicity in `T` and instantiate the abstract CL lower-bound theorem on this actual zeta-defined defect at a monotone sequence of heights (e.g. natural heights, with boundary conventions explicit).

This instantiation is a bridge only. It must not be advertised as a zero-defect proof.

## Part B — audit all current `N'` / zero-density assets

Search the full repository, not only IEANTN, for:

```text
riemannZeta.N'
zero_density_bound
Riemann_vonMangoldt_bound
RH_up_to
```

Produce:

```text
research/tour10cs_lock_h_right_half_bridge_20260813/NPRIME_ZERO_DENSITY_AUDIT.md
```

For every theorem that actually bounds `N'`, record:

```text
file
theorem name
sigma range
hypotheses
bound
whether it specializes to sigma=1/2
whether it can force N'(1/2,T)<1 independently
```

Do not count a structure definition or an assumed field as a proved zero-density theorem.

Expected based on the pre-audit, but VERIFY rather than assume:

```text
KadiriZeroCounting gives useful N'(0,T) / N(T) comparisons;
no proved half-line estimate currently forces N'(1/2,T)=0.
```

If that expectation is false, stop and exploit the stronger existing theorem immediately.

## Part C — next admissible non-local bridge, not a terminal assumption

After A is compiled, inspect the existing Hadamard/log-derivative/explicit-formula/contour infrastructure for an exact rectangle identity of Littlewood/Jensen/argument-principle type.

Goal class only:

```text
positive weighted right-half zero defect
=
exact boundary expression built from existing zeta/xi values or log-derivatives.
```

Allowed left-hand object: an existing `riemannZeta.zeroes_sum` with an explicit weight such as `Re ρ - 1/2`, provided it is an exact specialization of the existing zero-sum API.

Do NOT invent a free boundary functional and assume it is small. The identity itself must be proved from existing analytic/meromorphic machinery.

If the current corpus is insufficient to prove the rectangle identity, produce a precise dependency report instead of an axiom:

```text
research/tour10cs_lock_h_right_half_bridge_20260813/NONLOCAL_BOUNDARY_DEPENDENCY.md
```

It must name the first missing mathematical lemma (for example a contour argument-principle/log-modulus lemma), not merely say “RH is hard”.

## Part D — build and certification

Once CM compiles, import it from `RhGapCriterion.lean`.

Run and persist:

```bash
mkdir -p research/tour10cs_lock_h_right_half_bridge_20260813

lake env lean RhGapCriterion/Round26CMRightHalfDefectBridge.lean \
  2>&1 | tee ../../research/tour10cs_lock_h_right_half_bridge_20260813/cm_compile.log

lake build \
  2>&1 | tee ../../research/tour10cs_lock_h_right_half_bridge_20260813/full_lake_build.log
```

Also persist `#check` and `#print axioms` for every new theorem in:

```text
research/tour10cs_lock_h_right_half_bridge_20260813/names_and_axioms.log
```

Run anti-placeholder checks on CM and any additional Lean source.

## Part E — documents

Only after successful compilation:

- add `RIG-171 COMPILED` to `docs/RH_STRATEGIE_MATHEMATIQUE.md`;
- update `docs/RH_STRATEGIE_SEMANTIQUE.md`;
- register E071 in `docs/RH_EXPERIMENTS.md`;
- update `CLAUDE.md`;
- keep `LOCK-H = SOLE_TERMINAL_LOCK / OPEN` unless Part C genuinely proves an independent zero-defect consequence;
- keep `RIEMANN_HYPOTHESIS_PROVED = false` unless a complete non-circular dependency chain actually reaches the global theorem and compiles.

Exact semantic message if A succeeds but H remains open:

```text
The abstract defect W is no longer free: its positive-height right-half realization is the already-existing analytic counter N'(1/2,T), with exact support/reflection bridge compiled. Existing zero-density assets do not force this integer multiplicity counter to vanish. The remaining lock is therefore an independent non-local zeta/Hardy-Z boundary identity strong enough to annihilate that existing counter, not a missing definition or counting interface.
```

## Final report

Return exactly:

```text
START_SHA =
FINAL_SHA =
REMOTE_MAIN_SHA =
LOCAL_REMOTE_MATCH =
GIT_STATUS_SHORT =
CM_COMPILES =
FULL_BUILD =
PLACEHOLDERS =
AXIOM_PROFILE =
RIG171_COMPILED =
NPRIME_HALF_NONNEG_COMPILED =
NPRIME_HALF_ZERO_IFF_EMPTY_COMPILED =
RIGHT_HALF_EMPTY_IFF_BOUNDED_CRITICAL_LINE_COMPILED =
CL_INSTANTIATED_ON_ACTUAL_NPRIME_DEFECT =
ZERO_DENSITY_HALF_CLOSURE_FOUND =
NONLOCAL_BOUNDARY_IDENTITY_COMPILED =
FIRST_MISSING_NONLOCAL_LEMMA =
LOCK_H_STATUS =
RIEMANN_HYPOTHESIS_PROVED = false
```
