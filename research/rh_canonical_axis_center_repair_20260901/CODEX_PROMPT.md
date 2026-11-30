# CODEX — COMPILE CANONICAL AXIS CENTER REPAIR AND CONTINUE TERMINAL WELD

Work ONLY on `main`.

Current required base commit is the current `main` containing:

```text
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/TrueContactCanonicalAxisPrimeEvent.lean
```

## Authority

Read before editing:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_LEAN_DEMONSTRATION.md
```

Do NOT modify the semantic or mathematical masters.

## Correction already made

The historical midpoint center `(L+R)/2` is REVOKED.

The correct center representation is the canonical axis of the actual two-transition event:

```text
canonicalEventAxisPrime n = tourPivotPrime n = p(n+1)
```

The contact endpoints are NOT used to recompute the pivot by midpoint, nearest prime, floor-count, rank matching, or any selector.

The true contacts retain their exact member-sensitive role and recover `(Gamma,Beta)`.

## Task 1 — Compile the new module

Compile:

```text
RhGapCriterion/ScientificRebuild20260829/TrueContactCanonicalAxisPrimeEvent.lean
```

Repair ONLY mechanical Lean issues if any. Do not weaken theorem statements and do not add hypotheses.

Required declarations:

```text
canonicalEventAxisPrime
canonicalEventAxisPrime_eq
canonicalEventAxis
canonicalEventAxisPrime_isPrime
canonicalEventAxis_rigid
TrueContactCanonicalAxisPrimeEventCell
TrueContactCanonicalAxisPrimeEventCell.vonMangoldt_axis_position_lock
TrueContactCanonicalAxisPrimeEventCell.vonMangoldt_axis_gap_lock
TrueContactCanonicalAxisPrimeEventCell.canonical_axis_gap_pos
TrueContactCanonicalAxisPrimeEventCell.recovers_gamma
TrueContactCanonicalAxisPrimeEventCell.recovers_beta
TrueContactCanonicalAxisPrimeEventCell.contact_to_canonicalAxis_cocycle
```

## Task 2 — Remove midpoint center from active dependency graph

The old file may remain as historical provenance, but no active terminal/root file may depend on its claims:

```text
contactPairCenter := (L+R)/2
trueContactCenter_eq_contact_mul_stageFactor
trueContactCenter_eq_mirror_iff_critical
TrueContactCenterHitsCanonicalPrime based on midpoint
```

Do not delete historical provenance unless needed; deprecate/remove active imports instead.

Wire the new canonical-axis module into the active RH proof path where the event center is needed.

## Task 3 — Produce the precise rigidity seam, not a new assumption

Use the existing objects:

```text
actual OFF mirror gap = 0
same Gamma
true member contacts
HarmonicTower / transformedZeroScaleCocycle
FullyAlignedSameEventContext
canonical two-transition event
canonicalEventAxisPrime = p(n+1)
von Mangoldt position/gap locks
EncZ = M
```

Do NOT assert `DeltaGamma = gnat`.
Do NOT add `ZeroEntryIsNull ↔ PrimeEntryIsNull` as a premise.
Do NOT add a generic `SameEvent -> SameContact` axiom/field.

Instead test whether the rigid SAME-event Tour/contact equations already force equality of the member and mirror actual left-contact scales when Gamma is equal and the canonical axis/event is fixed.

Target theorem if derivable:

```lean
theorem sameGamma_sameCanonicalAxis_forces_sameActualLeftContact
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    ... :
    RhGap.trueZeroTangentContact rho ... =
      RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) ...
```

The proof must be DERIVED from the actual Tour/contact/event equations. No hypothesis may contain this equality or beta=1/2.

If the theorem is not derivable, stop at the first exact missing algebraic equality and report both sides verbatim. Do not replace it with a grammatical abstraction.

## Task 4 — Immediate terminal composition if Task 3 succeeds

Reuse:

```text
RhGap.ScientificRebuild20260828.beta_eq_half_of_reflection_sameEvent_leftContact
```

Then compile:

```text
OFF
-> same-height functional mirror
-> rigid same canonical axis/event
-> same actual left contact
-> beta(member)=beta(mirror)
-> beta(mirror)=1-beta(member)
-> beta=1/2
-> contradiction with OFF
```

Produce the unconditional theorem and universalize to RH only if all inputs are theorem-derived.

## Mandatory audit

Run and report:

```text
NEW_MODULE_COMPILE
ACTIVE_TERMINAL_COMPILE
ROOT_COMPILE
FULL_BUILD
SORRY_COUNT
ADMIT_COUNT
NEW_AXIOMS
#print axioms for every new theorem
```

Allowed axioms only:

```text
propext
Classical.choice
Quot.sound
```

Final report must include exactly:

```text
HEAD_INITIAL=
HEAD_FINAL=
CANONICAL_AXIS_COMPILE=
MIDPOINT_CENTER_ACTIVE=
SAME_GAMMA_SAME_AXIS_CONTACT_EQUALITY_DERIVED=
BETA_HALF_TERMINAL_COMPILED=
RIEMANN_HYPOTHESIS_PROVED=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
EXACT_FIRST_BLOCKER=  # only if not closed
```
