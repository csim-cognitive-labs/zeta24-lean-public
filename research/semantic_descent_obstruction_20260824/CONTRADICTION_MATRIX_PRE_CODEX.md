# Contradiction matrix — pre-Codex scientific audit

Date: 2026-08-24

A row is a `CONTRADICTION` only when both sides are independently established on the SAME object.  OFF sensitivity alone is never enough.

| Candidate | Exact OFF consequence | Candidate independent law | Status of independent law | Absorption / loss point | Verdict |
|---|---|---|---|---|---|
| C1 ZERO-GAP | two distinct ordered points at same height force a real adjacent `Delta gamma = 0` | corresponding genuine prime admissibility edge must have positive progression in the same metric | no edge-value/admissibility weld; direct `zeroGap=primeGap` forbidden/target-strength | physical zero gap and reconstructed prime gap are separate coordinates | `NO_CONTRADICTION` |
| C2 MAINTAIN LOOP | a `tau11/tau55` state loop carries normalized radial gain `R^(-d) != 1` OFF | state-loop label acts as identity on member-sensitive carrier | not proved; `Transform6` labels are graph edges, no carrier identity functor law | enriched vertex retains prime scale/character | `NO_CONTRADICTION` |
| C3 SAME LABEL | repeated same `Transform6` label carries different normalized gains OFF | calibrated action factors through label only | experimentally refuted for real prime occurrences; absent as theorem | `CompleteGrammarBlock` retains absolute positions/gaps | `REFUTED_CANDIDATE` |
| C4 FIRST RETURN | primitive state returns but normalized carrier holonomy is `(p_finish/p_start)^(-d) != 1` | primitive state return forces member-sensitive value return | not proved; same detector works on generic increasing scales | `M semidirect kappa` keeps scale coordinate | `NO_CONTRADICTION / GENERIC_DETECTOR` |
| C5 INVERSE ENDPOINTS | first-return endpoint labels are opposite `tau15/tau51`, but normalized endpoint gains are not inverse/cancelling OFF | inverse grammar edges lift to inverse calibrated pair actions | no independent lift-functor law; sufficiently strong version forces criticality | edge occurrence/scale retained separately | `NO_CONTRADICTION` |
| C6 ORIENTED COBBOUNDARY BREAK | signed grammar orientation is an exact state-potential coboundary, but its height-normalized member-sensitive first-return sum is `±(r_start^(-d)-r_last^(-d)) != 0` OFF | member-sensitive lift preserves exactness/zero loop integral of that coboundary | absent; transformed grammar explicitly multiplies the coboundary by the edge cocycle | multiplication by occurrence-dependent `kappa` turns exact state coboundary into twisted cochain | `NEW_EXACT_CONSEQUENCE / NO_EXCLUSION_YET` |
| C7 FIXED ROW ORDER vs OPPOSITE PRIME ORIENTATION | same mirror pair has one fixed real-part order; first-return endpoints use opposite prime orientations | one column-independent rule identifies pair orientation with prime orientation | absent; existing `RowContributionDefect` is symmetric and does not encode such naturality | row orientation and prime transition orientation remain independent coordinates; `!=` loses sign | `NEW_CROSS_LAYER_GAP / NO_CONTRADICTION` |
| C8 MIXED CURL | OFF gives nonzero first row difference; raw 2x2 curl records its variation across columns | prime-only law forces curl 0 or equal boundary row differences | repository type audit found no such law; finite grammar objects are row-blind | analytic row values are not constrained by grammar labels | `NO_CONTRADICTION` |
| C9 ROUND27G | two-base reflected Laurent cross-ratio varies as `(p_M/p_N)^(-2d)` OFF | true prime semantics forces equality of reflected Laurent factor at two bases | socket is certified but producer absent; equality itself iff critical | no smoothing: common source nuisance cancels, d remains | `TERMINAL_SOCKET / NO_PRODUCER` |
| C10 FULL GRAMMAR DESCENT | radial member-sensitive action does not descend to the 4-label quotient OFF | full canonical grammar forces label-only action | false formulation: full `CompleteGrammarBlock` contains absolute positions and gaps | full grammar legitimately knows scale | `REFUTED_AS_FULL_GRAMMAR_CONTRADICTION` |
| C11 SUPPORT vs MULTIPLICITY | OFF pair is two distinct points; double ON is one point of multiplicity 2 | prime-side multiplicity mass distinguishes these cases | false: mass can coincide | support -> multiplicity aggregation | `SMOOTHING_NO_GO` |
| C12 BLOCK OPERATOR COMPOSITION | matrix product of two local cross operators differs from cross operator of combined block | cross operators compose by matrix multiplication | wrong type/semantics; true carrier holonomies compose branchwise as scalars | matrix is simultaneous two-branch packaging, not path morphism | `TYPE_ERROR_REJECTED` |

## Strongest new consequence: oriented coboundary break

The base signed orientation obeys the existing finite-state coboundary law

```text
tau15_indicator - tau51_indicator
  = phi(state_next) - phi(state_current).
```

On a first return the unlifted sum is exactly zero.  After common-height normalization, OFF multiplies each edge by

```text
kappa_d(n) = (p[n+1]/p[n])^(-d).
```

All maintain edges have zero signed transition, so only the two opposite change endpoints remain.  Hence

```text
Omega_d = +/- (kappa_d(start) - kappa_d(last)).
```

Distinct consecutive-prime ratios imply

```text
OFF d != 0 -> Omega_d != 0
ON  d = 0 -> Omega_d = 0.
```

This is an exact finite consequence of OFF and uses the orientation structure that field 33 was designed to preserve.  It is **not yet a contradiction** because no independent theorem says the member-sensitive lifted signed channel must remain an exact coboundary on the two-state grammar.

## Exact absorption point

`Round26EPTransformedZeroGrammar` makes the absorption explicit:

```text
transformed oriented edge
 = signed grammatical coboundary
   * transformedZeroEdgeCocycle.
```

Thus the program currently allows the lift to turn an exact grammatical coboundary into a twisted cochain.  The enriched state `(grammar state, character)` remembers enough scale information for this to be consistent.

## What Codex must try to find

The highest-value search is no longer a new radial detector.  It is an **independent naturality law** weaker than field 33 that forces one of:

1. the lifted signed coboundary to remain exact on a genuine first return;
2. the fixed ordered mirror-pair orientation to couple canonically to the opposite prime orientations;
3. a common calibrated two-base value to descend through a semantic quotient that is genuinely part of `M`, not merely the 4-label projection.

If none exists, `M semidirect kappa` is the exact absorber and a new independent semantic principle is genuinely missing.

```text
TRUE_UNCONDITIONAL_CONTRADICTIONS_FOUND = 0
EXACT_OFF_CONSEQUENCES_WITH_PRESERVED_TROUBLE = 6+
STRONGEST_NEW_CONSEQUENCE = ORIENTED_COBBOUNDARY_BREAK
FIRST_MISSING_EXCLUSION_TYPE = LIFTED_ORIENTATION_NATURALITY / CROSS_LAYER_ORIENTATION_COMPATIBILITY
```
