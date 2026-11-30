# Sonnet compile mandate — transport/commutation rebuild

Work on branch:

```text
semantic-transport-commutation-rh-20260821
```

Repository:

```text
csim-cognitive-labs/neuro-symbolic-consensus
```

The active semantic and mathematical masters have been replaced. Read them FIRST and treat them as authoritative:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
research/semantic_transport_commutation_20260821/KEY_DIAGNOSTIC.md
research/semantic_transport_commutation_20260821/SEMANTIC_CERTIFICATION.md
```

Then inspect only the new independent Lean entrypoint:

```text
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821.lean
```

and its three modules:

```text
SemanticTransportClosure20260821/TransformedReturnAlgebra.lean
SemanticTransportClosure20260821/KnownRigidityCountermodel.lean
SemanticTransportClosure20260821/TrueZeroClosure.lean
```

## Scientific rule

Do NOT use historical terminal sockets, TDD fields, `field33`, `orientedFidelitySurface`, mirror-branch equality, unit modulus, normality, self-adjointness or unitarity as proof premises.

Historical Lean may be consulted only for elementary definitions/facts whose semantic provenance is transparent, especially:

- `IsNontrivialZetaZero`;
- Mathlib's `RiemannHypothesis` interface;
- elementary true-zero reflection facts, if later needed;
- positivity/injectivity facts for real powers.

Do not import a historical terminal module merely because it already proves an equivalent critical-line criterion.

## Required compile sequence

From `formalization/rh_gap_criterion`:

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/TransformedReturnAlgebra.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/KnownRigidityCountermodel.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/TrueZeroClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821.lean
```

Fix syntax/type/library-name errors if necessary, preserving the theorem meanings exactly.

After those compile, add the new entrypoint to the root import graph only if that can be done cleanly, then run:

```bash
lake build
```

## Mandatory proof audit

Run an exact audit on the new files for:

```text
sorry
admit
axiom
unsafe
```

No proof bypass is permitted.

Record `#print axioms` for at least:

```text
reverse_reverse
radial_returnProduct_eq_one
radial_naturality_iff_defect_zero
return_does_not_force_naturality
stage_naturality_iff_defect_zero
knownRigidities_admit_nonzero_defect
knownReturnRigidities_do_not_force_naturality
critical_of_zeroRadialTransport_natural
riemannHypothesis_of_partneredNaturality
partneredNaturality_iff_riemannHypothesis
```

Expected axiom policy: no new axioms beyond Mathlib/Lean foundational axioms already accepted by the repository.

## Central mathematical audit

You MUST verify these logical distinctions rather than simplifying them away:

1. `returnProduct = 1` holds for every radial defect.
2. reversal covariance holds for every radial defect.
3. therefore return + covariance do NOT imply criticality.
4. `NaturalUnderReversal` is stronger and is equivalent, for `R>1`, to zero radial defect.
5. the universal interface `TrueZeroPartneredNaturality` is equivalent in force to RH and therefore may NOT be left as an unexplained premise in a claimed unconditional proof.

## Producer search — restricted and exact

After compilation, inspect the repository's already established transformed-grammar facts ONLY to answer this question:

> Is there already an independent theorem whose semantic content is that grammatical reversal is a natural symmetry of the ACTUAL partnered transformed transport, not merely that reversal sends the transport of `rho` to the reciprocal/reflected transport of `rho*`?

In particular distinguish:

```text
covariance:    S T_d S = T_-d
naturality:    S T_d   = T_d S
```

Do not infer the second from the first.

Useful historical evidence to audit, not blindly reuse:

```text
research/tour10ed_interval_tower_symmetry_20260818/REPORT.md
formalization/rh_gap_criterion/RhGapCriterion/Round26FIPivotReflectionCovarianceAudit.lean
docs/RH_ZERO_TRANSFORMED_GRAMMAR_REORIENTATION_20260816.md
```

If an independent producer exists, create a NEW semantic-named module proving it without target-strength assumptions, then compose:

```text
independent naturality producer
-> NaturalUnderReversal
-> radial defect = 0
-> Re rho = 1/2
-> RiemannHypothesis
```

If no such producer exists, DO NOT fabricate one. Report the exact first missing theorem and leave:

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

The purpose of this compile pass is certification, not optimistic closure.

## Final report

Return exactly:

```text
HEAD
NEW_FILES
MODULE_COMPILE_RESULTS
FULL_BUILD_RESULT
SORRY_COUNT
ADMIT_COUNT
NEW_AXIOMS
AXIOM_LISTS
RETURN_COUNTERMODEL_CERTIFIED
NATURALITY_IFF_CRITICAL_CERTIFIED
INDEPENDENT_NATURALITY_PRODUCER_FOUND
INDEPENDENT_NATURALITY_PRODUCER_THEOREM
RIEMANN_HYPOTHESIS_PROVED
FIRST_MISSING_THEOREM (if any)
```

Commit all valid fixes to the same branch. Do not merge to `main`.
