# NEXT CODEX RUN — compile new S15 welds and attempt closure

Execute this file as the single entry point.

## 1. Read governing material

Read and obey, in this order:

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE_AUDIT_VALIDATION_THEOREMES.md
docs/RH_Hypotheses.md
research/current_semantic_s15_composition_20260822/CODEX_PROMPT.md
research/current_semantic_s15_composition_20260822/CODEX_PROMPT_V2_ZETA23_REUSE.md
docs/experiments/ANTHROPIC_ZETA23_LEAN_REUSE_AUDIT_20260822.md
```

The CURRENT semantic strategy S0-S15 remains the sole active workstream.

## 2. Synchronize

```bash
git checkout main
git pull --ff-only
```

Record `START_HEAD`.

## 3. Compile the two new OpenAI-authored S15 modules

New source modules:

```text
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedMetricInertiaReadout.lean
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedLiftRectangleBridge.lean
```

They are imported by the root spine.

### Semantic types that MUST be preserved

Metric readout:

```text
T_d = [[0,R^-d],[R^d,0]]
M_d = T_dᴴ*T_d-I
M_d = diag(R^(2d)-1, R^(-2d)-1)
d != 0 -> diagonal entries have opposite signs
```

Same-event instantiation:

```text
d = Re(X.zero)-1/2
X.offLine -> d != 0
same X.block
```

Lift/rectangle readout:

```text
lift_total-lift_line = 2W
RectangleIntegral'(-zeta'/zeta) = -N' = -W
therefore
cast(lift_total-lift_line) = -2 * Re(RectangleIntegral')
```

No boundary cancellation is asserted.

### Technical freedom

You MAY autonomously fix only Lean plumbing while preserving the exact mathematical types:

```text
namespace qualification
Matrix API
Fin 2 syntax
casts ℕ/ℤ/ℝ/ℂ
Real.rpow API names
rw/simp/simpa/norm_num/ring/linarith
explicit arguments
proof orientation
```

You MUST STOP for any proposed change involving:

```text
new hypothesis
weakened conclusion
changed semantic object
changed block
changed true zero
normality/unitarity/naturality premise
boundary vanishing
W=0 / N=N0 / N'=0 premise
sorry/admit/axiom
```

Run targeted builds until both compile, then ROOT `lake build`.

Audit #print axioms for at least:

```text
RhGap.blockRadialMetricDefect_oppositeSigns
RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.blockMetricDefect_oppositeSigns
RhGap.SemanticTransportClosure20260821.alignedDiscreteArgumentLift_gap_eq_neg_two_rectangle_re
RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.liftRectangleBridge_ge_two
```

Allowed axioms only:

```text
propext
Classical.choice
Quot.sound
```

## 4. Scientific audit of C1 already encoded

Do NOT merely say it compiles.

Verify independently from the definitions that:

```text
alignedOffLinePairCountInt = alignedRightMultiplicityNat cast to ℤ
alignedRightMultiplicityNat cast to ℝ = N'(1/2,T)
rightHalf rectangle = -N'(1/2,T)
lift gap = 2 * alignedOffLinePairCountInt
```

Then certify or reject mathematically:

```text
lift gap cast = -2 * rectangle real part
```

Classify its information content:

```text
LOSSLESS_SAME_COUNTER_IDENTIFICATION
```

unless you prove otherwise.

Explicitly test whether any EXISTING theorem consumes this equality to force a contradiction.

## 5. Scientific audit of C6 already encoded

Verify independently:

```text
R > 1
T_d = [[0,R^-d],[R^d,0]]
T_dᴴ T_d-I = diag(R^(2d)-1,R^(-2d)-1)
```

For `d != 0`, prove the signs are opposite.

Then search the CURRENT repository for a genuine consumer of this SAME matrix/object:

```text
Hermitian form
rank
trace
Frobenius norm
positive/negative index
signature
determinant
Perron/carrier same block
W/N' same cutoff
```

Do not invent a bridge.

## 6. Direct audit of anthropics/zeta-23-lean

Inspect tag `v1.0` directly, not only our audit document.

Relevant generic files:

```text
Zeta23/LinAlg/PosIndex.lean
Zeta23/LinAlg/Sylvester.lean
Zeta23/LinAlg/Inertia.lean
Zeta23/LinAlg/RankTrace.lean
Zeta23/LinAlg/Weyl.lean
Zeta23/ZeroSide.lean
```

Confirm exact types and certification status.

Do NOT make it a Lake dependency: external project uses Lean 4.33.0-rc2 while ours is 4.31.0.

Do NOT port anything merely because it is useful mathematics.

Port the minimum Apache-2.0 source only if you FIRST establish an exact active chain:

```text
our existing object
-> exact input type of external generic theorem
-> derived statement
-> existing S15 consumer
```

If the last arrow is absent:

```text
EXTERNAL_RHLINALG_HAS_CURRENT_CONSUMER = false
EXTERNAL_FILES_PORTED = none
```

and continue.

## 7. Continue all S15 closure attempts

Do not stop after C1/C6.

Execute C1-C6 from the two governing prompts and actively substitute/rewrite theorem outputs.

Particularly re-test after C1:

```text
C1 = integer lift × unweighted argument rectangle
C5 = W/N'/D_right × identified individual pair
```

and after C6:

```text
C3 = Perron/carrier × Tour × same first-return block
C6 = metric inertia readout × any genuine same-object invariant
```

For each composition, report exact theorem names, common object and rewrite chain.

## 8. Attempt terminal closure

The target remains ONLY:

```lean
hoff -> False
```

from the full current corpus S0-S14 plus the two NEW DERIVED READOUTS above.

These readouts add NO scientific premise.

If `False` is derived, implement it immediately, then use the existing universalization to produce
Mathlib `RiemannHypothesis`, root build, axiom audit, commit/push.

If not derived:

```text
CURRENT_STRATEGY_REFUTED = false
```

unless you have a genuine countermodel satisfying the COMPLETE S0-S14 semantic type.

Do not name a new unique lock.

## 9. Commit policy

Technical compile fixes preserving theorem types may be committed and pushed to main automatically.

If RH closes, commit/push the terminal theorem and required master-document status updates.

Otherwise do not change semantic strategy documents.

## 10. Required final report

```text
START_HEAD =
FINAL_HEAD =
HEAD_EQUALS_ORIGIN_MAIN =
WORKTREE_CLEAN =

ROOT_FULL_BUILD = PASS|FAIL
SORRY =
ADMIT =
NEW_AXIOMS =
ALLOWED_AXIOMS_ONLY =

METRIC_INERTIA_MODULE_COMPILED =
METRIC_INERTIA_SEMANTICALLY_VALID =
LIFT_RECTANGLE_BRIDGE_COMPILED =
LIFT_RECTANGLE_BRIDGE_SEMANTICALLY_VALID =
C1_INFORMATION_CLASS =

ZETA23_V1_DIRECTLY_AUDITED =
ZETA23_GENERIC_THEOREMS_REUSABLE_IN_PRINCIPLE =
EXTERNAL_RHLINALG_HAS_CURRENT_CONSUMER =
EXTERNAL_FILES_PORTED =

C1_RESULT =
C2_RESULT =
C3_RESULT =
C4_RESULT =
C5_RESULT =
C6_RESULT =

S0_S14_SAME_OBJECT_CERTIFIED =
HOFF_TO_FALSE_DERIVED =
RIEMANN_HYPOTHESIS_PROVED =
CURRENT_STRATEGY_REFUTED =

FIRST_ACTUAL_UNCONSUMED_DERIVED_STATEMENT =
```
