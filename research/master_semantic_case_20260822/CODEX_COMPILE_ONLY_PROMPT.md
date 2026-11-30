# CODEX — COMPILE ONLY — COMPLETE SEMANTIC SPINE 2026-08-22

## ABSOLUTE RULE

You are a compiler/auditor for this turn. **DO NOT EDIT, CREATE, DELETE, FORMAT OR COMMIT ANY FILE.**
If Lean reports an error, return the exact command, file, line/column and full error message. Do not repair it yourself. ChatGPT will make all source corrections.

## 0. MANDATORY VPS SYNCHRONIZATION BEFORE ANY AUDIT OR COMPILATION

```bash
git status --porcelain
git fetch origin main
git switch main
git merge --ff-only origin/main
PRE_BUILD_HEAD=$(git rev-parse HEAD)
ORIGIN_MAIN=$(git rev-parse origin/main)
printf 'PRE_BUILD_HEAD=%s\nORIGIN_MAIN=%s\n' "$PRE_BUILD_HEAD" "$ORIGIN_MAIN"
test "$PRE_BUILD_HEAD" = "$ORIGIN_MAIN"
test -z "$(git status --porcelain)"
```

Never compile before `HEAD == origin/main` and a clean worktree.

## 1. AUTHORITATIVE BUILD FIRST

The previous protocol was wrong: direct `lake env lean SomeModule.lean` can type-check a source without populating Lake's `.olean` dependency graph for the next imported module. The authoritative build must therefore be run first:

```bash
cd formalization/rh_gap_criterion
lake build
```

**STOP at the first real Lean/build failure and report it verbatim. DO NOT EDIT.**

## 2. IF `lake build` IS GREEN: DIRECT SOURCE RECHECKS

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ActualPartneredTransport.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProjectSemanticBridge.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ActualOrderedPairReturnContext.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/MasterSemanticCase.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/CompleteDiscoverySemanticSpine.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ActualGrammarReversalNaturality.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/MasterSemanticClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/R12ConstructionBoundary.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821.lean
lake env lean RhGapCriterion.lean
```

These are secondary rechecks only; they must never precede `lake build`.

## 3. INTEGRITY / PROOF ESCAPES

From repository root:

```bash
grep -RIn --include='*.lean' -E '\bsorry\b|\badmit\b' formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821 || true
grep -RIn --include='*.lean' -E '^[[:space:]]*(axiom|constant)[[:space:]]' formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821 || true
git status --porcelain
```

The worktree MUST remain clean and `FILES_CHANGED_BY_CODEX = none`.

## 4. AXIOM CERTIFICATION

Capture literal `#print axioms` outputs for at least:

```text
actualOrderedMirrorPairContext_exists
ActualOrderedMirrorPairContext.exactPair_internalConstellationGaps_zero
actualSameZeroReturnContext_holds
localizedRadialTransport_direct_eq_operator
localizedRadialTransport_reflected_eq_operator
masterOffLineSemanticCase_exists
MasterOffLineSemanticCase.R1ThroughR11_holds
completeOfflineDiscoveryBundle_exists
CompleteOfflineDiscoveryBundle.eventual_change_columns_are_defective
grammarReversalMatrix_sq
localizedOperator_eq_radialDiagonal_mul_reversal
localizedOperator_sq_eq_one
grammarReversal_conjugates_radialLift
actualMirrorNaturality
actualGrammarReversalNaturality_iff_mirroredOperator_eq
actualGrammarReversalNaturality_iff_orientedEntries
actualGrammarReversalNaturality_iff_critical
MasterOffLineSemanticCase.R1ThroughR11_and_not_R12MatrixNaturality
r1ThroughR11ProducesR12_iff_masterR12Producer
riemannHypothesis_of_masterR12Producer
masterR12Producer_iff_riemannHypothesis
r1ThroughR11ProducesR12_iff_riemannHypothesis
reflectionAccumulationRatio_eq_iff_blockHolonomy_eq
reflectionAccumulationRatio_two_eq_four_iff_critical
MasterOffLineSemanticCase.R12MatrixNaturality_iff_reflectionAccumulationRatio_baseIndependent
```

Allowed historical foundational axioms only: `propext`, `Classical.choice`, `Quot.sound`.

## 5. SEMANTIC STATUS — REPORT ONLY, DO NOT INTERPRET AWAY DISCOVERIES

The new `CompleteDiscoverySemanticSpine` exists specifically because `R1ThroughR11` was NOT the full set of discoveries. Report both packages separately.

```text
R1_TRUE_ZERO
R2_TRUE_MIRROR
R3_EXACT_SAME_HEIGHT
R4_EXACT_PAIR_ORDERED_INTERNAL_GAPS_ZERO
R5_SAME_ZERO_PARTNERSHIP
R6_ZERO_ENCODED_GRAMMAR_EQUALS_PRIME_GRAMMAR
R7_SAME_PARTNERSHIP_ACTUAL_TRANSPORT
R8_SAME_BLOCK_COMPOSITION
R9_SAME_BLOCK_REAL_PIVOT
R10_SAME_BLOCK_ACTUAL_GRAMMATICAL_RETURN
R10_SAME_BLOCK_TAU51_TAU15_EDGES
R11_MIRROR_NATURALITY_S_T_EQ_T_MIRROR_S
R1_THROUGH_R11_SINGLE_OBJECT_PACKAGE

COMPLETE_DISCOVERY_BUNDLE_EXISTS
DISCOVERY_RELATIONAL_RIGIDITY
DISCOVERY_EVENTUAL_STRICT_PERRON_DIFFERENCE
DISCOVERY_COFINITE_ROW_DEFECT
DISCOVERY_GENUINE_2_4_CHANGE_DEFECT
DISCOVERY_LOSSLESS_WINDOW_FAMILY_PATTERN_PERSISTENCE
DISCOVERY_STRICT_POSITIVE_PHASE_FLOOR
DISCOVERY_PHASE_FLOOR_AT_EVERY_PRIME
DISCOVERY_COMMON_ORIENTED_LAURENT_RESIDUE
DISCOVERY_COMMON_ORIENTED_LAURENT_RESIDUE_NONZERO
DISCOVERY_DIRECT_PERRON_TO_CARRIER_WELD
DISCOVERY_REFLECTED_PERRON_TO_CARRIER_WELD
DISCOVERY_TAU51_TAU15_PIVOT_REFLECTION_RELATION
DISCOVERY_EVENTUAL_EVERY_2_4_COLUMN_DEFECTIVE

R12_DEFINED_AS_INTERNAL_MATRIX_COMMUTATION_S_T_EQ_T_S
R12_IFF_MIRRORED_OPERATOR_EQUALS_DIRECT_OPERATOR
R12_MATRIX_NATURALITY_PROVED_UNCONDITIONALLY
OFFLINE_CASE_R1_R11_AND_NOT_R12_PROVED
R1_R11_IMPLIES_R12_IFF_RH
MASTER_R12_PRODUCER_IMPLIES_RH
MASTER_R12_PRODUCER_IFF_RH
R12_BASE_NORMALIZATION_ALIAS_CLASSIFIED
RIEMANN_HYPOTHESIS_PROVED_UNCONDITIONALLY
```

Strict interpretation:
- Do NOT infer from `R1_R11_IMPLIES_R12_IFF_RH` that the full discovery corpus cannot prove RH. It concerns only the smaller `R1ThroughR11` package.
- Do NOT call R12 a "missing piece". It is only one terminal readout of the smaller architecture.
- The `CompleteOfflineDiscoveryBundle` contains additional independent proved information that must be consumed by the continuing semantic proof search.
- Never label a conditional closure theorem as unconditional RH.

## 6. REQUIRED RESPONSE

```text
PRE_SYNC_HEAD =
POST_SYNC_HEAD =
ORIGIN_MAIN =
FAST_FORWARD_SUCCESS =
WORKTREE_CLEAN_BEFORE_COMPILE =
WORKTREE_CLEAN_AFTER_COMPILE =
FILES_CHANGED_BY_CODEX = none

LAKE_BUILD =
ACTUAL_ORDERED_PAIR_RETURN_CONTEXT_COMPILE =
MASTER_SEMANTIC_CASE_COMPILE =
COMPLETE_DISCOVERY_SEMANTIC_SPINE_COMPILE =
ACTUAL_GRAMMAR_REVERSAL_NATURALITY_COMPILE =
MASTER_SEMANTIC_CLOSURE_COMPILE =
R12_CONSTRUCTION_BOUNDARY_COMPILE =
SEMANTIC_ENTRYPOINT_COMPILE =
ROOT_ENTRYPOINT_COMPILE =
FIRST_COMPILE_ERROR =

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOM_LISTS =

R1_THROUGH_R11_SINGLE_OBJECT_PACKAGE =
COMPLETE_DISCOVERY_BUNDLE_EXISTS =
DISCOVERY_EVENTUAL_STRICT_PERRON_DIFFERENCE =
DISCOVERY_GENUINE_2_4_CHANGE_DEFECT =
DISCOVERY_LOSSLESS_WINDOW_FAMILY_PATTERN_PERSISTENCE =
DISCOVERY_STRICT_POSITIVE_PHASE_FLOOR =
DISCOVERY_PHASE_FLOOR_AT_EVERY_PRIME =
DISCOVERY_COMMON_ORIENTED_LAURENT_RESIDUE =
DISCOVERY_DIRECT_PERRON_TO_CARRIER_WELD =
DISCOVERY_REFLECTED_PERRON_TO_CARRIER_WELD =
DISCOVERY_TAU51_TAU15_PIVOT_REFLECTION_RELATION =
DISCOVERY_EVENTUAL_EVERY_2_4_COLUMN_DEFECTIVE =
R12_MATRIX_NATURALITY_PROVED_UNCONDITIONALLY =
R1_R11_IMPLIES_R12_IFF_RH =
RIEMANN_HYPOTHESIS_PROVED_UNCONDITIONALLY =
```
