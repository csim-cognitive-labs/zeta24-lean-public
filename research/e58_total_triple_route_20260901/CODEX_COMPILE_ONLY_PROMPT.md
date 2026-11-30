# CODEX — COMPILE AND TYPE-REPAIR — E58 THREE-ZERO / TWO-GAP ROUTE

Work only on `main` of `csim-cognitive-labs/neuro-symbolic-consensus`.

Compile the corrected master at HEAD containing commit:

`7f00835deaebb6746c08645a30ea6c4bfeccb171`

## Authority

Read in this order:

1. `docs/RH_STRATEGIE_SEMANTIQUE.md`
2. `docs/RH_STRATEGIE_MATHEMATIQUE.md`
3. `docs/RH_MAITRE_MATHEMATIQUE_E58_TOTAL_TRIPLE_ROUTE.md`
4. `formalization/rh_gap_criterion/RhGapCriterion/MasterLeanE58TotalTripleRoute.lean`

You may make ONLY minimal Lean type/namespace/import/coercion/simp repairs needed to compile; do not change the mathematics or reintroduce removed propositions.

## Semantic correction that is mandatory

The active route is exactly:

```text
three genuine ordered zeros
-> two genuine successive height gaps
-> for each true contact cell: exactly two DERIVED endpoints
-> exact Gamma/Beta recovery
-> exact Tour contact-width rigidity
-> OFF mirror: same Gamma, complementary different Beta
-> OFF mirror: BOTH true contact endpoints deform
-> OFF mirror: contact width remains equal because Gamma is equal
-> OFF mirror: zero height gap but nonzero full transformed member relation
-> canonical prime edges/gaps remain rigid and positive
-> three heights give two adjacent rigid Tower/prime-edge transition occurrences
-> von-Mangoldt locks those canonical occurrences
```

Absolutely DO NOT require, assume or prove that an OFF mirror preserves the same contacts, same contact interval, same pivot, or same two prime edges.

The following former E58 objects were erroneous and MUST NOT be restored:

```text
ContactDeterminesCanonicalEvent
ThreeZeroContactRaccordLaw
MiddleMemberOff
ThreeZeroMiddleOffTwoGapIncompatibility
E58_PRE_OFF_MASTER_READY
E58_TERMINAL_THREE_ZERO_ROUTE
```

An arbitrary `SemanticStructuralRaccord` is not proof of contact provenance and must not be used to manufacture one.

## Mandatory objects/theorems that must compile

```text
ThreeZeroWindow
ThreeZeroWindow.leftGap
ThreeZeroWindow.rightGap
TrueMemberContactCell
TrueMemberContactCell.leftScale
TrueMemberContactCell.rightScale
TrueMemberContactCell.contacts
TrueMemberContactCell.contacts_length
TrueMemberContactCell.recoversGamma
TrueMemberContactCell.recoversBeta
TrueMemberContactCell.contactWidth
offMirror_leftContact_ne
offMirror_rightContact_ne
offMirror_contactPair_deformation
offMirror_zeroHeightGap_but_lossless
off_creates_actual_ordered_zeroPassage
towerSpan_sub
towerSpanDifference_eq_zero_iff
PrimeEventEnvironment.incomingGap_pos
PrimeEventEnvironment.outgoingGap_pos
PrimeEventEnvironment.occurrences_ne
PrimeEventEnvironment.incoming_vonMangoldt_lock
PrimeEventEnvironment.outgoing_vonMangoldt_lock
threeZero_twoGap_tower_prime_rigidity
threeZero_twoGap_span_laws
master_has_exactly_99_constraints
master_99_constraints_nodup
master_has_exactly_99_evidence_rows
```

## Existing theorem provenance to preserve

Reuse the repository theorems; do not replace them with new assumptions:

```text
RhGap.trueOffline_tangentContact_ne_mirror
RhGap.nontrivialContactSignature_recoversGamma
RhGap.nontrivialContactSignature_recoversBeta
RhGap.ScientificRebuild20260828.trueZero_contactWidth_from_height
RhGap.off_mirror_zeroHeightGap_but_lossless_primeEdgeGap_nonzero
RhGap.off_trueZero_gives_actual_ordered_zeroGap_constructive
RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge_sub
RhGap.ScientificRebuild20260829.towerHeightSpanDifference_eq_zero_iff
RhGap.ScientificRebuild20260901.tripleTransitionRigidity
RhGap.ScientificRebuild20260901.reconstructedTransitionOccurrence_eq_canonical
RhGap.ScientificRebuild20260828.constraintEvidenceCoverage_length
```

For the right-contact OFF deformation, it is valid to unfold only the existing definitions
`trueZeroTangentStageRight` / `tangentStageRight` and reduce it to
`trueOffline_tangentContact_ne_mirror` at index `branch + stage`.

## 99 constraints

Do not claim that `allConstraints.length = 99` proves all 99 semantic constraints independently.
The master must compile both:

```text
allConstraints.length = 99
allConstraints.Nodup
(allConstraints.map constraintEvidence).length = 99
```

and preserve the evidence classifications from `ConstraintPreludeCoverage99.lean`.

## Forbidden

```text
sorry
admit
new axiom
RH as premise
beta = 1/2 as premise
same contacts under OFF
same contact interval under OFF
same prime edge(s) under OFF
E56 double-localization premise
contact interval containment => unique event address
arbitrary eventStart called contact-derived
arbitrary SemanticStructuralRaccord called contact-derived
GapKindNaturalityAt as premise
raw zero height gap = prime gap
rank matching
nearest prime
metric midpoint / TrueContactCenterHitsCanonicalPrime
constellation compensation
```

## Compile

From `formalization/rh_gap_criterion` run:

```bash
lake env lean RhGapCriterion/MasterLeanE58TotalTripleRoute.lean
lake env lean RhGapCriterion/Round27NTripleTransitionRigidity.lean
lake env lean RhGapCriterion/Round27OPassageTransitionOccurrence.lean
lake build
```

If the master fails, apply the smallest permitted type repair directly on `main`, rerun until green, and do not modify any semantic statement.

Then audit `sorry`, `admit`, new axioms and the `#print axioms` output of every new theorem.

Return exactly:

```text
HEAD_FINAL=
MASTER_E58_COMPILES=
TRUE_CONTACT_ENDPOINTS_DERIVED=true/false
TRUE_CONTACT_COUNT_TWO=true/false
GAMMA_RECOVERY=true/false
BETA_RECOVERY=true/false
CONTACT_WIDTH_RIGIDITY=true/false
OFF_LEFT_CONTACT_DEFORMS=true/false
OFF_RIGHT_CONTACT_DEFORMS=true/false
OFF_WIDTH_PRESERVED=true/false
OFF_ZERO_HEIGHT_FULL_TRANSFORM_NONZERO=true/false
THREE_ZERO_TWO_GAP_RIGIDITY=true/false
VON_MANGOLDT_OCCURRENCE_LOCKS=true/false
C01_C99_COUNT=99/NOT_99
C01_C99_EVIDENCE_ROWS=99/NOT_99
ROUND27N_COMPILES=
ROUND27O_COMPILES=
FULL_BUILD_GREEN=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
AXIOM_AUDIT=
RIEMANN_HYPOTHESIS_PROVED=
```

Do not infer `RIEMANN_HYPOTHESIS_PROVED=true` merely because this corrected pre-OFF rigidity master compiles; report it true only if an actual existing theorem of that type is compiled without prohibited premises.
