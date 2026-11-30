# CODEX — FINITE SEMANTIC CONSEQUENCE / CONTRADICTION CAMPAIGN

## Bootstrap

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only.
Expected base HEAD before this prompt commit: `7a96823fd12ac8f0850d55707d95cc9e0d6ae37b` or a descendant containing this file.

Start with:

```bash
git fetch origin
git checkout main
git pull --ff-only origin main
git status --short
git rev-parse HEAD
```

Read first, in authority order:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
research/gauge_anti_smoothing_20260824/EQ5_ANTI_SMOOTHING_MAP_CATALOG.md
research/semantic_descent_obstruction_20260824/REPORT.md
research/semantic_descent_obstruction_20260824/run_descent_experiments.py
```

## Objective

Do NOT search for another detector of `d`.

Search for one or more **actual contradictions** produced by CONSEQUENCES of a hypothetical true OFF zero after preserving all load-bearing information:

```text
distinct support
exact ordered mirror pair
same exact height
exact zero-gap segment
signed radial defect
ordered complex row difference, not only `!=`
raw canonical carrier
exact genuine prime block(s)
orientation labels
common/canonical calibration across blocks
```

The question is:

> WHICH EXISTING SEMANTIC OBJECT OR LAW MUST FAIL when OFF is kept losslessly, and is that law independently proved from the true prime structure rather than being RH-strength?

If no contradiction follows, identify exactly WHERE the structure absorbs the consequence and the first missing theorem.

## Hard prohibitions

- no `tsum`, infinite-series compensation, asymptotic REST control as terminal mechanism;
- no new terminal Lean theorem;
- no new axiom, `sorry`, `admit`;
- do not assume `Re rho = 1/2`, mirror coincidence, oriented fidelity, normality, unitary transport, `TwoBaseReflectedLaurentEqualityAt`, or any equivalent readout;
- do not assert `zeroGap = primeGap`;
- do not identify zero row index with prime index;
- do not replace exact zero gap by mod-6 family 0;
- do not replace two distinct zero points by multiplicity mass;
- do not replace `sourceRowDifference` by a symmetric `!=` predicate when orientation is load-bearing;
- do not use a block-dependent or `d`-dependent gauge and then call the result a prime law;
- do not invent a matrix-composition law for `BlockCrossOperator`; verify the exact type of every composition first;
- do not declare a contradiction because a detector differs ON/OFF. A contradiction requires an independently forced incompatible property of the SAME object.

## Phase A — exact replay

Run:

```bash
python3 research/semantic_descent_obstruction_20260824/run_descent_experiments.py \
  > research/semantic_descent_obstruction_20260824/CODEX_REPLAY_STDOUT.txt
```

Compare the generated `RESULTS.json` to the committed one. Record discrepancies exactly; do not tune formulas to match expected output.

## Phase B — theorem inventory on the same event

Audit at minimum:

```text
SemanticProofSpine.lean
SemanticMirrorPairPrimeWeld.lean
SemanticPairAssemblyWindow.lean
SemanticGrammarHierarchy.lean
SemanticFullAlignment.lean
SemanticTransportClosure20260821/FullyAlignedSameEventContext.lean
SemanticTransportClosure20260821/FullyAlignedRigidityClosure.lean
SemanticTransportClosure20260821/ActualGrammarReversalNaturality.lean
Round27KMixedRowColumnCurl.lean
Round27JOrderedRowPrefixRectangle.lean
Round27BSelectedPrimeBlock.lean
Round27FField33ProducerAudit.lean
Round27GTwoBaseReflectedLaurentTDD.lean
Round26EPTransformedZeroGrammar.lean
Round26EXCanonicalTrueZeroCarrier.lean
Round26EZCanonicalCarrierCore.lean
Round26FJSingleLockComposition.lean
Round26FDOrientedResidueCarrierWeld.lean
Round26FEAccumulatedCarrierResidueRealization.lean
Round26ANGrammarRigidityRestoration.lean
ZeroPrimeCompleteGrammarBridge.lean
Round26B4CompleteGrammarOfflineBlindness.lean
Round26B4GrammarVoiceRow.lean
Round26AUReflectedDefectEventuality.lean
Round26AVReflectedDifferenceClosedForm.lean
```

Build a table for EVERY potentially load-bearing law:

```text
THEOREM
TYPE
SAME_PAIR?
SAME_BLOCK?
KEEPS_DISTINCT_SUPPORT?
KEEPS_ROW_ORDER?
KEEPS_COMPLEX_SIGN/PHASE?
KEEPS_SIGNED_d?
KEEPS_BASE/INDEX?
GAUGE_INVARIANT_UNDER_CONSTANT_GLOBAL_GAUGE?
ERASED_BY_INDEX_DEPENDENT_GAUGE?
PRIME_FORCED?
TRUE_FOR_GENERIC_INCREASING_SCALES?
TRUE_FOR_GENERIC_COMPLEX_ROWS?
TARGET_STRENGTH?
CLASS = STRUCTURAL / TRANSPORT / DISCRIMINANT / EXCLUSION
```

## Phase C — five descent laws to attack

Search the whole repository for an INDEPENDENT theorem proving any nontrivial instance of:

### D1 — occurrence-independent action

Two occurrences of the same sufficiently rich semantic edge force the same calibrated member-sensitive action.

Be precise about what “same edge” means. `Transform6` label alone is insufficient; `CompleteGrammarBlock` contains absolute prime positions and may legitimately distinguish occurrences.

### D2 — return-value descent

A first return in the true prime semantic object forces some calibrated member-sensitive value to return, not merely the primitive state label.

### D3 — inverse-edge descent

The opposite endpoint transitions `tau15` and `tau51` in one first return force the corresponding calibrated pair actions to be inverse in a sense independently derived from the prime grammar.

Do NOT use `ActualGrammarReversalNaturality`; it is already audited as pointwise criticality.

### D4 — cross-layer orientation compatibility

The fixed order of the mirror pair in the zero history constrains how the same pair may be coupled to opposite prime orientations. Search for an existing theorem relating:

```text
ordered zero rows / sourceRowDifference
<-> tau15/tau51 orientation
```

rather than merely a symmetric `RowContributionDefect`.

### D5 — descent from enriched grammar to canonical grammar

Some part of the normalized member-sensitive carrier factors through a canonical prime semantic object after removing only a canonical/common nuisance. Distinguish carefully:

```text
Transform6 quotient
CompleteGrammarBlock with absolute positions
M ⋉ kappa enriched vertex
```

Do not claim a contradiction if the full grammar legitimately retains the scale needed by `kappa`.

For each D1–D5 return exactly one of:

```text
INDEPENDENTLY_PROVED
TARGET_STRENGTH_SOCKET
GENERIC_IDENTITY_NOT_PRIME_SPECIFIC
REFUTED_BY_EXISTING_COUNTERMODEL
ABSENT_FIRST_MISSING_TYPE = <exact semantic type>
```

## Phase D — raw orientation audit

Trace all conversions starting from the fixed ordered mirror pair through:

```text
zeroPrimeStepContribution
sourceRowDifference
RowContributionDefect
grammarVoiceStep
ordered prefix steps
mixedRowColumnCurl
first/last endpoint package
BlockCrossOperator / reflected Laurent ratios
```

Identify the first function/predicate that loses each of:

```text
row order
complex sign
complex phase
signed d
base provenance
```

Run ablation comparisons using the RAW quantity and the projected quantity. The aim is to discover a consequence that existed before the projection and vanished afterwards.

## Phase E — finite experiments aimed at CONSEQUENCES

Use true prime values and exact/fractional arithmetic where possible. Required controls:

1. ON control `d=0`.
2. OFF `d=1e-6,1e-3,1e-2,1e-1,0.25,0.49`.
3. sign flip `d -> -d` with row order preserved and with rows swapped.
4. geometric scale sequence with constant ratio.
5. arbitrary strictly increasing integer sequence.
6. same Transform6 labels with prime values permuted when meaningful.
7. exact first returns, not arbitrary two-edge windows.
8. same ordered mirror pair on both opposite endpoint orientations.
9. constant global gauge versus index-dependent gauge.
10. full `CompleteGrammarBlock` versus its `Transform6`/family quotient.

Investigate at least these consequences:

```text
C1 maintain/state-loop edge carries nonidentity normalized radial action OFF
C2 repeated same Transform6 label carries occurrence-dependent action OFF
C3 inverse endpoint labels fail inverse-action cancellation OFF
C4 primitive state return fails enriched return OFF
C5 fixed zero-row orientation meets opposite prime orientations on same first return
C6 raw sourceRowDifference behavior before reduction to RowContributionDefect
C7 two-base/common-calibration cross ratio retains d after common nuisance cancellation
C8 any exact relation between zero-gap segment and one of C1-C7 without rank matching
```

For every candidate contradiction, immediately execute a hostile control. If it survives generic increasing scales or generic complex rows and has no independent prime-side theorem, classify it as DETECTOR/GENERIC, not EXCLUSION.

## Phase F — contradiction matrix

Create:

```text
research/semantic_descent_obstruction_20260824/CONTRADICTION_MATRIX_CODEX.md
```

Rows must be concrete candidate contradictions. Columns:

```text
candidate
OFF consequence A
independent law B
same exact object proof
A and B incompatible?
B already proved?
B prime-specific?
B target-strength?
anti-smoothing passed?
hostile controls
verdict
first missing theorem if no contradiction
```

A row may be called `CONTRADICTION` only if B is already independently proved or a paper proof of B from existing nonterminal theorems is supplied without a hidden terminal premise.

## Phase G — if and only if a real contradiction is found

Do NOT write terminal Lean.

Write instead:

```text
research/semantic_descent_obstruction_20260824/PAPER_CONTRADICTION_CANDIDATE.md
```

containing:

- exact quantified statement;
- same-pair/same-block provenance;
- every dependency by theorem name/file;
- full derivation;
- proof that no information-smearing map is used;
- anti-circularity audit;
- destructive controls;
- whether the exclusion is actually prime-specific.

If no real contradiction is found, write:

```text
CONTRADICTION_FOUND = false
```

and identify the **smallest semantic missing law**, not a new target-equivalent field.

## Phase H — compilation/certification of existing code only

If source types are uncertain, compile existing modules and/or:

```bash
cd formalization/rh_gap_criterion
lake build RhGapCriterion
```

No scientific theorem modifications are authorized.

## Required final report

Create:

```text
research/semantic_descent_obstruction_20260824/CODEX_RESULTS.md
```

with exact flags:

```text
HEAD_INITIAL
HEAD_FINAL
FILES_CHANGED
EXPERIMENT_REPLAY
FULL_BUILD_IF_RUN
D1_STATUS
D2_STATUS
D3_STATUS
D4_STATUS
D5_STATUS
RAW_ORIENTATION_LOSS_POINT
FULL_GRAMMAR_ABSORPTION_POINT
GAUGE_ABSORPTION_POINT
CONTRADICTION_FOUND
CONTRADICTION_COUNT
CONTRADICTION_NAMES
SMALLEST_MISSING_LAWS
TARGET_STRENGTH_REJECTIONS
GENERIC_CONTROL_REJECTIONS
RH_PROVED=false   # unless an actual paper contradiction from independent laws is established, which must be separately reviewed
```

Commit and push only the research reports/replay outputs created by this mission. Do not alter the five master documents; ChatGPT will consolidate them after scientific review.
