# SONNET — GLOBAL BRIDGE AUDIT AFTER H10 PRIME-ONLY FALSIFICATION

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only. No branch. No web.

Start by syncing to the actual `origin/main`. The repository already contains the direct H10 falsification:

```text
research/pair_first_reflected_system_20260820/h10_second_edge_equality_falsification.py
research/pair_first_reflected_system_20260820/h10_second_edge_equality_falsification_results.json
```

and the updated canonical registers:

```text
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
```

## 0. Scientific correction you MUST preserve

The historical H10 candidate

```lean
MISSING_alternatingAssembly_forces_second_edge_row_equality
```

is NOT the next theorem to prove as a prime-only law.

Direct control on all 4,400 real `sigma=(-1,+1,-1)` prime blocks under `p<=300000`, 20 genuine zero heights and 88,000 cases per beta gives:

```text
beta=.50 : equality 88000/88000  (rho=mirror)
beta=.49 : equality     0/88000
beta=.40 : equality     0/88000
beta=.25 : equality     0/88000
beta=.60 : equality     0/88000
beta=.75 : equality     0/88000
```

This does NOT numerically refute a theorem restricted to genuine off-line zeta zeros, because no such zero is available to instantiate the type. It DOES refute the claimed source of such a theorem: the alternating prime/grammar condition alone does not force the row equality for generic reflected pairs.

Therefore:

```text
DO_NOT_TARGET = alternating grammar -> second-edge row equality as prime-only producer
REQUIRED_NEW_SOURCE = true-zero-specific OR global reconstruction/assembly constraint
```

## 1. Goal

Attack the unique scientific lock:

```text
LOCALIZED_ORDERED_TROUBLE_TO_PRIME_CONSTRAINT
```

from the already-certified strongest nonterminal object:

```text
RhGap.MirrorPairOrderedTroublePrimeCase
RhGap.MirrorPairOrderedTroublePrimeCase.scientificBoundary
```

The boundary already contains, for the SAME genuine off-line zero case:

```text
ordered zero-gap trouble
pair-specific RowContributionDefect on partnership.block.pStart
capture.primeSide = reconstructed active prime grammar
LocalizedPartnershipCoverage
radial != 0
```

Do NOT add another detector of `radial != 0`. The pair defect, energy, tower imbalance and local transport are already known.

The task is to find whether an EXISTING global bridge imposes an independent constraint on that already-localized two-member defect.

## 2. Mandatory objects to audit by exact Lean TYPE

Read fully and print the relevant theorem types from at least:

```text
formalization/rh_gap_criterion/RhGapCriterion/SemanticScientificBoundary.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticMirrorPairPrimeWeld.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticProofSpine.lean
formalization/rh_gap_criterion/RhGapCriterion/ZeroPrimeGrammarCapture.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26B4ConstellationRefinementTable.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27JOrderedRowPrefixRectangle.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27KMixedRowColumnCurl.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26DRReflectedPairEnergy.lean
```

At minimum audit these existing bridges:

```text
MirrorPairOrderedTroublePrimeCase.collectivePrimeBridge_at_pairSensitiveColumn
encodeZeroGrammar_reads_source
encodeZeroGrammar_congr_of_channel_eq
encodeZeroGrammar_canonical_eq_prime_grammar
capture_compatible_with_MZ_eq_M
capture_compatible_with_prime_determined_zero_grammar
primeDeterminedZeroSource_eq_canonical / prime_determined_any_zero_source_object_eq
orderedRowPrefix_step_eq_entry
pairAssemblyMixedCurl and sourceRowDifference identities
```

Search the whole repository for additional theorems involving:

```text
sourceZeroChannel
sourceSmoothedZeroFormula
sourcePsiRecovered
sourcePrimeCount
collectivePrimeBridge
totalColumnBridge
zeroPrimeStepContribution
tsum
summability
pair contribution
reflection / mirror
multiplicity
injective / extensionality / uniqueness / congr
```

## 3. Exact question for EACH candidate bridge

For every theorem/object `Q`, report:

```text
Q_NAME =
Q_EXACT_TYPE =
Q_FILE =
REAL_SOURCE = prime history | zero source | both | algebraic
USES_TRUE_ZERO_ESSENTIALLY = yes|no
PAIR_SPECIFIC = yes|no
SAME_REAL_COLUMN = yes|no
AGGREGATE_OR_INDIVIDUAL =
ROW_IDENTITY_PRESERVED = yes|no
INJECTIVE_IN_SOURCE = yes|no|not_proved
CAN_ISOLATE_ONE_MIRROR_PAIR_FROM_TSUM = yes|no|not_proved
HAS_NONCOMPENSATION = yes|no|not_proved
TRUE_FOR_GENERIC_COMPLEX_ROWS = yes|no
IMPLIES_CRITICALITY_ALONE = yes|no
TERMINAL_STRENGTH = yes|no
CAN_ACT_ON_SCIENTIFIC_BOUNDARY = exact composition|NONE
```

No semantic paraphrase without exact types.

## 4. Primary route A — collective bridge decomposition

The certified theorem

```lean
MirrorPairOrderedTroublePrimeCase.collectivePrimeBridge_at_pairSensitiveColumn
```

has a `tsum` over ALL genuine nontrivial zeros on the exact pair-sensitive column.

Determine exactly whether the repository already proves any of the following, without inventing them:

```text
A1. a decomposition of that tsum into chosen mirror pair + rest;
A2. invariance/covariance of the rest under rho <-> mirror;
A3. sign, positivity, orthogonality, phase separation or linear independence preventing rest compensation;
A4. injectivity of the map source -> one-column or multi-column prime observable;
A5. a finite multi-column version where the chosen pair can be recovered from aggregate data;
A6. a theorem that sourceZeroChannel equality on enough x forces source equality or equality of multiplicities/members.
```

If any exists, instantiate it on `MirrorPairOrderedTroublePrimeCase` and show the exact composition chain.

If none exists, state `NONE` and identify the first actual missing mathematical type, but DO NOT promote that type to a theorem target unless you can name its independent source.

## 5. Primary route B — sourceZeroChannel / reconstruction injectivity

`ZeroPrimeGrammarCapture` proves the forward direction:

```text
sourceZeroChannel equality
-> same derived zero formula
-> same recovered prime data
-> same encoded grammar
```

Audit whether ANY converse exists in the repository:

```text
same prime history / same encoded grammar / same recovered prime data
-> same sourceZeroChannel
-> same ZeroSource
```

Do not assume it.

If a converse or uniqueness theorem exists, determine whether it retains individual members/multiplicities strongly enough to reject a same-height off-line fibre split.

If only a conditional object such as `IsPrimeDeterminedZetaContinuation` provides uniqueness, force-audit that condition:

```text
where does it come from?
is it already equivalent/target-strength?
does it use a zero source essentially?
is it an assumption or a theorem for the canonical object?
```

## 6. Primary route C — pair extraction from several real columns

The single collective column can compensate. Test whether using 2, 3, or 4 consecutive genuine prime columns changes the rank/injectivity situation.

Use the EXACT current kernel and pair-first unit:

```text
rho = beta+i gamma
mirror = 1-beta+i gamma
```

For a selected true-zero height and synthetic off-line beta controls, construct the pair vector

```text
v_pair = [
  pair row difference at column n,
  pair row difference at n+1,
  ...
]
```

and compare it to the aggregate/rest degrees of freedom exposed by existing theorems.

The purpose is NOT to fit data. It is to falsify proposed finite-column injectivity or noncompensation types before Lean.

Any candidate must survive:

```text
family 0
family 2/4
alternating blocks
non-alternating blocks
generic gamma controls
true zero heights
beta close to 1/2 and far from 1/2
```

## 7. What counts as a productive discovery

A productive candidate must be independently sourced and nonterminal. Examples of acceptable shapes:

```text
GLOBAL_PRIME_OBSERVABLE_DETERMINES_PAIR_COMPONENT
SOURCE_CHANNEL_INJECTIVITY_ON_CANONICAL_ZERO_SOURCES
PAIR_PLUS_REST_DECOMPOSITION_WITH_INDEPENDENT_NONCOMPENSATION
MULTI_COLUMN_LINEAR_INDEPENDENCE_DERIVED_FROM_EXISTING PRIME/ZERO RECONSTRUCTION
```

Unacceptable:

```text
row equality inserted by hand
curl=0 inserted by hand
PrimeChannelEnergyBounded
MirrorBranchCoincidence
Re rho = 1/2 premise
free normalization/correlation
new structure field equal to desired conclusion
```

## 8. Force audit before any new Lean

For every surviving candidate `Q`:

```text
Q -> criticality ?
criticality -> Q ?
Q true for generic complex rows ?
Q requires actual IsNontrivialZetaZero load-bearing ?
Q independently proved from existing repository objects ?
Q merely repackages terminal readout ?
```

Only if `Q` is universal, nonterminal, independently sourced, and not already compiled should you create a Lean module.

Otherwise create NO Lean theorem.

## 9. Documentation

Update:

```text
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
research/pair_first_reflected_system_20260820/REPORT.md
```

Do not modify the normative semantic/mathematical strategy documents unless a genuinely new compiled theorem changes the closure arrow.

## 10. Final required report

```text
HEAD_INITIAL =
HEAD_FINAL =
WORKTREE_CLEAN =

H10_PRIME_ONLY_SECOND_EDGE_TARGET_RETIRED = yes

GLOBAL_BRIDGES_AUDITED = theorem list
COLLECTIVE_PAIR_PLUS_REST_DECOMPOSITION_FOUND = theorem|NONE
REST_NONCOMPENSATION_FOUND = theorem|NONE
SOURCE_ZERO_CHANNEL_CONVERSE_FOUND = theorem|NONE
SOURCE_OR_RECONSTRUCTION_INJECTIVITY_FOUND = theorem|NONE
MULTI_COLUMN_PAIR_RECOVERY_FOUND = theorem|NONE

BEST_SURVIVING_CANDIDATE = theorem/type|NONE
BEST_CANDIDATE_INDEPENDENT_SOURCE =
BEST_CANDIDATE_FORCE_CLASSIFICATION =
TRUE_ZERO_SPECIFIC_NEW_LAW_FOUND = theorem|NONE
INDEPENDENT_PRODUCER_FOUND = theorem|NONE

FIRST_ACTUAL_MISSING_MATHEMATICAL_TYPE =
WHY_THIS_TYPE_HAS_AN_INDEPENDENT_SOURCE =

NEW_LEAN_MODULE = file|NONE
FULL_BUILD = green|red
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none

OPEN_SCIENTIFIC_LOCK_COUNT = 1 unless genuine closure certified
RIEMANN_HYPOTHESIS_PROVED = false unless complete unconditional chain certified

NEXT_SINGLE_SCIENTIFIC_ACTION =
```

Do not stop after inventory. If a precise candidate is found, falsify it numerically/algebraically first, then force-audit it, then formalize only if it survives.