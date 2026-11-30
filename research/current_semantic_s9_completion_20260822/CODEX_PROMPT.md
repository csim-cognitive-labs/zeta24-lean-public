# Codex mission — current semantic strategy S9 completion

Synchronise `main`:

```bash
git fetch origin main
git switch main
git merge --ff-only origin/main
```

Verify:

```text
HEAD = origin/main
WORKTREE = clean
```

Read FIRST, in this order:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE_AUDIT_VALIDATION_THEOREMES.md
docs/RH_Hypotheses.md
CLAUDE.md
```

## Scientific authority

The current semantic strategy is the ONLY active workstream.

Historical routes that are not exactly refuted remain RESERVE ONLY. Do not branch into them, reprioritize them, or propose a new strategy during this mission.

The semantics is authoritative. Lean must represent it.

```text
BUILD PASS != semantic proof by itself
BUILD FAIL != semantic refutation
NO PRODUCER FOUND != impossibility
```

No strategy change is authorized.

## New source to compile

The new module is:

```text
formalization/rh_gap_criterion/RhGapCriterion/
SemanticTransportClosure20260821/FullyAlignedIntegerLiftWeld.lean
```

It is imported by:

```text
RhGapCriterion/SemanticTransportClosure20260821.lean
```

Its mathematical content is FIXED:

1. use the actual finite true-zero population at positive height `<T`;
2. partition it by real part into LEFT / LINE / RIGHT;
3. use `reflectConjZero` as the LEFT<->RIGHT involution;
4. use preservation of height and multiplicity;
5. derive

```text
N(T) = N0(T) + 2 W(T)
```

where the three quantities are actual multiplicity sums, not free variables;

6. identify `W(T)` with the already existing `rightHalfMultiplicityNat T` and hence with `N'(1/2,T)` after real cast;
7. instantiate the existing CH identity:

```text
discreteArgumentLift N n - discreteArgumentLift N0 n = 2 W
```

on THESE actual counters;

8. for a `FullyAlignedSameEventContext T`, use the identified member/mirror right-half representative to derive `W>=1` and therefore lift gap `>=2`.

This is a provenance/representation repair only. It does NOT assert a contradiction yet.

## Compile

Run:

```bash
cd formalization/rh_gap_criterion
lake build
```

## Very limited autonomous correction authority

You may fix ONLY Lean-technical issues while preserving the exact mathematics above.

Authorized examples:

- namespace qualification;
- exact API/theorem names;
- missing explicit arguments;
- `rw`/`simp`/`simpa`/`convert` orientation;
- `Finset.sum_image`, `Finset.single_le_sum`, filters, subtype/coercion syntax;
- casts `Nat/Int/Real`;
- arithmetic proof tactics (`omega`, `linarith`, `norm_num`);
- `include`/binder elaboration;
- imports required by already-used theorems;
- switching `theorem` to `def` ONLY when the value lives in `Type` and the mathematical object is unchanged.

For every technical edit verify:

```text
EXTERNAL_MATHEMATICAL_TYPE_CHANGED = false
SCIENTIFIC_HYPOTHESIS_ADDED = false
CONCLUSION_WEAKENED = false
SEMANTIC_OBJECT_CHANGED = false
```

You may commit and push such technical corrections directly to `main`.

## Mandatory scientific stop

STOP and return `SCIENTIFIC_DECISION_REQUIRED=true` if compilation would require ANY of:

- redefining `N` as `N0+2W` instead of proving the partition;
- defining `N0 := N-2W`;
- introducing a free `W`;
- assuming LEFT=RIGHT instead of deriving it from reflection;
- losing multiplicities;
- dropping the exact right-half identification;
- replacing the same cutoff `T` by unrelated cutoffs;
- changing the true-zero population;
- adding RH, criticality, `W=0`, `N=N0`, boundary vanishing, naturality, branch equality, base independence, normality or unitarity;
- adding `sorry`, `admit`, or an axiom;
- changing the semantic statement because it is inconvenient to elaborate.

If stopped, report:

```text
SCIENTIFIC_DECISION_REQUIRED = true
FILE =
DECLARATION =
CURRENT_EXACT_TYPE =
EXACT_ERROR =
MATHEMATICAL_STEP_BEING_REPRESENTED =
WHY_TECHNICAL_REPAIR_IS_INSUFFICIENT =
```

Do not apply a scientific change.

## Required post-build proof audit

If build becomes green, do NOT conclude validity merely from compilation. Independently verify the mathematical chain represented by the types:

### A. Actual support

```text
alignedPositiveZeroFinset T
```
contains exactly true nontrivial zeros with `0<Im rho<T`.

LEFT / LINE / RIGHT are an exhaustive trichotomy by real part.

### B. Reflection

Verify mathematically before citing Lean:

```text
Re(reflect rho)=1-Re rho
Im(reflect rho)=Im rho
multiplicity(reflect rho)=multiplicity(rho)
reflect^2=id
```

Then verify the Lean theorem really represents the bijection LEFT<->RIGHT.

### C. Counting identity

Verify the compiled types prove actual sums:

```text
alignedTotalMultiplicityNat T
 = alignedLineMultiplicityNat T
   + 2 * alignedRightMultiplicityNat T
```

No count may be definitionally manufactured from the others.

### D. Existing right-half counter

Verify the support equality between:

```text
alignedRightZeroFinset T
```

and

```text
rightHalfPositiveZerosFinset T
```

under subtype/coercion.

Then verify:

```text
alignedRightMultiplicityNat T
 = rightHalfMultiplicityNat T
```

uses the actual equality

```text
riemannZeta.order rho = zetaZeroMultiplicity rho
```

for true nontrivial zeros.

Then verify the real cast equals:

```text
riemannZeta.N' (1/2) T.
```

### E. Integer lift

Verify actual integer counters are casts of the actual natural sums and that:

```text
alignedTotalCountInt T - alignedLineCountInt T
 = 2 * alignedOffLinePairCountInt T
```

is derived from the partition theorem.

Then verify CH is instantiated, not restated with a free hypothesis.

### F. Same off-line case

For `X : FullyAlignedSameEventContext T` and the identified right-half representative `R`, verify:

```text
R.rep = X.zero OR R.rep = X.mirror
R.rep belongs to the actual RIGHT support
multiplicity(R.rep)>0
W(T)>=1
lift gap >=2
```

The proof must preserve same `T` and same pair provenance.

## Axiom audit

Require:

```text
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
```

Allowed axioms only:

```text
propext
Classical.choice
Quot.sound
```

Run `#print axioms` on at least:

```text
alignedTotalMultiplicityNat_eq_line_add_two_right
alignedLeftMultiplicityNat_eq_right
alignedRightZeroFinset_coe_image_eq_rightHalf
alignedRightMultiplicityNat_eq_rightHalfMultiplicityNat
alignedTotalCountInt_sub_line_eq_two_W
alignedDiscreteArgumentLift_gap_eq_two_W
FullyAlignedSameEventContext.alignedOffLinePairCount_pos
FullyAlignedSameEventContext.sameObjectDiscreteArgumentLift_gap_ge_two
```

## Current-strategy audit after build

Only after S9 is green, inspect the CURRENT semantic chain S0-S9.

Do not audit historical reserve routes.

Question:

```text
Does the now fully represented CURRENT semantic corpus already yield hoff -> False
by an existing theorem composition?
```

Inputs to compose include ALL of:

```text
true zero / mirror / same multiplicity / same height
ordered fiber
AV tail
start and last opposite defective 2/4 changes
AW multi-level
BG floors at both endpoints
H3 prefix defects at both endpoints
H11 mixed curl readout
first minimal return
Perron/Laurent/carrier same endpoints
radial Tower and reflection covariance
full zero capture
zero->prime reconstruction
prime->zero source determination
M^Z=M same block
identified right-half member
individual->global right-half lower bound
N=N0+2W
W=N'(1/2,T)
lift gap=2W>=2
argument-principle rectangle identities
```

CRITICAL RULE:

Do NOT declare any proposed missing arrow "necessary" unless all other direct compositions of this current corpus have been logically excluded.

In particular do NOT repeat the previous unsupported judgment:

```text
FIRST MISSING ARROW = weighted rectangle boundary equals zero
```

unless you prove that necessity.

If an existing chain gives `hoff -> False`, report it but DO NOT invent or add a scientific theorem. Give exact theorem/type/dependencies so OpenAI can implement it.

If no chain is found, report only:

```text
CURRENT_CORPUS_CLOSURE_FOUND = false
```

and then at most the smallest **observed** unproved implications encountered, classified as:

```text
IMPLEMENTATION_GAP
SEMANTIC_DERIVATION_GAP
NOT_FOUND_IN_AUDITED_SCOPE
```

Never call one of them "the unique lock" or "the necessary missing arrow" without proof.

## Final report

```text
HEAD_INITIAL =
HEAD_FINAL =
WORKTREE_CLEAN =
FULL_BUILD =

TECHNICAL_FIX_COUNT =
FILES_FIXED =
MATHEMATICAL_TYPES_CHANGED =
HYPOTHESES_ADDED =
CONCLUSIONS_WEAKENED =
SEMANTIC_MEANING_CHANGED =

SORRY =
ADMIT =
NEW_AXIOM =
ALLOWED_AXIOMS_ONLY =

S9_ACTUAL_PARTITION_COMPILED =
LEFT_RIGHT_REFLECTION_BIJECTION_COMPILED =
N_EQ_N0_PLUS_2W_COMPILED =
W_EQ_RIGHT_HALF_MULTIPLICITY_COMPILED =
W_CAST_EQ_NPRIME_HALF_COMPILED =
ACTUAL_INTEGER_LIFT_GAP_COMPILED =
SAME_PAIR_W_POSITIVE_COMPILED =
SAME_PAIR_LIFT_GAP_GE_TWO_COMPILED =

S0_S9_CURRENT_SEMANTIC_FIDELITY =
CURRENT_STRATEGY_REFUTED = false unless exact proof supplied
CURRENT_CORPUS_CLOSURE_FOUND =
HOFF_TO_FALSE_DERIVED =
RIEMANN_HYPOTHESIS_PROVED =

If CURRENT_CORPUS_CLOSURE_FOUND=false:
OBSERVED_UNPROVED_IMPLICATIONS =
```
