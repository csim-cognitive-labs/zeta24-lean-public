# CODEX — QUARTET-FIRST GRAMMAR LOCK

Date: 2026-08-25
Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only

This prompt supersedes every earlier pair-only terminal search prompt.

# 0. BOOTSTRAP

```bash
git fetch origin main
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git merge-base --is-ancestor HEAD origin/main
```

If clean, on `main`, and fast-forwardable:

```bash
git merge --ff-only origin/main
```

Record `HEAD_INITIAL`.

# 1. AUTHORITIES — READ FIRST

Read completely:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
AGENTS.md
research/zeta23_quartet_constraint_audit_20260825/AUDIT.md
```

Then read completely:

```text
RhGapCriterion/ZetaConjugationOrbit.lean
RhGapCriterion/ZetaReflectionMultiplicity.lean
RhGapCriterion/Round26B4ConstellationReflectionInvolution.lean
RhGapCriterion/Round26AXPsiConjugationRigidity.lean
RhGapCriterion/OfflineZeroOrbitDecomposition.lean
RhGapCriterion/TrueZeroQuartet.lean
RhGapCriterion/Round26B4ConstellationRefinementTable.lean
RhGapCriterion/Round26AUReflectedDefectEventuality.lean
RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean
RhGapCriterion/Round27KMixedRowColumnCurl.lean
RhGapCriterion/E44VonMangoldtGrammarBridge.lean
RhGapCriterion/E44MirrorPrimeThreshold.lean
RhGapCriterion/E44PrimeThresholdDefectTail.lean
RhGapCriterion/SemanticGrammarHierarchy.lean
RhGapCriterion/SemanticScientificBoundary.lean
```

# 2. NON-NEGOTIABLE IDENTITY RULE

For a true nontrivial off-critical zero, the terminal object is the FULL quartet:

```text
rho
conj rho
1-rho
1-conj rho
```

with:

```text
four true zero identities
two opposite heights
two complementary radial coordinates
same analytic multiplicity
```

The same-height reflected pair is only a HALF-QUARTET projection.

No theorem may silently replace the quartet by that pair.

Any two-row theorem used terminally must contain an explicit proof that projecting away the conjugate half is lossless for the exact observable in question.

# 3. MISSION A — COMPILE THE QUARTET WRAPPER

Compile first:

```bash
lake env lean RhGapCriterion/TrueZeroQuartet.lean
```

Minimal corrections allowed only for:

```text
imports
namespace qualification
exact existing theorem name
casts/subtype coercions
simp/rw orientation
routine arithmetic tactics
```

Do NOT weaken the semantic statements.

Required output:

```text
TRUE_ZERO_QUARTET_COMPILES
FOUR_MEMBERS_PAIRWISE_DISTINCT
QUARTET_CARD_EQ_FOUR
TWO_HEIGHT_FIBERS_EXPOSED
FOUR_MULTIPLICITIES_EQUAL
```

Audit all quartet theorems with `#print axioms`.

# 4. MISSION B — REPLACE PAIR + REST BY QUARTET + EXTERNAL REST

The old pair-only `psi` audit proves that conjugation is not internal to the positive-height pair. That is no longer a reason to assign the conjugate member to arbitrary REST.

Construct a new module, suggested name:

```text
RhGapCriterion/QuartetPsiDecomposition.lean
```

Define a quartet Finset of subtype zeros using `TrueZeroQuartet`.

Prove an exact decomposition of the complete nontrivial-zero sum:

```text
ALL_ZERO_ROWS
=
FOUR_QUARTET_ROWS
+
EXTERNAL_REST_ROWS
```

using the existing summability theorem, not truncation.

Then prove, for real positive scale, if derivable from current definitions:

```text
term(conj rho) = conj(term rho)
term(1-rho) = conj(term(1-conj rho))
```

with multiplicities carried explicitly.

From this, attempt to prove:

```text
quartet contribution is fixed by conjugation / has zero imaginary part
external rest is closed under conjugation
external rest contribution is fixed by conjugation
```

IMPORTANT:

If any one of these does not follow from existing theorems, do not assume it. Record the exact missing type.

# 5. MISSION C — REAUDIT THE OLD PSI COMPENSATION LOCK

Re-run the logic of `Round26AXPsiConjugationRigidity` under the exact three-way split:

```text
UPPER_HALF_QUARTET
LOWER_HALF_QUARTET
EXTERNAL_REST
```

Classify each former statement:

```text
STILL_VALID_UNCHANGED
VALID_BUT_INTERPRETATION_CHANGED
OBSOLETE_AFTER_QUARTET_SPLIT
FALSE
OPEN
```

Central question:

```text
Does conjugation reality become internal to the quartet,
leaving no arbitrary external-rest imaginary compensation?
```

This is a structural audit, not a terminal RH proof.

# 6. MISSION D — REPLAY CURRENT ARITHMETIC / GRAMMAR SPINE QUARTET-AWARE

Compile:

```bash
lake env lean RhGapCriterion/E44VonMangoldtGrammarBridge.lean
lake env lean RhGapCriterion/E44MirrorPrimeThreshold.lean
lake env lean RhGapCriterion/E44PrimeThresholdDefectTail.lean
```

Retain the current same-height E44 analysis as the upper half-quartet intervention.

Then add a typed connection back to `TrueZeroQuartet` so every same-height calculation knows its two conjugate partners.

Do NOT invent a second E44 law at negative height. Derive the transformation under conjugation from definitions, or leave an exact open type.

# 7. MISSION E — EXTERNAL CONSTRAINT AUDIT / PORT

Reference repository:

```text
https://github.com/anthropics/zeta-23-lean
```

If network access is available, inspect at least:

```text
Zeta23/Statement.lean
Zeta23/ZetaReflect.lean
Zeta23/ZeroSide.lean
Zeta23/ZeroSide/Final.lean
Zeta23/ZeroSide/RankTraceMult.lean
Zeta23/ZeroSide/TightMult.lean
AUDIT.md
```

If network is unavailable, use our checked audit:

```text
research/zeta23_quartet_constraint_audit_20260825/AUDIT.md
```

Do not import their theorem as an axiom.

Goal: identify the MINIMAL generic linear-algebra statement behind their half-quartet block decomposition and prove it independently in our repository if useful.

Candidate structural statement:

```text
one same-height half-quartet evaluation block
is generated by at most two underlying real directions
```

But do not force this statement onto `zeroPrimeStepContribution` unless an exact map between their evaluation vector and our row vector is proved.

Produce a type crosswalk:

```text
EXTERNAL_OBJECT
OUR_OBJECT
EXACT_MAP_EXISTS?
THEOREM_NEEDED
```

# 8. MISSION F — TEST GRAMMAR INDEPENDENCE, NOT NONZERO COUNT

A large number of nonzero columns does NOT contradict a rank-two block.

The only admissible rank route must prove genuine independence in one common finite-dimensional space.

Construct controlled matrices only from already aligned actual objects.

Test candidate column sets selected by semantic role:

```text
same Transform6 repeated
tau51 versus tau15
maintenance versus change transition
grammar return versus non-return
different pattern families
two incidences sharing one pivot
distinct meta-pattern positions
```

For each candidate publish:

```text
ambient vector space
rows
columns
why all entries belong to same quartet object
matrix rank / determinant tested
which theorem would make independence prime-side rather than numerical
```

Kill immediately if:

```text
only nonzero coordinates were shown
ambient spaces differ between stages
columns were chosen using the desired determinant
rank increase comes from adding unrelated quartets
```

# 9. MISSION G — FULL TWO-HEIGHT ASSEMBLY

If Mission F does not produce a legitimate candidate, prioritize the full quartet.

Build the smallest typed object containing:

```text
upper same-height two-row rectangle
lower conjugate two-row rectangle
same prime columns or explicitly transported prime columns
common multiplicity
conjugation links
reflection links
gaps
Transform6 word
entry/exit
pattern family
```

Search for a law that is lost when only the upper pair is retained.

Prioritize:

```text
conjugate incidence
return orientation across heights
pattern-family ordering
quartet multiplicity conservation
source/target provenance
```

# 10. FORMAL NO-GO — DO NOT REPEAT

The external `TightMult` result formally shows saturation of a rank-trace certificate on a class containing both multiple on-line atoms and tight off-line pair blocks.

Therefore DO NOT propose as terminal B any statement using only:

```text
total trace
global Frobenius norm / second aggregate moment
global matrix rank
positive index alone
unlabelled multiplicity counts
```

unless the candidate includes additional quartet/grammar structure not consumed by that certificate.

Also reject:

```text
mirror rows equal
radial defect zero
mixed curl zero as an axiom
edge curvature one as an axiom
any previously audited RH-equivalent compatibility
```

# 11. PAPER GATE

Before any terminal Lean theorem, write in `docs/RH_STRATEGIE_MATHEMATIQUE.md`:

```text
A — exact OFF quartet consequence
B — independent quartet-aware prime/grammar/assembly rigidity
SAME_QUARTET proof
SAME_COLUMNS / exact transport proof
C — contradiction
TARGET_STRENGTH audit
```

Require all five to be proved.

Otherwise:

```text
NEW_TERMINAL_RH_LEAN = FORBIDDEN
RIEMANN_HYPOTHESIS_PROVED = false
```

# 12. BUILD / AUDIT

After targeted builds:

```bash
lake build
rg -n '\bsorry\b|\badmit\b' RhGapCriterion
rg -n '^\s*axiom\b' RhGapCriterion
```

Expected allowed axioms only:

```text
propext
Classical.choice
Quot.sound
```

# 13. RESULTS FILE

Create:

```text
research/quartet_grammar_lock_20260825/CODEX_RESULTS.md
```

Required fields:

```text
HEAD_INITIAL=
HEAD_FINAL=

TRUE_ZERO_QUARTET_BUILD=
QUARTET_CARD_FOUR=
QUARTET_MULTIPLICITY=

QUARTET_PSI_DECOMPOSITION=
TERM_CONJUGATION=
QUARTET_CONTRIBUTION_REALITY=
EXTERNAL_REST_CONJUGATION_CLOSED=
OLD_PSI_REST_LOCK_STATUS=

E44_GRAMMAR_BRIDGE_BUILD=
PRIME_THRESHOLD_BUILD=
DEFECT_TAIL_BUILD=

EXTERNAL_BLOCK_CROSSWALK=
GENERIC_LOW_RANK_CONSTRAINT_PORTED=

GRAMMAR_INDEPENDENCE_CANDIDATE=
AMBIENT_SPACE=
RANK_RESULT=
INDEPENDENCE_PRIME_SIDE_PROVED=

FULL_TWO_HEIGHT_ASSEMBLY_CREATED=
BEST_QUARTET_RIGIDITY_CANDIDATE=
BEST_CANDIDATE_TARGET_STRENGTH_AUDIT=

A_OFF_QUARTET_CONSEQUENCE=
B_INDEPENDENT_RIGIDITY=
SAME_QUARTET=
SAME_COLUMNS=
C_CONTRADICTION=
PAPER_CONTRADICTION_COMPLETE=

FULL_BUILD=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
AXIOM_LISTS=

SCIENTIFIC_VERDICT=
FIRST_EXACT_MISSING_TYPE=
NEXT_SINGLE_THEOREM=
```

Allowed `SCIENTIFIC_VERDICT` values:

```text
QUARTET_SPLIT_REDUCED_LOCK
GRAMMAR_INDEPENDENCE_CANDIDATE_SURVIVES
GRAMMAR_INDEPENDENCE_REFUTED
TWO_HEIGHT_ASSEMBLY_CANDIDATE_SURVIVES
EXACT_QUARTET_LOCK_IDENTIFIED
PAPER_CLOSURE_COMPLETE
```

# 14. UPDATE MASTERS AND PUSH

Update all five masters with only the actually obtained verdicts.

Commit and push direct to `main`.

Final checks:

```bash
git push origin main
git rev-parse HEAD
git rev-parse origin/main
git status --short
```

Require clean worktree and `HEAD=origin/main`.
