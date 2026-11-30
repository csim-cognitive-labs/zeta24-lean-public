# CODEX — E44 finite-stage separation + mirror grammar compatibility lock

Date: 2026-08-25
Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only

## Mission

Continue the current RH research spine without reviving any superseded experimental protocol.

The mission has four mandatory layers:

1. replay/compile the exact nonterminal E44 × Psi × prime-gap grammar bridge;
2. execute the pre-registered 15-zero multistage experiment;
3. formalize the paper candidate `OFF mirror -> finite-stage prime-membership separation` by E44 dilation + a genuine prime-existence theorem;
4. audit the existing same-object mirror/grammar/assembly Lean to determine whether an **independent** compatibility law forbids that separation. If such a law is found, prove it nonterminally and write the paper A+B+C. If it is not found, expose the exact missing type and do not manufacture a terminal socket.

Do not stop after a documentation audit. Compile, search, falsify and formalize until the exact current boundary is certified.

---

## 0. Bootstrap

```bash
git fetch origin main
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git log -1 --oneline
git merge-base --is-ancestor HEAD origin/main
```

If clean/main/ancestor:

```bash
git merge --ff-only origin/main
```

Then recheck and record:

```text
HEAD_INITIAL = ...
WORKTREE_CLEAN = true
HEAD_INITIAL = origin/main
```

Stop only for real divergence, dirty worktree, wrong branch, or failed fast-forward.

---

## 1. Read authorities in full

```text
AGENTS.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
```

Then read in full:

```text
formalization/rh_gap_criterion/RhGapCriterion/E44VonMangoldtGrammarBridge.lean
formalization/rh_gap_criterion/RhGapCriterion/ZetaSmoothedUnsmoothingP5.lean
formalization/rh_gap_criterion/RhGapCriterion/ZeroPrimeTerminalReconstruction.lean
formalization/rh_gap_criterion/RhGapCriterion/ZeroPrimeGrammarCapture.lean
formalization/rh_gap_criterion/RhGapCriterion/TransformDecomposition.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26B4ConstellationRefinementTable.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FHCentralPrimePivotCarrier.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27KMixedRowColumnCurl.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticMirrorPairPrimeWeld.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticScientificBoundary.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ExhaustiveSameObjectOfflineContext.lean
```

Search dependencies when required. Existing theorem statements win over report prose.

---

## 2. Frozen scientific facts

### 2.1 E44

For `delta=log(R/L)`, stage `m>=1`:

```text
gamma = m*pi/delta
beta  = m*pi/(delta*tan(pi*log(L)/delta))
D_m   = delta*tan(pi*log(L)/delta)-2*m*pi
D_m   = m*pi*(1/beta-2)
D_m=0 <-> beta=1/2
D_m/m = pi*(1/beta-2)
```

For the mirror:

```text
D_m(beta)+D_m(1-beta)
 = m*pi*(2*beta-1)^2/(beta*(1-beta))
```

### 2.2 Complete zero-channel arithmetic reconstruction

Reuse, do not recreate:

```text
psiRecoveredFromZeros_eq_psi
PiMangoldtFromZeros_eq_PiMangoldt
zerosPrimeCountReal_eq_piReal
zeros_prime_positions_eq_prime_positions
zeros_prime_gaps_eq_prime_gaps
```

The first 15 numerical heights are a finite experimental projection only. Never replace the complete zero channel by a 15-zero truncated sum.

### 2.3 Gaps are grammar metric

Reuse:

```text
gap_transition_residue_exists
transformation_conditioned_increment_decomposition
```

The gap is an exact lift of the realized `Transform6` letter.

### 2.4 Individual row × genuine prime edge

Reuse:

```text
zeroPrimeStepContribution
sourceRowDifference
mixedRowColumnCurl
```

Never sum away the row identity before the terminal incompatibility is localized.

---

## 3. Compile the new bridge first

Find the Lake root and run the targeted file:

```bash
lake env lean RhGapCriterion/E44VonMangoldtGrammarBridge.lean
```

If it fails, minimal corrections are authorized:

```text
imports
namespace qualification
casts
parentheses
exact theorem names
ring/ring_nf
field_simp
linarith/nlinarith
positivity
rw/simp only when semantics unchanged
```

Forbidden:

```text
sorry
admit
axiom
weakening a theorem merely to compile
adding desired equality as a structure field
assuming criticality
```

Record every correction and why it is semantically neutral.

After compile, run `#print axioms` for all new structural theorems. Allowed only:

```text
propext
Classical.choice
Quot.sound
```

Status:

```text
E44_BRIDGE_COMPILE = PASS | FAIL_EXACT_REASON
```

---

## 4. Execute the registered experiment

Run:

```bash
python research/e44_grammar_vonmangoldt_multistage_20260825/run_experiment.py
```

Expected output file:

```text
research/e44_grammar_vonmangoldt_multistage_20260825/RESULTS.json
```

Compare it with:

```text
REPORT.md
RESULTS_SUMMARY.json
```

Required checks:

```text
ZERO_COUNT = 15
MAX_STAGE = 35
STAGE1_SIGNATURE_CHANGE_ROWS = 0
M35_MIRROR_SURVIVORS = []
49 OFF grid values have finite observed separation
```

Do not promote the grid to a theorem.

If any expected value differs, stop the theoretical promotion, diagnose and update the five masters with the true result.

---

# 5. Formalization F1 — forward E44 and branch invariance

Create a new module only after the current bridge compiles, e.g.:

```text
RhGapCriterion/E44MirrorFiniteSeparation.lean
```

Define exact forward coordinates:

```text
e44Phase beta gamma = atan2 gamma beta

e44ForwardLeft beta gamma m k
  = exp(m*(phase+k*pi)/gamma)

e44ForwardRight beta gamma m k
  = exp(m*(phase+(k+1)*pi)/gamma)
```

Formalize, with explicit domain assumptions (`0<beta`, `0<gamma`, `1<=m`):

### F1a — width

```text
log(R/L) = m*pi/gamma
```

or an equivalent exact exponential ratio theorem sufficient to derive it safely.

### F1b — forward -> eliminated E44 law

Prove that actual forward contacts satisfy `E44EliminatedLaw`.

Do not add this law as an assumption when it is derivable from definitions.

### F1c — branch translation

For integer/natural branch shift `j` prove exact scaling:

```text
L(k+j)=exp(m*j*pi/gamma)*L(k)
R(k+j)=exp(m*j*pi/gamma)*R(k)
```

and then:

```text
e44RecoveredBeta invariant
e44CriticalDefect invariant
```

Use the actual periodicity theorem for real `tan`; search Mathlib rather than postulating it.

If direct `Int` branch arithmetic is unnecessarily hard, use `k : ℤ` from the start and define casts cleanly. Do not restrict to one branch in order to hide the issue.

---

# 6. Formalization F2 — mirror dilation

Define:

```text
mirrorBeta beta = 1-beta
mirrorScale beta gamma m
 = exp(m*(phase(beta)-phase(1-beta))/gamma)
```

Prove on `0<beta<1/2`, `gamma>0`:

```text
phase(beta) > phase(1-beta)
mirrorScale > 1
```

and exact same-branch dilation:

```text
L(beta)=mirrorScale*L(1-beta)
R(beta)=mirrorScale*R(1-beta)
```

Also prove the cell-width factor:

```text
R/L = exp(m*pi/gamma)
```

and the strict exponent comparison needed for overlap:

```text
phase(beta)-phase(1-beta) < pi
```

so that:

```text
L(beta) < R(1-beta)
```

for the same branch.

### Important

Do not infer phase monotonicity from numerics. Search/prove it from `atan2`/`atan` identities under positive quadrant assumptions.

---

# 7. Formalization F3 — finite stage with scale >= 2

Prove:

```text
beta<1/2
-> exists m>=1, mirrorScale beta gamma m >= 2
```

This is a pure Archimedean/exponential-growth lemma.

Preferred proof routes:

```text
log 2 / positive exponent
Nat.ceil
exp monotonicity
```

No asymptotic black box is needed if an explicit integer stage can be constructed.

Record a quantitative bound/candidate stage if convenient:

```text
m >= gamma*log(2)/(phase(beta)-phase(1-beta))
```

with correct ceiling and positivity hypotheses.

---

# 8. Formalization F4 — genuine prime threshold separation

Search Mathlib for the strongest existing Bertrand theorem. Search terms:

```text
Bertrand
exists_prime
prime_between
prime interval twice
Nat.Prime
```

Do not invent an axiom.

Target a theorem of the form:

```text
PrimeCellMembershipSeparation beta (1-beta) gamma m k
```

meaning there exists a genuine rational prime `q` that lies in one E44 cell and not in the mirror cell.

A robust route for fixed branch `k=0`:

1. prove `R_star > 2` for some sufficiently large stage if needed;
2. let `N=floor(R_star)`;
3. use Bertrand to get `N < q < 2*N` (adapt to the exact Mathlib statement);
4. prove `R_star < q` using integrality of q and `N=floor(R_star)`;
5. prove `q <= R_beta` from `mirrorScale>=2`;
6. prove `L_beta < R_star` from the phase-width comparison;
7. conclude `L_beta < q <= R_beta` and `q > R_star`, so q is absent from the mirror cell.

Audit endpoint conventions carefully (`<`, `<=`, floor cases). Do not wave this away in prose.

Target scientific theorem:

```text
OFF_FINITE_PRIME_MEMBERSHIP_SEPARATION
```

with no RH conclusion.

Then derive the symmetric beta>1/2 case by swapping beta and `1-beta`.

Status:

```text
FINITE_STAGE_PRIME_SEPARATION = PROVED | PARTIAL_EXACT_LOCK
```

---

# 9. Formalization F5 — Psi and grammar consequences

From a prime-membership separation, derive only what is logically guaranteed.

Safe facts:

```text
prime sets differ
at least one prime-threshold event differs
Chebyshev/VonMangoldt support can differ
```

Do NOT claim `DeltaPi` counts must differ: a left-edge prime could exit while a right-edge prime enters.

Define a typed predicate for **membership-set separation**, not merely count separation.

For grammar, prove the minimal valid consequence:

```text
there exists a genuine prime event present in one cell and absent in the other
```

Then, when a consecutive-prime block is explicitly localized, attach its actual:

```text
gap
tau
zeroPrimeStepContribution
```

using existing prime enumeration theorems.

For `DeltaPsi`, keep prime-power events separate. Do not infer a prime crossing from a Psi-only crossing such as `q^a` with `a>1`.

---

# 10. Same-object terminal audit — exact lock

Once finite-stage OFF separation is proved, audit whether the repository already supplies an independent theorem B that forbids it for the exact same true mirror pair.

Search/read in full at least:

```text
ZeroPrimeGrammarCapture
ZeroPrimeCompleteGrammarBridge
PrimeDeterminedZeroCompleteGrammar
SemanticMirrorPairPrimeWeld
SemanticScientificBoundary
SemanticFullAlignment
FullyAlignedSameEventContext
ExhaustiveSameObjectOfflineContext
Round27KMixedRowColumnCurl
Round27JOrderedRowPrefixRectangle
Round26FHCentralPrimePivotCarrier
```

Questions:

### Q1
Does canonical zero/prime grammar capture prove that the two true mirror rows must induce the same **metric prime-event signature**, or only the same labels/block metadata?

### Q2
Can the finite threshold event be localized to the existing `pairSensitivePrimeColumn` / partnership block without identifying unrelated indices by hand?

### Q3
Does any prime-history or return law force a contradiction with a nonzero `sourceRowDifference` / `mixedRowColumnCurl`, without assuming curl zero or branch equality?

### Q4
If the global complete zero channel is reflection-invariant only after summing all rows, can REST compensate the pair separation? Keep REST explicit and test this.

### Q5
Can `DeltaPsi` prime-power threshold separation be mapped to a genuine existing grammar transition, or must it wait until an actual prime crossing?

For every candidate B, run target-strength audit:

```text
B -> beta=1/2 directly?
B <-> RH already?
B assumes mirror row equality?
B assumes D=0/radial=0?
B assumes mixed curl=0?
B assumes edgeCurvature=1?
```

If yes without an independent producer: reject.

---

# 11. Allowed outcomes

### Outcome A — finite separation proved, terminal B not found

Create/update a nonterminal scientific-boundary module that states the exact new boundary:

```text
true OFF mirror pair
+ E44 finite prime-event separation
+ existing localized pair-sensitive prime coupling
+ missing independent compatibility theorem B
```

Do not create terminal RH Lean.

### Outcome B — independent B found and proved

Before any terminal Lean, update `docs/RH_STRATEGIE_MATHEMATIQUE.md` with:

```text
A OFF CONSEQUENCE
B INDEPENDENT PRIME/GRAMMAR LAW
SAME_TYPED_OBJECT proof
C A+B -> False
TARGET_STRENGTH audit
```

Only if all five are complete may a terminal theorem be attempted.

### Outcome C — finite separation proof fails

Formalize the exact failed premise and produce a counterexample/type-level reason. Do not substitute the numerical grid for the theorem.

---

# 12. Experiment extensions authorized if needed

Only after registering them in `docs/RH_EXPERIMENTS.md` in the same commit before execution:

```text
continuous beta stress near 1/2
explicit predicted stage bound vs observed first separation
fixed branch k=0 versus comparator-aligned branch
prime-only separation stage versus Psi separation stage
REST compensation on localized mirror pair
non-return matched grammar blocks
```

Do not use experiments as universal premises.

---

# 13. Build and axiom audit

Target compile after each new module.

Then root:

```bash
lake build
```

Audits:

```bash
rg -n '\bsorry\b|\badmit\b' RhGapCriterion
rg -n '^\s*axiom\b' RhGapCriterion
```

Run `#print axioms` on every new structural theorem.

Required:

```text
SORRY=0
ADMIT=0
NEW_AXIOM=0
allowed dependencies only propext/Classical.choice/Quot.sound
```

---

# 14. Update the five masters

At the end, update all five master documents with the true status only.

Do not leave the masters saying `PAPER_DERIVATION_CANDIDATE` if F4 has actually compiled, and do not promote it if only the experiment passed.

---

# 15. Result artifact

Create:

```text
research/e44_grammar_vonmangoldt_multistage_20260825/CODEX_RESULTS.md
```

Required schema:

```text
HEAD_INITIAL =
HEAD_FINAL =
FILES_CHANGED =

EXPERIMENT_REPLAY =
E44_BRIDGE_COMPILE =
E44_DEFECT_THEOREMS =
BRANCH_INVARIANCE =
MIRROR_DILATION =
FINITE_STAGE_SCALE_GE_TWO =
BERTRAND_THEOREM_USED =
FINITE_STAGE_PRIME_SEPARATION =
PSI_CONSEQUENCE =
GRAMMAR_CONSEQUENCE =

SAME_OBJECT_AUDIT =
PAIR_SENSITIVE_COLUMN_LOCALIZATION =
REST_COMPENSATION_STATUS =
BEST_INDEPENDENT_COMPATIBILITY_CANDIDATE =
TARGET_STRENGTH_AUDIT =

A_OFF_CONSEQUENCE =
B_PRIME_GRAMMAR_LAW =
SAME_TYPED_OBJECT =
C_CONTRADICTION =
PAPER_CONTRADICTION_COMPLETE =
TERMINAL_LEAN_CREATED =
RIEMANN_HYPOTHESIS_PROVED = false unless actually certified by master gate

TARGETED_BUILD =
FULL_BUILD =
SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOM_LISTS =

SCIENTIFIC_VERDICT =
FIRST_EXACT_MISSING_TYPE =
NEXT_SINGLE_THEOREM_OR_EXPERIMENT =
```

Allowed scientific verdicts:

```text
FINITE_SEPARATION_PROVED_TERMINAL_LOCK_REMAINS
FINITE_SEPARATION_PARTIAL_EXACT_LOCK_FOUND
INDEPENDENT_COMPATIBILITY_FOUND_PAPER_A_B_C_COMPLETE
TERMINAL_CLOSURE_FORMALIZED_AND_PENDING_EXTERNAL_CERTIFICATION
```

Never use a stronger verdict than the evidence permits.

---

# 16. Commit/push

Commit directly to `main`, push, then verify:

```bash
git push origin main
git rev-parse HEAD
git rev-parse origin/main
git status --short
git merge-base HEAD_INITIAL HEAD_FINAL
```

Deliver only if:

```text
HEAD_FINAL=origin/main
WORKTREE_CLEAN=true
HEAD_INITIAL ancestor of HEAD_FINAL
```

No work branch.
