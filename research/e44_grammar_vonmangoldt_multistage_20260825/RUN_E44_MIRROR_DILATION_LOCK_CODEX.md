# CODEX — compile E44 bridge, prove mirror dilation, instantiate Bertrand threshold, audit terminal grammar lock

Date: 2026-08-25
Repo: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only

This prompt supersedes earlier prompts in this workstream.

## Mission

Continue from the current exact boundary. Do not recreate old protocols or old closure sockets.

Already present on `main`:

```text
5 master documents rewritten around E44 × Psi × gaps × Transform6
research/e44_grammar_vonmangoldt_multistage_20260825/run_experiment.py
research/e44_grammar_vonmangoldt_multistage_20260825/REPORT.md
research/e44_grammar_vonmangoldt_multistage_20260825/RESULTS_SUMMARY.json
RhGapCriterion/E44VonMangoldtGrammarBridge.lean
RhGapCriterion/E44MirrorPrimeThreshold.lean
```

The immediate objectives are:

```text
1. compile/replay both new Lean modules with minimal semantic-neutral corrections;
2. run the registered 15-zero experiment and generate RESULTS.json;
3. formalize E44 forward contacts and branch invariance;
4. formalize mirror multiplicative dilation;
5. prove finite stage with mirrorScale >= 2;
6. instantiate the already-added Bertrand threshold bridge;
7. obtain an unconditional nonterminal theorem:
   beta != 1/2 -> finite-stage genuine-prime membership separation;
8. localize this event into the actual prime/gap/Transform6 history;
9. audit existing same-object mirror Lean for an independent compatibility law;
10. only if A+B+same-object contradiction is genuinely complete, update masters before any terminal Lean.
```

Do not stop at an inventory.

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

Record `HEAD_INITIAL`.

---

## 1. Read authority

Read in full:

```text
AGENTS.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
```

Then:

```text
RhGapCriterion/E44VonMangoldtGrammarBridge.lean
RhGapCriterion/E44MirrorPrimeThreshold.lean
RhGapCriterion/ZetaSmoothedUnsmoothingP5.lean
RhGapCriterion/ZeroPrimeTerminalReconstruction.lean
RhGapCriterion/ZeroPrimeGrammarCapture.lean
RhGapCriterion/TransformDecomposition.lean
RhGapCriterion/Round26B4ConstellationRefinementTable.lean
RhGapCriterion/Round27KMixedRowColumnCurl.lean
RhGapCriterion/SemanticMirrorPairPrimeWeld.lean
RhGapCriterion/SemanticScientificBoundary.lean
RhGapCriterion/SemanticTransportClosure20260821/ExhaustiveSameObjectOfflineContext.lean
```

---

## 2. Compile current new Lean first

From the correct Lake root:

```bash
lake env lean RhGapCriterion/E44VonMangoldtGrammarBridge.lean
lake env lean RhGapCriterion/E44MirrorPrimeThreshold.lean
```

Minimal corrections allowed only for:

```text
imports
casts
namespace qualification
exact Mathlib theorem names
rw/simp normalization
ring/ring_nf
field_simp
linarith/nlinarith
positivity
floor/ceil coercions
```

Forbidden:

```text
sorry
admit
axiom
weakening a theorem merely to compile
adding desired equality as a field
assuming criticality/mirror equality
```

Publish exact compile errors and fixes in `CODEX_RESULTS.md`.

`E44MirrorPrimeThreshold.lean` is intended to use the Mathlib theorem:

```text
Mathlib.NumberTheory.Bertrand
Nat.exists_prime_lt_and_le_two_mul
```

whose statement is:

```text
(n : Nat) -> n != 0 -> exists p, Nat.Prime p /\ n < p /\ p <= 2*n
```

Do not search for or add a replacement axiom.

---

## 3. Execute the registered experiment

```bash
python research/e44_grammar_vonmangoldt_multistage_20260825/run_experiment.py
```

Expected:

```text
15 true heights
stage1 signature changes = 0 rows on beta=.01..99
mirror survivors by bound:
  m<=5  .19..49
  m<=10 .43..49
  m<=15 .48,.49
  m<=25 .49
  m<=35 none
```

If replay differs, stop theoretical promotion and diagnose first.

---

## 4. New module: exact E44 forward geometry

Create:

```text
RhGapCriterion/E44MirrorDilation.lean
```

Import the two new bridge modules.

Define with `k : Int` if this avoids branch-cast ambiguity:

```text
e44Phase beta gamma := atan2 gamma beta

e44ForwardLeft beta gamma m k
  := exp(m*(e44Phase beta gamma + k*pi)/gamma)

e44ForwardRight beta gamma m k
  := exp(m*(e44Phase beta gamma + (k+1)*pi)/gamma)
```

Domain for the main theorems:

```text
0 < beta
beta < 1
0 < gamma
1 <= m
```

### D1 — exact width

Prove:

```text
R/L = exp(m*pi/gamma)
log(R/L) = m*pi/gamma
```

with all positivity/nonzero premises discharged from the forward definitions.

### D2 — forward contacts satisfy E44

Prove the forward pair satisfies the eliminated law from `E44VonMangoldtGrammarBridge`:

```text
E44EliminatedLaw L R m beta
```

and therefore obtains the already-proved:

```text
e44CriticalDefect = e44RadialDefectFromBeta
e44CriticalDefect=0 <-> beta=1/2
```

Do not reprove the radial algebra differently unless necessary.

### D3 — branch translation

For integer shift `j`:

```text
L(k+j)=exp(m*j*pi/gamma)*L(k)
R(k+j)=exp(m*j*pi/gamma)*R(k)
```

then prove actual readout invariance:

```text
e44RecoveredBeta branch-invariant
e44CriticalDefect branch-invariant
```

Use actual tangent periodicity from Mathlib. Do not postulate it.

---

## 5. Mirror dilation

Let:

```text
betaStar = 1-beta
lambda_m = exp(m*(phase(beta)-phase(betaStar))/gamma)
```

For `0<beta<1/2`, `gamma>0` prove:

```text
phase(beta) > phase(betaStar)
lambda_m > 1
L(beta)=lambda_m*L(betaStar)
R(beta)=lambda_m*R(betaStar)
```

Search Mathlib for positive-quadrant `atan2` identities. If necessary reduce:

```text
atan2 gamma beta = atan(gamma/beta)
```

under positive beta/gamma and use strict monotonicity of `atan` together with:

```text
beta < 1-beta
=> gamma/beta > gamma/(1-beta)
```

Do not use numerical monotonicity.

Also prove:

```text
0 < phase(beta)-phase(betaStar)
phase(beta)-phase(betaStar) < pi
```

The latter is enough, together with exact cell width, to prove same-branch overlap:

```text
L(beta) < R(betaStar)
```

for fixed branch.

---

## 6. Finite stage with factor >= 2

Prove constructively:

```text
0 < c
-> exists m : Nat, 1<=m /\ 2 <= exp(m*c)
```

where:

```text
c=(phase(beta)-phase(betaStar))/gamma > 0
```

Preferred explicit route:

```text
m = max 1 (ceil(log 2 / c))
```

with careful casts.

Then obtain:

```text
exists m>=1, 2 <= lambda_m
```

Additionally ensure the mirror right endpoint is in the domain of the real Bertrand bridge:

```text
2 <= Rstar
```

If the first chosen m does not ensure this, take a larger max of the two explicit stage bounds. Do not hide this in an existential handwave.

---

## 7. Instantiate the generic prime-threshold bridge

Use:

```text
RhGap.primeRightTailSeparation_of_scale_two
```

from `E44MirrorPrimeThreshold.lean`.

Required hypotheses to discharge from E44 geometry:

```text
2 <= Rstar
Lbeta < Rstar
Rbeta = lambda * Rstar
2 <= lambda
```

Target theorem, nonterminal:

```text
finite_prime_membership_separation_of_offline
```

Suggested statement:

```text
0 < beta -> beta < 1 -> beta != 1/2 -> 0 < gamma
-> exists m>=1, exists q:Nat,
     Nat.Prime q
  /\ q belongs to the beta E44 cell at a fixed declared branch
  /\ q is strictly beyond the mirror cell right endpoint
```

Handle `beta>1/2` by swapping beta with `1-beta`.

This theorem must NOT conclude RH.

---

## 8. Promote prime membership to the exact grammar

Once a genuine `q` is obtained, use the canonical prime enumeration to obtain its unique rank/index.

Do not assume it equals the zero rank or an existing partnership index.

Produce a typed object containing:

```text
q
its prime index j
p j = q
incoming/outgoing gaps
Transform6 letter(s)
E44 stage m
mirror membership asymmetry
```

Reuse existing monotonicity / nth-prime theorems rather than inventing a decoder.

If the event is a prime-power-only `DeltaPsi` event, do not call it a grammar-letter event until a genuine prime crossing is present.

---

## 9. Raccord to `zeroPrimeStepContribution`

At the localized prime index `j`, attach:

```text
zeroPrimeStepContribution rho j 0
zeroPrimeStepContribution mirror j 0
sourceRowDifference rho mirror j 0
```

If two adjacent columns are needed, use:

```text
mixedRowColumnCurl rho mirror j 0
```

Maintain the exact prime index returned by the threshold event. Do not substitute the existing pair-sensitive column unless a theorem identifies them.

---

## 10. Terminal-lock audit

Now search for the missing independent B.

The current strongest existing boundary already says a true OFF pair can coexist with:

```text
exact mirror rows
same height collision
localized source-sensitive defect on a genuine prime column
canonical prime grammar on that block
nonterminal partnership coverage
nonzero radial separation
```

The new theorem adds finite-stage arithmetic/grammar threshold separation.

Question:

```text
What theorem from prime history / grammar / assembly forbids these two true mirror rows
from realizing that finite-stage separation on the same typed object?
```

Audit at least:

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

For every candidate B, record:

```text
statement
actual dependencies
same-object mapping
whether REST can compensate
whether B is prime-history-only
whether B implies criticality directly
whether B is already equivalent to RH
```

Reject B if it assumes:

```text
mirror row equality
D=0
radial=0
mixedCurl=0
edgeCurvature=1
any known target-strength socket
```

---

## 11. Paper gate

Only if a real B is proved, write in `RH_STRATEGIE_MATHEMATIQUE.md`:

```text
A = finite-stage OFF prime/grammar separation
B = independent prime/grammar/assembly incompatibility
SAME_OBJECT = exact typed localization
C = A+B -> False
TARGET_STRENGTH_AUDIT = pass
```

Only then may terminal Lean be attempted.

Otherwise create/update a NONTERMINAL boundary theorem and report the exact missing type.

---

## 12. Build/audit

After each new file:

```bash
lake env lean RhGapCriterion/<file>.lean
```

Then:

```bash
lake build
rg -n '\bsorry\b|\badmit\b' RhGapCriterion
rg -n '^\s*axiom\b' RhGapCriterion
```

`#print axioms` every new structural theorem.

Required:

```text
SORRY=0
ADMIT=0
NEW_AXIOM=0
allowed axioms only propext/Classical.choice/Quot.sound
```

---

## 13. Results artifact

Create:

```text
research/e44_grammar_vonmangoldt_multistage_20260825/CODEX_RESULTS.md
```

with:

```text
HEAD_INITIAL=
HEAD_FINAL=
FILES_CHANGED=

EXPERIMENT_REPLAY=
E44_VONMANGOLDT_GRAMMAR_BRIDGE_COMPILE=
E44_MIRROR_PRIME_THRESHOLD_COMPILE=
E44_FORWARD_LAW=
BRANCH_INVARIANCE=
MIRROR_PHASE_ORDER=
MIRROR_DILATION=
FINITE_STAGE_SCALE_GE_TWO=
RSTAR_GE_TWO_STAGE_BOUND=
FINITE_PRIME_MEMBERSHIP_SEPARATION=
PRIME_EVENT_GRAMMAR_LOCALIZATION=
ZERO_PRIME_STEP_LOCALIZATION=
MIXED_CURL_LOCALIZATION=

INDEPENDENT_B_FOUND=
B_STATEMENT=
B_PRIME_SIDE_PROOF=
REST_COMPENSATION_STATUS=
TARGET_STRENGTH_AUDIT=
SAME_TYPED_OBJECT=
A_B_TO_FALSE=
PAPER_CONTRADICTION_COMPLETE=
TERMINAL_LEAN_CREATED=
RIEMANN_HYPOTHESIS_PROVED=false unless master gate genuinely passes

TARGETED_BUILD=
FULL_BUILD=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
AXIOM_LISTS=

SCIENTIFIC_VERDICT=
FIRST_EXACT_MISSING_TYPE=
NEXT_SINGLE_THEOREM_OR_EXPERIMENT=
```

Allowed verdicts:

```text
FINITE_PRIME_SEPARATION_PROVED_MIRROR_GRAMMAR_LOCK_REMAINS
FINITE_PRIME_SEPARATION_PARTIAL_EXACT_LOCK
INDEPENDENT_COMPATIBILITY_FOUND_A_B_C_COMPLETE
TERMINAL_CLOSURE_FORMALIZED_PENDING_CERTIFICATION
```

---

## 14. Update masters, commit, push

Update all five masters with the true status.

Commit directly on `main`, push, then verify:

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
