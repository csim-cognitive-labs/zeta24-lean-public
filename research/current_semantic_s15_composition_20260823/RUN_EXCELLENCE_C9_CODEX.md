# RUN — FORMAL EXCELLENCE + C9 CLOSURE ATTEMPT

This is the single entry point for the next Codex run.

## 0. Safe bootstrap — DO NOT STOP ON A CLEAN STALE MAIN

```bash
git fetch origin main
git switch main
git status --short
git merge-base --is-ancestor HEAD origin/main
```

If branch is `main`, worktree is clean and local HEAD is an ancestor of `origin/main`, run:

```bash
git merge --ff-only origin/main
```

Stop only on dirty worktree, wrong branch, or true divergence.

Record START_HEAD after synchronization.

## 1. Read authoritative material

Read in full before editing:

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_PROTOCOL_FERMETURE_CERTIFICATION.md
docs/RH_FORMAL_EXCELLENCE_STANDARD.md
docs/RH_AUDIT_EXCELLENCE_FORMELLE_20260823.md
docs/RH_TABLEAU_CERTIFICATION_SEMANTIQUE_LEAN_20260823.md
docs/RH_PLAN_AMELIORATIONS_IMMEDIATES_20260823.md
```

The active strategy remains S0–S15 only. Historical routes remain reserve-only.

## 2. Compile and certify all new sources

Compile individually first:

```text
RhGapCriterion/Audit/TrustedNativeZeta.lean
RhGapCriterion/Audit/TrustedNativeBridge.lean
RhGapCriterion/Audit/PrintAxiomsCore.lean
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedFirstReturnCurlFourPoint.lean
```

Technical Lean fixes are allowed only when mathematical types and semantics are unchanged.

Then run:

```bash
bash scripts/rh_formal_excellence_audit.sh
```

and finally authoritative root build:

```bash
cd formalization/rh_gap_criterion
lake build
```

Report exact jobs, sorry/admit/new-axiom counts and all printed axioms.

## 3. Trusted statement layer — implement real bridges, do not redefine trusted objects

`RhGapCriterion/Audit/TrustedNativeZeta.lean` is a trusted statement definition layer. Do NOT weaken or redefine its semantics merely to make proofs compile.

### 3A — primitive bridges

Certify or technically repair without semantic change:

```text
projectNontrivialZero_to_trusted
projectMultiplicity_eq_trusted
projectMirror_coe_eq_trustedMirror
```

Attempt the converse zero bridge inside the open critical strip:

```text
RhGapTrusted.IsNontrivialZero rho -> RhGap.IsNontrivialZetaZero rho
```

If valid, prove exact iff.

### 3B — exact support equivalence

Prove explicit support equivalences for the SAME strict positive cutoff convention:

```text
project aligned positive support <-> RhGapTrusted.zerosPosBelow T
project aligned line support     <-> RhGapTrusted.zerosLinePosBelow T
project aligned right support    <-> RhGapTrusted.zerosRightPosBelow T
```

Do not silently change `< T` to `≤ T` or vice versa.

### 3C — count and weighted-sum bridges

Only after support equivalence, prove if valid:

```text
alignedTotalMultiplicityNat T = RhGapTrusted.Ncount T
alignedLineMultiplicityNat T  = RhGapTrusted.Nline T
alignedRightMultiplicityNat T = RhGapTrusted.Wright T
project D_right(T)             = RhGapTrusted.Dright T
```

Handle Finset/finsum conversions explicitly and prove finiteness from existing zeta-zero finiteness theorems.

### 3D — trusted solution wrappers

If 3B/3C succeed, add a solution module proving EXACTLY:

```text
RhGapTrusted.R12PartitionStatement T
RhGapTrusted.C8BarycentricStatement T
```

from project theorems, without changing trusted definitions.

If a bridge does not compile because an actual semantic mismatch is found, STOP that bridge and report the exact mismatch. Do not adapt the trusted statement to the project implementation automatically.

## 4. Comparator / independent kernel feasibility and execution

Audit `leanprover/comparator` directly.

Requirements from upstream README include `landrun`, a `lean4export` compatible with Lean 4.31.0 and optionally `nanoda`.

Perform this in an isolated tool directory outside the project dependency graph. Do not modify project Lake dependencies merely to run comparator.

### 4A — environment audit

Report:

```text
COMPARATOR_COMMIT
LEAN4EXPORT_COMPATIBLE_COMMIT_OR_TAG
LANDRUN_AVAILABLE
NANODA_AVAILABLE
CAN_RUN_COMPARATOR_WITH_LEAN_4_31
```

### 4B — ephemeral challenge files

The repository itself must remain zero-sorry. If comparator needs `sorry` challenge declarations, generate them in an ephemeral temporary audit project, never commit them into `RhGapCriterion/`.

Use the trusted statement types and the solution wrappers from 3D.

Run comparator for every trusted wrapper available. Enable nanoda or another external kernel if available.

Report statement equality, permitted axioms and kernel replay separately.

If comparator cannot run, do not claim equivalent assurance: document the exact blocker and continue with Lean-kernel checks.

## 5. C9 scientific audit

C9 candidate:

```text
firstReturnTotalCurl
 = [D(p(start+1))-D(p(start))]
   - [D(p(finish))-D(p(last))]
```

where `D = reflectedResidueDifference` of the SAME `X.zero`.

### C9 proposal card

Before further theorem writing, report:

```text
CANDIDATE_ID = C9_FIRST_RETURN_FOUR_POINT_PERRON
SEMANTIC_SENTENCE
EXACT_MATHEMATICAL_STATEMENT
WHY_IT_COULD_CLOSE
TARGET_CONTRADICTION
INPUT_RIGIDITIES
COMMON_OBJECT
KNOWN_COUNTERCONTROLS
```

C9 does not close merely because it is a four-point expression.

## 6. C9 next derivation — exact complex substitution, not norm-only

Using existing proven formulae, derive if valid an exact complex closed form for each vertex:

```text
D(x) = reflectedRowCoeff rho * x^rho
       - reflectedRowCoeff mirror * x^mirror
```

Substitute at the four C9 points and simplify without dropping phases.

Create a new theorem only if it is a pure derivation from existing theorems.

## 7. Edge factorization attempt

For positive prime scales `a<b`, test and prove if valid the exact branch identity:

```text
term(b,rho)-term(a,rho)
 = term(a,rho) * ((b/a)^rho - 1)
```

and the mirror analogue.

All cpow multiplicativity/nonzero/positivity conditions must be proved.

Then instantiate it on the first and last edges of X.

This is intended to expose the exact dependence on:

```text
first prime ratio
last prime ratio
rho
mirror
common height phase
radial defect d
```

## 8. Search for the SECOND independent evaluation

Now test the existing corpus, not a new hypothesis:

```text
AV exact closed form
BG
Perron centered signatures
carrier holonomies
Tower radial factors
common Laurent/oriented residue datum
M^Z=M correctly interpreted
argument/lift only if it truly touches the same four-point object
```

For each attempted weld report:

```text
LEFT_OBJECT
RIGHT_OBJECT
EXACT_PROVENANCE
SAME_OBJECT = true/false
NEW_INFORMATION = true/false
RESULT = DERIVED / TYPE_MISMATCH / SAME_INFORMATION / UNDECIDED
```

Forbidden inferences:

```text
strict growth of vertex norms -> unequal complex increments
opposite grammar orientations -> reciprocal prime ratios
first return -> spectral return
same carrier singular datum -> equal holonomy
M^Z=M -> row-sensitive value equality
```

## 9. Closure attempt

If a genuinely independent second calculation of the C9 four-point datum is found, attempt explicit incompatibility under `hoff`.

If `hoff -> False` is found, do NOT proclaim RH. Immediately factor:

```text
closure_core(P1,...,Pn) : False
closure_inputs_from_offline(hoff) : P1 ∧ ... ∧ Pn
```

Then execute the full closure certification protocol, source replay, dependency DAG, vacuity audit, constructor/definition audit, automation rewrite, ablation and hostile audit.

If no contradiction is found:

```text
C9_RESULT = DERIVED_UNCONSUMED or UNDECIDED
NONCLOSURE_CERTIFIED = false
```

unless an exact full-premise nonclosure proof is actually produced.

## 10. Proactive source replay — first risk family

Independently of closure success, begin the formal-excellence replay of R4/AV.

Create an audit module that reconstructs at least the load-bearing AV statements needed by the current fully-aligned context from lower-level sources, without importing/using the final theorem being replayed or its descendants circularly.

At minimum classify and trace:

```text
nontrivialZeroResidueTerm_eq_coeff_mul_cpow
norm_reflectedResidueDifference_sq
ReflectedDifferenceEventuallyStrictOnPrimes producer
defectTailStrict used by FullyAlignedSameEventContext
```

If a full replay of eventual strictness is too large for one turn, complete the exact dependency DAG and replay the closed-form theorem first. Do not label the family replay-complete unless the exact load-bearing result is reconstructed.

## 11. Update audit records after successful root build

Update:

```text
docs/RH_TABLEAU_CERTIFICATION_SEMANTIQUE_LEAN_20260823.md
formalization/rh_gap_criterion/audit/rh_coverage_manifest.json
```

Only mark C9/trusted modules ROOT_CERTIFIED after the authoritative root build.

## 12. Final report

Return at least:

```text
START_HEAD
FINAL_HEAD
ROOT_FULL_BUILD
WORKTREE_CLEAN
SORRY
ADMIT
NEW_AXIOM
AXIOMS

TRUSTED_NATIVE_LAYER_COMPILED
TRUSTED_PRIMITIVE_BRIDGES
TRUSTED_SUPPORT_BRIDGES
TRUSTED_COUNT_BRIDGES
TRUSTED_R12_WRAPPER
TRUSTED_C8_WRAPPER

COMPARATOR_STATUS
NANODA_STATUS
INDEPENDENT_KERNEL_REPLAY_STATUS

C9_MODULE_COMPILED
C9_FOUR_POINT_VALID
C9_COMPLEX_CLOSED_FORM_STATUS
C9_EDGE_FACTORIZATION_STATUS
C9_INDEPENDENT_SECOND_EVALUATION_STATUS
C9_RESULT

AV_SOURCE_REPLAY_STATUS

LEAN_TERMINAL_DERIVATION_FOUND
CLOSURE_CERTIFIED
NONCLOSURE_CERTIFIED
RIEMANN_HYPOTHESIS_PROVED
```

Expected terminal flags remain false unless every required gate has actually passed.
