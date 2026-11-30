# CODEX results — finite semantic consequence / contradiction campaign

Date: 2026-08-24
Campaign: `RUN_DESCENT_CONSEQUENCE_CAMPAIGN_CODEX.md`
Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main`

## Exact flags

```text
HEAD_INITIAL = ee993eff472b6cad3d3918ff0d13e38b78845551
HEAD_FINAL = SELF_AFTER_PUSH (resolved to the commit containing this report; exact SHA is emitted by the required final git commands)
FILES_CHANGED = [research/semantic_descent_obstruction_20260824/CODEX_REPLAY_STDOUT.txt, research/semantic_descent_obstruction_20260824/RESULTS.json, research/semantic_descent_obstruction_20260824/run_consequence_experiments.py, research/semantic_descent_obstruction_20260824/CONSEQUENCE_RESULTS.json, research/semantic_descent_obstruction_20260824/CONTRADICTION_MATRIX_CODEX.md, research/semantic_descent_obstruction_20260824/CODEX_RESULTS.md]
EXPERIMENT_REPLAY = PASS_WITH_RECORDED_DISCREPANCIES
FULL_BUILD_IF_RUN = PASS (lake build RhGapCriterion; 9004 jobs)
D1_STATUS = ABSENT_FIRST_MISSING_TYPE = ReusableSemanticEdgeAction(pair, occurrence₁, occurrence₂, same PatternShape 1, common prime-forced calibration) independent of absolute position
D2_STATUS = REFUTED_BY_EXISTING_COUNTERMODEL
D3_STATUS = TARGET_STRENGTH_SOCKET
D4_STATUS = ABSENT_FIRST_MISSING_TYPE = OrderedMirrorPrimeOrientationIncidence(ordered rho/rho*, raw sourceRowDifference, tau15/tau51, same first return, common calibration)
D5_STATUS = REFUTED_BY_EXISTING_COUNTERMODEL
RAW_ORIENTATION_LOSS_POINT = RowContributionDefect: sourceRowDifference rho sigma n k is replaced by the symmetric predicate zeroPrimeStepContribution rho n k != zeroPrimeStepContribution sigma n k
FULL_GRAMMAR_ABSORPTION_POINT = CompleteGrammarBlock.positions/globalDensityTheta retain absolute occurrence scale, and TransformedZeroGrammarVertex.character plus canonicalCarrier.edgeCocycle retain the M semidirect kappa coordinate
GAUGE_ABSORPTION_POINT = kappa_d(n)=h(n)/h(n+1) with h(n)=p(n)^d; an index-dependent vertex gauge trivializes every radial edge, while a block-dependent diagonal gauge trivializes each block separately
CONTRADICTION_FOUND = false
CONTRADICTION_COUNT = 0
CONTRADICTION_NAMES = []
SMALLEST_MISSING_LAWS = [PrimeForcedCommonOrientationCalibration independent of rho/d/block, OrderedMirrorPrimeOrientationIncidence on the same first return, non-target FirstReturnEndpointActionComparison, DistinctSupportZeroEdgePrimeAdmissibility without rank matching]
TARGET_STRENGTH_REJECTIONS = [MirrorBranchCoincidence, ActualGrammarReversalNaturality, TwoBaseReflectedLaurentEqualityAt, ReflectedChangeFamilyCompatibility, CapturePreservesIntruderDefect, Q5 two-orientation compatibility, direct BlockCrossOperator oriented fidelity, zeroGap=primeGap, exact enriched return under primitive return, exact inverse endpoint action cancellation]
GENERIC_CONTROL_REJECTIONS = [maintain-edge nonidentity, repeated-label occurrence dependence, primitive-return enriched nonreturn, raw complex row inequality, two-base cross-ratio detection, same-state calibration, index-dependent coboundary gauge, mirror reciprocity/product/involution]
RH_PROVED=false
```

`HEAD_FINAL` is necessarily self-referential inside a committed report.  `SELF_AFTER_PUSH`
means the final `main` commit containing this file; the post-push `git rev-parse HEAD` value is
the authoritative resolution and is included verbatim in the final handoff.

## Bootstrap and scope

The worktree was clean before synchronization.  `main` was fast-forwarded from
`a014cb39` to:

```text
ee993eff472b6cad3d3918ff0d13e38b78845551
```

This is exactly the required base commit.  The five master documents were read in authority
order and were not modified.  The separate prompt
`research/tower_iteration_consequence_20260824/RUN_MILLION_TOWER_CONSEQUENCES_CODEX.md`
was not executed.

No external web source, new terminal Lean theorem, `sorry`, `admit`, project axiom, rank
matching, `zeroGap = primeGap`, or OFF/ON-detector-to-contradiction conversion was used.

## Phase A — exact replay

Command executed verbatim:

```bash
python3 research/semantic_descent_obstruction_20260824/run_descent_experiments.py \
  > research/semantic_descent_obstruction_20260824/CODEX_REPLAY_STDOUT.txt
```

Execution status: `PASS`.

The generated `RESULTS.json` and `CODEX_REPLAY_STDOUT.txt` are byte-identical:

```text
sha256 = f30ea8f94f6edcc2d5698d859a1dcf7228dbcad756a5e1ca12e5bd55fe62c511
```

The generated result is not byte-identical to the committed pre-replay snapshot.  Exact
discrepancy classes, retained without tuning:

1. The script's `indent=2` expands compact snapshot objects into multiline JSON.
2. The script emits all six `E5_state_return_holonomy.runs`; the committed snapshot contained
   only `destructive_control` in E5.
3. Several E2 floating values differ by the final binary-to-decimal digit, for example
   `1.0950633631065882e-07` versus `1.0950633631065883e-07` and
   `0.057950403514331095` versus `0.057950403514331096`.
4. The `M ⋉ kappa` character is serialized as JSON `\u22c9` in the generated file.

The replay-generated `RESULTS.json` is retained as an exact mission output rather than edited
back to the expected snapshot.

## Phase B — theorem inventory on the same event

Legend: `Y` yes, `N` no, `P` partial/only while bundled, `NA` not applicable.  “Index gauge”
means a gauge allowed to vary with the prime vertex; “global gauge” is one constant diagonal
gauge across all compared blocks.

| THEOREM | TYPE | SAME_PAIR? | SAME_BLOCK? | KEEPS_DISTINCT_SUPPORT? | KEEPS_ROW_ORDER? | KEEPS_COMPLEX_SIGN/PHASE? | KEEPS_SIGNED_d? | KEEPS_BASE/INDEX? | GAUGE_INVARIANT_UNDER_CONSTANT_GLOBAL_GAUGE? | ERASED_BY_INDEX_DEPENDENT_GAUGE? | PRIME_FORCED? | TRUE_FOR_GENERIC_INCREASING_SCALES? | TRUE_FOR_GENERIC_COMPLEX_ROWS? | TARGET_STRENGTH? | CLASS = STRUCTURAL / TRANSPORT / DISCRIMINANT / EXCLUSION |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `offLineMirrorTroubleCase_exists` (`SemanticProofSpine`) | true OFF zero → `OffLineMirrorTroubleCase T` | Y | Y | Y | P | P | Y | Y | P | Y for radial edge | N | N | N | N | STRUCTURAL |
| `mirrorBranchCoincidence_iff_critical` (`SemanticProofSpine`) | `P.operator 0 1 = P.operator 1 0 ↔ Re(P.zero)=1/2` | Y | Y | P | Y | radial real entries | Y | Y | N | Y | N | Y | Y | Y | EXCLUSION socket |
| `rows_are_exact_mirror_pair` (`SemanticMirrorPairPrimeWeld`) | exact left/right cells = `rho/rho*`, distinct indices | Y | Y | Y | Y | NA | P | Y | NA | N | N | N | N | N | STRUCTURAL |
| `samePrimeLabels_differentSourceEntries` (`SemanticMirrorPairPrimeWeld`) | same prime labels, unequal source entries | Y | Y | Y | P | N: only `!=` | N: unsigned defect | Y | NA | N | Y at selected prime column | Y for generic rows | Y | N | DISCRIMINANT |
| `collectivePrimeBridge` (`SemanticMirrorPairPrimeWeld`) | `tsum` of all row steps = prime-side column difference | N after sum | Y | N | N | P aggregate | N | Y | NA | NA | Y | N | N | N | TRANSPORT/SMOOTHING |
| `PairAssemblyWindowCoverage` (`SemanticPairAssemblyWindow`) | same start, first-edge defect, unique central prime | Y | Y | P | N via defect | N | N | Y | NA | N | Y | N | N | N | STRUCTURAL |
| `zero_prime_patternFamilyAt_eq` / hierarchy transport (`SemanticGrammarHierarchy`) | reconstructed hierarchy = canonical prime hierarchy | N | Y | N | pattern order only | N | N | P | Y | Y | Y | N | N | N | TRANSPORT |
| `fullNonterminalSemanticAlignment_holds` (`SemanticFullAlignment`) | bundle of pair, zero gap, defect, grammar, pivot, radial separation | Y | Y | Y | P | N in defect projection | Y in parallel radial field | Y | P | Y | P | N | N | N | STRUCTURAL/TRANSPORT |
| `FullyAlignedSameEventContext.oppositeEndpointOrientations` | endpoint transforms are `tau15/tau51` in opposite order | Y in context | Y | Y in context | prime order only | N | N | Y | NA | N | Y | N | N | N | STRUCTURAL |
| `endpointRowDefects` (`FullyAlignedSameEventContext`) | defects at both endpoints of one first return | Y | Y | Y | N: `!=` | N | N | Y | NA | N | Y | generic row inequality possible | Y | N | DISCRIMINANT |
| `liftedMemberDoesNotReturn` (`FullyAlignedSameEventContext`) | primitive return and OFF → unequal carrier norms | Y | Y | P | N | N | N: magnitude only | Y | N | Y | P | Y | Y | N | DISCRIMINANT |
| `capture_primeSide_eq_M/MZ` (`FullyAlignedSameEventContext`) | full zero capture reconstructs canonical grammar | Y in context | Y | zero capture yes; prime projection no | zero list kept only in parallel | N | N | Y | NA | N | Y | N | N | N | TRANSPORT |
| `commonOrientedSingularDatum` (`FullyAlignedRigidityClosure`) | mirror/direct `carrierOrientedResidue` equal and nonzero | Y | Y in context | multiplicity only | orientation names only | N | N | N | Y trivially | N | zero-specific multiplicity | N | N | N | STRUCTURAL |
| `MZ_eq_M_same_prime_block` (`FullyAlignedRigidityClosure`) | exact grammar equality on the first-return block | Y only in ambient context | Y | N | grammar order only | N | N | Y | Y | Y | Y | N | N | N | TRANSPORT |
| `GrammarRigid` / `prime_completeGrammarBlock_rigid` (`Round26AN`) | five exact prime grammar laws on `CompleteGrammarBlock` | N | Y | N | transition order | N | N | Y | Y | Y | Y | N | N | N | STRUCTURAL |
| `zero_completeGrammarBlock_eq_prime_completeGrammarBlock` (`ZeroPrimeCompleteGrammarBridge`) | equality of all 13 grammar fields | N | Y | N | grammar order only | N | N | Y | Y | Y | Y | N | N | N | TRANSPORT |
| `offline_member_leaves_complete_grammar_unchanged` (`Round26B4CompleteGrammarOfflineBlindness`) | OFF premise leaves the full grammar unchanged | OFF member ignored | Y | N | grammar order only | N | N | Y | Y | Y | Y | N | N | N | STRUCTURAL countermodel |
| `T_increment_not_mod6_projection_function` (`Basic`, whole-repository D1 audit) | two same mod-6 occurrences have different exact increments | N | two edges | N | occurrence order | real sign yes | NA | Y | N | N | Y | related generic controls | NA | N | DISCRIMINANT/countermodel |
| `transformedZeroScaleCocycle_comp` (`Round26EP`) | exact multiplicative cocycle on three scales | one `rho` | path | N | oriented path | Y | Y | endpoints | N | Y | N | Y | Y | N | TRANSPORT |
| `CanonicalTrueZeroTransformedGrammarCarrier` / `canonicalCarrier` (`Round26EX`, `Round26EZ`) | data bundle with source, pair, state, signed transition, character, edge cocycle | Y | any queried block | Y | Y | Y | Y | Y | N | Y for radial cocycle | zero type required | algebraic projections generic | N | N | TRANSPORT/BUNDLE |
| `prod_transformedZeroEdgeCocycle_Ico` (`Round26EX`) | product of edges = endpoint scale cocycle | one member | Y | P | path orientation | Y | Y | endpoints only | N | Y | N | Y | Y | N | TRANSPORT |
| `blockCrossOperator_eq_radial` (`Round27B`) | normalized operator = ordered matrix `[0,R^-d;R^d,0]` | implicit mirror pair | Y | P | Y in entries | N: common height phase removed | Y | Y | N | Y | N | Y | Y | N | DISCRIMINANT/TRANSPORT |
| `blockCrossOperator_offdiag_product_eq_one` / square identities (`Round27B`) | product and involution equal one for all `d` | implicit pair | Y | P | N after product/square | N | N | P | Y | already erased | N | Y | Y | N | STRUCTURAL/SMOOTHING |
| `blockCrossOperator_orientedFidelity_iff_critical` (`Round27B`) | equality of ordered entries iff critical | implicit pair | Y | P | Y | phase already removed | Y | Y | N | Y | N | Y | Y | Y | EXCLUSION socket |
| `residue_orientedTau15_eq_tau51` (`Round26FD`) | oriented continuation residues equal on a right-half zero | one zero | N | N | orientation labels only | N | N | N | Y | N | analytic zero-side | N | N | N for carrier d | STRUCTURAL |
| `carrierBaseLaurentDatum_ratio_eq_blockHolonomy` (`Round26FD`, `Round26FE`) | ratio of realized Laurent data = carrier holonomy | one member | Y | P | edge direction | Y before reflection quotient | Y | Y | Y for common scalar | Y | zero-side analytic weld | Y algebraically | Y | N | TRANSPORT |
| `carrierBaseLaurentDatum_reflection_ratio_exact` (`Round26FJ`) | reflected/direct ratio = source ratio × `|character|²` | Y | one base | P | reflected/direct order | N: phase removed | Y but source-confounded | Y | N at one base | Y | zero-side | Y | Y | N | TRANSPORT/DISCRIMINANT |
| `canonical_tau51_tau15_reflected_blockHolonomy_relation` (`Round26FJ`) | pivot incidences compose with reciprocal-conjugate reflection | Y | fixed `[2,4)` | P | transition order | Y | Y | Y | P | Y | actual primes 5,7,11 | Y on analogous scales | Y | N | TRANSPORT |
| `TwoBaseReflectedLaurentEqualityAt` and `_iff_critical` (`Round27G`) | equality of reflected ratios at bases 2 and 4 iff critical | Y | two bases | P | reflected/direct order | N | Y | Y | Y | N for cross-ratio | bases are genuine primes | Y for distinct positive bases | Y | Y | EXCLUSION socket |
| `actualMirrorNaturality` (`ActualGrammarReversalNaturality`) | `S*T_d = T_-d*S` | Y | Y | P | Y | radial only | Y | Y | covariance under common basis | Y | N | Y | Y | N | TRANSPORT |
| `actualGrammarReversalNaturality_iff_critical` | internal `S*T_d=T_d*S` iff critical | Y | Y | P | Y | radial only | Y | Y | N | Y | N | Y | Y | Y | EXCLUSION socket |
| `sourceRowDifference` / `sourceRowDifference_reflect_eq_reflectedDifference_step` (`Round27K` plus first-return four-point audit) | ordered complex row difference = exact reflected Perron step | Y | one edge | Y through arguments | Y | Y | Y implicitly | Y | NA | N | prime scales used | Y | Y | N | DISCRIMINANT/TRANSPORT |
| `RowContributionDefect` (`Round26B4ConstellationCollisionRigidity`) | `zeroPrimeStepContribution rho != ... sigma` | pair arguments | one edge | Y | N semantically symmetric | N | N | Y | NA | N | N by type alone | Y | Y | N | DISCRIMINANT projection |
| `OrderedPositiveMirrorPairWitness.prefixSteps_exact` (`Round27J`) | successive ordered prefix differences recover exact row entries | Y | one edge | Y | Y | Y | Y implicitly | Y | NA | N | N | Y | Y | N | TRANSPORT/LOSSLESS |
| `mixedRowColumnCurl_eq_rowDifference_sub` (`Round27K`) | curl = difference of adjacent ordered row differences | Y | two adjacent edges | Y | Y | Y | Y implicitly | Y | NA | N | N | Y | Y | N | TRANSPORT |
| `firstReturnGrammarSupport` (`FullyAlignedFirstReturnGrammarSupport`) | weights are `(w,0,...,0,-w)` on exact first return | Y in context | Y | P | endpoint order | real sign only | N | Y | NA | N | Y | two-state generic grammar | NA | N | STRUCTURAL |
| `firstReturnTotalCurl_eq_endpointDifference` and Perron closed form | exact raw endpoint difference/four-point formula | Y | Y | Y | Y | Y | Y implicitly | Y | NA | N | prime bases | algebraic telescope generic | Y | N | TRANSPORT/DISCRIMINANT |
| `reflectedDifferenceEventuallyStrictOnPrimes_proved` (`Round26AV`) | OFF → eventually increasing norm on prime scales | Y | moving edges | Y | N | N | N: absolute radial separation | Y | N | N | primes only used as increasing unbounded scales | Y | N | N | DISCRIMINANT |
| `ReflectedChangeFamilyCompatibility` and `_iff_RH` (`Round26AU/AV`) | no row defect on a change family iff RH after proved eventuality | Y | one edge | Y | N | N | N | Y | NA | N | intended prime-side | N | N | Y | EXCLUSION socket |
| `CapturePreservesIntruderDefect` and `_iff_critical_line` (whole-repository audit) | zero-gap defect maps to captured prime-gap defect iff bounded critical line | constellation | capture block | Y at input, not output | N | N | N | two disjoint index types | NA | NA | prime positivity at output | N | N | Y | EXCLUSION socket |

### Inventory conclusion

The requested files contain structural bundles, exact transports, discriminants, and terminal
sockets.  None contains an independently proved exclusion B on the same raw ordered object.
The whole-repository search additionally found the integrated first-return curl chain and the
explicit capture/intruder no-go; neither supplies B.

## Phase C — D1 to D5

### D1 — occurrence-independent action

```text
D1 audit verdict: ABSENT_FIRST_MISSING_TYPE = ReusableSemanticEdgeAction(
  pair,
  occurrence_1,
  occurrence_2,
  same PatternShape 1,
  common prime-forced calibration
) independent of absolute position
```

`Transform6` is too small: `T_increment_not_mod6_projection_function` and the exact prime
ratio census exhibit distinct actions at equal labels.  `CompleteGrammarBlock` is too large
for reuse because `positions`, exact gaps, ranks and `globalDensityTheta` retain occurrence.
No intermediate reusable semantic-edge type with a canonical common action exists.

### D2 — return-value descent

`D2 audit verdict: REFUTED_BY_EXISTING_COUNTERMODEL`.

`grammatical_return_does_not_decide_loop` constructs both outcomes on the same grammatical
return type.  `grammatical_return_is_not_transport_return` and
`FullyAlignedSameEventContext.liftedMemberDoesNotReturn` prove that OFF explicitly prevents
the enriched carrier norm from returning.  The control `q(n)=1000+n` shows this is not
prime-specific.

### D3 — inverse-edge descent

`D3 audit verdict: TARGET_STRENGTH_SOCKET`.

The exact first return has opposite endpoint labels and unequal endpoint ratios.  For the
normalized radial actions, inverse cancellation would require

```text
d * (log r_start - log r_last) = 0.
```

Unique factorization gives `r_start != r_last`, so the proposed cancellation forces `d=0`.
`canonical_tau51_tau15_reflected_blockHolonomy_relation` proves only reciprocal-conjugate
reflection covariance.  `ActualGrammarReversalNaturality` was not used as a producer.

### D4 — cross-layer orientation compatibility

```text
D4 audit verdict: ABSENT_FIRST_MISSING_TYPE = OrderedMirrorPrimeOrientationIncidence(
  ordered rho/rho*,
  raw sourceRowDifference,
  tau15/tau51,
  same first return,
  common calibration
)
```

The repository separately proves the fixed ordered mirror rows and the opposite endpoint
prime orientations.  It has no theorem or data type specifying how the ordered complex row
difference transforms under `tau15` versus `tau51`.  `RowContributionDefect` cannot fill the
gap because it is symmetric.

### D5 — enriched-to-canonical descent

`D5 audit verdict: REFUTED_BY_EXISTING_COUNTERMODEL`.

Descent to `Transform6`/family fails on repeated prime occurrences.  Primitive return does not
imply enriched return.  The full grammar legitimately retains absolute positions, and the
actual zero-side object is `M ⋉ kappa`, with `character`/`edgeCocycle` retaining the scale.
Thus a trivial factorization through the full absolute block is not the desired canonical
quotient, while the desired quotient that forgets `kappa` is false OFF.

## Phase D — raw orientation audit

| stage | raw information retained | first loss introduced |
|---|---|---|
| fixed `orderedPositiveRepresentatives` mirror pair | distinct support, exact members, same height, `(Im,Re)` row order | none |
| `zeroPrimeStepContribution rho n k` | member identity, full complex value, exact prime edge `n+k -> n+k+1` | mirror pairing is external unless bundled |
| `sourceRowDifference rho sigma n k` | ordered rows, complex sign and phase, exact base/edge, signed `d` through row order | none for the active discriminant |
| `RowContributionDefect rho sigma n k` | only whether the two entries differ | **loses row orientation, complex sign, complex phase, and signed `d`** |
| `grammarVoiceStep` | on change edges, multiplication by `w=±1` is invertible and keeps the raw complex value | on maintain edges `w=0`, the row signal is totally erased |
| `grammarVoiceRow` | ordered row identity and a weighted aggregate | sums columns and loses individual base/edge provenance; cancellation becomes possible |
| ordered prefix steps | exact row entry recovered by a left inverse | none; this is the lossless parallel route |
| `mixedRowColumnCurl` | row order, sign, phase, two adjacent bases | loses the common additive level of the two row differences; telescoping loses interior values |
| first/last endpoint defect package | same pair and exact first-return endpoints | the commonly exported package keeps `!=`, not the two raw complex values; raw curl theorems remain available in parallel |
| `BlockCrossOperator` branch | ordered entries, selected block, signed `d` | removes common height phase and source/Perron amplitude; product/square/trace/determinant/spectrum then erase `d` |
| one-base reflected Laurent ratio | base, reflected/direct order, `d` mixed with common source ratio | complex height phase is gone; `d` is source-confounded |
| two-base cross ratio | signed `d`, two bases, global-gauge invariance | source, gamma phase, and individual row amplitudes are intentionally cancelled |

First losses by requested field:

```text
row order    -> RowContributionDefect
complex sign -> RowContributionDefect
complex phase -> RowContributionDefect (and independently common-height normalization in BlockCrossOperator)
signed d     -> RowContributionDefect if only the predicate is consumed; operator product/square/trace/det/spectrum on the radial branch
base provenance -> grammarVoiceRow column summation; toBlockHolonomy also telescopes internal edges while retaining endpoints
```

The C6 ablation at edge `5 -> 7` verifies exactly:

```text
raw(-d, same row convention) = -raw(d)
raw(d, rows swapped)         = -raw(d)
raw(-d, rows swapped)        =  raw(d)
RowContributionDefect        = true in all three OFF presentations.
```

## Phase E — consequence experiments and hostile controls

Raw output:

```text
research/semantic_descent_obstruction_20260824/CONSEQUENCE_RESULTS.json
sha256 = 64ccac913a19181724f8f19a2348a4f91f027424083bb99ec1310bd9f1be0066
```

Scope:

```text
primes                         = 200000
last prime                     = 2750159
prime edges                    = 199997
exact first returns            = 115139
d                              = 0, 1e-6, 1e-3, 1e-2, 1e-1, 0.25, 0.49
endpoint equal-ratio returns   = 0
same-orientation endpoint pair = 0
```

Required controls executed:

1. ON `d=0`.
2. All six requested positive OFF values.
3. `d -> -d`, row swap, and combined flip+swap on the raw complex value.
4. Constant-ratio geometric sequence.
5. Arbitrary strictly increasing integers `q(n)=1000+n`.
6. Ratio rotation within identical `Transform6` label classes, preserving label counts.
7. Exact first returns delimited by consecutive change edges.
8. The same ordered mirror pair at both opposite endpoint orientations.
9. One constant global gauge, per-block gauges, and the exact index gauge
   `h(n)=p(n)^d`.
10. Full occurrence keys/`CompleteGrammarBlock` scale versus the four-label quotient.

Consequence verdicts:

| consequence | result | hostile classification |
|---|---|---|
| C1 maintain/state-loop nonidentity | all 84,857 maintain edges are nonidentity for every tested `d != 0`; ON all identity | survives arbitrary increasing scales: `DETECTOR_GENERIC` |
| C2 repeated label occurrence dependence | every occurrence within every label has a distinct exact ratio; all 199,997 reassigned actions change under within-label rotation | geometric constant ratio defeats the obstruction; not an alphabet law |
| C3 inverse endpoint cancellation | 0/115,139 OFF cancellations; all endpoint labels opposite | no independent inverse-action law; proposed equality is target-strength |
| C4 primitive return/enriched return | primitive return 115,139/115,139; enriched return 0 OFF, all ON | arbitrary increasing control reproduces it |
| C5 fixed rows/opposite orientations | 115,139/115,139 exact events | missing typed orientation-incidence law |
| C6 raw difference | nonzero OFF; exact sign reversal under both row swap and `d` flip | 3/3 generic complex row pairs also nonzero; predicate is generic |
| C7 two-base cross ratio | equals 1 only ON; invariant under one global gauge | distinct generic geometric ratios also retain `d`; no prime-side exclusion |
| C8 zero-gap link | no exact link found without rank matching | repository types keep zero and prime indices disjoint |

No experiment is used as a universal premise.

## Phase F/G — contradiction verdict

The concrete matrix is in `CONTRADICTION_MATRIX_CODEX.md`.

No contradiction was found; the contradiction count is zero and the name list is empty.

No `PAPER_CONTRADICTION_CANDIDATE.md` was created because Phase G is conditional on finding a
real contradiction.

## Smallest missing types/laws

The smallest non-target prerequisite is not an equality forcing `d=0`.  It is a common-basis
and incidence layer that lets the raw ordered pair datum be compared at two genuine prime
occurrences without local recalibration:

1. `PrimeForcedCommonOrientationCalibration`: one calibration derived from the prime object,
   independent of `rho`, `d`, and the selected block.
2. `OrderedMirrorPrimeOrientationIncidence`: a typed map relating ordered
   `sourceRowDifference` to `tau15/tau51` on the same first return.
3. `FirstReturnEndpointActionComparison`: a prime-derived constraint weaker than exact
   equality or inverse cancellation.
4. `DistinctSupportZeroEdgePrimeAdmissibility`: a law consuming two distinct zero endpoints
   and exact zero progression without rank matching or `zeroGap=primeGap`.

Only after such a nonterminal type exists can an incompatible law B be meaningfully searched
for.  Exact enriched return, inverse cancellation, internal naturality, two-base equality, or
direct defect preservation are already target-strength and are rejected.

## Phase H — existing-code certification

Command:

```bash
cd formalization/rh_gap_criterion
lake build RhGapCriterion
```

Result:

The full build passed: `Build completed successfully (9004 jobs).`

No Lean source was modified.  The build's printed axiom dependencies for audited theorems are
the allowed set:

```text
[propext, Classical.choice, Quot.sound]
```

This certifies the compiled types only.  It does not certify a scientific contradiction or
RH.
