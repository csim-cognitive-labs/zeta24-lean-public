# CODEX — MILLION-FLOOR TOWER CONSEQUENCE / ANTI-SMOOTHING CAMPAIGN

## Scope

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only.

This mission does NOT replace or weaken the active finite semantic contradiction campaign. It is an additional controlled experiment requested after re-auditing the historical multi-level tower work.

The historical Tour 10CX tested the tower power law only for `m = 1..5` in `research/tour10cx_prime_zero_tower_bridge_20260814/radial_compat_experiment.py`, then classified R1..R6 as holding OFF. Later Round26ED proved exact prime-power amplification and explicitly recorded geometric amplification in `m` inside `case_off_line`.

The purpose here is NOT to rediscover that amplification. The purpose is to detect its CONSEQUENCES while preventing reciprocal/matrix/pair smoothing from hiding them.

## Bootstrap

```bash
git fetch origin
git checkout main
git pull --ff-only origin main
git status --short
git rev-parse HEAD
```

Refuse destructive reset. If the tree is dirty, report it and preserve user work.

Read first:

```text
research/tour10cx_prime_zero_tower_bridge_20260814/MULTI_LEVEL_TOWER_AUDIT.md
research/tour10cx_prime_zero_tower_bridge_20260814/radial_compat_experiment.py
research/tour10dj_integrated_transport_20260816/PREUVES_PAR_INDICATEUR_10DJ.md
formalization/rh_gap_criterion/RhGapCriterion/Round26DHTowerSpectralCharacter.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26DGTowerPairingInvariance.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26EDTrueZeroFullRigidityIntegration.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27BSelectedPrimeBlock.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27FField33ProducerAudit.lean
research/semantic_descent_obstruction_20260824/ORIENTED_COBOUNDARY_BREAK.md
research/semantic_descent_obstruction_20260824/PATTERN_OCCURRENCE_LIFT_RESULTS.md
```

## Critical distinction — DO NOT CONFLATE THESE THREE OPERATIONS

Audit three mathematically different processes separately.

### A. Harmonic-floor meeting-point dilation

```text
rho -> rho/m
u -> m*u
```

At the matching meeting point the repository proves exact cancellation:

```text
(rho/m) * (m log p) = rho log p
```

This is `towerPairing_invariant` / `towerMode_at_scaled_argument`. This process is expected to be informationally inert. It is a CONTROL, not the amplification experiment.

### B. Same true-zero branch transported to prime-power level

Keep the SAME `rho` and evaluate at `p^m` / iterate the same oriented character:

```text
q(P,rho)^m = q(P^m,rho)
|q(P,rho)^m| = P^(-m d)
d = Re(rho)-1/2
```

This is `towerCharacter_pow_base`, `norm_towerCharacter_pow`, `trueZeroLevelReturn`, `norm_trueZeroLevelReturn` and the prime-power weld in Round26ED. THIS is the historical geometric amplification to extend to `m=10^3,10^4,10^5,10^6`.

### C. Powers of the packaged reflected cross matrix

The repository proves:

```text
(BlockCrossOperator B rho)^2 = I
```

for EVERY `rho`, including OFF. Therefore matrix powering alternates `I,T,I,T,...` and can hide the branchwise exponential separation by swapping/reciprocating the branches. Treat this as a possible ANTI-SMOOTHING FAILURE MODE. Do NOT use `T^m` as a surrogate for process B.

Explicitly compare B and C and state why they are not the same iteration.

## Hard prohibitions

- no claim that numerical overflow/underflow is a mathematical contradiction;
- no use of `BlockCrossOperator^m` as the primary detector;
- no collapsing the ordered pair `(rho, reflectConjZero rho)` to product, energy, norm-sum, determinant, or `!=` before raw branch consequences are recorded;
- no `tsum`/global zero-sum cancellation as the first analysis layer;
- no `REST can absorb it` verdict until the RAW finite/local consequence has been fully traced;
- no assumption of boundedness, unitary transport, oriented fidelity, RH, criticality, or source equality;
- no terminal Lean theorem;
- no fake off-line zeta zero claim: OFF rows are hypothetical/synthetic controls under the contradiction scenario;
- no declaring `q^m` to be independent constraints: the historical rank-1 result remains valid. We are studying CONSEQUENCES, not rank.

## Experiment grid

Use log-space and arbitrary precision. Never rely on ordinary floating-point values once magnitudes exceed safe range.

Required iteration/floor values:

```text
m = 1,2,5,10,100,1000,10000,100000,1000000
```

Required signed defects:

```text
d = 0,
    +/-1e-6,
    +/-1e-4,
    +/-1e-3,
    +/-1e-2,
    +/-1e-1,
    +/-0.25,
    +/-0.49
```

Required bases / real prime data:

```text
P = 5,7,11
canonical block 5 -> 11
actual adjacent prime ratios from the repository
actual first-return endpoint ratios from the semantic assembly objects where available
```

Use at least the first 200,000 primes for occurrence/return statistics if runtime permits; no more than 30 minutes per individual experiment.

## Raw ordered observables — record BEFORE any projection

For every `(P,d,m)` record in log-space:

```text
log10 |q(P,rho)^m|                 = -m*d*log10(P)
log10 |q(P,rho*)^m|                = +m*d*log10(P)
log10 branch_ratio                 = 2*m*d*log10(P) with signed orientation retained
ordered_pair = (direct, reflected)  # NEVER sorted
condition_number_of_ordered_diagonal_pair = P^(2*m*|d|)
phase_direct
phase_reflected
phase_difference
```

Also record:

```text
centeredTrueZeroRow at p^m
trueZeroLevelReturn
raw sourceRowDifference where a direct bridge exists
raw endpoint oriented coboundary on an exact first return
```

Do not replace these with a symmetric scalar until after the raw table is saved.

## Anti-smoothing ablations

For each raw observable produce side-by-side results after the following projections:

```text
A0 raw ordered pair
A1 swap rows
A2 absolute values only
A3 product of reciprocal branches
A4 sum of reciprocal moduli / energy
A5 determinant
A6 BlockCrossOperator packaging
A7 BlockCrossOperator^m
A8 quotient direct/reflected
A9 logarithm of ordered magnitudes
```

For each projection state exactly which of these are lost:

```text
branch identity
row order
sign(d)
exponential scale
phase
base provenance
iteration count m
```

The key test is whether an earlier historical conclusion "nothing upstream breaks" was obtained only after passing through A3-A7.

## Consequence tests

### T1 — reciprocal branch separation

Determine exact growth/decay thresholds. For each `d`, find the smallest `m` such that the ordered branch ratio exceeds:

```text
10^3, 10^6, 10^12, 10^100, 10^1000
```

Do not call this contradiction. Trace where the semantic structures still admit it.

### T2 — polynomial prime-power weights versus exponential branch scale

At `p^m`, audit the exact already-proved facts:

```text
vonMangoldt(p^m) = log p
primePowerWeight(p^m) = 1/m
log(p^m) * primePowerWeight(p^m) = log p
```

Compare these polynomial/constant arithmetic weights to the RAW memberwise factor `P^(+/-m d)`.

Question: is there any EXISTING finite/local theorem saying the same memberwise carrier must be bounded by, equal to, or naturally scaled by those arithmetic weights? If yes, test for contradiction. If no, state the exact missing type. Do not jump immediately to global zero compensation.

### T3 — first-return oriented coboundary under iteration

For an exact first return with endpoint edge ratios `r_s != r_l`, evaluate separately:

```text
Omega_direct(m,d)    = +/- (r_s^(-m d) - r_l^(-m d))
Omega_reflected(m,d) = +/- (r_s^(+m d) - r_l^(+m d))
```

Preserve signs/orientation and endpoint identity.

Determine whether one branch collapses while the other explodes, whether the ordered pair crosses any existing exact return law, and which projection makes the effect disappear.

### T4 — cross-matrix smoothing diagnosis

Prove/verify numerically and by theorem reference:

```text
T = [[0,R^-d],[R^d,0]]
T^2 = I
```

Then compare to the branch-preserving diagonal iteration:

```text
D = diag(R^-d,R^d)
D^m = diag(R^(-md),R^(md))
```

Audit whether any historical experiment used the cross swapping operator when the semantic process actually required preserving member identity. Do not accuse prior work without file/theorem evidence.

### T5 — boundedness / compactness / admissibility search

Search the whole repository for independently proved laws on the SAME raw carrier implying any of:

```text
uniform boundedness in m
compact range
unit modulus
bounded condition number
finite-state value recurrence
return of raw memberwise value
equal endpoint action
```

Classify each as:

```text
INDEPENDENTLY_PROVED
CRITICAL_ONLY_CONSEQUENCE
TARGET_STRENGTH_SOCKET
GENERIC_IDENTITY
ABSENT
```

Only `INDEPENDENTLY_PROVED` can produce a contradiction with OFF amplification.

### T6 — finite-state grammar versus unbounded ordered carrier

The grammar support/labels are finite/recurrent while the ordered radial pair may acquire arbitrarily large condition number OFF.

Do NOT infer a contradiction from finite labels alone. Search specifically for an existing theorem that the member-sensitive action FACTORS THROUGH a finite/recurrent semantic state. If absent, identify the exact scale/index coordinate that absorbs the divergence.

### T7 — same PatternShape, high-m iterate

Reuse the proven/recorded occurrence fact that the same exact `PatternShape` can occur at different absolute prime locations with different block ratios. Raise the calibrated raw branch action to `m` and measure how rapidly the actions of two occurrences separate.

Ask whether `PatternShape` identity plus any existing naturality law forces their actions to agree. If not, classify the absolute scale as the absorber.

## Hostile controls

Required:

1. `d=0` ON control.
2. `d -> -d` with fixed row order.
3. swap rows without changing d.
4. arbitrary generic complex point with same d/gamma.
5. arbitrary positive non-prime base.
6. geometric scale sequence.
7. harmonic-floor process A (`rho/m` with `p^m`) to confirm exact no-amplification at matched meeting points.
8. cross-matrix process C to show involutive smoothing.
9. ordered diagonal/branch process B to show actual prime-power amplification.
10. log-space computation versus direct high-precision computation for small m as a consistency check.

## Contradiction standard

A candidate may be called `CONTRADICTION` only if:

```text
OFF consequence A
AND
independently proved law B on the SAME ordered/raw object
AND
A and B are logically incompatible
AND
B is not equivalent to criticality/RH and not a definition that erased d
```

Otherwise report exactly where the large-m effect is absorbed.

## Deliverables

Create:

```text
research/tower_iteration_consequence_20260824/run_million_tower_consequences.py
research/tower_iteration_consequence_20260824/RESULTS.json
research/tower_iteration_consequence_20260824/RAW_ORDERED_BRANCH_TABLE.csv
research/tower_iteration_consequence_20260824/ANTI_SMOOTHING_ABLATION.md
research/tower_iteration_consequence_20260824/CONSEQUENCE_MATRIX.md
research/tower_iteration_consequence_20260824/CODEX_RESULTS.md
```

`CODEX_RESULTS.md` must contain exact flags:

```text
HEAD_INITIAL
HEAD_FINAL
FILES_CHANGED
HISTORICAL_M_MAX
NEW_M_MAX
PROCESS_A_MEETING_POINT_INERT
PROCESS_B_BRANCH_AMPLIFICATION_CONFIRMED
PROCESS_C_CROSS_MATRIX_INVOLUTION_CONFIRMED
CROSS_MATRIX_POWER_IS_VALID_SURROGATE_FOR_BRANCH_ITERATION
FIRST_ANTI_SMOOTHING_LOSS_POINT
MAX_LOG10_BRANCH_RATIO_BY_D
FIRST_M_FOR_RATIO_1E100_BY_D
PRIME_POWER_WEIGHT_CONSEQUENCE
FIRST_RETURN_ORIENTED_ITERATION_CONSEQUENCE
INDEPENDENT_BOUNDEDNESS_LAW_FOUND
FINITE_STATE_FACTORISATION_LAW_FOUND
CONTRADICTION_FOUND
CONTRADICTION_COUNT
CONTRADICTION_NAMES
SMALLEST_MISSING_LAWS
TARGET_STRENGTH_REJECTIONS
GENERIC_CONTROL_REJECTIONS
RH_PROVED=false
```

Expected value for `CROSS_MATRIX_POWER_IS_VALID_SURROGATE_FOR_BRANCH_ITERATION` must be derived, not assumed.

## Build policy

No Lean changes are authorized. Existing Lean modules may be built/read to certify theorem types. No master-document changes.

Commit and push only the research artifacts produced by this mission.