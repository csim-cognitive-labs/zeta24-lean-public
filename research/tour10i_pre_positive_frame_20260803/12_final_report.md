# Tour 10I-pre Final Report

Decision: `D. POSITIVE_DEFECT_MATRIX_FAILS`

`TOUR10H_VERTICAL_CONTOUR_LOCKS_CLOSED = true`

`K3_FINITE_HEIGHT_UNSMOOTHING_STARTED = false`

`HISTORICAL_ROUND18_POSITIVE_PAIR_DEFECT_FOUND = true`

`HISTORICAL_ROUND18_IS_ACTIVE = false`

`HISTORICAL_ROUND18_PRIME_SIDE_PARSEVAL_BRIDGE = false`

`POSITIVE_FRAME_PRIME_ZERO_BRIDGE_PROVED = false`

`WINDOW_REMAINDER_NONCANCELLATION_PROVED = false`

`PRIME_SIDE_TOTAL_CHANNEL_BOUND_PROVED = false`

`RIEMANN_HYPOTHESIS_PROVED = false`

## Findings

- Round 18 confirms positivity only after the defect has already been diagonalized into weighted pair terms.
- The finite Gram matrix is Hermitian/PSD as expected, but the normalized orbit margin is small and cluster-sensitive.
- The true scale-four defect matrix is not PSD in the tested finite windows: `min = -1.2182788319267606`.
- Cross terms dominate the scale-defect matrix in at least one tested configuration: `share = 0.6544812093064611`.
- Prime-side recomposition is computed with an observed residual, but the Tour 10H theoretical boundary envelope is not numerically closed by active constants.
- Prime order controls do not supply an independent upper bound on the same positive quadratic form.
- Two-block coercivity remains a true prime-side positive statement, but no stable bounded-multiplicity bridge to the spectral Gram energy was found.

## Required Final Fields

```text
STARTING_MAIN_SHA = b06f06ce548cc3237b1f8ec92b38d046e638ae91
FINAL_MAIN_SHA = RECORDED_AFTER_COMMIT_IN_DELIVERY_RESPONSE
REMOTE_MAIN_SHA = RECORDED_AFTER_PUSH_IN_DELIVERY_RESPONSE
LOCAL_REMOTE_MATCH = RECORDED_AFTER_PUSH_IN_DELIVERY_RESPONSE
GIT_STATUS_SHORT = RECORDED_AFTER_PUSH_IN_DELIVERY_RESPONSE
INTERVENING_COMMITS_AUDITED = none; HEAD matched EXPECTED_HEAD_SHA at start

HISTORICAL_LEAN_FILES_AUDITED = ScaleFourTotalEnergy.lean at 773b7cb539b3d12d4c450201fa0e74e491782398
ACTIVE_LEAN_FILES_AUDITED = PrimeZeroIntertwining, OfflineZeroIncompatibility, OfflineZeroOrbitDecomposition, OfflineZeroOrbitDecompositionContract, OfflineZeroOrbitDecompositionAudit, Round26M57TwoBlockTerminalCoercivity, Round26M58ScaleFourEquivalence, ZetaSmoothedExplicitFormulaP4_6, ZetaSmoothedBoundaryRemainderP4_7, ZetaSmoothedBoundaryExplicitDecayP4_8

ROUND18_POSITIVE_PAIR_DEFECT_CONFIRMED = true
ROUND18_WEIGHTED_NO_CANCELLATION_CONFIRMED = true
ROUND18_MODULE_ACTIVE = false
ROUND18_REAL_PRIME_PARSEVAL_BRIDGE_FOUND = false

WINDOWED_PAIRING_REUSED = true
ORBIT_REST_DECOMPOSITION_REUSED = true
TWO_BLOCK_COERCIVITY_REUSED = true
TOUR10H_FINITE_FORMULA_REUSED = true

GRAM_MATRIX_EXACT_DEFINITION = phi_rho(U)=-m exp(rho U)/(rho(rho+1)); G_ij=integral w phi_i conj(phi_j)
WINDOWS_TESTED = fejer_triangular,hann,rectangular
ZERO_COUNTS_TESTED = 10,25,50,100
PRIME_RANGE_TESTED = primes <= 1000000 from canonical N1000000 census
SYNTHETIC_DELTA_VALUES = 0,0.005,0.01,0.02,0.05,0.10
FULL_ORBIT_SYMMETRY_PRESERVED = true

MIN_GRAM_EIGENVALUE = -1.6057667059706664e-15
MIN_NORMALIZED_ORBIT_MARGIN = 0.0
MARGIN_STABILITY_WITH_T = COLLAPSES_OR_NEAR_SINGULAR_UNDER_TRUNCATION
CLUSTER_MARGIN = 0.07395108256870814
WORST_ADVERSARIAL_CANCELLATION = 0.0

SCALE_FOUR_DEFECT_MATRIX_PSD = false
MIN_SCALE_FOUR_DEFECT_EIGENVALUE = -1.2182788319267606
NEGATIVE_DIRECTION_FOUND = true
CROSS_TERM_SHARE = 0.6544812093064611
FACTOR_3_CONTROL = -8.47426945108769e-05
FACTOR_5_CONTROL = -4.981117055197572e-05

PRIME_SIDE_SAME_OBSERVABLE_COMPUTED = true
FINITE_ZERO_PRIME_RECOMPOSITION_ERROR = see 08_prime_side_metrics.csv
TOUR10H_BOUND_NUMERICALLY_EVALUABLE = false
PRIME_ORDER_CONTROL_DISCRIMINATES = true
GRAMMAR_ORDER_EFFECT_SIZE = 0.7929844997105504

TWO_BLOCK_TO_WINDOW_BRIDGE_SIGNAL = NO_STABLE_LINK_FOUND
MISSING_FIVE_ZERO_PIPELINE_OUTPUTS_COMPLETED = PLACEHOLDER_AUDITED_NO_TERMINAL_SIGNAL

U1_STATUS_AFTER_EXPERIMENT = FRAME_LOWER_BOUND_NOT_PROMOTED
U2_STATUS_AFTER_EXPERIMENT = PRIME_SIDE_UPPER_BOUND_NOT_FOUND
U1_U2_COMMON_INEQUALITY_IDENTIFIED = false

CANDIDATE_THEOREM = none
CANDIDATE_LEAN_SIGNATURE = none
NONCIRCULARITY_STATUS = PASSED_NEGATIVE_VERDICT

K3_SHOULD_START_NEXT = false
K3_SHOULD_REMAIN_PAUSED = true
NEXT_EXACT_OBLIGATION = cross-term identity/refutation for true scale defect versus historical diagonal defect

RH_FOUND_EVALUATION_STATUS = NOT_EVALUATED_BEFORE_FINAL_STEP
CPU_TIME = recorded in 03_stage0_results.json as deterministic budget-class metadata
PEAK_MEMORY = recorded in 03_stage0_results.json as deterministic budget-class metadata
TARGETED_TEST_RESULT = 5 passed in 59.34s
FULL_PYTEST_RESULT = 2346 passed, 1 skipped, 20 warnings in 426.35s
DETERMINISM_RESULT = byte-for-byte deterministic in isolated output directories
GIT_DIFF_CHECK_RESULT = PASS
```
