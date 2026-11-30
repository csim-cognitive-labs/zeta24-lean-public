# Tour 10K Report - Direct Structural Intruder Match

```text
STARTING_MAIN_SHA = a4e5804cdaded6bed052019b7c2f07c79c686a59
FINAL_MAIN_SHA = a4e5804cdaded6bed052019b7c2f07c79c686a59
REMOTE_MAIN_SHA = a4e5804cdaded6bed052019b7c2f07c79c686a59
LOCAL_REMOTE_MATCH = true
GIT_STATUS_SHORT = M docs/RH_MASTER_FORMAL_SOLUTION.md
                   M docs/RH_MASTER_SEMANTIQUE_SOLUTION.md
                   M docs/RH_MASTER_SOLUTION.md
                   ?? research/tour10k_structural_intruder_match_20260804/

PREFLIGHT_P1_TO_P10 = PASS
FIVE_TRUE_ZEROS_REUSED = true
CONJUGATES_PRESERVED = true
FULL_INTRUDER_SYMMETRY_PRESERVED = true
MILLION_PRIME_CENSUS_REUSED = true
SUCCESSIVE_GAPS_USED = true

BASELINE_TRANSITION_MATCH = 0.0241024102410241
BASELINE_GAP_MATCH = 0.0427042704270427
BASELINE_PATTERN_MATCH = pattern_k2: 0.002000400080016003; pattern_k3: 0.0013003901170351106; pattern_k4: 0.0011004401760704283; pattern_k5: 0.0010005002501250625; pattern_k6: 0.0009005403241945167; pattern_k8: 0.0007005604483586869
BASELINE_FAMILY_MATCH = 0.1414141414141414
BASELINE_ORDER_MATCH = 0.0206
BASELINE_DENSITY_ORDER_MATCH = 0.8845244060881562

INTRUDER_TRANSITION_MATCH_LOSS = 0.007100710071007099
INTRUDER_GAP_MATCH_LOSS = 0.0
INTRUDER_PATTERN_MATCH_LOSS = 0.002000400080016003
INTRUDER_FAMILY_MATCH_LOSS = 0.0369036903690369
INTRUDER_ORDER_MATCH_LOSS = 0.0205
INTRUDER_DENSITY_ORDER_MATCH_LOSS = 0.20928870823269963

FIRST_NEW_MISMATCH = 1
STRUCTURAL_MISMATCH_AMPLIFIED = MIXED
DENSITY_DETECTS_BEFORE_ROUNDING = MIXED
HOLDOUT_CONFIRMED = false
PRECISION_STABLE = true

FINAL_DECISION = D
FABRICATED_INTRUDER_DETECTABLE = false
GENUINE_OFF_CRITICAL_ZERO_CONSTRAINED = false
EXPERIMENT_IS_PROOF_PREMISE = false

NEXT_EXACT_RESEARCH_QUESTION = Can a height-truncated constellation with enough baseline accuracy distinguish fabricated symmetric corruption on validation without relying on rounding absorption?
TERMINAL_THEOREM_EVALUATION = NOT_RUN
```

## Execution Scope

```text
MAX_COMPLETED_PREFIX = 10000
PREFIX_100000_STATUS = INTERRUPTED_BEFORE_ARTIFACT_WRITE_BY_USER_TIME_CAP
PREFIX_1000000_STATUS = NOT_STARTED
HOLDOUT_CONFIRMED = false
STOP_REASON = user requested not to go beyond 30 minutes
```

## Result

The five-zero baseline is below the preregistered validation adequacy threshold for complete-state matching. The required main verdict is therefore `D. FIVE_ZERO_BASELINE_TOO_WEAK_TO_DECIDE`.

The direct structural comparison was still produced at every preregistered level. When rounded reconstructed positions and gaps remain unchanged, the transition, pattern, family, succession, and complete-state rows remain deterministically unchanged as required. Where reconstructed events differ, mismatches propagate through patterns and family successions; the detailed counts are in the CSV files.

## Scope

This experiment detects only loss of correspondence caused by fabricated symmetric spectral corruption. It does not constrain a genuine off-critical nontrivial zero, because such a zero would be part of the true zero set rather than a fabricated replacement.
