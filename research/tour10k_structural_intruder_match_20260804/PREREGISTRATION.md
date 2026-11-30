# Tour 10K Preregistration - Direct Structural Intruder Match

```text
AUTORITE SEMANTIQUE LUE = true
PREFLIGHT P1-P10 = PASS
DATE = 2026-08-04
STATUS = preregistered before Tour 10K execution
EXPERIMENT_IS_PROOF_PREMISE = false
TERMINAL_THEOREM_EVALUATION = NOT_RUN
```

## Objective

Compare complete already-defined prime structures directly:

```text
MATCH(Z5, P)
MATCH(Z5_PLUS_INTRUDER, P)
```

The experiment does not assign a prime, gap, pattern, family, or grammar element to an individual zero. It compares complete structures produced by the same constructors on each side.

## Formal Object Map

| OBJET | CONSTRUCTEUR COTE PREMIERS | CONSTRUCTEUR COTE ZEROS | THEOREME D'EGALITE EXISTANT | ENTREE NUMERIQUE DISPONIBLE AVEC CINQ ZEROS |
|---|---|---|---|---|
| prime position | `p n := Nat.nth Nat.Prime n` | `zerosPrimePosition n` | `exact_meta_reconstruction_identity`; `zero_reconstructed_any_count_position_gap_object_eq` | rounded events from five-zero `pi_truncated`, previous exact prefix length 15 |
| gap | `gnat n = p(n+1)-p(n)`; `successive_gaps` | `zerosPrimeGap n` | `round23_zero_prime_gap_reconstruction`; `zero_reconstructed_order_eq` | `prime_gap_census_N1000000.successive_gaps`, reconstructed event gaps |
| transition | `transformOf (p n % 6) (p(n+1) % 6)` | `zeroReconstructedRelationOf n` | `zero_reconstructed_relations_eq`; `zeroReconstructedRelationOf_eq` | mod-6 labels on reconstructed events |
| ordered pattern | `patternBlockOf p gnat n k` | `patternBlockOf zerosPrimePosition zerosPrimeGap n k` | `zero_reconstructed_pattern_object_eq`; `zero_reconstructed_patterns_eq` | pattern windows of preregistered lengths from reconstructed event gaps |
| family | `pattern_family_closure` / gap class `{0,2,4}` for primitive transitions | same classifier after reconstruction | `zero_reconstructed_families_eq`; `zero_reconstructed_family_classifier_eq` | deterministic family labels from reconstructed event gaps |
| family succession | ordered sequence of family labels | ordered sequence after reconstruction | `zero_reconstructed_order_eq`; `ordered_meta_state_injective` | rank-aligned family sequence from reconstructed events |
| pattern entry/exit | `blockEntryState`, `blockExitState` | same block states after reconstruction | `real_blocks_adjacent_boundary`; `zero_reconstructed_complete_metapattern_eq` | first/last residues of reconstructed pattern windows |
| order | actual rank order in `p` and `successive_gaps` | order of reconstructed events | `zero_reconstructed_order_constructor_eq`; `zero_reconstructed_complete_metapattern_eq` | rank-aligned reconstructed event order |
| global density fields | `piCount`, `Li`, `theta`, `psi`, `1/log`, `g/log(p)` | same locations after reconstruction | `zero_reconstructed_density_fields_eq` | global fields evaluated at compared positions; no density by family |
| complete state | tuple of transition, gap, patterns, family, order, global density context | same tuple after reconstruction | `zero_reconstructed_complete_metapattern_eq`; `zero_reconstructed_any_derived_object_eq` | complete row tuples for all compared positions |

## Reused Data

Five true positive ordinates are the first five rows of:

```text
validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json
```

```text
14.1347251417346946311681677
21.0220396387715560138076398
25.0108575801456893827889871
30.4248761258595123990744469
32.9350615877391916797023441
```

Their conjugates are always included. The source manifest is certified, derived from `mpmath.zetazero`, cross-validated against Odlyzko/LMFDB, and is not derived from primes.

Prime census:

```text
validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json
```

The canonical gap field is:

```text
successive_gaps
```

No prime census regeneration is allowed.

## Intruder Grid

No isolated member is injected. Each object is named:

```text
FABRICATED_SPECTRAL_INTRUDER
```

Symmetric injected sets:

| control | beta | gamma | injected members |
|---|---:|---:|---|
| C1 amplitude_zero | none | none | no-op duplicate of Z5 |
| C2 critical_line_gamma1 | 0.5 | 14.1347251417346946311681677 | `1/2 +/- i gamma` |
| C2 critical_line_gamma100 | 0.5 | 100.0 | `1/2 +/- i gamma` |
| C3 offline_0p60_gamma1 | 0.6 | 14.1347251417346946311681677 | `beta +/- i gamma`, `1-beta +/- i gamma` |
| C3 offline_0p60_gamma100 | 0.6 | 100.0 | `beta +/- i gamma`, `1-beta +/- i gamma` |
| C3 offline_0p60_gamma1000 | 0.6 | 1000.0 | `beta +/- i gamma`, `1-beta +/- i gamma` |
| C4 offline_0p75_gamma1 | 0.75 | 14.1347251417346946311681677 | `beta +/- i gamma`, `1-beta +/- i gamma` |
| C4 offline_0p75_gamma100 | 0.75 | 100.0 | `beta +/- i gamma`, `1-beta +/- i gamma` |
| C7 shifted_height_0p60 | 0.6 | 14.6347251417346946311681677 | `beta +/- i gamma`, `1-beta +/- i gamma` |

## Pattern Lengths

```text
PATTERN_LENGTHS = 2, 3, 4, 5, 6, 8
```

## Global Density Fields

```text
pi(x)
Li(x)
pi(x)-Li(x)
theta(x)-x
psi(x)-x
1/log(x)
g_n/log(p_n)
```

No density by family, family density ranking, frequency eviction, or post-observation density cell is permitted.

## Metrics

For each prefix `1000`, `10000`, `100000`, `1000000`, and for the frozen validation split `800001..1000000`:

```text
BASELINE_MATCH
INTRUDER_MATCH
MATCH_LOSS
FIRST_NEW_MISMATCH
MISMATCH_POSITIONS
```

are measured separately for:

```text
transition
gap
pattern_k for each preregistered k
family
family succession
pattern entry/exit
order
global density context
complete state
```

Exact-match metrics are rank-aligned against the real prime history. Density-order degradation uses the same positions and reports vector MAE/RMSE deltas field by field; it is not collapsed into a single verdict score.

## Splits

```text
exploration = prime ranks 1..800000
validation = prime ranks 800001..1000000
```

Criteria are fixed here and cannot be changed after reading validation outputs.

## Decisions

H10K-1:

```text
DISCRETE_STRUCTURE_INTRUDER_DETECTED
DISCRETE_STRUCTURE_INTRUDER_NOT_DETECTED
DISCRETE_STRUCTURE_DETECTION_ABSORBED_BY_ROUNDING
DISCRETE_STRUCTURE_RESULT_MIXED
```

H10K-2:

```text
DENSITY_ORDER_DETECTS_BEFORE_DISCRETE_CHANGE
DENSITY_ORDER_DETECTS_ONLY_AFTER_DISCRETE_CHANGE
DENSITY_ORDER_DOES_NOT_DETECT
DENSITY_ORDER_RESULT_MIXED
```

H10K-3:

```text
STRUCTURAL_MISMATCH_AMPLIFIED
STRUCTURAL_MISMATCH_NOT_AMPLIFIED
AMPLIFICATION_DEPENDS_ON_PATTERN_LENGTH
MIXED
```

H10K-4:

```text
A. INTRUDER_ROBUSTLY_DETECTED_BY_STRUCTURE_MATCH
B. INTRUDER_DETECTED_ONLY_BY_EXACT_ARITHMETIC
C. INTRUDER_NOT_DETECTED_WITH_FIVE_ZERO_TRUNCATION
D. FIVE_ZERO_BASELINE_TOO_WEAK_TO_DECIDE
```

Frozen adequacy criteria:

```text
baseline validation complete_state_match >= 0.95 is required before A, B, or C can be selected.
A requires validation match loss >= 0.05 on transition, gap, family, and complete_state for at least two off-line intruder controls with precision stability.
B requires validation match loss > 0 but < A criteria, with precision instability or absorption.
C requires adequate baseline and validation complete_state match loss < 0.005 across all intruders.
D is selected if baseline validation complete_state_match < 0.95.
```

## Controls

```text
C0 five true zeros without intruder
C1 amplitude-zero/no-op intruder
C2 fabricated symmetric set on beta=1/2
C3 fabricated symmetric sets off-line
C4 gamma variation at comparable amplitude
C5 increased numeric precision on pilot prefix 10000
C6 before and after count rounding
C7 shifted-height negative control
C8 disjoint prime-history windows
```

## Stopping Criteria

Execution order:

```text
pilot 10000 primes
then 100000 primes
then 1000000 primes
```

Stop cleanly if projected sustained compute exceeds three hours. No multiprocessing, no background process, no repeated polling, no intensive logging.

## Prior Results Preserved

```text
les cinq vrais zeros ont retrouve un prefixe exact ;
la grammaire du prefixe exact correspond a celle des premiers ;
le premier evenement errone observe etait 52 au lieu de 53 ;
la perturbation du comptage possede une bande d'absorption due a l'arrondi ;
un intrus de faible amplitude peut etre indetectable dans les positions ;
l'ancienne experience ne testait pas le match structurel complet demande ici.
```

## Claim Boundary

This experiment does not reevaluate RH. A positive result can certify only that a fabricated complex set not equal to the true zeta-zero set is detectable by loss of correspondence between already-defined structures. It does not certify that a genuine off-critical nontrivial zero would be detected in the same way.
