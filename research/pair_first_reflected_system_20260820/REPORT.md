# Pair-first reflected system — report

Date: 2026-08-20 (continuation tour, corrective mandate executed on top of the
previously published preparatory pass)

## Scope

This tour corrects the experimental unit used for an off-critical true zero. The minimum positive-height object is the reflected pair

```text
rho    = beta + i gamma
mirror = 1-beta + i gamma
```

with member identities kept separate. No experiment assumes that the contradiction must be carried by the prime grammar.

The first pass (commits `2baee62d`/`a56923a7`/`86966e96`) published the preparatory audit,
2000-case H11 replay, 200-zero E036 baseline, and a first-probe Perron curvature. This report
completes the corrective mandate item by item, without replacing any published number.

## Scientific corrections (unchanged from the first pass)

1. **10EG did not refute `pivot + fibre`.** It established that one specific `LEFT/RIGHT -> carrier` bridge was not found. Its own P5 four-state pair/pivot analysis was gated by P3/P4, so the complete pair dynamics was not exhausted.
2. **Round 6 is an instrument test, not a full OFF-system simulation.** Its historical injection contains one off-line branch, whereas a genuine off-line zero forces the reflected second member at the same height.
3. **The historical H11 numeric amplitudes are superseded.** The script used `x^rho/rho`; current Lean proves the Perron residue term with denominator `rho*(rho+1)`. The corrected replay preserves the qualitative result: curl is zero at beta=.5 and nonzero in all tested off-line controls.
4. **Negative-result scope rule:** a negative experiment closes only the exact formula, metric and type tested.

## A — H11 corrected kernel, full protocol scale (>=5000 cases per beta/family)

`h11_extended_5000.py` (50 zeta-zero heights x 100 columns per family = 5000 cases per
(beta,family), completing the 2000-case replay in `pair_first_results.json` without
replacing it):

```text
beta=0.5 : curl == 0 in 5000/5000 cases, both family strata (rho == mirror)
every off-line beta in {.49,.40,.25,.60,.75} : zero_count_1e_12 == 0/5000, both strata
```

Verdict reproduced at full scale: `H11_QUALITATIVE_VERDICT_AFTER_CORRECTION = REPRODUCED_ON_5000_PLUS_PER_CELL`.

## B — Round 6 pair-first, completed

`round6_pair_extended.py`, gamma=27.5, exact Perron kernel `-1/(rho(rho+1))`:

| delta | branch | slope (full window) | quad. curvature | slope 1st half | slope 2nd half | growing/decaying at U_min | growing/decaying at U_max |
|---:|---|---:|---:|---:|---:|---:|---:|
| .02 | single | .020000 | 7.4e-09 | .020000 | .020000 | 1.636 | 1.845 |
| .02 | pair | .005388 | 1.85e-04 | .005101 | .005674 | 1.636 | 1.845 |
| .05 | single | .050000 | ~0 | .050000 | .050000 | 2.567 | 3.234 |
| .05 | pair | .029897 | 8.02e-04 | .028647 | .031125 | 2.567 | 3.234 |
| .10 | single | .100000 | ~0 | .100000 | .100000 | 11.72 | 21.40 |
| .10 | pair | .088031 | 1.12e-03 | .086252 | .089716 | 11.72 | 21.40 |
| .20 | single | .200000 | ~0 | .200000 | .200000 | 137.4 | 458.2 |
| .20 | pair | .198352 | 3.25e-04 | .197822 | .198822 | 137.4 | 458.2 |

Reading: the single-branch instrument has essentially zero curvature and zero half-window
drift (it is a pure exponential by construction). The full pair has strictly positive
curvature and a first-half/second-half slope split at every delta, because the demodulated
signal is the sum of a branch growing as `exp(+d u)` at `rho` and a branch decaying as
`exp(-d u)` at `mirror`; their magnitude ratio (columns 6-7) grows monotonically with `u` by
construction (`exp(2 d u)`), so the pair slope only approaches the single-branch value once
the growing branch dominates near `U_max`. This is the exact mechanism by which the historical
Round-6 single-branch injection overstates `delta_hat` for small delta.

## C — E036 stress test (priority section)

### C1 — historical reproduction, K=1000

`e036_extended_stress.py`, discovery 1..500 / holdout 501..1000, same rule
`e_k=q_k-(k-2)`, `|e_k|<=1`, `e=+1=>r<1/4`, `e=-1=>r>3/4`, against 2000 independently
computed zeta-zero heights (`generate_zeros_cache.py` / `zeros_cache.json`; exact
`mp.zetazero`, no approximation):

```text
discovery 1..500  : outside_abs1=0, plus1_residual_violations=0, minus1_residual_violations=0
holdout 501..1000 : outside_abs1=0, plus1_residual_violations=0, minus1_residual_violations=0
matches_historical_zero_violations = true
```

### C2 — extension without changing the rule

K was independently extended to 2000 (K=5000/10000 attempted but not completed this
session — see note below). Without changing the rule at all:

```text
K=1000 : 0 violations (unchanged)
K=2000 : 3 violations (outside_abs1=0, plus1_residual=2, minus1_residual=1)

FIRST_COUNTEREXAMPLE:
  rank  = 1748
  gamma = 2249.5501985735373
  q     = 1747
  r     = 0.26478646634427605
  e     = +1
  rule violated: e=+1 => r<1/4   (r=0.2648, just above the 1/4 threshold)

classification = FINITE_PATTERN_NOT_UNIVERSAL
```

The original finite E036 offset rule is falsified beyond its tested 1000-zero perimeter, at
an explicit, reproducible rank. This does not affect H3/H7/H10/H11 (E036 was never a Lean
premise) but retires any temptation to universalize it.

**K=5000/10000 not completed this session.** Independently verified zeta-zero heights cost
`O(sqrt(gamma))` per zero (Riemann-Siegel term count grows with height); K=2000 alone took
~570s with the simple, exact, no-approximation method (`mp.zetazero` per rank). A first
attempt using Gram-point bracketing + bisection (to go faster) hit a rapidly growing
Gram's-law-violation rate (~5% by rank 1000, ~25% by rank 3000, ~50% by rank ~3050), and a
widened-scan fallback for those failures was, empirically, not faster than the exact method
it was meant to avoid — so it was abandoned in favour of the exact method at a reduced K.
This is reported honestly rather than fabricating K=5000/10000 numbers.

### C3 — same-height duplicate insertion (fibre split), every K that stayed rule-valid

Uses the exact O(K) shift identity (verified against brute-force recomputation on K=200:
100% agreement across all tested insertion positions) instead of O(K^2) special-function
recomputation. Only K=1000 stayed rule-valid (K=2000 already has 3 baseline violations, so
per the mandate only rule-valid K's get the fibre-split sweep):

```text
K=1000, e-rule duplicate sweep:
  positions_tested = 1000
  positions_breaking_any_rule = 1000/1000
  positions_breaking_abs_e_rule (|e|>1 directly) = 994/1000
  first_violation_position: min=2, max=1001
  perturbation_length: min=1, max=1000
  recovery_never_all_break = true (no insertion position leaves the rule intact)
```

This extends the first-pass 200-zero result (200/200 breaking, 136/200 direct `|e|>1`) to the
full 1000-zero discovery+holdout perimeter: **every one of the 1000 possible same-height
insertion positions breaks the finite order rule**, with no exception found. Scale-4 seam
check (`e036_extended_results.json`, `C3_fibre_split_scale4`): 0/1000 and 0/2000 seam-state
mismatches, as expected definitionally (a duplicate has the same scale-4 state as its source
by construction — this check is a sanity control, not a discriminating result).

## D — Pivot + pair, four-state audit at harmonic levels m=1,2,4

`pivot_pair_energy_harmonics.py`, section D. For each `m in {1,2,4}`, 240000 cases
(6 off-line beta x 20 true heights x 2000 alternating-return pivots), four states
`(rho,incoming) (rho,outgoing) (mirror,incoming) (mirror,outgoing)`:

| m | incidence factorization residual (max) | pivot pair-ratio vs `P^(-2dm)` residual (max) | incoming/outgoing edge-defect asymmetry (max) |
|---:|---:|---:|---:|
| 1 | 6.0e-15 | 1.7e-13 | 0.2298 |
| 2 | 9.5e-14 | 6.6e-11 | 0.4710 |
| 4 | 2.1e-11 | 7.2e-06 | 1.0348 |

Readout (no grammar assumed as producer):
- **grows / shrinks**: `|tower_character(P,rho,m)| = P^(-dm)` — member identity of which
  branch grows vs. shrinks is preserved at every `m`.
- **inverts**: the pivot pair ratio `P1^(-2dm)` inverts its exponent sign under `rho<->mirror`
  swap, at every `m`.
- **returns**: the edge-cocycle factorization (incoming * outgoing = direct transport) holds
  in FORM at every `m` to float precision.
- **does not return**: the incoming/outgoing edge-defect asymmetry is nonzero and *grows*
  with `m` (0.23 -> 0.47 -> 1.03) — the pair imbalance compounds under harmonic refinement,
  it does not cancel or become periodic.
- **identity loss point**: never inside this table. Member identity, height and multiplicity
  survive every state at every `m`; identity is only lost if/when a `tsum` aggregates across
  all primes (the Round27K-style total column bridge), which this table never performs.

## E — Pair energy: local/finite laws only (never `PrimeChannelEnergyBounded`)

`pivot_pair_energy_harmonics.py`, section E. Closed form (matches
`Round26DRReflectedPairEnergy.reflectedPairEnergy_eq_sq_div` exactly):

```text
E(P,d) = P^d + P^(-d) - 2      (gamma-blind; depends only on P and d = beta-1/2)
```

- `E > 0` off-line at every tested (m, beta, prime, group): confirmed algebraically
  (`E'(P) = d P^{d-1} - d P^{-d-1}`, sign = sign(d)*sign(P^{2d}-1) = sign(d) for `P>1`, so `E`
  is strictly monotone increasing off-line) — `delta1_positive_off_line` = 100% at every level.
- Divided curvature of `E(P)` is **negative** off-line at every level tested (600/600 at m=1):
  `E` is monotone but *concave*, not convex, for the tested `|d|<0.5` (exponent `|d|<1` places
  `P^d` in the concave regime of a real power function).
- On-line control: `E_in = E_pivot = E_out = 0` identically at beta=0.5 (float precision, 100%).

**Classification: GENERIC_IDENTITY.** Gamma-blind, holds for any complex `rho` with the tested
real part, not specific to true zeros beyond needing `d != 0`. It is the same fact already
compiled in `Round26DRReflectedPairEnergy` (`reflectedPairEnergy_eq_sq_div`,
`reflectedPairEnergy_pos_of_off_line`), reproduced here as a *local, un-summed* statement
instead of the terminal target-strength inequality `PrimeChannelEnergyBounded`, which was
deliberately not tested.

## F — Perron divided curvature: falsification stress test

`perron_curvature_stress.py`. Exact closed form (mirrors the compiled Lean identity
`norm_reflectedResidueDifference_sq` in `Round26AVReflectedDifferenceClosedForm.lean`):

```text
||D(x)||^2 = A x^(2 beta) + B x^(2(1-beta)) + 2 C x
```

Cross-check against direct complex computation: max relative error `1.27e-15`. (An earlier
run of this script had a sign bug in the closed-form cross term -- `-2Cx` instead of the
correct `+2Cx`, giving a spurious `8.19` cross-check error; fixed before any number below was
recorded. The bug did not change the qualitative conclusion, only some borderline counts.)

Full falsification sweep (prime alternating/constant/nonreturn triples, 500 random
non-prime triples, small-scale and large-scale triples, gamma in
`{.1,1,5,10,14,100,1000}` union 5 true zero heights, beta dense in `(0,1)` with fine
resolution near 1/2):

```text
prime_alternating_return   pos=156000  neg=0      zero=6000
prime_constant_return      pos=156000  neg=0      zero=6000
prime_nonreturn            pos=156000  neg=0      zero=6000
nonprime_random_triples    pos=156000  neg=0      zero=6000
small_scale                pos=1430    neg=130    zero=60
large_scale                pos=1230    neg=12     zero=54
beta_near_half_fine        pos=7098    neg=57     zero=1245
```

**Real counterexamples were found** (K<0), all traced to `gamma=0.1` in the small-scale and
large-scale sweeps. A targeted threshold scan (triple `(2,3,4)`, 19 off-line beta, gamma from
0.01 to 1000) pins the transition precisely:

```text
gamma=0.01 .. 0.1  : 19/19 negative
gamma=0.3          : 12/19 negative, 7/19 positive
gamma=0.5          : 0/19 negative, 19/19 positive
gamma=0.8 .. 1000  : 0/19 negative, 19/19 positive (every value tested, incl. every true zero height)
```

No true nontrivial zeta zero can have `gamma < 14.134725` (classical unconditional fact, the
first zero's height). **Classification: `FINITE_RANGE_ARTIFACT`**, not
`GENERIC_CONVEXITY_IDENTITY`: `K` is falsified as a fully generic complex-plane identity, but
holds without exception on the entire physically relevant range (`gamma>=0.5`, in particular
every true zero height and every generic `gamma>=1`), across all beta, all prime/non-prime
and return/non-return triples, and all scales tested. Symbolic decomposition confirms why:
the affine term of the closed form contributes exactly zero to any second divided difference,
so `K = A*DD2(x^{2beta}) + B*DD2(x^{2-2beta})` — a signed competition between one concave and
one convex power term, decided empirically here rather than by pure convexity alone. It is
**not** true-zero-specific (holds for any complex `rho` with `gamma>=0.5`, not only actual
zeros) and cannot be promoted to a Lean producer without an unproved `gamma>=0.5` side
hypothesis.

## G — Round-5 method, pair-first table

`round5_pair_first_table.py`: 480000-row table (6 off-line beta x 20 heights x 4000 pivots),
random discovery/holdout split (240000/240000), adversarial family-label shuffle.

- **Rule A** (`sign(E_pivot)` always `>0` off-line, gamma/grammar/prime-blind): confirmed
  0 violations on discovery, 0 on holdout, unaffected by the adversarial family shuffle.
  Classification: `CONFIRMED_DETERMINISTIC_GENERIC_IDENTITY` — restates Round26DR, no new
  content.
- **Rule B** (`pair_difference_pivot_abs` monotone non-decreasing in `|beta-1/2|` at fixed
  (pivot,gamma)): confirmed on 400000/400000 matched comparisons.
- No grammar-coupled candidate was searched for or found; family/pattern/transition labels
  were used only as descriptive strata, per the mandate.

## H — Lean

No new *universal, nonterminal* law was found beyond what is already compiled
(`Round26DRReflectedPairEnergy`, `Round26AVReflectedDifferenceClosedForm`). Sections D-G above
are local/finite restatements and stress tests of those existing theorems, not new
mathematical content, and the Perron-curvature candidate (§F) was falsified as a fully generic
identity (its true domain requires an unproved `gamma>=0.5` side condition that nothing on the
prime/grammar side currently derives).

```text
NEW_LEAN_MODULE = NONE_JUSTIFIED_AFTER_COMPLETE_AUDIT
```

## I — Full build certification

```text
cd formalization/rh_gap_criterion && lake build
```

```text
FULL_BUILD = green (8973 jobs)
SORRY = 0   (0 "declaration uses 'sorry'" warnings in the build log)
ADMIT = 0
NEW_AXIOMS = none (only propext, Classical.choice, Quot.sound appear in #print axioms output)
```

No new Lean module was added this tour (§H), so this build certifies that the existing tree
(including the docs/experiments updates) is unaffected.

## Active method

```text
PAIR FIRST
rho + mirror
-> fibre/cardinality/order
-> zero-height phase and lifted order
-> tower at 1/2/4 levels
-> 1/2/4 transition dynamics
-> pivot and incidences
-> Perron/explicit-formula rows
-> flux/prefix/rectangle
-> pair energy and finite variations
-> grammar only as one surface among others
-> cross surfaces only after isolated classification
```

## Status

```text
E036_BASELINE_1000_REPRODUCED = true (0 violations, discovery 1..500 and holdout 501..1000)
E036_EXTENSION_MAX_K = 2000 (5000/10000 attempted, not completed this session -- see C2 note)
E036_ORIGINAL_RULE_FIRST_COUNTEREXAMPLE = rank 1748, gamma=2249.550, q=1747, r=0.26479, e=+1, violates e=+1=>r<1/4

PAIR_1_2_4_TOWER_LEVEL_VERDICT = incidence factorization holds at m=1,2,4 to float precision; incoming/outgoing edge-defect asymmetry is nonzero and grows with m (does not return)
PAIR_ENERGY_LOCAL_NEW_LAWS = GENERIC_IDENTITY (E(P,d)=P^d+P^-d-2, monotone off-line, concave, matches Round26DR)
PAIR_PERRON_CURVATURE_CLASSIFICATION = FINITE_RANGE_ARTIFACT (positive for all gamma>=0.5 tested, falsified only below the physically unreachable gamma<0.5 region)

GRAMMAR_NEEDED_FOR_ANY_NEW_PAIR_LAW = no
TRUE_ZERO_SPECIFIC_NEW_LAW_FOUND = NONE (both new local laws are generic-d identities, not IsNontrivialZetaZero-load-bearing)
INDEPENDENT_PRODUCER_FOUND = false

FULL_BUILD = green (8973 jobs), SORRY=0, ADMIT=0, NEW_AXIOMS=none

OPEN_SCIENTIFIC_LOCK_COUNT = 1
RIEMANN_HYPOTHESIS_PROVED = false
```

---

# Global bridge audit (2026-08-21)

Executed from `SONNET_GLOBAL_BRIDGE_AUDIT_PROMPT.md`. Full protocol, counts and exact Lean
types are recorded as **E26** in `docs/RH_EXPERIMENTS.md`; the route is registered as **H13**
in `docs/RH_Hypotheses.md`.

## The one result that changes the map

The prompt asked whether a pair+rest decomposition of the collective `tsum` exists (question
A1) and expected `NONE`. It exists, and it is unconditional:

```text
offline_zero_orbit_rest_tsum_decomposition      OfflineZeroOrbitDecomposition.lean:120

  tsum(all zeros) = Finset.sum(orbit {rho, conj rho}) + tsum(complement)
```

via Mathlib `Summable.sum_add_tsum_subtype_compl`, on absolute summability proved without RH
(`nontrivial_zero_residue_series_summable`, down to a Backlund-type `N(T)=O(T)` count). It is
already applied a second time at `Round26B4ReflectedPairLabelledTransport.lean:258`.

The first audit pass returned `NONE` because the prompt listed 8 files to read and this
theorem is in none of them. The prompt pointed at the wrong place.

## Consequence

The obstruction was never the separation mechanics. It is entirely the rest.

```text
Subexponential                     Basic.lean:804                        def : Prop, NOT PROVED
WindowRemainderNonCancellation     OfflineZeroIncompatibility.lean:226   def : Prop, NOT PROVED
PrimeChannelEnergyBounded          Round26DRReflectedPairEnergy.lean:260 def : Prop, NOT PROVED
```

All three are documented as von Koch-Schoenfeld strength. No unconditional `‖∑' …‖ ≤` on the
rest exists anywhere in the repository. `Round26B4OfflineRemainderAudit.lean` proves
unconditionally that `WindowRemainderNonCancellation`, applied to the rest and then to the
deeper rest, is self-contradictory at the same rate.

## Route C falsified

Going from 1 to `k = 2,3,4` consecutive prime columns creates no injectivity and no
non-compensation. Once `R >= k` rest vectors exist, `v_pair(k)` is recovered (median relative
residual `3.8e-16` against a true-zero rest pool, `8.6e-7` and shrinking against a generic
one). Cause: `v_pair(k) ∈ ℂ^k`, and `R >= k` generic complex points span `ℂ^k` almost surely.
No dependence on family, on the alternating pattern, or on `beta`.

## Blindness of the pair row difference

E25's own data is invariant under `beta <-> 1-beta` (columns `.60`/`.40` and `.75`/`.25` are
numerically identical) because that exchange permutes `rho` and `mirror`. The pair row
difference measures `|beta - 1/2|` only. It is a detector, never a producer — an a priori
reason, independent of E25's 88000 cases, that applies to every route built on it.

## Build re-certification

`CLAUDE.md` §18 declared `CERTIFIED_LEAN_HEAD = 48a98664`, but `Round27H/I/J/K` (621 lines)
were added after it — including two modules this audit was asked to read. Re-verified
directly at HEAD `7789ab77`:

```text
FULL_BUILD = green, FULL_BUILD_JOBS = 8973
ROUND27H/I/J/K in import graph = yes (RhGapCriterion.lean:343-346)
SORRY = 0, ADMIT = 0, NEW_AXIOMS = none
allowed axioms only on scientificBoundary, collectivePrimeBridge_at_pairSensitiveColumn,
mirrorPairOrderedTroublePrimeCase_exists, mixedRowColumnCurl
```

The documented grep trap reproduced exactly: 51 raw `sorry`/`admit` hits, all prose,
identifiers or `#print axioms` lines; the compiler reports 0.

## Status

```text
COLLECTIVE_PAIR_PLUS_REST_DECOMPOSITION_FOUND = offline_zero_orbit_rest_tsum_decomposition
REST_NONCOMPENSATION_FOUND = NONE
SOURCE_ZERO_CHANNEL_CONVERSE_FOUND = NONE
SOURCE_OR_RECONSTRUCTION_INJECTIVITY_FOUND = NONE
MULTI_COLUMN_PAIR_RECOVERY_FOUND = NONE (numerically falsified)

BEST_SURVIVING_CANDIDATE = A1 -> rest non-compensation
BEST_CANDIDATE_INDEPENDENT_SOURCE = first half already compiled; second half has NONE
BEST_CANDIDATE_FORCE_CLASSIFICATION = EXTERNAL_UNPROVED_STRENGTH (explicit-formula error term)

TRUE_ZERO_SPECIFIC_NEW_LAW_FOUND = NONE
INDEPENDENT_PRODUCER_FOUND = NONE
NEW_LEAN_MODULE = NONE

OPEN_SCIENTIFIC_LOCK_COUNT = 1
RIEMANN_HYPOTHESIS_PROVED = false
```
