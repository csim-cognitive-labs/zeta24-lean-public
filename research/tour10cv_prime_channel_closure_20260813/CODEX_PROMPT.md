# Tour 10CV — LOCK-H prime-channel closure

Work directly on `main`. No branch.

## Required starting point

The current `main` contains an unverified source file written by ChatGPT:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean
```

and currently imports it from the aggregate module. GitHub Actions did NOT run Lean: the hosted
runner failed before any step (`runner_id=0`, zero job steps). Therefore do not interpret the
GitHub Actions failure as a Lean failure.

Expected current HEAD at mission start (unless a later explicit ChatGPT commit is present):

```text
12d190eed3f8ca85b114d30e8ff7f96414c7b548
```

First command:

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Main only. Keep all existing work. Do not reset, checkout, clean, or discard CP.

## Global scientific constraints

- Lean 4.31.0 / pinned Mathlib.
- 0 `sorry`, 0 `admit`, no new axioms.
- Allowed standard dependencies only: `propext`, `Classical.choice`, `Quot.sound`.
- LOCK-Q stays closed; do not reopen it.
- Do not assume RH, `N'(1/2,T)=0`, empty right-half support, weighted boundary vanishing,
  bounded/sublinear defect, zero winding, or sector holomorphy on `Re>1/2`.
- No new free semantic observable. A new analytic definition is admissible only when it is
  immediately proved to be an exact rewrite/continuation of already compiled objects.
- Do not weaken theorem statements merely to make them compile.
- Do not stop at a generic "Millennium problem" diagnosis. Stop only at the first exact
  nonterminal mathematical obligation after exhausting the compiled corpus.

## Part 0 — certify/fix CP first

Compile:

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean
```

CP is intended to compile these facts:

```lean
RhGap.primeGrammarChannelContinuation
RhGap.analyticAt_primePowerCorrectionTerm
RhGap.meromorphicAt_primeGrammarChannelContinuation
RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero
```

The last theorem must prove, for every zeta zero `rho` with `1/2 < rho.re`:

```lean
meromorphicOrderAt RhGap.primeGrammarChannelContinuation rho
  = ((-1 : ℤ) : WithTop ℤ)
```

It must use only:

```text
primePowerCorrectionMellin_analyticOn_right_half_plane / analyticAt_primePowerCorrectionMellin
meromorphicAt_neg_logDeriv_riemannZeta
meromorphicOrderAt_neg_logDeriv_riemannZeta_zero
AnalyticAt.meromorphicOrderAt_nonneg
meromorphicOrderAt_add_eq_left_of_lt
```

If ChatGPT's source has mechanical elaboration issues, fix them without changing the mathematical
statement. Persist the exact error and final fix in the report.

Once CP compiles, keep it imported from `RhGapCriterion.lean`.

## Part A — close the missing theta Mellin bridge, not by assumption

Create:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CQThetaPrimeDirichletBridge.lean
```

Read first:

```text
RhGapCriterion/Basic.lean
RhGapCriterion/ChebyshevThetaAbelBridge.lean
RhGapCriterion/Round25M53MellinZetaIdentity.lean
RhGapCriterion/Round26B4GrammarSpectralSectors.lean
RhGapCriterion/Round26COPrimeHarmonicBoundaryReduction.lean
RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean
```

Important existing enumeration facts in `Basic.lean`:

```lean
p n = Nat.nth Nat.Prime n
p_prime
p_strictMono
enumeration_bookkeeping
Nat.count_nth_of_infinite Nat.infinite_setOf_prime
Nat.nth_count
```

Important existing theta/sector layer-cake facts:

```lean
hasSum_indicator_grammarSector_eq_theta
hasSum_grammarSectorMellinValueTerm
grammarSectorMellinValueTerm_integrableOn
integral_grammarSectorMellinValueTerm
sum_grammarThetaSector_eq_chebyshevTheta
primeDirichletWeight_summable_re_gt_one
grammarSectorPrimeDirichlet_summable_re_gt_one
four_grammar_sector_prime_dirichlet_recomposition_re_gt_one
```

Important M53 model proof:

```lean
integral_psi_Ioi_one_eq
hasSum_integral_of_summable_integral_norm
summable_integral_norm_vonMangoldtMellinTerm
```

### A1. Prime enumeration bridge

Prove the exact reindexing needed to identify the value-indexed prime support with the canonical
prime sequence `p n`. Prefer a reusable theorem over an ad-hoc simp proof.

Acceptable shape (adjust syntax to pinned Mathlib):

```lean
∑' q : ℕ,
  ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ) * (q : ℂ) ^ (-s)
=
∑' n : ℕ, primeDirichletWeight s n
```

for `1 < s.re`.

Use the actual `Nat.nth`/`Nat.count` bijection already compiled in `enumeration_bookkeeping`.
Do not assume an enumeration lemma if it can be proved from those facts.

If easier, construct an internal proof-only equivalence between `ℕ` and the subtype of primes;
it is not a new semantic object.

### A2. Theta Mellin identity

Compile, for `1 < s.re`:

```lean
∫ x in Set.Ioi (1 : ℝ),
    (Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1)
  = (∑' n : ℕ, primeDirichletWeight s n) / s
```

Use the same layer-cake / exchange-of-sum-and-integral architecture as `integral_psi_Ioi_one_eq`.
Do not introduce a new asymptotic hypothesis.

Set:

```text
THETA_MELLIN_EQ_PRIME_DIRICHLET = true
```

only if this exact theorem compiles.

## Part B — close zeta = grammar + harmonics on Re>1

From:

```text
integral_psi_Ioi_one_eq
primePowerCorrectionMellin_eq_integral
thetaPsiPrimePowerCorrection = psi - theta
A2
negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt
four_grammar_sector_prime_dirichlet_recomposition_re_gt_one
```

prove, with the sign checked by Lean:

```lean
negLogDerivRiemannZeta s
  = (∑ τ : Transform6, grammarSectorPrimeDirichlet τ s)
      + s * primePowerCorrectionMellin s
```

for `1 < s.re`.

Also prove:

```lean
primeGrammarChannelContinuation s
  = ∑ τ : Transform6, grammarSectorPrimeDirichlet τ s
```

for `1 < s.re`.

This is the exact bridge from the already-defined continuation to the canonical four-sector prime
grammar. It must not require sector continuation beyond `Re>1`.

If these compile:

```text
ZETA_EQ_GRAMMAR_PLUS_HARMONICS_RE_GT_ONE = true
PRIME_GRAMMAR_CHANNEL_CONTINUATION_DEFINED = true
PRIME_GRAMMAR_CHANNEL_EQ_FOUR_SECTORS_RE_GT_ONE = true
```

## Part C — pole/residue carriage

CP must already prove simple pole order `-1` at any hypothetical right-half zeta zero.

Now attempt the exact residue statement:

```lean
residue primeGrammarChannelContinuation ρ
  = -(zetaZeroMultiplicity ρ : ℂ)
```

for `riemannZeta ρ = 0` and `1/2 < ρ.re`.

Reuse:

```text
residue_neg_logDeriv_riemannZeta_zero
neg_logDeriv_riemannZeta_sub_principal_zero_isBigO
analyticAt_primePowerCorrectionTerm
```

Do not add a residue axiom. If the pinned residue API makes additivity awkward, prove that the
analytic correction contributes a bounded local remainder and reuse the same principal-part
residue characterization already used in `ZetaPerronResidueInterface.lean`.

If exact residue compiles:

```text
RIGHT_HALF_ZERO_RESIDUE_CARRIED_BY_PRIME_CHANNEL = true
```

At minimum the already stronger-than-before pole-order theorem must compile.

## Part D — attack the oriented coboundary channel immediately

Do not stop after Parts A-C.

Audit and reuse:

```lean
finite_weighted_coboundary_summation_by_parts
grammarPotentialCoboundaryDirichlet
grammarPotentialCoboundaryDirichletTail
grammar_tau15_sub_tau51_eq_potential_coboundary
grammarSectorPrimeDirichlet_initial_tail_re_gt_one
```

The coefficient

```lean
grammarPotentialV2 (p n % 6)
```

is in `{0,1}` for `n >= 2`, so the coboundary is an exact first difference of a bounded state.

Try to prove an unconditional analytic continuation of the COBBOUNDARY coordinate to a region
strictly larger than `Re>1`, ideally `Re>0`, using the compiled finite summation-by-parts identity.

The key remaining analytic series after summation by parts is the difference of canonical weights:

```lean
primeDirichletWeight s n - primeDirichletWeight s (n+1)
```

Do not assume its summability. Prove the strongest region actually obtainable.

If `Re>1/2` continuation compiles, conclude the coboundary coordinate cannot carry CP's right-half
simple pole and remove it from the pole-carrying coordinate set.

If it fails, record the FIRST exact missing estimate/theorem, not a vague diagnosis.

## Part E — continue through the basis; do not stop prematurely

Use the compiled coordinate basis:

```lean
sectorGlobalCoord
sectorStateCoord
sectorCrossCoord
sectorCoboundaryCoord
four_transform_indicators_basis_decomposition
```

and the existing state character:

```lean
grammarPrimeStateChi3
```

Audit whether the state coordinate is already reducible to the Dirichlet character `χ3` / existing
`L(s,χ3)` infrastructure in the repository. Reuse existing objects only. If an exact state-channel
identity with a Dirichlet-L logarithmic derivative exists or can be compiled, do it and determine
its meromorphic/analytic domain without assuming GRH for that L-function.

Then isolate exactly which basis coordinate(s) can still carry CP's mandatory pole.

The target of the tour is not merely a decomposition. It is to reduce LOCK-H to the smallest
possible independently attackable coordinate.

## Part F — closure attempt

After all harmless coordinates are removed, attempt a genuine contradiction for the remaining
pole-carrying coordinate using ONLY already compiled grammatical identities/rigidity and exact
analytic bridges.

A valid terminal theorem must derive, without target-strength premises, either:

```lean
¬ (riemannZeta ρ = 0 ∧ 1/2 < ρ.re)
```

or equivalently the bounded critical-line conclusion.

If such a theorem compiles, reflect by the existing involution to conclude RH and set the RH flags.

If it does NOT compile, STOP at the first exact independent mathematical statement still missing.
Do not rename that statement as a theorem or an assumption.

## Required verification

Run in foreground:

```bash
lake env lean RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean
lake env lean RhGapCriterion/Round26CQThetaPrimeDirichletBridge.lean
lake build
```

Also run:

```bash
grep -R -n -E '\bsorry\b|\badmit\b' \
  RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean \
  RhGapCriterion/Round26CQThetaPrimeDirichletBridge.lean
```

Persist:

```text
formalization/rh_gap_criterion/build_logs/round26cp_target_20260813.log
formalization/rh_gap_criterion/build_logs/round26cq_target_20260813.log
formalization/rh_gap_criterion/build_logs/round26cp_cq_lake_build_20260813.log
formalization/rh_gap_criterion/build_logs/round26cp_cq_axioms_20260813.log
```

Run `#print axioms` for every terminal theorem added.

Only after actual compilation:
- import CQ from `RhGapCriterion.lean`;
- synchronize `CLAUDE.md`, `docs/RH_STRATEGIE_SEMANTIQUE.md`,
  `docs/RH_STRATEGIE_MATHEMATIQUE.md`, `docs/RH_EXPERIMENTS.md`;
- commit and push `main`;
- require clean worktree and `HEAD == origin/main`.

## Required final report

```text
START_SHA =
FINAL_SHA =
REMOTE_MAIN_SHA =
LOCAL_REMOTE_MATCH =
GIT_STATUS_SHORT =

CP_COMPILES =
CQ_COMPILES =
FULL_BUILD =
PLACEHOLDERS =
AXIOM_PROFILE =

PRIME_CHANNEL_SIMPLE_POLE_AT_RIGHT_ZERO =
THETA_MELLIN_EQ_PRIME_DIRICHLET =
FOUR_GRAMMAR_SECTOR_RECOMPOSITION = true
ZETA_EQ_GRAMMAR_PLUS_HARMONICS_RE_GT_ONE =
PRIME_GRAMMAR_CHANNEL_CONTINUATION_DEFINED =
PRIME_GRAMMAR_CHANNEL_EQ_FOUR_SECTORS_RE_GT_ONE =
RIGHT_HALF_ZERO_RESIDUE_CARRIED_BY_PRIME_CHANNEL =
COBOUNDARY_CHANNEL_CONTINUATION_RE_GT_ZERO =
COBOUNDARY_CHANNEL_ANALYTIC_RE_GT_HALF =
STATE_CHANNEL_IDENTIFIED_WITH_EXISTING_L_FUNCTION =
REMAINING_POLE_CARRYING_COORDINATES =

LOCK_H_STATUS =
RIEMANN_HYPOTHESIS_PROVED =
FIRST_EXACT_MISSING_NONTERMINAL_LEMMA =
```

Do not report `LOCK_H_STATUS = CLOSED` unless an unconditional Lean theorem actually excludes every
nontrivial zero with `Re>1/2` and the existing reflection machinery completes the opposite side.
