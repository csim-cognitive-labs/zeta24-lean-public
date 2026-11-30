# Tour 10CV Terminal Dependency Ledger — 2026-08-13

## Repository Synchronization

THEOREM_NEEDED: canonical CP source
SEARCH_PERFORMED:
- `git ls-remote origin refs/heads/main`
- `git fetch origin --prune`
- `git show 9f2e563c:formalization/rh_gap_criterion/RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean`
EXISTING_CLOSEST_THEOREM:
- `RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero`
REUSED_OR_NEW: reused canonical source from GitHub history, then mechanically repaired proof elaboration
REASON_NEW_THEOREM_REQUIRED: none

## CP Pole Isolation

THEOREM_NEEDED: simple pole of exact prime channel at right-half zeta zero
SEARCH_PERFORMED:
- `rg -n "primeGrammarChannelContinuation|meromorphicOrderAt_primeGrammarChannelContinuation_zero|primePowerCorrectionMellin|meromorphicOrderAt_neg_logDeriv_riemannZeta_zero" formalization research docs CLAUDE.md`
- `rg -n "meromorphicOrderAt_add_eq_left_of_lt|AnalyticAt.meromorphicOrderAt_nonneg" RhGapCriterion .lake/packages/mathlib/Mathlib`
EXISTING_CLOSEST_THEOREM:
- `RhGap.meromorphicOrderAt_neg_logDeriv_riemannZeta_zero`
- `RhGap.analyticAt_primePowerCorrectionMellin`
- `RhGap.primePowerCorrectionMellin_analyticOn_right_half_plane`
REUSED_OR_NEW: reused; CP source existed in canonical history
REASON_NEW_THEOREM_REQUIRED: canonical CP file was not present before remote refresh

## Prime Enumeration Dirichlet Reindexing

THEOREM_NEEDED:
```lean
∑' q : ℕ,
  ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
    * (q : ℂ) ^ (-s)
=
∑' n : ℕ, primeDirichletWeight s n
```
SEARCH_PERFORMED:
- `rg -n "tsum.*primeIndicator|primeIndicator.*tsum|Nat\\.nth_count|Nat\\.count.*Prime|nth_count|count_nth|grammarPrimeIndicator_at_p|primeDirichletWeight.*primeIndicator|reindex.*prime|Equiv.*Prime|Subtype.*Prime" RhGapCriterion .lake/packages/mathlib/Mathlib`
- `rg -n "tsum.*Equiv|Equiv.*tsum|Summable.*subtype|tsum_subtype|HasSum.*subtype|Nat\\.nth.*infinite" .lake/packages/mathlib/Mathlib RhGapCriterion`
EXISTING_CLOSEST_THEOREM:
- `RhGap.grammarPrimeIndicator_at_p`
- `Nat.nth_count`
- `Nat.count_nth_of_infinite Nat.infinite_setOf_prime`
- `RhGap.primeDirichletWeight_summable_re_gt_one`
REUSED_OR_NEW: new
REASON_NEW_THEOREM_REQUIRED: no compiled infinite `tsum` reindexing from prime-valued support to `Nat.nth Nat.Prime` was found
COMPILED_THEOREM:
- `RhGap.prime_enumeration_dirichlet_reindexing`

## Theta Mellin Bridge

THEOREM_NEEDED:
```lean
∫ x in Set.Ioi (1 : ℝ),
    (Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1)
=
(∑' n : ℕ, primeDirichletWeight s n) / s
```
SEARCH_PERFORMED:
- `rg -n "hasSum_indicator_grammarSector_eq_theta|grammarSectorMellinValueTerm|integral_grammarSectorMellinValueTerm|sum_grammarThetaSector_eq_chebyshevTheta|hasSum_integral_of_summable_integral_norm|summable_integral_norm_vonMangoldtMellinTerm" RhGapCriterion`
EXISTING_CLOSEST_THEOREM:
- `RhGap.hasSum_grammarSectorMellinValueTerm`
- `RhGap.grammarSectorMellinValueTerm_integrableOn`
- `RhGap.integral_grammarSectorMellinValueTerm`
- `RhGap.integral_psi_Ioi_one_eq`
- `RhGap.summable_integral_norm_vonMangoldtMellinTerm`
REUSED_OR_NEW: open
REASON_NEW_THEOREM_REQUIRED: the theta/prime value-layer analogue of `summable_integral_norm_vonMangoldtMellinTerm` was not found

FIRST_EXACT_MISSING_NONTERMINAL_LEMMA:
```lean
theorem summable_integral_norm_primeThetaMellinValueTerm
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : ℕ =>
      ∫ x,
        ‖primeThetaMellinValueTerm s q x‖
          ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))) := by
  ...
```
WHY_NOT_ALREADY_COMPILED:
- The repository has `summable_integral_norm_vonMangoldtMellinTerm` for `ψ`.
- The repository has `grammarSectorMellinValueTerm_integrableOn` and
  `integral_grammarSectorMellinValueTerm` for one theta sector.
- No compiled total-prime or sector-prime `L¹` summability theorem for the theta
  value layers was found.
WHY_NOT_TARGET_STRENGTH:
- It is a standard absolute-convergence statement on `Re(s)>1`, strictly inside the
  classical Dirichlet-series half-plane.
- It does not mention zeta zeros, right-half zero absence, boundary vanishing,
  zero-density, or RH.
DIRECT_DEPENDENCIES:
- elementary bound `|log q| q^{-σ}` summable for `σ>1`
- `primeIndicator q ∈ {0,1}`
- `integral_Ioi_rpow_neg_sigma_sub_one`
- `MeasureTheory.hasSum_integral_of_summable_integral_norm`
