/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26DAContactDefectWelding

/-!
# Tour 10CV / Round 26-DB — the coboundary Dirichlet channel is summable on `Re(s) > 1`

`Round26CYCoboundaryLogBound.lean` and `Round26DAContactDefectWelding.lean` prove that the
oriented `tau15`/`tau51` coboundary partial sums, weighted by `Real.log (p ·)`, are bounded by a
single logarithm: `|S N| ≤ Real.log (p (N-1))` (`abs_weighted_grammar_coboundary_le_log_p`).

This module packages the coboundary difference as an honest Dirichlet series against the same
`primeDirichletWeight` carrier used throughout `Round26B4GrammarSpectralSectors.lean`, and proves:

1. (`grammarCoboundaryDirichlet_summable_re_gt_one`) The series is summable on `Re(s) > 1`, by
   direct reduction to the already-compiled sector summability
   `grammarSectorPrimeDirichlet_summable_re_gt_one` for `Transform6.tau15` and `Transform6.tau51`
   separately (the coboundary difference is summable because each sector series is, term by
   term).

2. (`grammarCoboundaryDirichlet_eq_sector_difference`) On the same half-plane, the coboundary
   Dirichlet series equals the exact difference of the two sector Dirichlet series, matching the
   already-compiled algebraic identity `grammar_tau15_sub_tau51_eq_potential_coboundary`.

## What this does **not** show, and why

The scientific goal stated for this module was to upgrade the DA logarithmic partial-sum bound
into analyticity strictly to the LEFT of `Re(s) = 1` (ideally on all of `Re(s) > 0`, or at worst
`Re(s) > 1/2`), via a discrete Abel/Dirichlet-test argument using the DA bound on the SIGNED
partial sums `S N`. That argument requires a genuinely different (conditionally convergent, not
absolutely convergent) summability criterion: a bound on the norm of *partial sums* of the
coefficients, together with a monotone-decay estimate on the weight `n ↦ (p n : ℂ) ^ (-s)`
(specifically a bound on `‖(p (k-1) : ℂ) ^ (-s) - (p k : ℂ) ^ (-s)‖`, the discrete analogue of a
derivative bound for `t ↦ t ^ (-s)`).

An explicit search of the available Mathlib Abel-summation / Dirichlet-series infrastructure
(`Mathlib/NumberTheory/AbelSummation.lean`, `Mathlib/NumberTheory/LSeries/SumCoeff.lean`) found
only ABSOLUTE-convergence criteria:

* `summable_mul_of_bigO_atTop` (`AbelSummation.lean`) requires the norm-weighted sum
  `‖f n‖ * ∑ k ∈ Icc 0 n, ‖c k‖` to be `O(1)`, i.e. it needs the sum of the ABSOLUTE VALUES of the
  coefficients `c k` (not their signed partial sums) to stay bounded after weighting.
* `LSeriesSummable_of_sum_norm_bigO` (`LSeries/SumCoeff.lean`) requires
  `∑ k ∈ Icc 1 n, ‖f k‖ = O(n ^ r)`, again a bound on the sum of norms of the coefficients, not on
  the norm of their partial sum.

For the coboundary coefficients `c n = tau15-indicator − tau51-indicator ∈ {-1,0,1}`, the sum of
ABSOLUTE VALUES `∑ ‖c k‖` grows linearly in `N` (every second transition roughly contributes `1`
in absolute value), so neither Mathlib lemma applies: the DA bound is a cancellation
(conditional-convergence) statement, not an absolute-summability statement, and no ready-made
Mathlib "Dirichlet test" (bounded/slowly-growing signed partial sums + monotone decaying weight
⇒ convergence) for this exact discrete, complex-weighted setting was found. Constructing that
test from scratch would additionally require a derivative/mean-value bound on
`(p (k-1) : ℂ) ^ (-s) - (p k : ℂ) ^ (-s)` valid for complex `s`, which was not located either.

Consequently **TARGET 2 (analyticity strictly left of `Re s = 1`) and TARGET 3 (the LOCK-H
consequence at a hypothetical right-half zero) are NOT proved in this module.** Only the `Re(s) >
1` summability and sector-difference identity below are compiled. This is reported plainly as
required: the "logarithmic against `sqrt x`" DA/CY remark remains a SIZE remark, not (yet) an
analytic continuation result, and this module does not change that.

## Scope discipline

No hypothesis is assumed anywhere in this file about `RH`, zero-freeness, boundary vanishing,
`W`, `N`, `N'(1/2,T)`, or any energy quantity. This module says nothing about the cross channel
(shown in `Round26CWTowerContactRigidity.lean`, `cross_not_coboundary`, not to be a coboundary at
all) or the global channel (`Round26CUPrimeChannelCompletion.lean`, where the already-compiled
`meromorphicOrderAt_primeGrammarChannelContinuation_zero` places the right-half pole). LOCK-H
remains OPEN and `RIEMANN_HYPOTHESIS_PROVED` remains `false`.
-/

noncomputable section

open Finset

namespace RhGap

/-! ## TARGET 1 — the coboundary Dirichlet term and its summability on `Re s > 1` -/

/-- Dirichlet series of the oriented `tau15`/`tau51` coboundary against the canonical
prime-Dirichlet weight `primeDirichletWeight`. -/
noncomputable def grammarCoboundaryDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((grammarTransformIndicator Transform6.tau15 n
               - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
             * primeDirichletWeight s n

theorem grammarCoboundaryDirichlet_summable_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((grammarTransformIndicator Transform6.tau15 n
         - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * primeDirichletWeight s n) := by
  have h15 : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau15 n : ℂ) * primeDirichletWeight s n) := by
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one Transform6.tau15 hs
  have h51 : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau51 n : ℂ) * primeDirichletWeight s n) := by
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one Transform6.tau51 hs
  refine (h15.sub h51).congr ?_
  intro n
  push_cast
  ring

theorem grammarCoboundaryDirichlet_eq_sector_difference {s : ℂ} (hs : 1 < s.re) :
    grammarCoboundaryDirichlet s
      = grammarSectorPrimeDirichlet Transform6.tau15 s
        - grammarSectorPrimeDirichlet Transform6.tau51 s := by
  have h15 : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau15 n : ℂ) * primeDirichletWeight s n) := by
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one Transform6.tau15 hs
  have h51 : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau51 n : ℂ) * primeDirichletWeight s n) := by
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one Transform6.tau51 hs
  unfold grammarCoboundaryDirichlet
  rw [grammarSectorPrimeDirichlet_eq_tsum_weight Transform6.tau15 s,
      grammarSectorPrimeDirichlet_eq_tsum_weight Transform6.tau51 s,
      ← h15.tsum_sub h51]
  apply tsum_congr
  intro n
  push_cast
  ring

end RhGap

#check RhGap.grammarCoboundaryDirichlet
#check RhGap.grammarCoboundaryDirichlet_summable_re_gt_one
#check RhGap.grammarCoboundaryDirichlet_eq_sector_difference

#print axioms RhGap.grammarCoboundaryDirichlet_summable_re_gt_one
#print axioms RhGap.grammarCoboundaryDirichlet_eq_sector_difference
