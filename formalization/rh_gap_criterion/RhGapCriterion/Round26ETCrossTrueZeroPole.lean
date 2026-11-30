/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CUPrimeChannelCompletion
import RhGapCriterion.Round26ERCrossChannelReduction
import RhGapCriterion.Round26ESOrientedPrincipalPartGeneric

/-!
# Round 26-ET — the two oriented continuations share ONE Laurent datum, PARAMETERIZED by `Corr`

This module chains the already-compiled pieces `Round26CP/CU` (pole carriage of the raw
prime-channel continuation), `Round26ER` (exact reduction of the cross series), and
`Round26EQ/ES` (holomorphy of the cobord channel and the generic oriented-pair machinery) into
one canonical construction:

* `globalTailContinuation` — the canonical meromorphic continuation of the GLOBAL TAIL series
  `globalPrimeDirichletTail`, obtained from `primeGrammarChannelContinuation` by removing the
  entire finite correction `crossInitialCorrection`.
* `crossChannelContinuation Corr` — PARAMETERIZED by an arbitrary candidate continuation `Corr`
  of the adjacent character-correlation channel. No existence of `Corr` is asserted anywhere.
* `orientedTau15Cont Corr` / `orientedTau51Cont Corr` — the two oriented halves built from
  `crossChannelContinuation Corr` and the already-holomorphic `coboundaryChannelLimit`.

The terminal theorem `orientedTau_trailingCoeff_value` shows that, PROVIDED `Corr` is analytic at
a hypothetical right-half zero `ρ` (a hypothesis carried explicitly in the type, never
discharged), the common oriented Laurent datum at `ρ` is entirely determined by the global zeta
channel `primeGrammarChannelContinuation`, independently of the grammar, the prime scale, or the
orientation. No existence of `Corr`, no `Re ρ = 1/2`, no `RiemannHypothesis`, and no
`orientedFidelitySurface` is assumed anywhere in this module.
-/

noncomputable section

open Filter Topology

namespace RhGap

/-! ## T0 — the two oriented sectors sum to the TAIL of the cross series -/

theorem grammarTransformIndicator_tau15_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) :
    grammarTransformIndicator Transform6.tau15 n = 0 := by
  interval_cases n
  · unfold grammarTransformIndicator
    rw [show (0 : ℕ) + 1 = 1 from rfl, p_zero, p_one]
    norm_num [transformOf]; decide
  · unfold grammarTransformIndicator
    rw [show (1 : ℕ) + 1 = 2 from rfl, p_one, p_two]
    norm_num [transformOf]; decide

theorem grammarTransformIndicator_tau51_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) :
    grammarTransformIndicator Transform6.tau51 n = 0 := by
  interval_cases n
  · unfold grammarTransformIndicator
    rw [show (0 : ℕ) + 1 = 1 from rfl, p_zero, p_one]
    norm_num [transformOf]; decide
  · unfold grammarTransformIndicator
    rw [show (1 : ℕ) + 1 = 2 from rfl, p_one, p_two]
    norm_num [transformOf]; decide

/-- **The two oriented sectors `tau15`, `tau51` sum EXACTLY to the tail of the cross series**
(the first two exceptional indices `n=0,1` contribute nothing to either oriented sector, so the
sum of the two raw sector series is the TAIL of the cross series, not the whole cross series). -/
theorem sector_tau15_add_tau51_eq_crossTail_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    grammarSectorPrimeDirichlet Transform6.tau15 s
      + grammarSectorPrimeDirichlet Transform6.tau51 s
      = grammarCrossPrimeDirichletTail s := by
  have hinit15 : grammarSectorPrimeDirichletInitial Transform6.tau15 s = 0 := by
    rw [grammarSectorPrimeDirichletInitial_explicit,
      grammarTransformIndicator_tau15_eq_zero_of_lt_two (n := 0) (by norm_num),
      grammarTransformIndicator_tau15_eq_zero_of_lt_two (n := 1) (by norm_num)]
    simp
  have hinit51 : grammarSectorPrimeDirichletInitial Transform6.tau51 s = 0 := by
    rw [grammarSectorPrimeDirichletInitial_explicit,
      grammarTransformIndicator_tau51_eq_zero_of_lt_two (n := 0) (by norm_num),
      grammarTransformIndicator_tau51_eq_zero_of_lt_two (n := 1) (by norm_num)]
    simp
  rw [grammarSectorPrimeDirichlet_initial_tail_re_gt_one Transform6.tau15 hs,
    grammarSectorPrimeDirichlet_initial_tail_re_gt_one Transform6.tau51 hs,
    hinit15, hinit51, zero_add, zero_add]
  unfold grammarSectorPrimeDirichletTail grammarCrossPrimeDirichletTail
  rw [← (grammarSectorPrimeDirichlet_tail_summable_re_gt_one Transform6.tau15 hs).tsum_add
      (grammarSectorPrimeDirichlet_tail_summable_re_gt_one Transform6.tau51 hs)]
  apply tsum_congr
  intro n
  exact grammar_tau15_add_tau51_weighted_term_eq_cross (n := n + 2) (by omega) s

/-! ## T1 — canonical continuation of the GLOBAL TAIL channel -/

/-- Canonical continuation of the global-tail channel: the already-continued full prime
channel, minus the ENTIRE finite initial correction. No new object is introduced. -/
def globalTailContinuation (s : ℂ) : ℂ :=
  primeGrammarChannelContinuation s - crossInitialCorrection s

theorem globalTailContinuation_eq_raw_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    globalTailContinuation s = globalPrimeDirichletTail s := by
  have hsum := primeDirichletWeight_summable_re_gt_one hs
  unfold globalTailContinuation
  rw [primeGrammarChannelContinuation_eq_fourGrammarSectors hs,
    four_grammar_sector_prime_dirichlet_recomposition_re_gt_one hs]
  unfold crossInitialCorrection globalPrimeDirichletTail
  rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  ring

theorem globalTailContinuation_meromorphicAt {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    MeromorphicAt globalTailContinuation s := by
  have hmain := meromorphicAt_primeGrammarChannelContinuation hs
  have hcorr : MeromorphicAt crossInitialCorrection s :=
    (crossInitialCorrection_differentiable.analyticAt s).meromorphicAt
  exact hmain.sub hcorr

/-- Auxiliary: `globalTailContinuation` equals `primeGrammarChannelContinuation` plus the
negated (entire) initial correction, at the function level. -/
theorem globalTailContinuation_eq_add_neg :
    globalTailContinuation = primeGrammarChannelContinuation + (-crossInitialCorrection) := by
  funext z
  show globalTailContinuation z = primeGrammarChannelContinuation z + (-crossInitialCorrection) z
  unfold globalTailContinuation
  simp only [Pi.neg_apply]
  ring

theorem globalTailContinuation_order_at_true_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt globalTailContinuation ρ = ((-1 : ℤ) : WithTop ℤ) := by
  have hmainOrder := meromorphicOrderAt_primeGrammarChannelContinuation_zero hρ hre
  have hcorrAna : AnalyticAt ℂ crossInitialCorrection ρ :=
    crossInitialCorrection_differentiable.analyticAt ρ
  have hcorrNeg : MeromorphicAt (-crossInitialCorrection) ρ := hcorrAna.neg.meromorphicAt
  have hcorrNonneg : 0 ≤ meromorphicOrderAt (-crossInitialCorrection) ρ :=
    hcorrAna.neg.meromorphicOrderAt_nonneg
  have hneg1lt0 : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hlt : meromorphicOrderAt primeGrammarChannelContinuation ρ
      < meromorphicOrderAt (-crossInitialCorrection) ρ := by
    rw [hmainOrder]; exact lt_of_lt_of_le hneg1lt0 hcorrNonneg
  have horder := meromorphicOrderAt_add_eq_left_of_lt hcorrNeg hlt
  rw [globalTailContinuation_eq_add_neg, horder, hmainOrder]

theorem globalTailContinuation_trailingCoeff_at_true_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicTrailingCoeffAt globalTailContinuation ρ
      = meromorphicTrailingCoeffAt primeGrammarChannelContinuation ρ := by
  have hmainOrder := meromorphicOrderAt_primeGrammarChannelContinuation_zero hρ hre
  have hcorrAna : AnalyticAt ℂ crossInitialCorrection ρ :=
    crossInitialCorrection_differentiable.analyticAt ρ
  have hcorrNeg : MeromorphicAt (-crossInitialCorrection) ρ := hcorrAna.neg.meromorphicAt
  have hcorrNonneg : 0 ≤ meromorphicOrderAt (-crossInitialCorrection) ρ :=
    hcorrAna.neg.meromorphicOrderAt_nonneg
  have hneg1lt0 : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hlt : meromorphicOrderAt primeGrammarChannelContinuation ρ
      < meromorphicOrderAt (-crossInitialCorrection) ρ := by
    rw [hmainOrder]; exact lt_of_lt_of_le hneg1lt0 hcorrNonneg
  have htrail :=
    MeromorphicAt.meromorphicTrailingCoeffAt_add_eq_left_of_lt hcorrNeg hlt
  rw [globalTailContinuation_eq_add_neg]
  exact htrail

/-! ## T2 — `crossChannelContinuation` PARAMETERIZED by an arbitrary candidate `Corr`, no
existence of `Corr` asserted -/

/-- Canonical continuation of the cross series, PARAMETERIZED by a candidate continuation `Corr`
of the adjacent character-correlation channel. No existence of `Corr` is asserted: this is a
PARAMETERIZED definition. -/
def crossChannelContinuation (Corr : ℂ → ℂ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * globalTailContinuation s - (1 / 2 : ℂ) * Corr s

theorem crossChannelContinuation_eq_raw_re_gt_one
    {Corr : ℂ → ℂ}
    (hCorr : ∀ s : ℂ, 1 < s.re → Corr s = consecutivePrimeCharacterCorrelationDirichlet s)
    {s : ℂ} (hs : 1 < s.re) :
    crossChannelContinuation Corr s = grammarCrossPrimeDirichletTail s := by
  unfold crossChannelContinuation
  rw [globalTailContinuation_eq_raw_re_gt_one hs, hCorr s hs,
    grammarCrossPrimeDirichletTail_eq_global_tail_sub_character_correlation_re_gt_one hs]

theorem crossChannelContinuation_meromorphicAt
    {Corr : ℂ → ℂ} {s : ℂ} (hCorrAna : AnalyticAt ℂ Corr s) (hs : (1 : ℝ) / 2 < s.re) :
    MeromorphicAt (crossChannelContinuation Corr) s := by
  have hG := globalTailContinuation_meromorphicAt hs
  have hHalfG : MeromorphicAt (fun z => (1 / 2 : ℂ) * globalTailContinuation z) s :=
    (MeromorphicAt.const (1 / 2 : ℂ) s).mul hG
  have hHalfC : MeromorphicAt (fun z => (1 / 2 : ℂ) * Corr z) s :=
    (analyticAt_const.mul hCorrAna).meromorphicAt
  have heq : crossChannelContinuation Corr
      = (fun z => (1 / 2 : ℂ) * globalTailContinuation z)
        - (fun z => (1 / 2 : ℂ) * Corr z) := by
    funext z
    unfold crossChannelContinuation
    simp only [Pi.sub_apply]
  rw [heq]
  exact hHalfG.sub hHalfC

theorem crossChannelContinuation_order_at_true_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt (crossChannelContinuation Corr) ρ = ((-1 : ℤ) : WithTop ℤ) := by
  have hGorder := globalTailContinuation_order_at_true_zero hρ hre
  have hHalfGorder : meromorphicOrderAt (fun z => (1 / 2 : ℂ) * globalTailContinuation z) ρ
      = meromorphicOrderAt globalTailContinuation ρ :=
    meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num)
  have hCorrHalfAna : AnalyticAt ℂ (fun z => (1 / 2 : ℂ) * Corr z) ρ :=
    analyticAt_const.mul hCorrAna
  have hCorrHalfNegMero : MeromorphicAt (fun z => -((1 / 2 : ℂ) * Corr z)) ρ :=
    hCorrHalfAna.neg.meromorphicAt
  have hCorrHalfNonneg : 0 ≤ meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * Corr z)) ρ :=
    hCorrHalfAna.neg.meromorphicOrderAt_nonneg
  have hneg1lt0 : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hlt : meromorphicOrderAt (fun z => (1 / 2 : ℂ) * globalTailContinuation z) ρ
      < meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * Corr z)) ρ := by
    rw [hHalfGorder, hGorder]
    exact lt_of_lt_of_le hneg1lt0 hCorrHalfNonneg
  have horder := meromorphicOrderAt_add_eq_left_of_lt hCorrHalfNegMero hlt
  have heq : crossChannelContinuation Corr
      = (fun z => (1 / 2 : ℂ) * globalTailContinuation z)
        + (fun z => -((1 / 2 : ℂ) * Corr z)) := by
    funext z
    unfold crossChannelContinuation
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [heq, horder, hHalfGorder, hGorder]

theorem crossChannelContinuation_trailingCoeff_at_true_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicTrailingCoeffAt (crossChannelContinuation Corr) ρ
      = (1 / 2 : ℂ) * meromorphicTrailingCoeffAt primeGrammarChannelContinuation ρ := by
  have hGorder := globalTailContinuation_order_at_true_zero hρ hre
  have hGtrail := globalTailContinuation_trailingCoeff_at_true_zero hρ hre
  have hGmero := globalTailContinuation_meromorphicAt hre
  have hHalfGorder : meromorphicOrderAt (fun z => (1 / 2 : ℂ) * globalTailContinuation z) ρ
      = meromorphicOrderAt globalTailContinuation ρ :=
    meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num)
  have hHalfGtrail : meromorphicTrailingCoeffAt (fun z => (1 / 2 : ℂ) * globalTailContinuation z) ρ
      = (1 / 2 : ℂ) * meromorphicTrailingCoeffAt globalTailContinuation ρ := by
    have hconstMero : MeromorphicAt (fun _ : ℂ => (1 / 2 : ℂ)) ρ := MeromorphicAt.const _ _
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_fun_mul hconstMero hGmero,
      meromorphicTrailingCoeffAt_const]
  have hCorrHalfAna : AnalyticAt ℂ (fun z => (1 / 2 : ℂ) * Corr z) ρ :=
    analyticAt_const.mul hCorrAna
  have hCorrHalfNegMero : MeromorphicAt (fun z => -((1 / 2 : ℂ) * Corr z)) ρ :=
    hCorrHalfAna.neg.meromorphicAt
  have hCorrHalfNonneg : 0 ≤ meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * Corr z)) ρ :=
    hCorrHalfAna.neg.meromorphicOrderAt_nonneg
  have hneg1lt0 : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hlt : meromorphicOrderAt (fun z => (1 / 2 : ℂ) * globalTailContinuation z) ρ
      < meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * Corr z)) ρ := by
    rw [hHalfGorder, hGorder]
    exact lt_of_lt_of_le hneg1lt0 hCorrHalfNonneg
  have htrail := MeromorphicAt.meromorphicTrailingCoeffAt_add_eq_left_of_lt hCorrHalfNegMero hlt
  have heq : crossChannelContinuation Corr
      = (fun z => (1 / 2 : ℂ) * globalTailContinuation z)
        + (fun z => -((1 / 2 : ℂ) * Corr z)) := by
    funext z
    unfold crossChannelContinuation
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [heq, htrail, hHalfGtrail, hGtrail]

/-! ## T3 — canonical ORIENTED continuations -/

def orientedTau15Cont (Corr : ℂ → ℂ) (s : ℂ) : ℂ :=
  (crossChannelContinuation Corr s + coboundaryChannelLimit s) / 2

def orientedTau51Cont (Corr : ℂ → ℂ) (s : ℂ) : ℂ :=
  (crossChannelContinuation Corr s - coboundaryChannelLimit s) / 2

theorem orientedTau15Cont_eq_raw_re_gt_one
    {Corr : ℂ → ℂ}
    (hCorr : ∀ s : ℂ, 1 < s.re → Corr s = consecutivePrimeCharacterCorrelationDirichlet s)
    {s : ℂ} (hs : 1 < s.re) :
    orientedTau15Cont Corr s = grammarSectorPrimeDirichlet Transform6.tau15 s := by
  unfold orientedTau15Cont
  rw [crossChannelContinuation_eq_raw_re_gt_one hCorr hs,
    coboundaryChannelLimit_eq_sector_difference hs]
  have hT0 := sector_tau15_add_tau51_eq_crossTail_re_gt_one hs
  rw [← hT0]; ring

theorem orientedTau51Cont_eq_raw_re_gt_one
    {Corr : ℂ → ℂ}
    (hCorr : ∀ s : ℂ, 1 < s.re → Corr s = consecutivePrimeCharacterCorrelationDirichlet s)
    {s : ℂ} (hs : 1 < s.re) :
    orientedTau51Cont Corr s = grammarSectorPrimeDirichlet Transform6.tau51 s := by
  unfold orientedTau51Cont
  rw [crossChannelContinuation_eq_raw_re_gt_one hCorr hs,
    coboundaryChannelLimit_eq_sector_difference hs]
  have hT0 := sector_tau15_add_tau51_eq_crossTail_re_gt_one hs
  rw [← hT0]; ring

theorem orientedTau51Cont_meromorphicAt
    {Corr : ℂ → ℂ} {s : ℂ} (hCorrAna : AnalyticAt ℂ Corr s) (hs : (1 : ℝ) / 2 < s.re) :
    MeromorphicAt (orientedTau51Cont Corr) s := by
  have hCross := crossChannelContinuation_meromorphicAt hCorrAna hs
  have hzpos : 0 < s.re := lt_trans (by norm_num) hs
  have hCob : AnalyticAt ℂ coboundaryChannelLimit s := coboundaryChannelLimit_analyticAt hzpos
  have heq : orientedTau51Cont Corr
      = (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z)
        - (fun z => (1 / 2 : ℂ) * coboundaryChannelLimit z) := by
    funext z
    unfold orientedTau51Cont
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact ((MeromorphicAt.const (1 / 2 : ℂ) s).mul hCross).sub
    ((analyticAt_const.mul hCob).meromorphicAt)

theorem orientedTau51Cont_order_at_true_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ) (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt (orientedTau51Cont Corr) ρ = ((-1 : ℤ) : WithTop ℤ) := by
  have hCrossOrder := crossChannelContinuation_order_at_true_zero hCorrAna hρ hre
  have hzpos : 0 < ρ.re := lt_trans (by norm_num) hre
  have hHalfCrossOrder :
      meromorphicOrderAt (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z) ρ
        = meromorphicOrderAt (crossChannelContinuation Corr) ρ :=
    meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num)
  have hCobAna : AnalyticAt ℂ coboundaryChannelLimit ρ := coboundaryChannelLimit_analyticAt hzpos
  have hCobHalfAna : AnalyticAt ℂ (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ :=
    (analyticAt_const.mul hCobAna).neg
  have hCobHalfMero : MeromorphicAt (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ :=
    hCobHalfAna.meromorphicAt
  have hCobHalfNonneg :
      0 ≤ meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ :=
    hCobHalfAna.meromorphicOrderAt_nonneg
  have hneg1lt0 : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hlt : meromorphicOrderAt (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z) ρ
      < meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ := by
    rw [hHalfCrossOrder, hCrossOrder]
    exact lt_of_lt_of_le hneg1lt0 hCobHalfNonneg
  have horder := meromorphicOrderAt_add_eq_left_of_lt hCobHalfMero hlt
  have heq : orientedTau51Cont Corr
      = (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z)
        + (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) := by
    funext z
    unfold orientedTau51Cont
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [heq, horder, hHalfCrossOrder, hCrossOrder]

theorem orientedTau51Cont_trailingCoeff_at_true_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ) (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicTrailingCoeffAt (orientedTau51Cont Corr) ρ
      = (1 / 4 : ℂ) * meromorphicTrailingCoeffAt primeGrammarChannelContinuation ρ := by
  have hCrossOrder := crossChannelContinuation_order_at_true_zero hCorrAna hρ hre
  have hCrossTrail := crossChannelContinuation_trailingCoeff_at_true_zero hCorrAna hρ hre
  have hCrossMero := crossChannelContinuation_meromorphicAt hCorrAna hre
  have hzpos : 0 < ρ.re := lt_trans (by norm_num) hre
  have hHalfCrossOrder :
      meromorphicOrderAt (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z) ρ
        = meromorphicOrderAt (crossChannelContinuation Corr) ρ :=
    meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num)
  have hHalfCrossTrail :
      meromorphicTrailingCoeffAt (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z) ρ
        = (1 / 2 : ℂ) * meromorphicTrailingCoeffAt (crossChannelContinuation Corr) ρ := by
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_fun_mul (MeromorphicAt.const _ _) hCrossMero,
      meromorphicTrailingCoeffAt_const]
  have hCobAna : AnalyticAt ℂ coboundaryChannelLimit ρ := coboundaryChannelLimit_analyticAt hzpos
  have hCobHalfAna : AnalyticAt ℂ (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ :=
    (analyticAt_const.mul hCobAna).neg
  have hCobHalfMero : MeromorphicAt (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ :=
    hCobHalfAna.meromorphicAt
  have hCobHalfNonneg :
      0 ≤ meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ :=
    hCobHalfAna.meromorphicOrderAt_nonneg
  have hneg1lt0 : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hlt : meromorphicOrderAt (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z) ρ
      < meromorphicOrderAt (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) ρ := by
    rw [hHalfCrossOrder, hCrossOrder]
    exact lt_of_lt_of_le hneg1lt0 hCobHalfNonneg
  have htrail := MeromorphicAt.meromorphicTrailingCoeffAt_add_eq_left_of_lt hCobHalfMero hlt
  have heq : orientedTau51Cont Corr
      = (fun z => (1 / 2 : ℂ) * crossChannelContinuation Corr z)
        + (fun z => -((1 / 2 : ℂ) * coboundaryChannelLimit z)) := by
    funext z
    unfold orientedTau51Cont
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [heq, htrail, hHalfCrossTrail, hCrossTrail]
  ring

theorem orientedTauCont_isPair (Corr : ℂ → ℂ) :
    IsOrientedContinuationPair (orientedTau15Cont Corr) (orientedTau51Cont Corr) := by
  intro s _
  unfold orientedTau15Cont orientedTau51Cont
  ring

theorem orientedTau15Cont_order_at_true_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ) (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt (orientedTau15Cont Corr) ρ = ((-1 : ℤ) : WithTop ℤ) := by
  have hpair := orientedTauCont_isPair Corr
  have hzpos : 0 < ρ.re := lt_trans (by norm_num) hre
  have hF51mero := orientedTau51Cont_meromorphicAt hCorrAna hre
  have hF51order := orientedTau51Cont_order_at_true_zero hCorrAna hρ hre
  have hpole : meromorphicOrderAt (orientedTau51Cont Corr) ρ < 0 := by
    rw [hF51order]; exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have := orientedPair_meromorphicOrderAt_eq hpair hzpos hF51mero hpole
  rw [this, hF51order]

/-- **LES DEUX ORIENTATIONS ONT LE MÊME COEFFICIENT DOMINANT AU VRAI ZÉRO.** -/
theorem orientedTau_trailingCoeff_eq
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ) (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicTrailingCoeffAt (orientedTau15Cont Corr) ρ
      = meromorphicTrailingCoeffAt (orientedTau51Cont Corr) ρ := by
  have hpair := orientedTauCont_isPair Corr
  have hzpos : 0 < ρ.re := lt_trans (by norm_num) hre
  have hF51mero := orientedTau51Cont_meromorphicAt hCorrAna hre
  have hF51order := orientedTau51Cont_order_at_true_zero hCorrAna hρ hre
  have hpole : meromorphicOrderAt (orientedTau51Cont Corr) ρ < 0 := by
    rw [hF51order]; exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  exact orientedPair_meromorphicTrailingCoeffAt_eq hpair hzpos hF51mero hpole

/-- **ET SA VALEUR NE DÉPEND QUE DU CANAL ZÊTA GLOBAL.**

Le datum de Laurent orienté commun ne dépend d'aucune donnée grammaticale, d'aucune
échelle première et d'aucune orientation : il est entièrement déterminé par le canal
zêta global au point rho. -/
theorem orientedTau_trailingCoeff_value
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ) (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicTrailingCoeffAt (orientedTau15Cont Corr) ρ
      = (1 / 4 : ℂ) * meromorphicTrailingCoeffAt primeGrammarChannelContinuation ρ := by
  rw [orientedTau_trailingCoeff_eq hCorrAna hρ hre,
    orientedTau51Cont_trailingCoeff_at_true_zero hCorrAna hρ hre]

end RhGap

#check @RhGap.sector_tau15_add_tau51_eq_crossTail_re_gt_one
#check @RhGap.globalTailContinuation_eq_raw_re_gt_one
#check @RhGap.globalTailContinuation_meromorphicAt
#check @RhGap.globalTailContinuation_order_at_true_zero
#check @RhGap.globalTailContinuation_trailingCoeff_at_true_zero
#check @RhGap.crossChannelContinuation_eq_raw_re_gt_one
#check @RhGap.crossChannelContinuation_order_at_true_zero
#check @RhGap.crossChannelContinuation_trailingCoeff_at_true_zero
#check @RhGap.orientedTau15Cont_eq_raw_re_gt_one
#check @RhGap.orientedTau51Cont_eq_raw_re_gt_one
#check @RhGap.orientedTau15Cont_order_at_true_zero
#check @RhGap.orientedTau51Cont_order_at_true_zero
#check @RhGap.orientedTau_trailingCoeff_eq
#check @RhGap.orientedTau_trailingCoeff_value

#print axioms RhGap.sector_tau15_add_tau51_eq_crossTail_re_gt_one
#print axioms RhGap.globalTailContinuation_eq_raw_re_gt_one
#print axioms RhGap.globalTailContinuation_meromorphicAt
#print axioms RhGap.globalTailContinuation_order_at_true_zero
#print axioms RhGap.globalTailContinuation_trailingCoeff_at_true_zero
#print axioms RhGap.crossChannelContinuation_eq_raw_re_gt_one
#print axioms RhGap.crossChannelContinuation_order_at_true_zero
#print axioms RhGap.crossChannelContinuation_trailingCoeff_at_true_zero
#print axioms RhGap.orientedTau15Cont_eq_raw_re_gt_one
#print axioms RhGap.orientedTau51Cont_eq_raw_re_gt_one
#print axioms RhGap.orientedTau15Cont_order_at_true_zero
#print axioms RhGap.orientedTau51Cont_order_at_true_zero
#print axioms RhGap.orientedTau_trailingCoeff_eq
#print axioms RhGap.orientedTau_trailingCoeff_value
