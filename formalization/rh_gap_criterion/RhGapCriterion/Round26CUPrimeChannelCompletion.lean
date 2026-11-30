/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CTPrimeChannelCore

/-!
# Round 26-CU — prime channel completion

Terminal algebraic consequences of the theta/psi/prime-power chain.
-/

open Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

theorem negLogDerivRiemannZeta_eq_primeDirichlet_add_correction
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivRiemannZeta s
      =
    (∑' n : ℕ, primeDirichletWeight s n)
      + s * primePowerCorrectionMellin s := by
  have hpsi := integral_psi_Ioi_one_eq hs
  have hsplit := psiMellin_eq_thetaMellin_add_primePowerCorrection hs
  have htheta := thetaMellin_eq_primeDirichlet hs
  have hzeta := negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt hs
  have hsne : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    norm_num at hs
  rw [hpsi, htheta] at hsplit
  change -logDeriv riemannZeta s
    = (∑' n : ℕ, primeDirichletWeight s n)
      + s * primePowerCorrectionMellin s
  rw [hzeta]
  field_simp [hsne] at hsplit ⊢
  linear_combination hsplit

theorem primeGrammarChannelContinuation_eq_fourGrammarSectors
    {s : ℂ} (hs : 1 < s.re) :
    primeGrammarChannelContinuation s
      =
    ∑ τ : Transform6, grammarSectorPrimeDirichlet τ s := by
  rw [primeGrammarChannelContinuation_eq,
    negLogDerivRiemannZeta_eq_primeDirichlet_add_correction hs,
    ← four_grammar_sector_prime_dirichlet_recomposition_re_gt_one hs]
  ring

theorem analytic_primeGrammarChannel_impossible_at_right_zero
    {ρ : ℂ}
    (hzero : riemannZeta ρ = 0)
    (hre : (1 : ℝ) / 2 < ρ.re)
    (hana : AnalyticAt ℂ primeGrammarChannelContinuation ρ) :
    False := by
  have hpole :=
    meromorphicOrderAt_primeGrammarChannelContinuation_zero hzero hre
  have hnonneg :
      0 ≤ meromorphicOrderAt primeGrammarChannelContinuation ρ :=
    hana.meromorphicOrderAt_nonneg
  rw [hpole] at hnonneg
  have hneg : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  exact (not_le_of_gt hneg) hnonneg

end RhGap

#check RhGap.negLogDerivRiemannZeta_eq_primeDirichlet_add_correction
#check RhGap.primeGrammarChannelContinuation_eq_fourGrammarSectors
#check RhGap.analytic_primeGrammarChannel_impossible_at_right_zero

#print axioms RhGap.negLogDerivRiemannZeta_eq_primeDirichlet_add_correction
#print axioms RhGap.primeGrammarChannelContinuation_eq_fourGrammarSectors
#print axioms RhGap.analytic_primeGrammarChannel_impossible_at_right_zero
