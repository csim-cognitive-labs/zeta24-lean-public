/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.PrimeGrammarQuantitative

/-!
# TDD ciblé : candidats arithmétiques réellement isolés

Ce fichier ne postule pas une nouvelle borne. Il teste seulement les deux formes
arithmétiques qui existent effectivement dans la bibliothèque :

* une borne de `p_k - ϑ(p_k)` aux rangs premiers ;
* une borne uniforme du résidu pondéré `weightedResidual α`.

Le premier TDD mesure exactement ce que la première hypothèse apporte : une bande
`Re ρ ≤ η` pour chaque zéro. Le second mesure la même force pour la loi pondérée.
Les preuves de ces candidats depuis les seuls premiers ne sont pas présentes ici.
Les familles pour tout `η > 1/2` ou `α > 1/2` sont explicitement classées
comme des fermetures conditionnelles, non comme des découvertes arithmétiques.
-/

namespace RHV6Fresh

open RHV3Lean

/-! ## TDD-A : borne de `p_k - ϑ(p_k)` -/

def RankThetaBound (η C : ℝ) : Prop :=
  1 / 2 < η ∧ η ≤ 1 ∧ 0 ≤ C ∧
    ∀ k, |(fnPrimeAtRank k : ℝ) - rankTheta k| ≤ C * (fnPrimeAtRank k : ℝ) ^ η

theorem rankThetaBound_implies_zero_free_strip {η C : ℝ}
    (h : RankThetaBound η C) (w : TrueZero) :
    rZeroRadialPosition w.1 ≤ η := by
  exact zero_free_of_rank_bound h.1 h.2.1 h.2.2.1 h.2.2.2 w

/-! ## TDD-B : borne pondérée -/

def WeightedResidualBound (α B : ℝ) : Prop :=
  1 / 2 < α ∧ α ≤ 1 ∧ ∃ B₀ : ℝ, B ≤ B₀ ∧
    ∀ m, |weightedResidual α m| ≤ B₀

theorem weightedResidualBound_implies_zero_free_strip {α B : ℝ}
    (hα : 1 / 2 < α) (hα1 : α ≤ 1) (h : ∃ B₀, B ≤ B₀ ∧ ∀ m, |weightedResidual α m| ≤ B₀)
    (w : TrueZero) :
    rZeroRadialPosition w.1 ≤ α := by
  obtain ⟨B₀, _, hB⟩ := h
  exact zero_free_of_weighted_residual hα hα1 hB w

/-! ## Statut : familles fermantes, sans les rebaptiser -/

theorem rankTheta_family_is_the_existing_conditional_route
    (h : ∀ η : ℝ, 1 / 2 < η → η ≤ 1 → ∃ C : ℝ, RankThetaBound η C) :
    RiemannHypothesis := by
  refine riemannHypothesis_iff_noLowerSide.mpr (fun z hz => ?_)
  have hβ : rZeroRadialPosition (mirrorMember z).1 ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    set η := min ((rZeroRadialPosition (mirrorMember z).1 + 1 / 2) / 2) 1
    obtain ⟨C, hC⟩ := h η (lt_min (by linarith) (by norm_num)) (min_le_right _ _)
    have hstrip := rankThetaBound_implies_zero_free_strip hC (mirrorMember z)
    have hmin := le_trans hstrip (min_le_left _ _)
    linarith
  rw [mirrorMember_radial] at hβ
  linarith

theorem weightedResidual_family_is_the_existing_conditional_route
    (h : ∀ α : ℝ, 1 / 2 < α → α ≤ 1 → ∃ B, ∀ m, |weightedResidual α m| ≤ B) :
    RiemannHypothesis :=
  riemannHypothesis_of_weighted_residual h

#print axioms rankThetaBound_implies_zero_free_strip
#print axioms weightedResidualBound_implies_zero_free_strip
#print axioms rankTheta_family_is_the_existing_conditional_route
#print axioms weightedResidual_family_is_the_existing_conditional_route

end RHV6Fresh
