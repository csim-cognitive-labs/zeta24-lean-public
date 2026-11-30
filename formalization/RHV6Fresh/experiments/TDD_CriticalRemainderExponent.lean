/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.RemainderExponent

/-!
# TDD — Critical remainder exponent (2026-10-22)

TESTS CONDITIONNELS, PAS UNE PREUVE INCONDITIONNELLE DE RH.
Les proprietes non etablies sont des hypotheses locales explicites.
Aucun `axiom`, `sorry` ou `admit` n'est ajoute a la bibliotheque.
Compiler avec: lake env lean RHV6Fresh/experiments/TDD_CriticalRemainderExponent.lean
Depuis formalization/RHV6Fresh.
-/

namespace RHV6Fresh

open RHV3Lean

/-- TDD 1: l'unique borne critique sur l'exposant suffit. -/
example (hCritical : remainderExponent ≤ (1 / 2 : ℝ)) :
    RiemannHypothesis := by
  apply riemannHypothesis_iff_remainderExponent_eq_half.mpr
  exact le_antisymm hCritical remainderExponent_mem_bracket.1

/-- TDD 2: une borne globale de croissance O(sqrt x) suffit. -/
example (hSqrt : ∃ C : ℝ, ∀ x : ℝ, 1 < x →
    ‖smoothedRemainder x‖ ≤ C * x ^ (1 / 2 : ℝ)) :
    RiemannHypothesis := by
  obtain ⟨C, hC⟩ := hSqrt
  have hMember : (1 / 2 : ℝ) ∈ remainderExponents := ⟨C, hC⟩
  have hCritical : remainderExponent ≤ (1 / 2 : ℝ) :=
    csInf_le remainderExponents_bddBelow hMember
  exact (riemannHypothesis_iff_remainderExponent_eq_half).mpr
    (le_antisymm hCritical remainderExponent_mem_bracket.1)

/-- TDD 3: la famille des bornes O(x^(1/2+epsilon)) suffit. -/
example (hAllEps : ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ x : ℝ, 1 < x →
      ‖smoothedRemainder x‖ ≤ C * x ^ ((1 / 2 : ℝ) + ε)) :
    RiemannHypothesis := by
  exact riemannHypothesis_iff_remainder_growth_all_eps.mpr hAllEps

/-- TDD 4: sous la borne critique, chaque paire miroir est sur la ligne. -/
example (hCritical : remainderExponent ≤ (1 / 2 : ℝ)) (z : TrueZero) :
    rZeroRadialPosition z.1 = 1 / 2 := by
  have hPair := mirror_pair_exponent_le_remainderExponent z
  have hUpper : rZeroRadialPosition z.1 ≤ 1 / 2 :=
    le_trans (le_max_left _ _) (le_trans hPair hCritical)
  have hLower : 1 / 2 ≤ rZeroRadialPosition z.1 := by
    have hh : 1 - rZeroRadialPosition z.1 ≤ 1 / 2 :=
      le_trans (le_max_right _ _) (le_trans hPair hCritical)
    linarith
  exact le_antisymm hUpper hLower

/-- TDD 5: la borne θ*=1/2 est exactement RH, pas une premisse independante. -/
example : (remainderExponent ≤ (1 / 2 : ℝ)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact (riemannHypothesis_iff_remainderExponent_eq_half).mpr
      (le_antisymm h remainderExponent_mem_bracket.1)
  · intro h
    exact le_of_eq ((riemannHypothesis_iff_remainderExponent_eq_half).mp h)

#print axioms riemannHypothesis_iff_remainderExponent_eq_half
#print axioms mirror_pair_exponent_le_remainderExponent

end RHV6Fresh
