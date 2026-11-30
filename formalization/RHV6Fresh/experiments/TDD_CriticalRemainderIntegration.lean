/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.OffAmplificationAudit
import RHV6Fresh.Terminal.OnLineBetaEqPrevious

/-!
# TDD 6--12 — intégration conditionnelle de l'exposant critique

Ces exemples rendent visibles les hypothèses locales. Ils ne ferment pas la borne
`remainderExponent ≤ 1/2`; aucune hypothèse équivalente à RH n'est introduite.
-/

namespace RHV6Fresh

open RHV3Lean

/-! TDD 6 : une borne globale lit chaque exposant de paire miroir. -/
example {θ C : ℝ}
    (hGrowth : ∀ x : ℝ, 1 < x → ‖smoothedRemainder x‖ ≤ C * x ^ θ)
    (z : TrueZero) :
    max (rZeroRadialPosition z.1) (1 - rZeroRadialPosition z.1) ≤ θ :=
  mirror_pair_exponent_le hGrowth z

/-! TDD 7 : une paire strictement hors ligne force θ* > 1/2. -/
example (z : TrueZero)
    (hOff : rZeroRadialPosition z.1 ≠ 1 / 2) :
    (1 / 2 : ℝ) < remainderExponent := by
  have hPair := mirror_pair_exponent_le_remainderExponent z
  have hStrip := radial_strip_from_primes z
  have hMax : (1 / 2 : ℝ) <
      max (rZeroRadialPosition z.1) (1 - rZeroRadialPosition z.1) := by
    rcases lt_or_gt_of_ne hOff with hlt | hgt
    · exact (by linarith : (1 / 2 : ℝ) < 1 - rZeroRadialPosition z.1) |>.trans_le
        (le_max_right _ _)
    · exact hgt.trans_le (le_max_left _ _)
  exact lt_of_lt_of_le hMax hPair

/-! TDD 8 : la borne critique exclut un premier passage OFF. -/
example (hCritical : remainderExponent ≤ (1 / 2 : ℝ)) (z : TrueZero) :
    rZeroRadialPosition z.1 = 1 / 2 := by
  have hPair := mirror_pair_exponent_le_remainderExponent z
  have hup : rZeroRadialPosition z.1 ≤ 1 / 2 :=
    (le_max_left _ _).trans (hPair.trans hCritical)
  have hlo : 1 / 2 ≤ rZeroRadialPosition z.1 := by
    have : 1 - rZeroRadialPosition z.1 ≤ 1 / 2 :=
      (le_max_right _ _).trans (hPair.trans hCritical)
    linarith
  exact le_antisymm hup hlo

/-! TDD 9 : sous O(√x), le transport radial devient plat. -/
example {C : ℝ}
    (hSqrt : ∀ x : ℝ, 1 < x →
      ‖smoothedRemainder x‖ ≤ C * x ^ (1 / 2 : ℝ))
    (e l : TrueZero) :
    rZeroRadialPosition l.1 = rZeroRadialPosition e.1 := by
  have hFlat := all_transports_flat_of_remainder_sqrt_growth hSqrt e l
  exact hFlat

/-! TDD 10 : la chaîne terminale compile sous l'hypothèse critique explicite. -/
theorem conditional_terminal_of_critical
    (hCritical : remainderExponent ≤ (1 / 2 : ℝ)) : RiemannHypothesis := by
  exact (riemannHypothesis_iff_remainderExponent_eq_half).mpr
    (le_antisymm hCritical remainderExponent_mem_bracket.1)

/-! TDD 11 : la borne critique n'est pas indépendante : elle est équivalente à RH. -/
example : (remainderExponent ≤ (1 / 2 : ℝ)) ↔ RiemannHypothesis := by
  constructor
  · exact conditional_terminal_of_critical
  · intro hRH
    exact le_of_eq ((riemannHypothesis_iff_remainderExponent_eq_half).mp hRH)

/-! TDD 12 : une candidate arithmétique est séparée de sa conséquence. -/
example (hCandidate : ∃ C : ℝ, ∀ x : ℝ, 1 < x →
    ‖smoothedRemainder x‖ ≤ C * x ^ (1 / 2 : ℝ)) :
    RiemannHypothesis := by
  obtain ⟨C, hC⟩ := hCandidate
  exact conditional_terminal_of_critical
    (csInf_le remainderExponents_bddBelow ⟨C, hC⟩)

#print axioms conditional_terminal_of_critical
#print axioms mirror_pair_exponent_le
#print axioms all_transports_flat_of_remainder_sqrt_growth

end RHV6Fresh
