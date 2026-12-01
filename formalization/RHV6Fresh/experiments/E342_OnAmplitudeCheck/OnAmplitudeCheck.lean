/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.FirstGainPremise
import RHV6Fresh.Terminal.RadialSlope
import RHV6Fresh.Terminal.TowerTwoSidedRoom

/-!
# Vérification : sous RH, l'amplitude propre de chaque signal, à l'échelle commune `√x`, est constante

Module de vérification HORS du graphe de `lake build RHV6Fresh` (compilé par `lake env lean`).
Il compose des théorèmes déjà compilés ; il n'ajoute aucune hypothèse au but `:484`.

Signal d'un zéro `ρ = β + iT` : `x^ρ/ρ` (canal `ψ`), amplitude propre `x^β/‖ρ‖`.
Échelle commune : `√x`. Amplitude rapportée : `x^{β − 1/2}/‖ρ‖`.
-/

namespace RHV6Fresh.E342

open RHV3Lean

/-- **Sens direct.** Sous RH, pour TOUS les zéros à la fois, l'amplitude propre rapportée à `√x` vaut
`1/‖ρ‖` en tout `x > 0`, et son rapport d'un premier au suivant vaut `1` à TOUT écart. -/
theorem amplitude_constant_of_riemannHypothesis (hRH : RiemannHypothesis) (z : TrueZero) :
    (∀ x : ℝ, 0 < x → x ^ (-(1 / 2 : ℝ)) * ‖zeroTerm z x‖ = 1 / ‖zeroPoint z‖) ∧
      ∀ r : ℕ, pairAmplitude z (fnPrimeSuccessor r : ℝ) / pairAmplitude z (fnPrimeAtRank r : ℝ) = 1 := by
  have hβ : rZeroRadialPosition z.1 = 1 / 2 := thm_zeroRadialPosition_half_of_riemannHypothesis hRH z.1
  exact ⟨(rescaled_amplitude_flat_iff z).mpr hβ, fun r => (onLine_prime_step z hβ r).1⟩

/-- **Réciproque.** Si l'amplitude rapportée de chaque signal est constante, chaque zéro est en ligne :
la propriété n'est pas seulement vraie sous RH, elle est équivalente à « tout zéro en ligne ». -/
theorem onLine_of_amplitude_constant
    (h : ∀ z : TrueZero, ∀ x : ℝ, 0 < x → x ^ (-(1 / 2 : ℝ)) * ‖zeroTerm z x‖ = 1 / ‖zeroPoint z‖)
    (z : TrueZero) : rZeroRadialPosition z.1 = 1 / 2 :=
  (rescaled_amplitude_flat_iff z).mp (h z)

/-- **Écart par écart, toute position radiale** : le rapport vaut `e^{(β − 1/2) log(p_{r+1}/p_r)}` ; il vaut
`1` sur un écart exactement quand `β = 1/2` (l'écart `log(p_{r+1}/p_r)` est non nul). -/
theorem gap_ratio_eq_one_iff (z : TrueZero) (r : ℕ) :
    pairAmplitude z (fnPrimeSuccessor r : ℝ) / pairAmplitude z (fnPrimeAtRank r : ℝ) = 1 ↔
      rZeroRadialPosition z.1 = 1 / 2 := by
  have h0 : (0 : ℝ) < (fnPrimeAtRank r : ℝ) := by exact_mod_cast thm_primeAtRank_pos r
  have hlt : (fnPrimeAtRank r : ℝ) < (fnPrimeSuccessor r : ℝ) := by
    unfold fnPrimeSuccessor; exact_mod_cast thm_primeAtRank_strictMono (Nat.lt_succ_self r)
  have hL : rPrimeGapLogRatio r ≠ 0 := by
    unfold rPrimeGapLogRatio
    exact (Real.log_pos ((one_lt_div h0).mpr hlt)).ne'
  rw [pairAmplitude_prime_step, Real.exp_eq_one_iff, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_right hL, Or.inl⟩

end RHV6Fresh.E342

#print axioms RHV6Fresh.E342.amplitude_constant_of_riemannHypothesis
#print axioms RHV6Fresh.E342.onLine_of_amplitude_constant
#print axioms RHV6Fresh.E342.gap_ratio_eq_one_iff
