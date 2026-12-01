/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaSmoothedUnsmoothingP5
import RhGapCriterion.ZetaTour22InstantiationP5

/-!
# P5 closure — arithmetic unsmoothing and Tour 22 modal parameters
-/

noncomputable section

namespace RhGap

theorem P5_complete :
  (
    ∀ x : ℝ, 2 ≤ x →
      PiMangoldtFromZeros x =
        PiWeighted x ⌊Real.log x / Real.log 2⌋₊
  )
  ∧
  (
    ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      explicitFormulaZeroModeAmplitude ρ ≠ 0
  )
  ∧
  (
    ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      ∀ U : ℝ,
        explicitFormulaProjectedChannel ρ U =
          zeroMode
            (ρ : ℂ)
            (explicitFormulaZeroModeAmplitude ρ)
            U
  )
  ∧
  (
    ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      Subexponential
        (fun U =>
          ‖tour22ExplicitFormulaRemainder ρ U‖)
  ) := by
  constructor
  · intro x hx
    exact smoothed_formula_recovers_weighted_prime_count hx
  constructor
  · intro ρ
    exact explicit_formula_zero_mode_amplitude_ne_zero ρ
  constructor
  · intro ρ U
    exact exact_modal_projection_from_explicit_formula ρ U
  · intro ρ
    exact tour22_remainder_subexponential_bound ρ

end RhGap
