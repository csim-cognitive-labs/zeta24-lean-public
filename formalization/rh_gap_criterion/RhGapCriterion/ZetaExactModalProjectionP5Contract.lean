/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaExactModalProjectionP5

/-! Contract checks for P5.4. -/

namespace RhGap

example (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    explicitFormulaZeroModeAmplitude ρ ≠ 0 :=
  explicit_formula_zero_mode_amplitude_ne_zero ρ

example {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    residue (unsmoothedZetaPerronIntegrand x) (ρ : ℂ)
      =
    -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) *
      ((x : ℂ) ^ (ρ : ℂ) / (ρ : ℂ)) :=
  residue_unsmoothedZetaPerronIntegrand_at_zero hx ρ

example (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    explicitFormulaProjectedChannel ρ U
      =
    zeroMode (ρ : ℂ) (explicitFormulaZeroModeAmplitude ρ) U :=
  exact_modal_projection_from_explicit_formula ρ U

end RhGap
