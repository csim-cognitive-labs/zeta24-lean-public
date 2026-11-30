/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaExactModalProjectionP5

/-!
# P5.6 — exact instantiation of the Tour 22 remainder
-/

noncomputable section

namespace RhGap

/-- The historical Tour 22 remainder object, instantiated with the channel
projected from the explicit formula. This is not definitionally zero. -/
noncomputable def tour22ExplicitFormulaRemainder
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    ℂ :=
  windowRemainder
    (explicitFormulaProjectedChannel ρ)
    (zeroMode
      (ρ : ℂ)
      (explicitFormulaZeroModeAmplitude ρ))
    U

theorem tour22_decomposition_instantiated
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    explicitFormulaProjectedChannel ρ U
      =
    zeroMode
        (ρ : ℂ)
        (explicitFormulaZeroModeAmplitude ρ)
        U
      +
    tour22ExplicitFormulaRemainder ρ U := by
  exact windowed_identity_exact
    (explicitFormulaProjectedChannel ρ)
    (zeroMode (ρ : ℂ) (explicitFormulaZeroModeAmplitude ρ))
    U

theorem tour22_remainder_eq_explicit_formula_remainder
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    tour22ExplicitFormulaRemainder ρ = fun _ => 0 := by
  funext U
  unfold tour22ExplicitFormulaRemainder windowRemainder
  rw [exact_modal_projection_from_explicit_formula ρ U]
  ring

theorem tour22_remainder_subexponential_bound
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    Subexponential
      (fun U =>
        ‖tour22ExplicitFormulaRemainder ρ U‖) := by
  rw [tour22_remainder_eq_explicit_formula_remainder ρ]
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro U _hU
  simpa using (Real.exp_pos (ε * U)).le

open Classical in
theorem tour22_P5_parameters_closed :
    let Z : Set ℂ := {ρ | IsNontrivialZetaZero ρ}
    let WT : ℂ → ℝ → ℂ := fun ρ U =>
      if hρ : IsNontrivialZetaZero ρ then
        explicitFormulaProjectedChannel ⟨ρ, hρ⟩ U
      else
        0
    let A : ℂ → ℂ := fun ρ =>
      if hρ : IsNontrivialZetaZero ρ then
        explicitFormulaZeroModeAmplitude ⟨ρ, hρ⟩
      else
        0
    let R : ℂ → ℝ → ℂ := fun ρ U =>
      if hρ : IsNontrivialZetaZero ρ then
        tour22ExplicitFormulaRemainder ⟨ρ, hρ⟩ U
      else
        0
    (∀ ρ ∈ Z, A ρ ≠ 0)
      ∧
    (∀ ρ ∈ Z, ∀ U,
      WT ρ U = zeroMode ρ (A ρ) U + R ρ U)
      ∧
    (∀ ρ ∈ Z,
      Subexponential (fun U => ‖R ρ U‖)) := by
  classical
  dsimp
  constructor
  · intro ρ hρ
    simpa [hρ] using explicit_formula_zero_mode_amplitude_ne_zero ⟨ρ, hρ⟩
  constructor
  · intro ρ hρ U
    simpa [hρ] using tour22_decomposition_instantiated ⟨ρ, hρ⟩ U
  · intro ρ hρ
    simpa [hρ] using tour22_remainder_subexponential_bound ⟨ρ, hρ⟩

end RhGap
