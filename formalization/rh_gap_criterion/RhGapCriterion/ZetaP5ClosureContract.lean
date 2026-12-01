/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaP5Closure

/-!
# Contract checks for P5 closure
-/

noncomputable section

namespace RhGap

example :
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
  ) :=
  P5_complete

example (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    explicitFormulaProjectedChannel ρ U =
      zeroMode (ρ : ℂ) (explicitFormulaZeroModeAmplitude ρ) U
      + tour22ExplicitFormulaRemainder ρ U :=
  tour22_decomposition_instantiated ρ U

example (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    tour22ExplicitFormulaRemainder ρ = fun _ => 0 :=
  tour22_remainder_eq_explicit_formula_remainder ρ

open Classical in
example :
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
      Subexponential (fun U => ‖R ρ U‖)) :=
  tour22_P5_parameters_closed

end RhGap
