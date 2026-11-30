/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw

/-! E370-A. Une somme finie à fréquences et coefficients fixés est une fonction
unique de la variable logarithmique. Ce TDD ne dit rien sur le complément infini. -/
namespace RHV6Fresh

noncomputable def fixedRenormalizedSignal (T : Finset ℕ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  Finset.sum T (fun k => c k * Real.cos ((k : ℝ) * u))

theorem fixedRenormalizedSignal_congr {T : Finset ℕ} {c d : ℕ → ℝ} (h : ∀ k ∈ T, c k = d k) (u : ℝ) :
    fixedRenormalizedSignal T c u = fixedRenormalizedSignal T d u := by
  unfold fixedRenormalizedSignal
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k hk]

theorem fixedSignal_window_telescope {T : Finset ℕ} {c : ℕ → ℝ} {u₁ u₂ u₃ : ℝ} :
    (fixedRenormalizedSignal T c u₃ - fixedRenormalizedSignal T c u₂) +
      (fixedRenormalizedSignal T c u₂ - fixedRenormalizedSignal T c u₁) =
        fixedRenormalizedSignal T c u₃ - fixedRenormalizedSignal T c u₁ := by ring

#print axioms fixedRenormalizedSignal_congr
#print axioms fixedSignal_window_telescope
end RHV6Fresh
