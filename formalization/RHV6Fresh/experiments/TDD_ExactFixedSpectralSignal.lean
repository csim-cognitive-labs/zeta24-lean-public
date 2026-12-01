/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw

/-! E376-A. A fixed finite real-frequency signal is uniquely determined by its
frequencies and coefficients.  This formalizes an identity only; it does not
identify frequencies from arithmetic data or control the omitted spectrum. -/
namespace RHV6Fresh

noncomputable def exactFixedSignal (T : Finset ℕ) (freq coef : ℕ → ℝ) (u : ℝ) : ℝ :=
  Finset.sum T (fun k => coef k * Real.cos (freq k * u))

theorem exactFixedSignal_congr {T : Finset ℕ} {f g c d : ℕ → ℝ}
    (hf : ∀ k ∈ T, f k = g k) (hc : ∀ k ∈ T, c k = d k) (u : ℝ) :
    exactFixedSignal T f c u = exactFixedSignal T g d u := by
  unfold exactFixedSignal
  apply Finset.sum_congr rfl
  intro k hk
  rw [hf k hk, hc k hk]

theorem exactFixedSignal_window_telescope {T : Finset ℕ} {f c : ℕ → ℝ}
    {u₁ u₂ u₃ : ℝ} :
    (exactFixedSignal T f c u₃ - exactFixedSignal T f c u₂) +
      (exactFixedSignal T f c u₂ - exactFixedSignal T f c u₁) =
        exactFixedSignal T f c u₃ - exactFixedSignal T f c u₁ := by ring

#print axioms exactFixedSignal_congr
#print axioms exactFixedSignal_window_telescope
end RHV6Fresh
