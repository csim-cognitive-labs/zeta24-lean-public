/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib

/-! A symbolic countermodel to deriving a tower-height bound from a prime log-gap
alone.  It makes no claim about zeta zeros or authentic tower incidences. -/
namespace RHV6Fresh.AstraIncidenceFreedom

/-- At a fixed positive logarithmic gap, the incidence quotient can be any
prescribed nonnegative real value plus one by choosing the still-free height. -/
theorem incidence_budget_is_free {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ T : ℝ, 0 < T ∧ r * T / Real.pi = M + 1 := by
  refine ⟨Real.pi * (M + 1) / r, ?_, ?_⟩
  · exact div_pos (mul_pos Real.pi_pos (by linarith)) hr
  · field_simp

#print axioms incidence_budget_is_free

end RHV6Fresh.AstraIncidenceFreedom
