/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.MellinInversion

/-!
# RHV2 Fresh — M9a Mellin inversion bridge

This is a direct, theorem-producing bridge to the pinned Mathlib Mellin
inversion formula.  It introduces no RHV2 premise and no replacement for the
master's midpoint explicit formula.

The purpose is to keep the analytic chain executable:

  arithmetic function / Mellin transform
  -> vertical Mellin integral
  -> exact pointwise recovery.

No sorry, no admit, no axiom.
-/

namespace RHV2Fresh

open Real Complex Set MeasureTheory

/-- Exact Mathlib Mellin inversion, re-exported under the RHV2 M9a namespace. -/
theorem thm_M9a_mellinInv_mellin_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (sigma : ℝ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x)
    (hf : MellinConvergent f sigma)
    (hVertical : VerticalIntegrable (mellin f) sigma)
    (hContinuous : ContinuousAt f x) :
    mellinInv sigma (mellin f) x = f x :=
  mellinInv_mellin_eq sigma f hx hf hVertical hContinuous

#check thm_M9a_mellinInv_mellin_eq

end RHV2Fresh
