/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaSmoothedZeroFormulaP5

/-! Contract checks for P5.1. -/

namespace RhGap

example {x : ℝ} (hx : 1 < x) :
    smoothedZeroFormula x = smoothedVonMangoldtSum x :=
  smoothedZeroFormula_eq_smoothedVonMangoldtSum hx

example {x : ℝ} (hx : 1 < x) :
    smoothedZeroFormula x - smoothedZeroBackground x
      =
    ∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      nontrivialZeroResidueTerm x ρ :=
  smoothedZeroFormula_sub_background hx

end RhGap

