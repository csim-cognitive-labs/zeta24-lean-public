/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaUnsmoothedPerronTransformP5

/-! Contract checks for P5.3. -/

namespace RhGap

example {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hsm1 : s ≠ -1) :
    unsmoothedZetaPerronIntegrand x s
      =
    -logDeriv riemannZeta s * ((x : ℂ) ^ s / s) :=
  unsmoothedZetaPerronIntegrand_eq hx hs0 hsm1

example {G H : ℝ → ℂ → ℂ} {ρ : ℂ} {U : ℝ}
    (h : G (Real.exp U) = H (Real.exp U)) :
    perronResidueProjection G ρ U =
      perronResidueProjection H ρ U :=
  perronResidueProjection_congr h

end RhGap

