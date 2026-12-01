/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaSmoothedZeroFormulaP5

/-!
# P5.3 — unsmoothed Perron transform and independent local projector
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

/-- The unsmoothed Perron integrand obtained from the proved smoothed integrand
by multiplication by `s + 1`. -/
noncomputable def unsmoothedZetaPerronIntegrand
    (x : ℝ)
    (s : ℂ) :
    ℂ :=
  (s + 1) * zetaPerronIntegrand x s

theorem unsmoothedZetaPerronIntegrand_eq
    {x : ℝ}
    (hx : 0 < x)
    {s : ℂ}
    (hs0 : s ≠ 0)
    (hsm1 : s ≠ -1) :
    unsmoothedZetaPerronIntegrand x s
      =
    -logDeriv riemannZeta s *
      ((x : ℂ) ^ s / s) := by
  have hsadd : s + 1 ≠ 0 := by
    intro h
    exact hsm1 (by linear_combination h)
  unfold unsmoothedZetaPerronIntegrand zetaPerronIntegrand Perron.f
  field_simp [hs0, hsadd]

/-- Local residue projector. It is defined for an arbitrary family of integrands
and contains no reference to zero modes or amplitudes. -/
noncomputable def perronResidueProjection
    (G : ℝ → ℂ → ℂ)
    (ρ : ℂ)
    (U : ℝ) :
    ℂ :=
  (Real.exp (-U / 2) : ℂ) *
    residue (G (Real.exp U)) ρ

theorem perronResidueProjection_congr
    {G H : ℝ → ℂ → ℂ}
    {ρ : ℂ}
    {U : ℝ}
    (h : G (Real.exp U) = H (Real.exp U)) :
    perronResidueProjection G ρ U =
      perronResidueProjection H ρ U := by
  simp [perronResidueProjection, h]

end RhGap
