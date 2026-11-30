/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.RightVerticalMidpoint

/-!
# RHV2 Fresh — exact assembly interface for the safe Perron boundary

This module isolates the already-closed right vertical side from the three
remaining sides of the *same* safe rectangle.  It introduces no analytic
hypothesis and no replacement contour.

No `sorry`, no `admit`, no new axiom.
-/

namespace RHV2Fresh

noncomputable section

open Complex Filter Set Topology

/-- The normalized contribution of the lower horizontal, upper horizontal
and left vertical sides, with exactly the orientations used by
`cFreshRectangleIntegral`. -/
noncomputable def cSafePerronRemainingBoundary
    (x R : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) *
    (cFreshHIntegral (cUnsmoothedZetaPerronIntegrand x)
        (-(rSafeLeftAbscissa R)) 2 (-(rSafeContourHeight R)) -
      cFreshHIntegral (cUnsmoothedZetaPerronIntegrand x)
        (-(rSafeLeftAbscissa R)) 2 (rSafeContourHeight R) -
      cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x)
        (-(rSafeLeftAbscissa R))
        (-(rSafeContourHeight R)) (rSafeContourHeight R))

/-- Exact four-side decomposition of the normalized safe rectangle. -/
theorem thm_safePerronRectangle_eq_rightVertical_add_remaining
    (x R : ℝ) :
    cFreshRectangleIntegralNormalized
        (cUnsmoothedZetaPerronIntegrand x)
        (cSafePerronLowerCorner R) (cSafePerronUpperCorner R) =
      (1 / (2 * Real.pi * Complex.I)) *
        cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2
          (-(rSafeContourHeight R)) (rSafeContourHeight R) +
      cSafePerronRemainingBoundary x R := by
  unfold cFreshRectangleIntegralNormalized cFreshRectangleIntegral
    cSafePerronRemainingBoundary
  rw [thm_safePerronLowerCorner_re, thm_safePerronLowerCorner_im,
    thm_safePerronUpperCorner_re, thm_safePerronUpperCorner_im]
  ring

/-- The already-proved right vertical convergence remains valid after
composition with the canonical safe contour height. -/
theorem thm_rightVertical_safeContour_tendsto_psiMidpoint
    (x : ℝ) (hx : 1 < x) :
    Tendsto
      (fun R : ℝ =>
        ((1 / (2 * Real.pi * Complex.I)) *
          cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2
            (-(rSafeContourHeight R)) (rSafeContourHeight R)).re)
      atTop
      (nhds ((1 / 2) *
        (Chebyshev.psi x +
          limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi))) :=
  (thm_rightVertical_tendsto_psiMidpoint x hx).comp
    thm_safeContourHeight_tendsto_atTop

/-- Pure assembly lemma.  Once the three remaining *actual* sides tend to
zero, the same safe rectangle tends to the midpoint.  The hypothesis is kept
at this technical boundary and is not a master joint or an active producer. -/
theorem thm_safePerronRectangle_tendsto_of_remaining
    (x : ℝ) (hx : 1 < x)
    (hRemaining :
      Tendsto (fun R : ℝ => (cSafePerronRemainingBoundary x R).re)
        atTop (nhds 0)) :
    Tendsto
      (fun R : ℝ =>
        (cFreshRectangleIntegralNormalized
          (cUnsmoothedZetaPerronIntegrand x)
          (cSafePerronLowerCorner R) (cSafePerronUpperCorner R)).re)
      atTop
      (nhds ((1 / 2) *
        (Chebyshev.psi x +
          limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi))) := by
  have hSum :=
    (thm_rightVertical_safeContour_tendsto_psiMidpoint x hx).add hRemaining
  simpa only [add_zero] using hSum.congr'
    (Filter.Eventually.of_forall fun R => by
      rw [← Complex.add_re,
        ← thm_safePerronRectangle_eq_rightVertical_add_remaining])

end

end RHV2Fresh
