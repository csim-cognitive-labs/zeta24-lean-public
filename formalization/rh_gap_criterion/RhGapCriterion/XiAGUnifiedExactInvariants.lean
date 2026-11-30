/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import Mathlib

/-!
# Exact invariants retained by the unified Xi/E44 hypothesis campaign

This file contains only unconditional algebra.  It formalizes the mirror first-moment collapse,
the surviving radial second moment, the centered quartet polynomial/discriminant, and the generic
implicit-curve identities used to audit the proposed curvature/Wronskian routes.

No statement asserts that a zeta zero is critical, that an A/G common zero is absent, or that a
right-half count vanishes.
-/

open Complex

noncomputable section

namespace RhGap

def centeredSameHeightFirstMoment (x gamma : ℝ) : ℂ :=
  ((x : ℂ) + (gamma : ℂ) * I) + ((-x : ℂ) + (gamma : ℂ) * I)

def centeredQuartetFirstMoment (x gamma : ℝ) : ℂ :=
  ((x : ℂ) + (gamma : ℂ) * I) + ((-x : ℂ) + (gamma : ℂ) * I)
    + ((x : ℂ) - (gamma : ℂ) * I) + ((-x : ℂ) - (gamma : ℂ) * I)

def quartetRadialSecondMoment (x : ℝ) : ℝ :=
  x ^ 2 + (-x) ^ 2 + x ^ 2 + (-x) ^ 2

def centeredQuartetPolynomial (x gamma : ℝ) (z : ℂ) : ℂ :=
  (z - ((x : ℂ) + (gamma : ℂ) * I)) * (z - ((-x : ℂ) + (gamma : ℂ) * I))
    * (z - ((x : ℂ) - (gamma : ℂ) * I)) * (z - ((-x : ℂ) - (gamma : ℂ) * I))

def centeredQuartetSquaredVariableDiscriminant (x gamma : ℝ) : ℝ :=
  -16 * x ^ 2 * gamma ^ 2

theorem centeredSameHeightFirstMoment_eq (x gamma : ℝ) :
    centeredSameHeightFirstMoment x gamma = 2 * (gamma : ℂ) * I := by
  simp [centeredSameHeightFirstMoment]
  ring

theorem centeredQuartetFirstMoment_eq_zero (x gamma : ℝ) :
    centeredQuartetFirstMoment x gamma = 0 := by
  simp [centeredQuartetFirstMoment]
  ring

theorem quartetRadialSecondMoment_eq (x : ℝ) :
    quartetRadialSecondMoment x = 4 * x ^ 2 := by
  simp [quartetRadialSecondMoment]
  ring

theorem quartetRadialSecondMoment_eq_zero_iff (x : ℝ) :
    quartetRadialSecondMoment x = 0 ↔ x = 0 := by
  rw [quartetRadialSecondMoment_eq]
  constructor
  · intro h
    have hx2 : x ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hx2
  · intro hx
    simp [hx]

theorem quartetRadialSecondMoment_pos_iff (x : ℝ) :
    0 < quartetRadialSecondMoment x ↔ x ≠ 0 := by
  rw [quartetRadialSecondMoment_eq]
  constructor
  · exact fun h hx => by simp [hx] at h
  · intro hx
    positivity

theorem mirror_quotient_coordinate_invariant (x : ℝ) : (-x) ^ 2 = x ^ 2 := by
  ring

theorem centeredQuartetPolynomial_closed_form (x gamma : ℝ) (z : ℂ) :
    centeredQuartetPolynomial x gamma z =
      z ^ 4 + 2 * ((gamma : ℂ) ^ 2 - (x : ℂ) ^ 2) * z ^ 2
        + ((x : ℂ) ^ 2 + (gamma : ℂ) ^ 2) ^ 2 := by
  unfold centeredQuartetPolynomial
  ring_nf
  all_goals norm_num [Complex.I_mul_I]

theorem centeredQuartetSquaredVariableDiscriminant_eq_zero_iff
    {x gamma : ℝ} (hgamma : gamma ≠ 0) :
    centeredQuartetSquaredVariableDiscriminant x gamma = 0 ↔ x = 0 := by
  unfold centeredQuartetSquaredVariableDiscriminant
  constructor
  · intro h
    have hprod : x ^ 2 * gamma ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hx | hgamma2
    · exact sq_eq_zero_iff.mp hx
    · exact False.elim (hgamma (sq_eq_zero_iff.mp hgamma2))
  · intro hx
    simp [hx]

theorem centeredQuartetSquaredVariableDiscriminant_neg
    {x gamma : ℝ} (hx : x ≠ 0) (hgamma : gamma ≠ 0) :
    centeredQuartetSquaredVariableDiscriminant x gamma < 0 := by
  unfold centeredQuartetSquaredVariableDiscriminant
  have hx_sq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hgamma_sq : 0 < gamma ^ 2 := sq_pos_of_ne_zero hgamma
  have hprod : 0 < x ^ 2 * gamma ^ 2 := mul_pos hx_sq hgamma_sq
  nlinarith

/-! Generic implicit-curve audit identities for H31. -/

def implicitVelocity (fy ft : ℝ) : ℝ := -fy / ft

def implicitCurvature (fy ft fyy fyt ftt : ℝ) : ℝ :=
  -(fyy + 2 * fyt * implicitVelocity fy ft + ftt * implicitVelocity fy ft ^ 2) / ft

theorem implicitVelocity_equation {fy ft : ℝ} (hft : ft ≠ 0) :
    fy + ft * implicitVelocity fy ft = 0 := by
  unfold implicitVelocity
  field_simp [hft]
  ring

theorem implicitCurvature_equation {fy ft fyy fyt ftt : ℝ} (hft : ft ≠ 0) :
    fyy + 2 * fyt * implicitVelocity fy ft + ftt * implicitVelocity fy ft ^ 2
      + ft * implicitCurvature fy ft fyy fyt ftt = 0 := by
  unfold implicitCurvature implicitVelocity
  field_simp [hft]
  ring

/-! Exact local algebra used to audit H32. -/

def AGJacobian (Ay At Gy Gt : ℝ) : ℝ := Ay * Gt - At * Gy

def AGVerticalPhaseSpeed (A G At Gt : ℝ) : ℝ := A * Gt - G * At

theorem AGVerticalPhaseSpeed_eq_zero_at_common_zero
    {A G At Gt : ℝ} (hA : A = 0) (hG : G = 0) :
    AGVerticalPhaseSpeed A G At Gt = 0 := by
  simp [AGVerticalPhaseSpeed, hA, hG]

theorem AGJacobian_at_common_zero_of_CR
    {y G Ay At Gy Gt : ℝ}
    (hG : G = 0) (hGt : Gt = 2 * Ay) (hAt : At = -(G + 2 * y * Gy)) :
    AGJacobian Ay At Gy Gt = 2 * Ay ^ 2 + 2 * y * Gy ^ 2 := by
  subst G
  simp only [zero_add] at hAt
  unfold AGJacobian
  rw [hGt, hAt]
  ring

#print axioms RhGap.centeredSameHeightFirstMoment_eq
#print axioms RhGap.centeredQuartetFirstMoment_eq_zero
#print axioms RhGap.quartetRadialSecondMoment_eq_zero_iff
#print axioms RhGap.quartetRadialSecondMoment_pos_iff
#print axioms RhGap.centeredQuartetPolynomial_closed_form
#print axioms RhGap.centeredQuartetSquaredVariableDiscriminant_eq_zero_iff
#print axioms RhGap.centeredQuartetSquaredVariableDiscriminant_neg
#print axioms RhGap.implicitVelocity_equation
#print axioms RhGap.implicitCurvature_equation
#print axioms RhGap.AGVerticalPhaseSpeed_eq_zero_at_common_zero
#print axioms RhGap.AGJacobian_at_common_zero_of_CR

end RhGap
