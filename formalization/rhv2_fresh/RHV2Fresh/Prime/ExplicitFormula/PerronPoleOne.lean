/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import RHV2Fresh.Prime.ExplicitFormula.PerronConstantTerm

/-!
# RHV2 Fresh — M9a: the s = 1 Perron pole term

Mathlib supplies the multiplicative regularization

  zeta(s) = (s - 1)^(-1) * zeta_1(s),   zeta_1(1) = 1,

and the corresponding punctured-neighbourhood identity

  zeta'(s)/zeta(s)
    = -(s - 1)^(-1) + zeta_1'(s)/zeta_1(s).

Therefore

  (s - 1) * (-(zeta'/zeta)(s)) -> 1.

Multiplication by the ordinary Perron kernel x^s/s, continuous at s = 1,
gives the residue coefficient x.  This is exactly the leading term of the
master's midpoint explicit formula.

No historical RH module is imported.
-/

namespace RHV2Fresh

open Complex Filter
open scoped Topology

/-- The pole coefficient of the negative logarithmic derivative at s = 1
is exactly 1. -/
theorem thm_M9a_negLogDerivZeta_one_poleCoefficient :
    Tendsto
      (fun s : ℂ => (s - 1) * (-logDeriv riemannZeta s))
      (𝓝[≠] (1 : ℂ))
      (𝓝 (1 : ℂ)) := by
  have hRegular :
      Tendsto
        (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s)
        (𝓝[≠] (1 : ℂ))
        (𝓝 (deriv riemannZeta₁ 1 / riemannZeta₁ 1)) := by
    exact
      ((differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
          differentiable_riemannZeta₁.continuous.continuousAt
          (by simp)).tendsto).mono_left
        nhdsWithin_le_nhds

  have hSub :
      Tendsto (fun s : ℂ => s - 1)
        (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hFull :
        Tendsto (fun s : ℂ => s - 1) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
      (continuous_id.sub continuous_const).continuousAt.tendsto
    simpa using hFull.mono_left nhdsWithin_le_nhds

  have hRegularMul :
      Tendsto
        (fun s : ℂ =>
          (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
        (𝓝[≠] (1 : ℂ))
        (𝓝 0) := by
    simpa using hSub.mul hRegular

  have hRhs :
      Tendsto
        (fun s : ℂ =>
          1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
        (𝓝[≠] (1 : ℂ))
        (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.sub hRegularMul

  have hEq :
      (fun s : ℂ => (s - 1) * (-logDeriv riemannZeta s)) =ᶠ[
          𝓝[≠] (1 : ℂ)]
        (fun s : ℂ =>
          1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s)) := by
    filter_upwards
      [log_deriv_riemannZeta_eq_neg_inv_sub_add,
       self_mem_nhdsWithin]
      with s hLog hMem
    have hsOne : s ≠ 1 := by
      simpa using hMem
    simp only [logDeriv_apply]
    rw [hLog]
    field_simp [sub_ne_zero.mpr hsOne]
    ring

  exact hRhs.congr' hEq.symm

/-- The ordinary Perron kernel tends to x at s = 1. -/
theorem thm_M9a_unsmoothedPerronKernel_tendsto_one
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (cUnsmoothedPerronKernel x)
      (𝓝[≠] (1 : ℂ))
      (𝓝 (x : ℂ)) := by
  have hBase : (x : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.2 hx
  have hContinuous :
      ContinuousAt
        (cUnsmoothedPerronKernel x)
        (1 : ℂ) := by
    unfold cUnsmoothedPerronKernel
    exact
      (continuousAt_const.cpow continuousAt_id hBase).div
        continuousAt_id one_ne_zero
  simpa [cUnsmoothedPerronKernel] using
    hContinuous.tendsto.mono_left nhdsWithin_le_nhds

/-- The s = 1 residue contribution of the unsmoothed Perron integrand is
exactly x. -/
theorem thm_M9a_unsmoothedPerron_one_poleTerm
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun s : ℂ =>
        (s - 1) * cUnsmoothedZetaPerronIntegrand x s)
      (𝓝[≠] (1 : ℂ))
      (𝓝 (x : ℂ)) := by
  have hProduct :=
    thm_M9a_negLogDerivZeta_one_poleCoefficient.mul
      (thm_M9a_unsmoothedPerronKernel_tendsto_one hx)
  convert hProduct using 1 <;>
    simp [cUnsmoothedZetaPerronIntegrand, mul_assoc]

#check thm_M9a_negLogDerivZeta_one_poleCoefficient
#check thm_M9a_unsmoothedPerronKernel_tendsto_one
#check thm_M9a_unsmoothedPerron_one_poleTerm

end RHV2Fresh
