/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import RHV2Fresh.Prime.ExplicitFormula.UnsmoothedPerronLocalResidue

/-!
# RHV2 Fresh — M9a: the s = 0 Perron constant term

For the unsmoothed Perron integrand

  G_x(s) = -(zeta'/zeta)(s) * x^s / s,

the pole at s = 0 comes only from the Perron factor 1/s, because zeta is
analytic and nonzero at 0.  Mathlib proves

  zeta(0)  = -1/2,
  zeta'(0) = -log(2*pi)/2.

Hence

  -zeta'(0)/zeta(0) = -log(2*pi),

and therefore

  s * G_x(s) -> -log(2*pi).

This is exactly the constant term of the master's midpoint explicit formula.
No historical RH module is imported.
-/

namespace RHV2Fresh

open Complex Filter
open scoped Topology

/-- Exact value of the negative logarithmic derivative at zero. -/
theorem thm_M9a_negLogDerivZeta_zero :
    -logDeriv riemannZeta 0 =
      -(Real.log (2 * Real.pi) : ℂ) := by
  simp only [logDeriv_apply]
  rw [deriv_riemannZeta_zero, riemannZeta_zero]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2pi, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring

/-- The negative logarithmic derivative is continuous at zero. -/
theorem thm_M9a_negLogDerivZeta_continuousAt_zero :
    ContinuousAt (fun s : ℂ => -logDeriv riemannZeta s) 0 := by
  have hAnalytic : AnalyticAt ℂ riemannZeta 0 :=
    analyticOn_riemannZeta 0 (by simp)
  have hNonzero : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  unfold logDeriv
  exact
    (hAnalytic.deriv.continuousAt.div hAnalytic.continuousAt hNonzero).neg

/-- **The Perron coefficient at s = 0 is exactly -log(2*pi).** -/
theorem thm_M9a_unsmoothedPerron_zero_constantTerm
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun s : ℂ => s * cUnsmoothedZetaPerronIntegrand x s)
      (𝓝[≠] 0)
      (𝓝 (-(Real.log (2 * Real.pi) : ℂ))) := by
  have hPow :
      Tendsto
        (fun s : ℂ => (x : ℂ) ^ s)
        (𝓝[≠] 0)
        (𝓝 ((x : ℂ) ^ (0 : ℂ))) := by
    have hBase : (x : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.2 hx
    exact
      (continuousAt_const.cpow continuousAt_id hBase).tendsto.mono_left
        nhdsWithin_le_nhds
  have hNegLog :
      Tendsto
        (fun s : ℂ => -logDeriv riemannZeta s)
        (𝓝[≠] 0)
        (𝓝 (-(Real.log (2 * Real.pi) : ℂ))) := by
    simpa [thm_M9a_negLogDerivZeta_zero] using
      thm_M9a_negLogDerivZeta_continuousAt_zero.tendsto.mono_left
        nhdsWithin_le_nhds
  have hProduct := hNegLog.mul hPow
  have hProduct' :
      Tendsto
        (fun s : ℂ =>
          (-logDeriv riemannZeta s) * ((x : ℂ) ^ s))
        (𝓝[≠] 0)
        (𝓝 (-(Real.log (2 * Real.pi) : ℂ))) := by
    simpa using hProduct
  refine hProduct'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := by
    simpa using hs
  unfold cUnsmoothedZetaPerronIntegrand cUnsmoothedPerronKernel
  field_simp [hs0]

#check thm_M9a_negLogDerivZeta_zero
#check thm_M9a_unsmoothedPerron_zero_constantTerm

end RHV2Fresh
