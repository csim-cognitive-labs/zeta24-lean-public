/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import RHV2Fresh.Prime.ExplicitFormula.LogDerivativeResidues

/-!
# RHV2 Fresh — M9a: unsmoothed Perron kernel at a genuine zero

This module is a Fresh re-derivation of the local analytic step required by the
master's unsmoothed midpoint explicit formula.  It imports no historical RH
corpus.

For x > 0 define the ordinary Perron kernel

  K_x(s) = x^s / s

and the zeta Perron integrand

  G_x(s) = -(zeta'/zeta)(s) * K_x(s).

At every genuine non-trivial zeta zero rho, with its exact analytic
multiplicity m(rho), the punctured local coefficient is

  (s-rho) G_x(s) -> -m(rho) x^rho / rho.

This is precisely the non-trivial-zero residue contribution used by the
midpoint explicit formula.  No simple-zero hypothesis is used.

No sorry, no admit, no axiom.
-/

namespace RHV2Fresh

open Complex Filter
open scoped Topology

/-- The unsmoothed Perron kernel x^s / s. -/
noncomputable def cUnsmoothedPerronKernel
    (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / s

/-- The unsmoothed zeta Perron integrand
\`-(zeta'/zeta)(s) * x^s/s\`. -/
noncomputable def cUnsmoothedZetaPerronIntegrand
    (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * cUnsmoothedPerronKernel x s

/-- The Perron kernel is continuous at every genuine non-trivial zero. -/
theorem thm_M9a_unsmoothedPerronKernel_continuousAt
    {x : ℝ} (hx : 0 < x)
    (zZero : TNonTrivialZetaZero) :
    ContinuousAt
      (cUnsmoothedPerronKernel x)
      (cNonTrivialZetaZero zZero) := by
  have hBase :
      ((x : ℂ) : ℂ) ∈ Complex.slitPlane := by
    exact Complex.ofReal_mem_slitPlane.2 hx
  have hPow :
      ContinuousAt
        (fun s : ℂ => (x : ℂ) ^ s)
        (cNonTrivialZetaZero zZero) :=
    continuousAt_const.cpow continuousAt_id hBase
  have hZero :
      cNonTrivialZetaZero zZero ≠ 0 :=
    thm_genuineZero_ne_zero zZero.2
  unfold cUnsmoothedPerronKernel
  exact hPow.div continuousAt_id hZero

/-- **Multiplicity-safe local Perron residue coefficient.**

At a genuine zero \`rho\`, the coefficient of the simple principal part of the
logarithmic derivative after multiplication by the ordinary Perron kernel is
exactly \`-m(rho) * x^rho / rho\`. -/
theorem thm_M9a_nonTrivialZero_unsmoothedPerron_localResidue
    {x : ℝ} (hx : 0 < x)
    (zZero : TNonTrivialZetaZero) :
    Tendsto
      (fun s : ℂ =>
        (s - cNonTrivialZetaZero zZero) *
          cUnsmoothedZetaPerronIntegrand x s)
      (𝓝[≠] cNonTrivialZetaZero zZero)
      (𝓝
        (-(nZetaZeroMultiplicity zZero : ℂ) *
          ((x : ℂ) ^ cNonTrivialZetaZero zZero /
            cNonTrivialZetaZero zZero))) := by
  have hLog :=
    thm_M9a_nonTrivialZero_logDeriv_residue zZero
  have hKernel :
      Tendsto
        (cUnsmoothedPerronKernel x)
        (𝓝[≠] cNonTrivialZetaZero zZero)
        (𝓝
          ((x : ℂ) ^ cNonTrivialZetaZero zZero /
            cNonTrivialZetaZero zZero)) := by
    exact
      (thm_M9a_unsmoothedPerronKernel_continuousAt hx zZero).tendsto.mono_left
        nhdsWithin_le_nhds
  have hProduct := hLog.neg.mul hKernel
  convert hProduct using 1 <;>
    simp [cUnsmoothedZetaPerronIntegrand, mul_assoc, mul_left_comm,
      mul_comm]

#check cUnsmoothedPerronKernel
#check cUnsmoothedZetaPerronIntegrand
#check thm_M9a_unsmoothedPerronKernel_continuousAt
#check thm_M9a_nonTrivialZero_unsmoothedPerron_localResidue

end RHV2Fresh
