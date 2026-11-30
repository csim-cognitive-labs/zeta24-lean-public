/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.Calculus.LogDeriv
import RHV2Fresh.Prime.ExplicitFormula.ZeroSource

/-!
# RHV2 Fresh — M9a: multiplicity-safe logarithmic residues at genuine zeros

For an analytic function of finite order, factor locally

  f(w) = (w - rho)^m * g(w),   g(rho) != 0.

The logarithmic derivative therefore has principal part

  m / (w - rho),

so

  (w - rho) * f'(w) / f(w) -> m.

Applied to `riemannZeta`, Fresh already proves:
* analyticity at every non-trivial zero;
* finiteness of the analytic order away from the pole;
* positivity of the analytic multiplicity.

Hence the residue coefficient of `zeta'/zeta` at a genuine non-trivial zero
is its exact analytic multiplicity.  No simplicity assumption is made.

No sorry, no admit, no new axiom.
-/

namespace RHV2Fresh

open Filter Set
open scoped Topology

/-- Multiplicity-safe local residue of the logarithmic derivative.

This is stated for a general complex analytic function and then specialized to
zeta below. -/
theorem thm_logDeriv_residue_eq_analyticMultiplicity
    {f : ℂ → ℂ} {rho : ℂ}
    (hf : AnalyticAt ℂ f rho)
    (hFinite : analyticOrderAt f rho ≠ ⊤) :
    Tendsto
      (fun w : ℂ => (w - rho) * logDeriv f w)
      (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt f rho : ℂ)) := by
  let m : ℕ := analyticOrderNatAt f rho
  obtain ⟨g, hgAnalytic, hgNonzero, hFactor⟩ :=
    hf.analyticOrderAt_ne_top.mp hFinite

  have hFactorMul :
      f =ᶠ[𝓝 rho] fun w : ℂ => (w - rho) ^ m * g w := by
    filter_upwards [hFactor] with w hw
    simpa [m, smul_eq_mul] using hw

  have hLogCongr :
      logDeriv f =ᶠ[𝓝 rho]
        logDeriv (fun w : ℂ => (w - rho) ^ m * g w) := by
    filter_upwards [hFactorMul.deriv, hFactorMul] with w hDeriv hValue
    simp only [logDeriv_apply, hDeriv, hValue]

  have hgEventuallyAnalytic :
      ∀ᶠ w in 𝓝 rho, AnalyticAt ℂ g w :=
    hgAnalytic.eventually_analyticAt

  have hgEventuallyNonzero :
      ∀ᶠ w in 𝓝 rho, g w ≠ 0 :=
    hgAnalytic.continuousAt.eventually_ne hgNonzero

  have hPointwise :
      (fun w : ℂ => (w - rho) * logDeriv f w) =ᶠ[𝓝[≠] rho]
        (fun w : ℂ =>
          (m : ℂ) + (w - rho) * logDeriv g w) := by
    filter_upwards
      [hLogCongr.filter_mono nhdsWithin_le_nhds,
       hgEventuallyAnalytic.filter_mono nhdsWithin_le_nhds,
       hgEventuallyNonzero.filter_mono nhdsWithin_le_nhds,
       self_mem_nhdsWithin]
      with w hLog hgwAnalytic hgwNonzero hwNe
    have hwrho : w ≠ rho := by
      simpa using hwNe
    rw [hLog]
    rw [logDeriv_mul (f := fun z : ℂ => (z - rho) ^ m) (g := g) w
      (pow_ne_zero _ (sub_ne_zero.mpr hwrho))
      hgwNonzero
      (by fun_prop)
      hgwAnalytic.differentiableAt]
    rw [logDeriv_fun_pow (by fun_prop)]
    simp only [logDeriv_apply]
    have hDerivSub :
        deriv (fun z : ℂ => z - rho) w = 1 := by
      simpa using
        (deriv_sub_const (f := fun z : ℂ => z) (x := w) rho)
    rw [hDerivSub]
    field_simp [hwrho]

  have hLogDerivG :
      Tendsto (logDeriv g) (𝓝 rho) (𝓝 (logDeriv g rho)) := by
    unfold logDeriv
    exact
      (hgAnalytic.deriv.continuousAt.div
        hgAnalytic.continuousAt hgNonzero).tendsto

  have hRegular :
      Tendsto
        (fun w : ℂ => (w - rho) * logDeriv g w)
        (𝓝[≠] rho) (𝓝 0) := by
    have hAt :
        Tendsto
          (fun w : ℂ => (w - rho) * logDeriv g w)
          (𝓝 rho)
          (𝓝 ((rho - rho) * logDeriv g rho)) :=
      (tendsto_id.sub tendsto_const_nhds).mul hLogDerivG
    simpa using hAt.mono_left nhdsWithin_le_nhds

  have hRhs :
      Tendsto
        (fun w : ℂ => (m : ℂ) + (w - rho) * logDeriv g w)
        (𝓝[≠] rho)
        (𝓝 (m : ℂ)) := by
    simpa using tendsto_const_nhds.add hRegular

  have hMain :=
    hRhs.congr' hPointwise.symm
  simpa [m] using hMain

/-- At every genuine non-trivial zeta zero, the residue coefficient of
`zeta'/zeta` is exactly the analytic multiplicity of that zero. -/
theorem thm_M9a_nonTrivialZero_logDeriv_residue
    (zZero : TNonTrivialZetaZero) :
    Tendsto
      (fun w : ℂ =>
        (w - cNonTrivialZetaZero zZero) * logDeriv riemannZeta w)
      (𝓝[≠] cNonTrivialZetaZero zZero)
      (𝓝 (nZetaZeroMultiplicity zZero : ℂ)) := by
  exact thm_logDeriv_residue_eq_analyticMultiplicity
    (lem_riemannZeta_analyticAtNonTrivialZero zZero)
    (thm_riemannZeta_analyticOrderFiniteAwayFromPole
      (cNonTrivialZetaZero zZero)
      (lem_nonTrivialZetaZero_notPole zZero))

/-- Point-indexed form used by the finite symmetric zero sum. -/
theorem thm_M9a_zeroPoint_logDeriv_residue
    {cPoint : ℂ}
    (hGenuine : PIsNonTrivialZetaZero cPoint) :
    Tendsto
      (fun w : ℂ => (w - cPoint) * logDeriv riemannZeta w)
      (𝓝[≠] cPoint)
      (𝓝 (nZeroPointMultiplicity cPoint : ℂ)) := by
  let zZero : TNonTrivialZetaZero := ⟨cPoint, hGenuine⟩
  simpa [zZero, nZeroPointMultiplicity, nZetaZeroMultiplicity,
    cNonTrivialZetaZero] using
    thm_M9a_nonTrivialZero_logDeriv_residue zZero

/-- The generic logarithmic-derivative residue theorem already applies at every
trivial zero.  The coefficient here is its exact analytic multiplicity.  Thus
the only additional fact needed to recover the classical coefficient `1` is
the *simplicity* of the trivial zero; no new residue theory is required. -/
theorem thm_M9a_trivialZero_logDeriv_residue_withMultiplicity
    (n : ℕ) :
    Tendsto
      (fun w : ℂ =>
        (w - (-2 * (n + 1) : ℂ)) * logDeriv riemannZeta w)
      (𝓝[≠] (-2 * (n + 1) : ℂ))
      (𝓝
        (analyticOrderNatAt riemannZeta
          (-2 * (n + 1) : ℂ) : ℂ)) := by
  have hNotPole : (-2 * (n + 1) : ℂ) ≠ 1 := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact
    thm_logDeriv_residue_eq_analyticMultiplicity
      (thm_riemannZeta_analyticAwayFromPole
        (-2 * (n + 1) : ℂ) (by simpa using hNotPole))
      (thm_riemannZeta_analyticOrderFiniteAwayFromPole
        (-2 * (n + 1) : ℂ) hNotPole)

/-- Every trivial zeta zero has positive analytic multiplicity.

This is strictly weaker than simplicity, but it isolates the remaining L3
obligation exactly: prove that this positive multiplicity is `1`. -/
theorem thm_trivialZetaZero_multiplicityPositive
    (n : ℕ) :
    1 ≤ analyticOrderNatAt riemannZeta (-2 * (n + 1) : ℂ) := by
  have hNotPole : (-2 * (n + 1) : ℂ) ≠ 1 := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hAnalytic :
      AnalyticAt ℂ riemannZeta (-2 * (n + 1) : ℂ) :=
    thm_riemannZeta_analyticAwayFromPole
      (-2 * (n + 1) : ℂ) (by simpa using hNotPole)
  have hFinite :
      analyticOrderAt riemannZeta (-2 * (n + 1) : ℂ) ≠ ⊤ :=
    thm_riemannZeta_analyticOrderFiniteAwayFromPole
      (-2 * (n + 1) : ℂ) hNotPole
  rw [Nat.one_le_iff_ne_zero]
  intro hMultiplicityZero
  have hOrderZero :
      analyticOrderAt riemannZeta (-2 * (n + 1) : ℂ) = 0 := by
    rw [← Nat.cast_analyticOrderNatAt hFinite]
    exact_mod_cast hMultiplicityZero
  exact
    (analyticOrderAt_ne_zero.mpr
      ⟨hAnalytic, riemannZeta_neg_two_mul_nat_add_one n⟩)
      hOrderZero

#check thm_logDeriv_residue_eq_analyticMultiplicity
#check thm_M9a_nonTrivialZero_logDeriv_residue
#check thm_M9a_zeroPoint_logDeriv_residue
#check thm_M9a_trivialZero_logDeriv_residue_withMultiplicity
#check thm_trivialZetaZero_multiplicityPositive

end RHV2Fresh
