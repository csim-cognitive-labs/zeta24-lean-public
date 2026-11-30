/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import RHV2Fresh.Prime.ExplicitFormula.PerronPoleOne
import RHV2Fresh.Zeta.ReflectionAnalytic

/-!
# RHV2 Fresh — M9a: principal parts for the unsmoothed Perron integrand

This file contains actual local analytic bodies used by the unsmoothed explicit
formula.  It does not import any historical RH corpus.

For a genuine non-trivial zero rho of multiplicity m:

  -(zeta'/zeta)(s)
    = -m / (s-rho) + O(1).

At s = 1:

  -(zeta'/zeta)(s)
    = 1 / (s-1) + O(1).

Multiplying by x^s/s gives the corresponding principal parts of the ordinary
Perron integrand.

No sorry, no admit, no axiom.
-/

namespace RHV2Fresh

open Complex Filter Set Asymptotics
open scoped Topology

/-- Local logarithmic-derivative factorization for any analytic function of
finite order. -/
theorem thm_logDeriv_eventuallyEq_principal_add
    {f : ℂ → ℂ} {rho : ℂ}
    (hf : AnalyticAt ℂ f rho)
    (hFinite : analyticOrderAt f rho ≠ ⊤) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g rho ∧
      g rho ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] rho,
        logDeriv f w =
          (analyticOrderNatAt f rho : ℂ) / (w - rho) +
            logDeriv g w := by
  obtain ⟨g, hg, hg0, hFactor⟩ :=
    hf.analyticOrderAt_ne_top.mp hFinite
  let m : ℕ := analyticOrderNatAt f rho
  refine ⟨g, hg, hg0, ?_⟩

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
    hg.eventually_analyticAt

  have hgEventuallyNonzero :
      ∀ᶠ w in 𝓝 rho, g w ≠ 0 :=
    hg.continuousAt.eventually_ne hg0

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
  ring

/-- For any analytic finite-order zero, subtracting the principal part leaves a
bounded logarithmic derivative on the punctured neighbourhood. -/
theorem thm_logDeriv_sub_principal_isBigO
    {f : ℂ → ℂ} {rho : ℂ}
    (hf : AnalyticAt ℂ f rho)
    (hFinite : analyticOrderAt f rho ≠ ⊤) :
    ((logDeriv f) -
      fun w => (analyticOrderNatAt f rho : ℂ) / (w - rho))
      =O[𝓝[≠] rho] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg, hg0, hEq⟩ :=
    thm_logDeriv_eventuallyEq_principal_add hf hFinite

  have hCont : ContinuousAt (logDeriv g) rho := by
    unfold logDeriv
    exact
      hg.deriv.continuousAt.div hg.continuousAt hg0

  have hBound :
      (logDeriv g) =O[𝓝[≠] rho] (1 : ℂ → ℂ) :=
    (hCont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ

  have hEventually :
      ((logDeriv f) -
          fun w => (analyticOrderNatAt f rho : ℂ) / (w - rho))
        =ᶠ[𝓝[≠] rho] logDeriv g := by
    filter_upwards [hEq] with w hw
    simp only [Pi.sub_apply]
    rw [hw]
    ring

  exact hEventually.trans_isBigO hBound

/-- Principal part of the negative logarithmic derivative at a genuine
non-trivial zeta zero, with exact analytic multiplicity. -/
theorem thm_M9a_negLogDeriv_sub_zeroPrincipal_isBigO
    (zZero : TNonTrivialZetaZero) :
    ((fun s => -logDeriv riemannZeta s) -
      fun s =>
        (-(nZetaZeroMultiplicity zZero : ℂ)) /
          (s - cNonTrivialZetaZero zZero))
      =O[𝓝[≠] cNonTrivialZetaZero zZero] (1 : ℂ → ℂ) := by
  have hBase :=
    (thm_logDeriv_sub_principal_isBigO
      (lem_riemannZeta_analyticAtNonTrivialZero zZero)
      (thm_riemannZeta_analyticOrderFiniteAwayFromPole
        (cNonTrivialZetaZero zZero)
        (lem_nonTrivialZetaZero_notPole zZero))).neg_left

  have hMultiplicity :
      analyticOrderNatAt riemannZeta
          (cNonTrivialZetaZero zZero) =
        nZetaZeroMultiplicity zZero := rfl

  have hEventually :
      ((fun s => -logDeriv riemannZeta s) -
          fun s =>
            (-(nZetaZeroMultiplicity zZero : ℂ)) /
              (s - cNonTrivialZetaZero zZero))
        =ᶠ[𝓝[≠] cNonTrivialZetaZero zZero]
      fun s =>
        -(((logDeriv riemannZeta) -
          fun w =>
            (analyticOrderNatAt riemannZeta
                (cNonTrivialZetaZero zZero) : ℂ) /
              (w - cNonTrivialZetaZero zZero)) s) := by
    apply Filter.Eventually.of_forall
    intro s
    simp only [Pi.sub_apply, hMultiplicity, neg_div]
    ring

  exact hEventually.trans_isBigO hBase

/-- Mathlib's regularized zeta factor gives the exact punctured-neighbourhood
decomposition at the pole s=1. -/
theorem thm_M9a_negLogDeriv_eventuallyEq_polePrincipal :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      -logDeriv riemannZeta s =
        1 / (s - 1) -
          deriv riemannZeta₁ s / riemannZeta₁ s := by
  filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add] with s hs
  simp only [logDeriv_apply]
  rw [hs]
  ring

/-- Subtracting the principal pole 1/(s-1) leaves a bounded regular term. -/
theorem thm_M9a_negLogDeriv_sub_polePrincipal_isBigO :
    ((fun s : ℂ => -logDeriv riemannZeta s) -
      fun s => 1 / (s - 1))
      =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
  have hRegularContinuous :
      ContinuousAt
        (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s)
        1 := by
    exact
      differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
        differentiable_riemannZeta₁.continuous.continuousAt
        (by simp [riemannZeta₁_one])

  have hRegularBound :
      (fun s : ℂ => -(deriv riemannZeta₁ s / riemannZeta₁ s))
        =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) :=
    ((hRegularContinuous.tendsto.mono_left nhdsWithin_le_nhds).neg).isBigO_one ℂ

  have hEventually :
      ((fun s : ℂ => -logDeriv riemannZeta s) -
          fun s => 1 / (s - 1))
        =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s => -(deriv riemannZeta₁ s / riemannZeta₁ s)) := by
    filter_upwards [thm_M9a_negLogDeriv_eventuallyEq_polePrincipal] with s hs
    simp only [Pi.sub_apply]
    rw [hs]
    ring

  exact hEventually.trans_isBigO hRegularBound

/-- The ordinary Perron kernel is analytic at every nonzero complex point. -/
theorem thm_M9a_unsmoothedPerronKernel_analyticAt_point
    {x : ℝ} (hx : 0 < x) {rho : ℂ} (hRho : rho ≠ 0) :
    AnalyticAt ℂ (cUnsmoothedPerronKernel x) rho := by
  have hBase : (x : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hx.ne'
  have hPow :
      AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) rho := by
    have hEq :
        (fun s : ℂ => (x : ℂ) ^ s) =
          fun s : ℂ => Complex.exp (Complex.log x * s) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero hBase]
    rw [hEq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  unfold cUnsmoothedPerronKernel
  exact hPow.div analyticAt_id hRho

/-- The ordinary Perron kernel is analytic at every genuine non-trivial zero. -/
theorem thm_M9a_unsmoothedPerronKernel_analyticAt_zero
    {x : ℝ} (hx : 0 < x)
    (zZero : TNonTrivialZetaZero) :
    AnalyticAt ℂ
      (cUnsmoothedPerronKernel x)
      (cNonTrivialZetaZero zZero) :=
  thm_M9a_unsmoothedPerronKernel_analyticAt_point
    hx (thm_genuineZero_ne_zero zZero.2)

/-- Difference quotients of an analytic function are bounded on the punctured
neighbourhood. -/
theorem thm_analytic_differenceQuotient_isBigO
    {F : ℂ → ℂ} {p : ℂ}
    (hF : AnalyticAt ℂ F p) :
    (fun s => (F s - F p) / (s - p))
      =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have hCont : ContinuousAt (dslope F p) p :=
    continuousAt_dslope_same.2 hF.differentiableAt
  have hBigNhds :
      dslope F p =O[𝓝 p] (1 : ℂ → ℂ) :=
    hCont.norm.isBoundedUnder_le.isBigO_one ℂ
  have hBig :
      dslope F p =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    IsBigO.mono hBigNhds inf_le_left
  have hSlope :
      slope F p =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    hBig.congr'
      (dslope_eventuallyEq_slope_nhdsNE (f := F) (a := p))
      EventuallyEq.rfl
  have hEq : slope F p = fun s => (F s - F p) / (s - p) := by
    funext u
    simp [slope, div_eq_inv_mul]
  rwa [hEq] at hSlope

/-- **Generic zeta-zero Perron principal part.**

At any nonzero point away from the pole `1`, the logarithmic derivative has
the analytic-multiplicity principal part.  This is the common theorem for
non-trivial and trivial zeta zeros; zerohood only determines whether the
multiplicity is positive. -/
theorem thm_M9a_unsmoothedPerron_sub_zetaPointPrincipal_isBigO
    {x : ℝ} (hx : 0 < x) {rho : ℂ}
    (hRho0 : rho ≠ 0) (hRho1 : rho ≠ 1) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s =>
        (-(analyticOrderNatAt riemannZeta rho : ℂ) *
          ((x : ℂ) ^ rho / rho)) / (s - rho))
      =O[𝓝[≠] rho] (1 : ℂ → ℂ) := by
  let m : ℂ := (analyticOrderNatAt riemannZeta rho : ℂ)
  let K : ℂ → ℂ := cUnsmoothedPerronKernel x

  obtain ⟨g, hg, hg0, hEq⟩ :=
    thm_logDeriv_eventuallyEq_principal_add
      (thm_riemannZeta_analyticAwayFromPole rho (by simpa using hRho1))
      (thm_riemannZeta_analyticOrderFiniteAwayFromPole rho hRho1)

  have hKAnalytic : AnalyticAt ℂ K rho := by
    simpa [K] using
      thm_M9a_unsmoothedPerronKernel_analyticAt_point hx hRho0

  have hBound :
      (fun s =>
          -(m * ((K s - K rho) / (s - rho))) -
            (logDeriv g s) * K s)
        =O[𝓝[≠] rho] (1 : ℂ → ℂ) := by
    have hDiffQuot :
        (fun s => (K s - K rho) / (s - rho))
          =O[𝓝[≠] rho] (1 : ℂ → ℂ) :=
      thm_analytic_differenceQuotient_isBigO hKAnalytic
    have hLogGContinuous : ContinuousAt (logDeriv g) rho := by
      unfold logDeriv
      exact hg.deriv.continuousAt.div hg.continuousAt hg0
    have hLogG :
        (logDeriv g) =O[𝓝[≠] rho] (1 : ℂ → ℂ) :=
      (hLogGContinuous.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    have hK : K =O[𝓝[≠] rho] (1 : ℂ → ℂ) :=
      (hKAnalytic.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℂ
    have hFirst :
        (fun s => -(m * ((K s - K rho) / (s - rho))))
          =O[𝓝[≠] rho] (1 : ℂ → ℂ) :=
      (hDiffQuot.const_mul_left m).neg_left
    have hSecond :
        (fun s => (logDeriv g s) * K s)
          =O[𝓝[≠] rho] (1 : ℂ → ℂ) :=
      (hLogG.mul hK).congr_right (fun _ => one_mul 1)
    exact hFirst.sub hSecond

  have hEventually :
      ((cUnsmoothedZetaPerronIntegrand x) -
          fun s =>
            (-(analyticOrderNatAt riemannZeta rho : ℂ) *
              ((x : ℂ) ^ rho / rho)) / (s - rho))
        =ᶠ[𝓝[≠] rho]
      (fun s =>
        -(m * ((K s - K rho) / (s - rho))) -
          (logDeriv g s) * K s) := by
    filter_upwards [hEq, self_mem_nhdsWithin] with s hs hsNe
    have hsrho : s ≠ rho := by simpa using hsNe
    have hKValue : K rho = (x : ℂ) ^ rho / rho := rfl
    simp only [Pi.sub_apply]
    rw [hKValue]
    simp only [cUnsmoothedZetaPerronIntegrand]
    rw [hs]
    dsimp only [m, K]
    simp only [cUnsmoothedPerronKernel]
    have hsub : s - rho ≠ 0 := sub_ne_zero.mpr hsrho
    field_simp [hsub, hRho0]
    ring

  exact hEventually.trans_isBigO hBound

/-- The principal part of the full unsmoothed Perron integrand at a genuine
non-trivial zero is exactly `-m(rho) x^rho/(rho (s-rho))`. -/
theorem thm_M9a_unsmoothedPerron_sub_zeroPrincipal_isBigO
    {x : ℝ} (hx : 0 < x)
    (zZero : TNonTrivialZetaZero) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s =>
        (-(nZetaZeroMultiplicity zZero : ℂ) *
          ((x : ℂ) ^ cNonTrivialZetaZero zZero /
            cNonTrivialZetaZero zZero)) /
          (s - cNonTrivialZetaZero zZero))
      =O[𝓝[≠] cNonTrivialZetaZero zZero] (1 : ℂ → ℂ) := by
  simpa [cNonTrivialZetaZero, nZetaZeroMultiplicity, nZeroPointMultiplicity] using
    (thm_M9a_unsmoothedPerron_sub_zetaPointPrincipal_isBigO
      hx
      (thm_genuineZero_ne_zero zZero.2)
      (lem_nonTrivialZetaZero_notPole zZero))

/-- The same full Perron principal-part theorem specialized to a trivial zero.

The coefficient is deliberately kept as the exact analytic multiplicity.
Once trivial-zero simplicity is proved, rewriting that multiplicity to `1`
gives the master's coefficient `-x^rho/rho` immediately. -/
theorem thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_withMultiplicity_isBigO
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s =>
        (-(analyticOrderNatAt riemannZeta
              (-2 * (n + 1) : ℂ) : ℂ) *
          ((x : ℂ) ^ (-2 * (n + 1) : ℂ) /
            (-2 * (n + 1) : ℂ))) /
          (s - (-2 * (n + 1) : ℂ)))
      =O[𝓝[≠] (-2 * (n + 1) : ℂ)] (1 : ℂ → ℂ) := by
  have hRho0 : (-2 * (n + 1) : ℂ) ≠ 0 := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hRho1 : (-2 * (n + 1) : ℂ) ≠ 1 := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact
    thm_M9a_unsmoothedPerron_sub_zetaPointPrincipal_isBigO
      hx hRho0 hRho1

/-- **Classical trivial-zero Perron principal part.**

The generic analytic-multiplicity theorem plus
`thm_riemannZeta_trivialZero_analyticOrderNat_eq_one` gives coefficient
exactly `-x^rho/rho`.  This closes the L3-trivial residue shape without
introducing any new residue axiom. -/
theorem thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_isBigO
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s =>
        (-((x : ℂ) ^ (-2 * (n + 1) : ℂ) /
            (-2 * (n + 1) : ℂ))) /
          (s - (-2 * (n + 1) : ℂ)))
      =O[𝓝[≠] (-2 * (n + 1) : ℂ)] (1 : ℂ → ℂ) := by
  have h :=
    thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_withMultiplicity_isBigO
      hx n
  rw [thm_riemannZeta_trivialZero_analyticOrderNat_eq_one n] at h
  simpa using h


/-! ## Full Perron principal parts at s=1 and s=0 -/

/-- The ordinary Perron kernel is analytic at s=1. -/
theorem thm_M9a_unsmoothedPerronKernel_analyticAt_one
    {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (cUnsmoothedPerronKernel x) (1 : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hx.ne'
  have hPow :
      AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) (1 : ℂ) := by
    have hEq :
        (fun s : ℂ => (x : ℂ) ^ s) =
          fun s : ℂ => Complex.exp (Complex.log x * s) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero hx0]
    rw [hEq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  unfold cUnsmoothedPerronKernel
  exact hPow.div analyticAt_id one_ne_zero

/-- Full unsmoothed Perron principal part at s=1:
G_x(s) = x/(s-1) + O(1). -/
theorem thm_M9a_unsmoothedPerron_sub_onePrincipal_isBigO
    {x : ℝ} (hx : 0 < x) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s => (x : ℂ) / (s - 1))
      =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
  let N : ℂ → ℂ := fun s => -logDeriv riemannZeta s
  let K : ℂ → ℂ := cUnsmoothedPerronKernel x
  let R : ℂ → ℂ := fun s => N s - 1 / (s - 1)

  have hKAnalytic : AnalyticAt ℂ K (1 : ℂ) := by
    simpa [K] using thm_M9a_unsmoothedPerronKernel_analyticAt_one hx

  have hKOne : K 1 = (x : ℂ) := by
    simp [K, cUnsmoothedPerronKernel]

  have hDiff :
      (fun s : ℂ => (K s - (x : ℂ)) / (s - 1))
        =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
    have hRaw := thm_analytic_differenceQuotient_isBigO hKAnalytic
    rwa [hKOne] at hRaw

  have hR :
      R =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
    refine thm_M9a_negLogDeriv_sub_polePrincipal_isBigO.congr'
      ?_ EventuallyEq.rfl
    filter_upwards with u
    simp [R, N]

  have hKBound :
      K =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) :=
    (hKAnalytic.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).isBigO_one ℂ

  have hRK :
      (fun s => R s * K s)
        =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
    exact (hR.mul hKBound).congr_right (fun _ => one_mul 1)

  have hSum :
      (fun s =>
        (K s - (x : ℂ)) / (s - 1) + R s * K s)
        =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) :=
    hDiff.add hRK

  have hEventually :
      ((cUnsmoothedZetaPerronIntegrand x) -
          fun s => (x : ℂ) / (s - 1))
        =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s =>
        (K s - (x : ℂ)) / (s - 1) + R s * K s) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)).filter_mono
        nhdsWithin_le_nhds] with s hs hs0
    have hs1 : s ≠ 1 := by simpa using hs
    simp only [Pi.sub_apply]
    dsimp only [N, K, R]
    simp only [cUnsmoothedZetaPerronIntegrand, cUnsmoothedPerronKernel]
    field_simp [sub_ne_zero.mpr hs1, hs0]
    ring

  exact hEventually.trans_isBigO hSum

/-- The numerator H_x(s)=-(zeta'/zeta)(s)*x^s is analytic at s=0. -/
theorem thm_M9a_unsmoothedPerronNumerator_analyticAt_zero
    {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ
      (fun s : ℂ =>
        (-logDeriv riemannZeta s) * ((x : ℂ) ^ s))
      0 := by
  have hZeta : AnalyticAt ℂ riemannZeta 0 :=
    analyticOn_riemannZeta 0 (by simp)
  have hZeta0 : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  have hNegLog :
      AnalyticAt ℂ (fun s : ℂ => -logDeriv riemannZeta s) 0 := by
    simp only [logDeriv_apply]
    exact ((hZeta.deriv).div hZeta hZeta0).neg
  have hx0 : (x : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hx.ne'
  have hPow :
      AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) 0 := by
    have hEq :
        (fun s : ℂ => (x : ℂ) ^ s) =
          fun s : ℂ => Complex.exp (Complex.log x * s) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero hx0]
    rw [hEq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  exact hNegLog.mul hPow

/-- Full unsmoothed Perron principal part at s=0:
G_x(s) = -log(2*pi)/s + O(1). -/
theorem thm_M9a_unsmoothedPerron_sub_zeroConstantPrincipal_isBigO
    {x : ℝ} (hx : 0 < x) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s => (-(Real.log (2 * Real.pi) : ℂ)) / s)
      =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
  let H : ℂ → ℂ := fun s =>
    (-logDeriv riemannZeta s) * ((x : ℂ) ^ s)

  have hHAnalytic : AnalyticAt ℂ H 0 := by
    simpa [H] using
      thm_M9a_unsmoothedPerronNumerator_analyticAt_zero hx

  have hHZero :
      H 0 = -(Real.log (2 * Real.pi) : ℂ) := by
    dsimp [H]
    rw [thm_M9a_negLogDerivZeta_zero]
    simp

  have hDiff :
      (fun s : ℂ => (H s - H 0) / (s - 0))
        =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) :=
    thm_analytic_differenceQuotient_isBigO hHAnalytic

  have hEventually :
      ((cUnsmoothedZetaPerronIntegrand x) -
          fun s => (-(Real.log (2 * Real.pi) : ℂ)) / s)
        =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => (H s - H 0) / (s - 0)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := by simpa using hs
    simp only [Pi.sub_apply, sub_zero, hHZero]
    dsimp only [H]
    simp only [cUnsmoothedZetaPerronIntegrand, cUnsmoothedPerronKernel]
    field_simp [hs0]

  exact hEventually.trans_isBigO hDiff

#check thm_M9a_negLogDeriv_sub_zeroPrincipal_isBigO
#check thm_M9a_negLogDeriv_sub_polePrincipal_isBigO
#check thm_M9a_unsmoothedPerron_sub_zeroPrincipal_isBigO
#check thm_M9a_unsmoothedPerron_sub_zetaPointPrincipal_isBigO
#check thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_withMultiplicity_isBigO
#check thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_isBigO

end RHV2Fresh
