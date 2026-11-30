/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ZetaLogDerivativeBridge
import RHV2Fresh.Zeta.DigammaBound
import RHV2Fresh.Prime.ExplicitFormula.ContourHeight
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# RHV2 Fresh — growth bounds for `zeta'/zeta` in the left half plane

ACTIVE_ROUTE — M9a (master joint #3).

This module holds the functional-equation toolkit required by contract §4.3 C/D of the V3 Lean
master.  It is consumed by `Prime/ExplicitFormula/PerronBoundaryDecay.lean` on the safe far-left
horizontal sides and on the safe left vertical side of the M9a Perron rectangle.  It introduces
no new premise, object or closure condition: every statement is an unconditional analytic bound
with no zero-free hypothesis.

## Status of the three pieces requested by the sprint plan

* Piece 1, `lem_logDeriv_zeta_bounded_right`: **CLOSED**. For `Re s ≥ 2`,
  `‖logDeriv riemannZeta s‖` is bounded by the explicit constant
  `K := (∑' n, ‖LSeries.term (↗ArithmeticFunction.vonMangoldt) (2 : ℂ) n‖) + 1`, obtained directly
  from the Dirichlet-series bridge `thm_M9a_vonMangoldt_LSeries_eq_negLogDerivZeta` together with
  the pointwise monotonicity lemma `LSeries.norm_term_le_of_re_le_re` (no new summability fact is
  needed: summability of the von Mangoldt Dirichlet series at the single fixed point `s = 2` is
  already exactly Mathlib's `LSeriesSummable_vonMangoldt`).

* The digamma, cotangent and functional-equation pieces are now **CLOSED**.  Their composition
  is `thm_logDeriv_zeta_norm_le_left_linear`, a linear bound on the safe left half-plane with
  no zero-free premise.  No `sorry`, no `admit`, no new axiom is used.
-/

noncomputable section

namespace RHV2Fresh

open ArithmeticFunction Complex
open scoped LSeries.notation

/-- **Piece 1 (CLOSED).** On the closed half-plane `Re s ≥ 2`, the logarithmic derivative of
`riemannZeta` is bounded by an explicit universal constant `K`. This is the Dirichlet-series
bound `‖zeta'/zeta(s)‖ ≤ ∑' n, Λ(n) * n⁻² =: K`, transported pointwise from the fixed comparison
point `s = 2` via `LSeries.norm_term_le_of_re_le_re`. -/
theorem lem_logDeriv_zeta_bounded_right :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ K := by
  have hsum2 : LSeriesSummable (↗Λ) (2 : ℂ) := LSeriesSummable_vonMangoldt (by norm_num)
  set K : ℝ := (∑' n : ℕ, ‖LSeries.term (↗Λ) (2 : ℂ) n‖) + 1 with hKdef
  have hKnonneg : 0 ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) (2 : ℂ) n‖ :=
    tsum_nonneg fun n => norm_nonneg _
  refine ⟨K, by rw [hKdef]; linarith, fun s hs => ?_⟩
  have hs1 : (1 : ℝ) < s.re := lt_of_lt_of_le (by norm_num) hs
  -- `logDeriv riemannZeta s = - L Λ s`, from the M9a bridge.
  have hbridge : (L ↗Λ s) = - deriv riemannZeta s / riemannZeta s :=
    thm_M9a_vonMangoldt_LSeries_eq_negLogDerivZeta hs1
  have heq : logDeriv riemannZeta s = - (L ↗Λ s) := by
    rw [logDeriv_apply, hbridge]; ring
  have hsums : LSeriesSummable (↗Λ) s := LSeriesSummable_vonMangoldt hs1
  have hsumsNorm : Summable (fun n : ℕ => ‖LSeries.term (↗Λ) s n‖) :=
    summable_norm_iff.mpr hsums
  have hsum2Norm : Summable (fun n : ℕ => ‖LSeries.term (↗Λ) (2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum2
  have hstep1 : ‖L ↗Λ s‖ ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) s n‖ :=
    norm_tsum_le_tsum_norm hsumsNorm
  have hpointwise : ∀ n : ℕ, ‖LSeries.term (↗Λ) s n‖ ≤ ‖LSeries.term (↗Λ) (2 : ℂ) n‖ :=
    fun n => LSeries.norm_term_le_of_re_le_re (↗Λ) hs n
  have hstep2 : ∑' n : ℕ, ‖LSeries.term (↗Λ) s n‖ ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) (2 : ℂ) n‖ :=
    hsumsNorm.tsum_le_tsum hpointwise hsum2Norm
  rw [heq, norm_neg]
  calc ‖L ↗Λ s‖ ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) s n‖ := hstep1
    _ ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) (2 : ℂ) n‖ := hstep2
    _ ≤ K := by rw [hKdef]; linarith

/-- The digamma factor occurring after functional reflection has at most
linear growth on the whole left half-plane `Re s ≤ -1`.  This is the exact
transport of `thm_digamma_norm_le_linear` under `s ↦ 1 - s`; it introduces
no extra separation or zero-free hypothesis. -/
theorem lem_digamma_one_sub_norm_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ -1 →
      ‖Complex.digamma (1 - s)‖ ≤ C * (1 + ‖s‖) := by
  obtain ⟨C, hC, hBound⟩ := thm_digamma_norm_le_linear
  refine ⟨2 * C, by positivity, fun s hs => ?_⟩
  have hRe : (2 : ℝ) ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hNorm : ‖1 - s‖ ≤ 1 + ‖s‖ := by
    calc
      ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ = 1 + ‖s‖ := by norm_num
  calc
    ‖Complex.digamma (1 - s)‖ ≤ C * (1 + ‖1 - s‖) := hBound (1 - s) hRe
    _ ≤ C * (2 + ‖s‖) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    _ ≤ (2 * C) * (1 + ‖s‖) := by
      have hsNorm : 0 ≤ ‖s‖ := norm_nonneg s
      nlinarith

/-- A uniform cotangent bound in the upper horizontal region.  This is the
trigonometric estimate needed on the safe horizontal sides after applying the
functional equation; its proof uses the exponential quotient for cotangent. -/
theorem lem_cot_norm_le_three_of_one_le_im
    (z : ℂ) (hz : 1 ≤ z.im) :
    ‖Complex.cot z‖ ≤ 3 := by
  let q : ℂ := Complex.exp (2 * Complex.I * z)
  have hqNorm : ‖q‖ = Real.exp (-2 * z.im) := by
    change ‖Complex.exp (2 * Complex.I * z)‖ = _
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hExpNegOne : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    exact Real.exp_neg_one_lt_half.le
  have hqHalf : ‖q‖ ≤ (1 / 2 : ℝ) := by
    rw [hqNorm]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hExpNegOne
  have hDenLower : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q‖ := by
    have hReverse : ‖(1 : ℂ)‖ - ‖q‖ ≤ ‖(1 : ℂ) - q‖ :=
      norm_sub_norm_le _ _
    norm_num at hReverse
    linarith
  have hDenPos : 0 < ‖Complex.I * ((1 : ℂ) - q)‖ := by
    rw [norm_mul, Complex.norm_I]
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hDenLower
  rw [Complex.cot_eq_exp_ratio, show Complex.exp (2 * Complex.I * z) = q by rfl,
    norm_div]
  have hNum : ‖q + 1‖ ≤ (3 / 2 : ℝ) := by
    calc
      ‖q + 1‖ ≤ ‖q‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := by
        simpa [add_comm] using add_le_add_right hqHalf 1
      _ = 3 / 2 := by norm_num
  have hDen : (1 / 2 : ℝ) ≤ ‖Complex.I * (1 - q)‖ := by
    simpa [norm_mul] using hDenLower
  apply (div_le_iff₀ hDenPos).2
  exact hNum.trans (by nlinarith [hDen])

/-- The matching lower-horizontal bound, obtained from oddness of cotangent. -/
theorem lem_cot_norm_le_three_of_im_le_neg_one
    (z : ℂ) (hz : z.im ≤ -1) :
    ‖Complex.cot z‖ ≤ 3 := by
  have hUpper : (1 : ℝ) ≤ (-z).im := by
    simp only [Complex.neg_im]
    linarith
  have h := lem_cot_norm_le_three_of_one_le_im (-z) hUpper
  simpa [Complex.cot] using h

/-- Uniform control of the exact cotangent factor in the logarithmic
derivative of zeta's functional equation on either safe horizontal side. -/
theorem lem_cot_pi_mul_div_two_norm_le_three
    (s : ℂ) (hs : 1 ≤ |s.im|) :
    ‖Complex.cot ((Real.pi : ℂ) * s / 2)‖ ≤ 3 := by
  rcases le_total 0 s.im with hNonneg | hNonpos
  · have hsIm : 1 ≤ s.im := by
      rwa [abs_of_nonneg hNonneg] at hs
    apply lem_cot_norm_le_three_of_one_le_im
    have hIm : (((Real.pi : ℂ) * s / 2).im) = Real.pi * s.im / 2 := by
      norm_num [Complex.div_im, Complex.mul_im]
    rw [hIm]
    have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  · have hsIm : s.im ≤ -1 := by
      rw [abs_of_nonpos hNonpos] at hs
      linarith
    apply lem_cot_norm_le_three_of_im_le_neg_one
    have hIm : (((Real.pi : ℂ) * s / 2).im) = Real.pi * s.im / 2 := by
      norm_num [Complex.div_im, Complex.mul_im]
    rw [hIm]
    have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith

/-! ## Functional-equation assembly on the safe left half-plane -/

/-- The nonvanishing functional-equation factor used to reflect a safe left-half-plane point
to `1 - s`.  It is kept private: the public interface is the logarithmic-derivative identity
below, on exactly the same point `s` and its reflection `1 - s`. -/
private def leftFunctionalFactor (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
    Complex.sin ((Real.pi : ℂ) * s / 2)

private theorem leftFunctionalEquation (s : ℂ) (hs : s.re < 0) :
    riemannZeta s = leftFunctionalFactor s * riemannZeta (1 - s) := by
  have hn : ∀ n : ℕ, (1 : ℂ) - s ≠ -n := by
    intro n h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith
  have hfe := riemannZeta_one_sub hn h1
  simp only [sub_sub_cancel] at hfe
  rw [show (Real.pi : ℂ) * (1 - s) / 2 =
      (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
    Complex.cos_pi_div_two_sub] at hfe
  simpa [leftFunctionalFactor, mul_assoc] using hfe

private theorem leftFunctionalFactor_ne
    (s : ℂ) (hs : s.re ≤ -1)
    (hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0) :
    leftFunctionalFactor s ≠ 0 := by
  have hp : (2 * (Real.pi : ℂ)) ^ (s - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hg : Complex.Gamma (1 - s) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hg) hsin

private theorem leftFunctionalFactor_logDeriv
    (s : ℂ) (hs : s.re ≤ -1)
    (hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0) :
    logDeriv leftFunctionalFactor s =
      Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
        (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) := by
  let p : ℂ → ℂ := fun w => (2 * (Real.pi : ℂ)) ^ (w - 1)
  let g : ℂ → ℂ := fun w => Complex.Gamma (1 - w)
  let q : ℂ → ℂ := fun w => Complex.sin ((Real.pi : ℂ) * w / 2)
  have hp : p s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have harg : ∀ n : ℕ, (1 : ℂ) - s ≠ -n := by
    intro n h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hg : g s ≠ 0 := Complex.Gamma_ne_zero harg
  have hq : q s ≠ 0 := by
    simpa [q] using hsin
  have hdp : DifferentiableAt ℂ p s := by
    dsimp [p]
    exact (differentiableAt_id.sub (differentiableAt_const (c := (1 : ℂ)))).const_cpow
      (Or.inl (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hdg : DifferentiableAt ℂ g s :=
    (Complex.differentiableAt_Gamma (1 - s) harg).comp s (by fun_prop)
  have hdq : DifferentiableAt ℂ q s := by dsimp [q]; fun_prop
  have hlogp : logDeriv p s = Complex.log (2 * (Real.pi : ℂ)) := by
    rw [logDeriv_apply, Complex.deriv_const_cpow (by fun_prop)]
    dsimp [p]
    simp only [deriv_sub_const, deriv_id'']
    field_simp
  have hlogg : logDeriv g s = -Complex.digamma (1 - s) := by
    rw [show g = Complex.Gamma ∘ (fun w : ℂ => 1 - w) by rfl,
      logDeriv_comp (Complex.differentiableAt_Gamma (1 - s) harg) (by fun_prop),
      Complex.digamma_def, deriv_const_sub]
    simp
  have hlogq : logDeriv q s =
      (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) := by
    rw [show q = Complex.sin ∘ (fun w : ℂ => (Real.pi : ℂ) * w / 2) by rfl,
      logDeriv_comp Complex.differentiableAt_sin (by fun_prop), Complex.logDeriv_sin]
    rw [deriv_div_const, deriv_const_mul_id]
    ring
  have h2p : (2 : ℂ) * p s ≠ 0 := mul_ne_zero (by norm_num) hp
  have h2pg : (2 : ℂ) * p s * g s ≠ 0 := mul_ne_zero h2p hg
  change logDeriv (fun w => (((2 : ℂ) * p w) * g w) * q w) s = _
  calc
    logDeriv (fun w => (((2 : ℂ) * p w) * g w) * q w) s =
        logDeriv (fun w => ((2 : ℂ) * p w) * g w) s + logDeriv q s :=
      logDeriv_mul s h2pg hq ((hdp.const_mul (2 : ℂ)).mul hdg) hdq
    _ = (logDeriv (fun w => (2 : ℂ) * p w) s + logDeriv g s) + logDeriv q s := by
      rw [logDeriv_mul s h2p hg (hdp.const_mul (2 : ℂ)) hdg]
    _ = _ := by
      rw [logDeriv_const_mul s (2 : ℂ) (by norm_num), hlogp, hlogg, hlogq]
      ring

/-- The exact logarithmic derivative of zeta obtained from the functional equation at any
left-half-plane point away from the sine factor's (trivial-zero) divisor. -/
theorem thm_logDeriv_zeta_functionalEquation_left_of_sin_ne_zero
    (s : ℂ) (hs : s.re ≤ -1)
    (hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0) :
    logDeriv riemannZeta s =
      Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
        (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) -
          logDeriv riemannZeta (1 - s) := by
  have hs0 : s.re < 0 := lt_of_le_of_lt hs (by norm_num)
  have hOpen : IsOpen {w : ℂ | w.re < 0} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hFE : Filter.EventuallyEq (nhds s) riemannZeta
      (fun w => leftFunctionalFactor w * riemannZeta (1 - w)) := by
    filter_upwards [hOpen.mem_nhds hs0] with w hw
    exact leftFunctionalEquation w hw
  have hRefOne : (1 : ℂ) - s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith
  have hdf : DifferentiableAt ℂ leftFunctionalFactor s := by
    let p : ℂ → ℂ := fun w => (2 * (Real.pi : ℂ)) ^ (w - 1)
    let g : ℂ → ℂ := fun w => Complex.Gamma (1 - w)
    let q : ℂ → ℂ := fun w => Complex.sin ((Real.pi : ℂ) * w / 2)
    have harg : ∀ n : ℕ, (1 : ℂ) - s ≠ -n := by
      intro n h
      have hr := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hdp : DifferentiableAt ℂ p s := by
      dsimp [p]
      exact (differentiableAt_id.sub (differentiableAt_const (c := (1 : ℂ)))).const_cpow
        (Or.inl (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    have hdg : DifferentiableAt ℂ g s :=
      (Complex.differentiableAt_Gamma (1 - s) harg).comp s (by fun_prop)
    have hdq : DifferentiableAt ℂ q s := by dsimp [q]; fun_prop
    change DifferentiableAt ℂ (fun w => (((2 : ℂ) * p w) * g w) * q w) s
    exact ((hdp.const_mul (2 : ℂ)).mul hdg).mul hdq
  have hzf : leftFunctionalFactor s ≠ 0 := leftFunctionalFactor_ne s hs hsin
  have hzr : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hdz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (1 - w)) s :=
    (differentiableAt_riemannZeta hRefOne).comp s (by fun_prop)
  have hlogEq : logDeriv riemannZeta s =
      logDeriv (fun w => leftFunctionalFactor w * riemannZeta (1 - w)) s := by
    rw [logDeriv_apply, logDeriv_apply, hFE.deriv_eq, hFE.eq_of_nhds]
  rw [hlogEq, logDeriv_mul s hzf hzr hdf hdz,
    leftFunctionalFactor_logDeriv s hs hsin,
    show (fun w : ℂ => riemannZeta (1 - w)) =
      riemannZeta ∘ (fun w => 1 - w) by rfl,
    logDeriv_comp (differentiableAt_riemannZeta hRefOne) (by fun_prop), deriv_const_sub]
  simp
  ring

/-- The horizontal-contour specialization of the functional-equation identity.  The separation
`|Im s| ≥ 1` directly excludes the real trivial-zero divisor. -/
theorem thm_logDeriv_zeta_functionalEquation_left
    (s : ℂ) (hs : s.re ≤ -1) (him : 1 ≤ |s.im|) :
    logDeriv riemannZeta s =
      Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
        (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) -
          logDeriv riemannZeta (1 - s) := by
  apply thm_logDeriv_zeta_functionalEquation_left_of_sin_ne_zero s hs
  apply Complex.sin_ne_zero_iff.mpr
  intro k hk
  have hi := congrArg Complex.im hk
  norm_num [Complex.div_im, Complex.mul_im] at hi
  rw [hi, abs_zero] at him
  norm_num at him

/-- A single linear majorant for `zeta'/zeta` on the safe left half-plane.  This is the
quantitative form consumed by the far-left vertical and horizontal contour estimates: it
combines the reflected right-half-plane Dirichlet-series bound with the proved digamma and
cotangent bounds, without a zero-free premise. -/
theorem thm_logDeriv_zeta_norm_le_left_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ -1 → 1 ≤ |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ C * (1 + ‖s‖) := by
  obtain ⟨K, hK, hright⟩ := lem_logDeriv_zeta_bounded_right
  obtain ⟨D, hD, hdigamma⟩ := lem_digamma_one_sub_norm_le_linear
  let A : ℝ := ‖Complex.log (2 * (Real.pi : ℂ))‖
  let P : ℝ := ‖(Real.pi : ℂ) / 2‖
  let C : ℝ := A + D + 3 * P + K + 1
  have hA : 0 ≤ A := norm_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s hs him => ?_⟩
  have hd := hdigamma s hs
  have hc := lem_cot_pi_mul_div_two_norm_le_three s him
  have hr := hright (1 - s) (by simp; linarith)
  rw [thm_logDeriv_zeta_functionalEquation_left s hs him]
  have htri :
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
          (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) -
            logDeriv riemannZeta (1 - s)‖ ≤
        A + D * (1 + ‖s‖) + P * 3 + K := by
    calc
      _ ≤ ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
              (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖ +
            ‖logDeriv riemannZeta (1 - s)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s)‖ +
              ‖(Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖) +
            ‖logDeriv riemannZeta (1 - s)‖ :=
          add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ ((‖Complex.log (2 * (Real.pi : ℂ))‖ +
              ‖Complex.digamma (1 - s)‖) +
              ‖(Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖) +
            ‖logDeriv riemannZeta (1 - s)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ A + D * (1 + ‖s‖) + P * 3 + K := by
          dsimp [A, P]
          rw [norm_mul]
          gcongr
  calc
    _ ≤ A + D * (1 + ‖s‖) + P * 3 + K := htri
    _ ≤ C * (1 + ‖s‖) := by
      have hn : 0 ≤ ‖s‖ := norm_nonneg s
      dsimp [C]
      nlinarith

/-- Away from the real axis the sine factor of the functional equation cannot vanish: its zeros
`2k` are all real.  This is the separation used on the horizontal sides. -/
theorem lem_sin_pi_mul_div_two_ne_zero_of_one_le_abs_im
    (s : ℂ) (him : 1 ≤ |s.im|) :
    Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := by
  apply Complex.sin_ne_zero_iff.mpr
  intro k hk
  have hi := congrArg Complex.im hk
  norm_num [Complex.div_im, Complex.mul_im] at hi
  rw [hi, abs_zero] at him
  norm_num at him

/-! ## Non-vanishing and continuity on the safe left half-plane

The contour estimates need more than a pointwise bound: they need the integrand to be
integrable on each side.  Both facts come from the same functional-equation factorisation
already used for the logarithmic-derivative identity. -/

/-- **`zeta` does not vanish on the safe left half-plane off the trivial-zero divisor.**
`zeta s = leftFunctionalFactor s * zeta (1 - s)`, the factor is nonzero exactly when
`sin(pi s / 2) != 0`, and `zeta (1 - s)` is nonzero because `Re (1 - s) >= 2`. -/
theorem thm_zeta_ne_zero_left_of_sin_ne_zero
    (s : ℂ) (hs : s.re ≤ -1)
    (hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0) :
    riemannZeta s ≠ 0 := by
  rw [leftFunctionalEquation s (by linarith)]
  refine mul_ne_zero (leftFunctionalFactor_ne s hs hsin) ?_
  refine riemannZeta_ne_zero_of_one_le_re ?_
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- `zeta'/zeta` is continuous at every safe left-half-plane point off the trivial-zero
divisor: `zeta` is analytic there (the only pole is `s = 1`) and nonvanishing. -/
theorem thm_logDeriv_zeta_continuousAt_left
    (s : ℂ) (hs : s.re ≤ -1)
    (hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have hs1 : s ≠ 1 := by
    intro hc
    rw [hc] at hs
    norm_num at hs
  have hana : AnalyticAt ℂ riemannZeta s :=
    analyticOn_riemannZeta s (by simpa using hs1)
  have hderiv : ContinuousAt (deriv riemannZeta) s := hana.deriv.continuousAt
  have hzeta : ContinuousAt riemannZeta s := hana.continuousAt
  have hne : riemannZeta s ≠ 0 := thm_zeta_ne_zero_left_of_sin_ne_zero s hs hsin
  simpa only [logDeriv] using hderiv.div hzeta hne

/-! ## The sublinear majorant needed by the far-left horizontal side

The linear majorant above is exactly cancelled by the Perron denominator `1/‖s‖`, so it leaves
the far-left horizontal integral bounded away from zero.  Replacing the linear digamma input by
`thm_digamma_norm_le_sublinear` produces a majorant that is `O(‖s‖ / √|Im s|)`, i.e. `o(‖s‖)`
along the horizontal sides, which is what the M9a horizontal estimate consumes. -/

/-- The reflected form of the sublinear digamma bound. -/
theorem lem_digamma_one_sub_norm_le_sublinear :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ -1 → 1 ≤ |s.im| →
      ‖Complex.digamma (1 - s)‖ ≤ C * (1 + ‖s‖ / Real.sqrt |s.im|) := by
  obtain ⟨C, hC, hBound⟩ := thm_digamma_norm_le_sublinear
  refine ⟨2 * C, by positivity, fun s hs him => ?_⟩
  have hRe : (2 : ℝ) ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hIm : (1 - s).im = -s.im := by simp [Complex.sub_im]
  have hsim : s.im ≠ 0 := by
    intro hc
    rw [hc, abs_zero] at him
    norm_num at him
  have hImne : (1 - s).im ≠ 0 := by rw [hIm]; exact neg_ne_zero.mpr hsim
  have habs : |(1 - s).im| = |s.im| := by rw [hIm, abs_neg]
  have h := hBound (1 - s) hRe hImne
  rw [habs] at h
  set q : ℝ := Real.sqrt |s.im| with hqdef
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt him
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hNorm : ‖1 - s‖ ≤ 1 + ‖s‖ := by
    calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ = 1 + ‖s‖ := by rw [norm_one]
  have hdiv : ‖1 - s‖ / q ≤ 1 + ‖s‖ / q := by
    rw [div_le_iff₀ hq0]
    have hexp : (1 + ‖s‖ / q) * q = q + ‖s‖ := by field_simp
    rw [hexp]
    linarith
  have hquot : 0 ≤ ‖s‖ / q := by positivity
  calc ‖Complex.digamma (1 - s)‖ ≤ C * (1 + ‖1 - s‖ / q) := h
    _ ≤ C * (1 + (1 + ‖s‖ / q)) := by gcongr
    _ ≤ 2 * C * (1 + ‖s‖ / q) := by nlinarith

/-- **A sublinear majorant for `zeta'/zeta` on the safe left half-plane.**

This is the corrected quantitative interface required by the M9a far-left horizontal estimate.
Along a horizontal side `Im s = ±H` the right-hand side is `O(‖s‖ / √H)`, so after division by
the Perron denominator `‖s‖` a factor `1/√H` survives — which the merely linear
`thm_logDeriv_zeta_norm_le_left_linear` cannot provide.

No zero-free premise is used: on `Re s ≤ -1` the functional equation reflects everything into
`Re(1-s) ≥ 2`, where the Dirichlet series converges absolutely. -/
theorem thm_logDeriv_zeta_norm_le_left_sublinear :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ -1 → 1 ≤ |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ C * (1 + ‖s‖ / Real.sqrt |s.im|) := by
  obtain ⟨K, hK, hright⟩ := lem_logDeriv_zeta_bounded_right
  obtain ⟨D, hD, hdigamma⟩ := lem_digamma_one_sub_norm_le_sublinear
  let A : ℝ := ‖Complex.log (2 * (Real.pi : ℂ))‖
  let P : ℝ := ‖(Real.pi : ℂ) / 2‖
  let C : ℝ := A + D + 3 * P + K + 1
  have hA : 0 ≤ A := norm_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s hs him => ?_⟩
  have hd := hdigamma s hs him
  have hc := lem_cot_pi_mul_div_two_norm_le_three s him
  have hr := hright (1 - s) (by simp; linarith)
  have hquot : 0 ≤ ‖s‖ / Real.sqrt |s.im| := by positivity
  rw [thm_logDeriv_zeta_functionalEquation_left s hs him]
  have htri :
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
          (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) -
            logDeriv riemannZeta (1 - s)‖ ≤
        A + D * (1 + ‖s‖ / Real.sqrt |s.im|) + P * 3 + K := by
    calc
      _ ≤ ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
              (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖ +
            ‖logDeriv riemannZeta (1 - s)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s)‖ +
              ‖(Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖) +
            ‖logDeriv riemannZeta (1 - s)‖ :=
          add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ ((‖Complex.log (2 * (Real.pi : ℂ))‖ +
              ‖Complex.digamma (1 - s)‖) +
              ‖(Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖) +
            ‖logDeriv riemannZeta (1 - s)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ A + D * (1 + ‖s‖ / Real.sqrt |s.im|) + P * 3 + K := by
          dsimp [A, P]
          rw [norm_mul]
          gcongr
  calc
    _ ≤ A + D * (1 + ‖s‖ / Real.sqrt |s.im|) + P * 3 + K := htri
    _ ≤ C * (1 + ‖s‖ / Real.sqrt |s.im|) := by
      dsimp [C]
      nlinarith

end RHV2Fresh
