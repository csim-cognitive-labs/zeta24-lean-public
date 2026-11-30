/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.PerronBoundaryAssembly
import RHV2Fresh.Zeta.LeftHalfPlaneLogDeriv

/-!
# RHV2 Fresh — pointwise decay on the safe left part of the Perron boundary

This module transports the functional-equation bound for `zeta'/zeta` to the exact unsmoothed
Perron integrand.  It concerns the same integrand and the same contour parameters used by
`cSafePerronRemainingBoundary`.
-/

noncomputable section

namespace RHV2Fresh

open Complex

/-- On a vertical line of negative odd real part, the cotangent factor in the zeta functional
equation is uniformly bounded, including at `t = 0`. -/
theorem lem_cot_pi_mul_div_two_norm_le_one_of_neg_odd_re
    (n : ℕ) (t : ℝ) :
    ‖Complex.cot ((Real.pi : ℂ) *
      ((-(2 * (n : ℝ) + 1) : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ≤ 1 := by
  have hcot : Function.Periodic Complex.cot (Real.pi : ℂ) :=
    Complex.cos_antiperiodic.div Complex.sin_antiperiodic
  let u : ℂ := ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) / 2
  have hz : (Real.pi : ℂ) *
      ((-(2 * (n : ℝ) + 1) : ℂ) + (t : ℂ) * Complex.I) / 2 =
      u - (n : ℂ) * (Real.pi : ℂ) := by
    dsimp [u]
    push_cast
    ring
  rw [hz, hcot.sub_nat_mul_eq]
  have hu : Complex.cot u =
      -((Real.tanh (Real.pi * t / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp [u]
    rw [Complex.cot, Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two,
      Complex.sin_mul_I, Complex.cos_mul_I]
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      Real.tanh_eq_sinh_div_cosh]
    push_cast
    ring
  rw [hu, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact (Real.abs_tanh_lt_one _).le

/-- The sine factor is nonzero on the same negative-odd vertical line. -/
theorem lem_sin_pi_mul_div_two_ne_zero_of_neg_odd_re
    (n : ℕ) (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) *
      ((-(2 * (n : ℝ) + 1) : ℂ) + (t : ℂ) * Complex.I) / 2) ≠ 0 := by
  let u : ℂ := ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) / 2
  have hz : (Real.pi : ℂ) *
      ((-(2 * (n : ℝ) + 1) : ℂ) + (t : ℂ) * Complex.I) / 2 =
      u - (n : ℂ) * (Real.pi : ℂ) := by
    dsimp [u]
    push_cast
    ring
  rw [hz, Complex.sin_antiperiodic.sub_nat_mul_eq]
  have hu : Complex.sin u = -Complex.cosh ((Real.pi * t / 2 : ℝ) : ℂ) := by
    dsimp [u]
    rw [Complex.sin_sub_pi_div_two, Complex.cos_mul_I]
  rw [hu]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  apply neg_ne_zero.mpr
  rw [← Complex.ofReal_cosh]
  exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

/-- The two odd-line facts specialized to the exact safe left abscissa. -/
theorem lem_safeLeftAbscissa_cot_le_one_and_sin_ne_zero (R t : ℝ) :
    ‖Complex.cot ((Real.pi : ℂ) *
      ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ≤ 1 ∧
    Complex.sin ((Real.pi : ℂ) *
      ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I) / 2) ≠ 0 := by
  constructor
  · unfold rSafeLeftAbscissa rSafeLeftMagnitude
    convert lem_cot_pi_mul_div_two_norm_le_one_of_neg_odd_re
      ⌊(rSafeContourHeight R)⌋₊ t using 1
    push_cast
    ring
  · unfold rSafeLeftAbscissa rSafeLeftMagnitude
    convert lem_sin_pi_mul_div_two_ne_zero_of_neg_odd_re
      ⌊(rSafeContourHeight R)⌋₊ t using 1
    push_cast
    ring

/-- Linear control of `zeta'/zeta` on the entire actual safe left vertical side, including its
compact central part. -/
theorem thm_logDeriv_zeta_norm_le_safeLeftVertical :
    ∃ C : ℝ, 0 < C ∧ ∀ (R t : ℝ), 1 ≤ R →
      ‖logDeriv riemannZeta
        ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * (1 + ‖(-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I‖) := by
  obtain ⟨K, hK, hright⟩ := lem_logDeriv_zeta_bounded_right
  obtain ⟨D, hD, hdigamma⟩ := lem_digamma_one_sub_norm_le_linear
  let A : ℝ := ‖Complex.log (2 * (Real.pi : ℂ))‖
  let P : ℝ := ‖(Real.pi : ℂ) / 2‖
  let C : ℝ := A + D + P + K + 1
  have hC : 0 < C := by dsimp [C, A, P]; positivity
  refine ⟨C, hC, fun R t hR => ?_⟩
  let s : ℂ := (-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hLeft : 1 ≤ rSafeLeftAbscissa R :=
    hHeight.trans (le_of_lt (thm_safeLeftAbscissa_gt_safeContourHeight R))
  have hsre : s.re ≤ -1 := by dsimp [s]; simp; linarith
  have htrig := lem_safeLeftAbscissa_cot_le_one_and_sin_ne_zero R t
  have hd := hdigamma s hsre
  have hr := hright (1 - s) (by simp [s]; linarith)
  rw [thm_logDeriv_zeta_functionalEquation_left_of_sin_ne_zero s hsre htrig.2]
  have htri :
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma (1 - s) +
          (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2) -
            logDeriv riemannZeta (1 - s)‖ ≤
        A + D * (1 + ‖s‖) + P + K := by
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
      _ ≤ A + D * (1 + ‖s‖) + P + K := by
          have hcotFactor :
              ‖(Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * s / 2)‖ ≤ P := by
            rw [norm_mul]
            calc
              ‖(Real.pi : ℂ) / 2‖ * ‖Complex.cot ((Real.pi : ℂ) * s / 2)‖
                  ≤ ‖(Real.pi : ℂ) / 2‖ * 1 :=
                mul_le_mul_of_nonneg_left (by dsimp [s]; exact htrig.1) (norm_nonneg _)
              _ = P := by dsimp [P]; ring
          exact add_le_add (add_le_add (add_le_add le_rfl hd) hcotFactor) hr
  calc
    _ ≤ A + D * (1 + ‖s‖) + P + K := htri
    _ ≤ C * (1 + ‖s‖) := by
      have hn : 0 ≤ ‖s‖ := norm_nonneg s
      have hA : 0 ≤ A := norm_nonneg _
      have hP : 0 ≤ P := norm_nonneg _
      dsimp [C]
      nlinarith

/-- On the left half-plane, away from the real axis by one unit, the polynomial growth of
`zeta'/zeta` is cancelled by the Perron denominator.  What remains is the exponentially decaying
factor `x ^ Re s`.  The constant is uniform in both `x` and `s`. -/
theorem thm_unsmoothedZetaPerronIntegrand_norm_le_left_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (s : ℂ), 1 < x → s.re ≤ -1 → 1 ≤ |s.im| →
      ‖cUnsmoothedZetaPerronIntegrand x s‖ ≤ 2 * C * x ^ s.re := by
  obtain ⟨C, hC, hlog⟩ := thm_logDeriv_zeta_norm_le_left_linear
  refine ⟨C, hC, fun x s hx hre him => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hsnorm : 1 ≤ ‖s‖ := by
    calc
      1 ≤ |s.im| := him
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hspos : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hsnorm
  have hxpow : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
  unfold cUnsmoothedZetaPerronIntegrand cUnsmoothedPerronKernel
  rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  calc
    ‖logDeriv riemannZeta s‖ * (x ^ s.re / ‖s‖) ≤
        (C * (1 + ‖s‖)) * (x ^ s.re / ‖s‖) := by
      gcongr
      exact hlog s hre him
    _ ≤ 2 * C * x ^ s.re := by
      rw [div_eq_mul_inv]
      have hinv : ‖s‖⁻¹ ≤ 1 := (inv_le_one₀ hspos).mpr hsnorm
      have hinvNonneg : 0 ≤ ‖s‖⁻¹ := inv_nonneg.mpr (norm_nonneg s)
      have hmul : ‖s‖ * ‖s‖⁻¹ = 1 := mul_inv_cancel₀ hspos.ne'
      have hratio : (1 + ‖s‖) * ‖s‖⁻¹ ≤ 2 := by
        rw [add_mul, one_mul, hmul]
        linarith
      calc
        C * (1 + ‖s‖) * (x ^ s.re * ‖s‖⁻¹) =
            (C * x ^ s.re) * ((1 + ‖s‖) * ‖s‖⁻¹) := by ring
        _ ≤ (C * x ^ s.re) * 2 :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg hC.le hxpow)
        _ = 2 * C * x ^ s.re := by ring

/-- Specialization to either safe horizontal side and its actual far-left portion. -/
theorem thm_unsmoothedZetaPerronIntegrand_norm_le_safeHorizontal_left
    : ∃ C : ℝ, 0 < C ∧ ∀ (x R sigma : ℝ),
      1 < x → 1 ≤ R → sigma ≤ -1 →
      ‖cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + (rSafeContourHeight R : ℂ) * Complex.I)‖ ≤
        2 * C * x ^ sigma ∧
      ‖cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + (-(rSafeContourHeight R) : ℂ) * Complex.I)‖ ≤
        2 * C * x ^ sigma := by
  obtain ⟨C, hCpos, hC⟩ := thm_unsmoothedZetaPerronIntegrand_norm_le_left_decay
  refine ⟨C, hCpos, fun x R sigma hx hR hsigma => ?_⟩
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hHeight0 : 0 ≤ rSafeContourHeight R := zero_le_one.trans hHeight
  constructor
  · simpa using hC x
      ((sigma : ℂ) + (rSafeContourHeight R : ℂ) * Complex.I) hx
      (by simpa using hsigma) (by simpa [abs_of_nonneg hHeight0])
  · simpa using hC x
      ((sigma : ℂ) + (-(rSafeContourHeight R) : ℂ) * Complex.I) hx
      (by simpa using hsigma) (by simpa [abs_of_nonneg hHeight0])

/-! ## The decaying horizontal majorant

The bound above is enough on the LEFT VERTICAL side, where the factor `x ^ (-L(R))` already
decays exponentially.  It is NOT enough on the far-left HORIZONTAL sides: integrating
`2 * C * x ^ sigma` over `sigma ∈ [-L(R), -1]` gives `2 * C * (x⁻¹ - x ^ (-L(R))) / log x`, which
converges to the nonzero constant `2 * C / (x * log x)`.  The linear majorant for `zeta'/zeta` is
cancelled exactly by the Perron denominator `1/‖s‖`, so nothing decays.

Feeding `thm_logDeriv_zeta_norm_le_left_sublinear` into the same computation keeps a factor
`1/√(H(R))`, which does tend to zero. -/

/-- **The decaying pointwise bound.**  On `Re s ≤ -1` with `|Im s| ≥ 1`, the unsmoothed Perron
integrand is bounded by `x ^ Re s / √|Im s|` up to a uniform constant.  Compared with
`thm_unsmoothedZetaPerronIntegrand_norm_le_left_decay`, the extra factor `1/√|Im s|` is exactly
what makes the far-left horizontal contribution vanish. -/
theorem thm_unsmoothedZetaPerronIntegrand_norm_le_left_sublinear_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (s : ℂ), 1 < x → s.re ≤ -1 → 1 ≤ |s.im| →
      ‖cUnsmoothedZetaPerronIntegrand x s‖ ≤
        2 * C * (x ^ s.re / Real.sqrt |s.im|) := by
  obtain ⟨C, hC, hlog⟩ := thm_logDeriv_zeta_norm_le_left_sublinear
  refine ⟨C, hC, fun x s hx hre him => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hxpow : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
  set q : ℝ := Real.sqrt |s.im| with hqdef
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt him
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  -- `√|Im s| ≤ |Im s| ≤ ‖s‖`, because `|Im s| ≥ 1`
  have hqs : q ≤ ‖s‖ := by
    have hsqle : q ≤ |s.im| := by
      rw [hqdef]
      exact Real.sqrt_le_self_iff.mpr (Or.inr him)
    exact hsqle.trans (Complex.abs_im_le_norm s)
  have hspos : (0 : ℝ) < ‖s‖ := lt_of_lt_of_le hq0 hqs
  unfold cUnsmoothedZetaPerronIntegrand cUnsmoothedPerronKernel
  rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  calc
    ‖logDeriv riemannZeta s‖ * (x ^ s.re / ‖s‖) ≤
        (C * (1 + ‖s‖ / q)) * (x ^ s.re / ‖s‖) := by
      gcongr
      exact hlog s hre him
    _ = C * (x ^ s.re / ‖s‖) + C * (x ^ s.re / q) := by
      field_simp
    _ ≤ C * (x ^ s.re / q) + C * (x ^ s.re / q) := by
      gcongr
    _ = 2 * C * (x ^ s.re / q) := by ring

/-- Specialization of the decaying bound to the two safe horizontal sides.  This is the exact
pointwise input of the far-left horizontal integral estimate P4b. -/
theorem thm_unsmoothedZetaPerronIntegrand_norm_le_safeHorizontal_left_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (x R sigma : ℝ),
      1 < x → 1 ≤ R → sigma ≤ -1 →
      ‖cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + (rSafeContourHeight R : ℂ) * Complex.I)‖ ≤
        2 * C * (x ^ sigma / Real.sqrt (rSafeContourHeight R)) ∧
      ‖cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + (-(rSafeContourHeight R) : ℂ) * Complex.I)‖ ≤
        2 * C * (x ^ sigma / Real.sqrt (rSafeContourHeight R)) := by
  obtain ⟨C, hCpos, hC⟩ := thm_unsmoothedZetaPerronIntegrand_norm_le_left_sublinear_decay
  refine ⟨C, hCpos, fun x R sigma hx hR hsigma => ?_⟩
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hHeight0 : 0 ≤ rSafeContourHeight R := zero_le_one.trans hHeight
  constructor
  · simpa [abs_of_nonneg hHeight0] using hC x
      ((sigma : ℂ) + (rSafeContourHeight R : ℂ) * Complex.I) hx
      (by simpa using hsigma) (by simpa [abs_of_nonneg hHeight0])
  · simpa [abs_of_nonneg hHeight0] using hC x
      ((sigma : ℂ) + (-(rSafeContourHeight R) : ℂ) * Complex.I) hx
      (by simpa using hsigma) (by simpa [abs_of_nonneg hHeight0])

/-- Specialization to the two outer portions `|t| ≥ 1` of the actual safe left vertical side.
The remaining compact central portion requires the separate odd-abscissa cotangent estimate; no
claim about that still-open estimate is hidden in this theorem. -/
theorem thm_unsmoothedZetaPerronIntegrand_norm_le_safeLeftVertical_outer :
    ∃ C : ℝ, 0 < C ∧ ∀ (x R t : ℝ),
      1 < x → 1 ≤ R → 1 ≤ |t| → |t| ≤ rSafeContourHeight R →
      ‖cUnsmoothedZetaPerronIntegrand x
          ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * C * x ^ (-(rSafeLeftAbscissa R)) := by
  obtain ⟨C, hCpos, hC⟩ := thm_unsmoothedZetaPerronIntegrand_norm_le_left_decay
  refine ⟨C, hCpos, fun x R t hx hR ht _htUpper => ?_⟩
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hLeft : 1 ≤ rSafeLeftAbscissa R :=
    hHeight.trans (le_of_lt (thm_safeLeftAbscissa_gt_safeContourHeight R))
  simpa using hC x
    ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I) hx
    (by simpa using neg_le_neg hLeft) (by simpa using ht)

/-! ## The full left vertical side, and continuity of the integrand on the safe sides -/

/-- **The pointwise bound on the ENTIRE safe left vertical side**, compact central segment
included.  Here the linear majorant is enough: the factor `x ^ (-L(R))` already decays
exponentially, and the odd abscissa keeps `‖cot‖ ≤ 1` uniformly down to `t = 0`. -/
theorem thm_unsmoothedZetaPerronIntegrand_norm_le_safeLeftVertical :
    ∃ C : ℝ, 0 < C ∧ ∀ (x R t : ℝ), 1 < x → 1 ≤ R →
      ‖cUnsmoothedZetaPerronIntegrand x
          ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * C * x ^ (-(rSafeLeftAbscissa R)) := by
  obtain ⟨C, hC, hlog⟩ := thm_logDeriv_zeta_norm_le_safeLeftVertical
  refine ⟨C, hC, fun x R t hx hR => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hLeft : 1 ≤ rSafeLeftAbscissa R :=
    hHeight.trans (le_of_lt (thm_safeLeftAbscissa_gt_safeContourHeight R))
  set s : ℂ := (-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = -(rSafeLeftAbscissa R) := by rw [hsdef]; simp
  have hsnorm : 1 ≤ ‖s‖ := by
    have habs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    rw [hsre, abs_neg, abs_of_nonneg (by linarith)] at habs
    linarith
  have hspos : (0 : ℝ) < ‖s‖ := lt_of_lt_of_le zero_lt_one hsnorm
  have hxpow : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
  have hbound := hlog R t hR
  rw [← hsdef] at hbound
  have hfinal : ‖cUnsmoothedZetaPerronIntegrand x s‖ ≤ 2 * C * x ^ s.re := by
    unfold cUnsmoothedZetaPerronIntegrand cUnsmoothedPerronKernel
    rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc
      ‖logDeriv riemannZeta s‖ * (x ^ s.re / ‖s‖) ≤
          (C * (1 + ‖s‖)) * (x ^ s.re / ‖s‖) := by
        gcongr
      _ ≤ 2 * C * x ^ s.re := by
        rw [div_eq_mul_inv]
        have hinv : ‖s‖⁻¹ ≤ 1 := (inv_le_one₀ hspos).mpr hsnorm
        have hmul : ‖s‖ * ‖s‖⁻¹ = 1 := mul_inv_cancel₀ hspos.ne'
        have hratio : (1 + ‖s‖) * ‖s‖⁻¹ ≤ 2 := by
          rw [add_mul, one_mul, hmul]
          have : 0 ≤ ‖s‖⁻¹ := inv_nonneg.mpr (norm_nonneg s)
          linarith
        calc
          C * (1 + ‖s‖) * (x ^ s.re * ‖s‖⁻¹) =
              (C * x ^ s.re) * ((1 + ‖s‖) * ‖s‖⁻¹) := by ring
          _ ≤ (C * x ^ s.re) * 2 :=
            mul_le_mul_of_nonneg_left hratio (mul_nonneg hC.le hxpow)
          _ = 2 * C * x ^ s.re := by ring
  rwa [hsre] at hfinal

/-- The integrand is continuous on the safe left vertical line: the abscissa is odd, so the
sine factor never vanishes and `zeta` has neither zero nor pole there. -/
theorem thm_unsmoothedZetaPerronIntegrand_continuousOn_safeLeftVertical
    (x R : ℝ) (hx : 0 < x) (hR : 1 ≤ R) :
    Continuous (fun t : ℝ => cUnsmoothedZetaPerronIntegrand x
      ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)) := by
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hLeft : 1 ≤ rSafeLeftAbscissa R :=
    hHeight.trans (le_of_lt (thm_safeLeftAbscissa_gt_safeContourHeight R))
  refine continuous_iff_continuousAt.mpr fun t => ?_
  set s : ℂ := (-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = -(rSafeLeftAbscissa R) := by rw [hsdef]; simp
  have hsle : s.re ≤ -1 := by rw [hsre]; linarith
  have hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 :=
    (lem_safeLeftAbscissa_cot_le_one_and_sin_ne_zero R t).2
  have hsne : s ≠ 0 := by
    intro hc
    rw [hc] at hsre
    simp at hsre
    linarith
  have hmap : ContinuousAt (fun u : ℝ =>
      (-(rSafeLeftAbscissa R) : ℂ) + (u : ℂ) * Complex.I) t := by fun_prop
  have hlog : ContinuousAt (logDeriv riemannZeta) s :=
    thm_logDeriv_zeta_continuousAt_left s hsle hsin
  have hker : ContinuousAt (cUnsmoothedPerronKernel x) s := by
    unfold cUnsmoothedPerronKernel
    exact ContinuousAt.div
      (continuousAt_const_cpow (a := (x : ℂ)) (b := s)
        (by exact_mod_cast hx.ne'))
      continuousAt_id hsne
  exact ContinuousAt.comp (x := t) (hlog.neg.mul hker) hmap

/-- The integrand is continuous on either safe horizontal line restricted to `Re s ≤ -1`.
The height is off every zero ordinate and off the real axis, so `zeta` again has neither zero
nor pole there. -/
theorem thm_unsmoothedZetaPerronIntegrand_continuousOn_safeHorizontal_left
    (x R h : ℝ) (hx : 0 < x) (hh : 1 ≤ |h|) :
    ContinuousOn (fun sigma : ℝ => cUnsmoothedZetaPerronIntegrand x
      ((sigma : ℂ) + (h : ℂ) * Complex.I)) (Set.Iic (-1)) := by
  intro sigma hsigma
  have hsigmaLe : sigma ≤ -1 := hsigma
  set s : ℂ := (sigma : ℂ) + (h : ℂ) * Complex.I with hsdef
  have hsre : s.re = sigma := by rw [hsdef]; simp
  have hsim : s.im = h := by rw [hsdef]; simp
  have hsle : s.re ≤ -1 := by rw [hsre]; exact hsigmaLe
  have hsin : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 :=
    lem_sin_pi_mul_div_two_ne_zero_of_one_le_abs_im s (by rw [hsim]; exact hh)
  have hsne : s ≠ 0 := by
    intro hc
    rw [hc] at hsre
    simp at hsre
    linarith
  have hmap : ContinuousAt (fun u : ℝ => (u : ℂ) + (h : ℂ) * Complex.I) sigma := by fun_prop
  have hlog : ContinuousAt (logDeriv riemannZeta) s :=
    thm_logDeriv_zeta_continuousAt_left s hsle hsin
  have hker : ContinuousAt (cUnsmoothedPerronKernel x) s := by
    unfold cUnsmoothedPerronKernel
    exact ContinuousAt.div
      (continuousAt_const_cpow (a := (x : ℂ)) (b := s)
        (by exact_mod_cast hx.ne'))
      continuousAt_id hsne
  exact (ContinuousAt.comp (x := sigma) (hlog.neg.mul hker) hmap).continuousWithinAt

end RHV2Fresh
