/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CNRightHalfRectangleIdentity
import RhGapCriterion.Round25M53MellinZetaIdentity
import RhGapCriterion.Round26B4GrammarSpectralSectors

/-!
# Tour 10CU / Round 26-CO — prime-harmonic boundary reduction

This file is deliberately conservative.  It records the anti-circularity gate that makes
right-half weighted boundary vanishing exactly RH-strength on a bounded window, and it
constructs only the Mellin transform of the already compiled prime-power correction
`thetaPsiPrimePowerCorrection x = Chebyshev.psi x - Chebyshev.theta x`.

No right-half support, winding, sector holomorphy, or zeta-zero exclusion is assumed.
-/

open MeasureTheory Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-! ## A. RIG-173 anti-circularity gate -/

/-- TARGET-STRENGTH: weighted right-half boundary vanishing is exactly the bounded
critical-line statement on the padded window.  This theorem is only a gate compiled from
CM+CN:
`rightHalf_weighted_rectangle_real_identity`,
`rightHalf_weighted_defect_eq_zero_iff_isEmpty`, and
`rightHalf_isEmpty_iff_bounded_critical_line`.

Future work must not use the boundary-integral vanishing as an independent premise. -/
theorem rightHalf_weighted_rectangle_vanishing_iff_bounded_critical_line
    {T : ℝ} (R : RightHalfPaddedRectangle T) :
    -((RectangleIntegral' weightedRightHalfNegLogDeriv
        R.lowerLeft R.upperRight).re) = 0
      ↔
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      0 < ρ.im → ρ.im < T → ρ.re = 1 / 2 := by
  rw [rightHalf_weighted_rectangle_real_identity R]
  exact (rightHalf_weighted_defect_eq_zero_iff_isEmpty T).trans
    (rightHalf_isEmpty_iff_bounded_critical_line T)

/-! ## B. Existing prime-power correction Mellin transform -/

/-- Mellin transform of the already compiled prime-power correction
`thetaPsiPrimePowerCorrection x = Chebyshev.psi x - Chebyshev.theta x`. -/
noncomputable def primePowerCorrectionMellin (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ),
    (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1)

/-- The Mellin definition transforms exactly the existing correction object and nothing else. -/
theorem primePowerCorrectionMellin_eq_integral (s : ℂ) :
    primePowerCorrectionMellin s =
      ∫ x in Set.Ioi (1 : ℝ),
        ((Chebyshev.psi x - Chebyshev.theta x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  unfold primePowerCorrectionMellin thetaPsiPrimePowerCorrection
  rfl

lemma primePowerCorrectionMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one
    (s : ℂ) :
    AEStronglyMeasurable
      (fun x : ℝ => (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hcorr :
      AEStronglyMeasurable (fun x : ℝ => (thetaPsiPrimePowerCorrection x : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    exact (Complex.measurable_ofReal.comp
      thetaPsiPrimePowerCorrection_measurable).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro x hx
    exact Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
  have hcpow :
      AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    hcpow_cont.aestronglyMeasurable measurableSet_Ioi
  exact hcorr.mul hcpow

theorem abs_thetaPsiPrimePowerCorrection_le
    {x : ℝ} (hx : 1 < x) :
    |thetaPsiPrimePowerCorrection x|
      ≤ 2 * Real.sqrt x * Real.log x := by
  have hx1 : 1 ≤ x := hx.le
  have hnonneg : 0 ≤ thetaPsiPrimePowerCorrection x :=
    thetaPsiPrimePowerCorrection_nonneg x
  rw [abs_of_nonneg hnonneg]
  exact thetaPsiPrimePowerCorrection_le_sqrt_mul_log hx1

theorem primePowerCorrectionMellin_integrableOn_re_gt_half
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    IntegrableOn
      (fun x : ℝ => (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  set δ : ℝ := (s.re - (1 : ℝ) / 2) / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    linarith
  set A : ℝ := 2 * (1 / δ) with hAdef
  have hAnonneg : 0 ≤ A := by
    rw [hAdef]
    positivity
  have hexp_lt : -s.re - (1 : ℝ) / 2 + δ < -1 := by
    rw [hδdef]
    linarith
  have hmaj_int :
      IntegrableOn
        (fun x : ℝ => A * x ^ (-s.re - (1 : ℝ) / 2 + δ))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    exact (integrableOn_Ioi_rpow_of_lt hexp_lt one_pos).const_mul A
  refine MeasureTheory.Integrable.mono' hmaj_int
    (primePowerCorrectionMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hx1 : 1 ≤ x := hx.le
  have hcorr := abs_thetaPsiPrimePowerCorrection_le (x := x) hx
  have hpow_nonneg : 0 ≤ x ^ (-s.re - 1) :=
    (Real.rpow_pos_of_pos hxpos _).le
  have hlog_le : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h := Real.log_le_rpow_div hxpos.le hδpos
    calc
      Real.log x ≤ x ^ δ / δ := h
      _ = (1 / δ) * x ^ δ := by ring
  have hcorr_pow :
      |thetaPsiPrimePowerCorrection x| * x ^ (-s.re - 1)
        ≤ (2 * Real.sqrt x * Real.log x) * x ^ (-s.re - 1) := by
    exact mul_le_mul_of_nonneg_right hcorr hpow_nonneg
  have hlog_absorb :
      (2 * Real.sqrt x * Real.log x) * x ^ (-s.re - 1)
        ≤ (2 * Real.sqrt x * ((1 / δ) * x ^ δ)) * x ^ (-s.re - 1) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hpow_nonneg
  have hpow_eq :
      (2 * Real.sqrt x * ((1 / δ) * x ^ δ)) * x ^ (-s.re - 1)
        =
      A * x ^ (-s.re - (1 : ℝ) / 2 + δ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      (2 * x ^ ((1 : ℝ) / 2) * ((1 / δ) * x ^ δ)) * x ^ (-s.re - 1)
          = 2 * (1 / δ) * ((x ^ ((1 : ℝ) / 2) * x ^ δ) * x ^ (-s.re - 1)) := by
            ring
      _ = 2 * (1 / δ) * (x ^ ((1 : ℝ) / 2 + δ) * x ^ (-s.re - 1)) := by
            rw [← Real.rpow_add hxpos]
      _ = 2 * (1 / δ) * x ^ (((1 : ℝ) / 2 + δ) + (-s.re - 1)) := by
            rw [← Real.rpow_add hxpos]
      _ = A * x ^ (-s.re - (1 : ℝ) / 2 + δ) := by
            rw [hAdef]
            ring_nf
  have hnorm :
      ‖(thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1)‖
        = |thetaPsiPrimePowerCorrection x| * x ^ (-s.re - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_cpow_neg_s_sub_one hxpos s]
  rw [hnorm]
  calc
    |thetaPsiPrimePowerCorrection x| * x ^ (-s.re - 1)
        ≤ (2 * Real.sqrt x * Real.log x) * x ^ (-s.re - 1) := hcorr_pow
    _ ≤ (2 * Real.sqrt x * ((1 / δ) * x ^ δ)) * x ^ (-s.re - 1) := hlog_absorb
    _ = A * x ^ (-s.re - (1 : ℝ) / 2 + δ) := hpow_eq

lemma primePowerCorrectionMellinDeriv_aestronglyMeasurable_restrict_Ioi_one
    (s : ℂ) :
    AEStronglyMeasurable
      (fun x : ℝ =>
        (thetaPsiPrimePowerCorrection x : ℂ)
          * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hcorr :
      AEStronglyMeasurable (fun x : ℝ => (thetaPsiPrimePowerCorrection x : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    exact (Complex.measurable_ofReal.comp
      thetaPsiPrimePowerCorrection_measurable).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro x hx
    exact Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
  have hlog_cont :
      ContinuousOn (fun x : ℝ => Complex.log (x : ℂ)) (Set.Ioi (1 : ℝ)) := by
    apply Complex.continuous_ofReal.continuousOn.clog
    intro x hx
    left
    exact lt_trans zero_lt_one hx
  have hfactor :
      AEStronglyMeasurable
        (fun x : ℝ => (x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((hcpow_cont.mul hlog_cont).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  exact hcorr.mul hfactor

theorem hasDerivAt_primePowerCorrectionMellin_integrand
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt
      (fun w : ℂ =>
        (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-w - 1))
      ((thetaPsiPrimePowerCorrection x : ℂ)
        * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1))) s := by
  exact (hasDerivAt_cpow_kernel hx s).const_mul _

private lemma co_ae_on_Ioi_one_of_all {p : ℝ → Prop}
    (h : ∀ x ∈ Set.Ioi (1 : ℝ), p x) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))), p x :=
  MeasureTheory.ae_restrict_iff' measurableSet_Ioi |>.2
    (ae_of_all _ fun x hx => h x hx)

private lemma co_dist_lt_of_mem_ball_half {z s : ℂ} {δ : ℝ}
    (hz : z ∈ Metric.ball s (δ / 2)) (hδ : 0 < δ) :
    dist z s < δ :=
  lt_trans (Metric.mem_ball.mp hz) (half_lt_self hδ)

theorem analyticAt_primePowerCorrectionMellin
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ primePowerCorrectionMellin s := by
  set α : ℝ := ((1 : ℝ) / 2 + s.re) / 2 with hαdef
  have hαhalf : (1 : ℝ) / 2 < α := by
    rw [hαdef]
    linarith
  have hαs : α < s.re := by
    rw [hαdef]
    linarith
  set ε : ℝ := (α - (1 : ℝ) / 2) / 4 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    linarith
  set B : ℝ := 2 * ((1 / ε) * (1 / ε)) with hBdef
  have hBnonneg : 0 ≤ B := by
    rw [hBdef]
    positivity
  have hexp_lt : -α - (1 : ℝ) / 2 + 2 * ε < -1 := by
    rw [hεdef]
    linarith
  obtain ⟨δ, hδpos, hδprop⟩ :=
    Complex.exists_pos_radius_forall_mem_ball_re_ge (z₀ := s) (a := α) hαs
  let F : ℂ → ℝ → ℂ := fun z x =>
    (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-z - 1)
  let F' : ℂ → ℝ → ℂ := fun z x =>
    (thetaPsiPrimePowerCorrection x : ℂ)
      * ((x : ℂ) ^ (-z - 1) * Complex.log (x : ℂ) * (-1))
  let bound : ℝ → ℝ := fun x => B * x ^ (-α - (1 : ℝ) / 2 + 2 * ε)
  have hbound_int :
      Integrable bound (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    simpa [bound, IntegrableOn] using
      (integrableOn_Ioi_rpow_of_lt hexp_lt one_pos).const_mul B
  have hDiff : ∀ᶠ z in 𝓝 s,
      DifferentiableAt ℂ
        (fun z0 => ∫ x in Set.Ioi (1 : ℝ), F z0 x) z := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s (half_pos hδpos)) ?_
    intro z hz
    set δ' : ℝ := δ / 2 with hδ'def
    have hδ'pos : 0 < δ' := by
      rw [hδ'def]
      exact half_pos hδpos
    have hz_lt : dist z s < δ := co_dist_lt_of_mem_ball_half hz hδpos
    have hRe : ∀ y ∈ Metric.ball z δ', α ≤ y.re := fun y hy =>
      hδprop z y hz_lt (by
        rw [hδ'def] at hy
        exact co_dist_lt_of_mem_ball_half hy hδpos)
    have hzRe : α ≤ z.re :=
      hδprop s z (by simpa [dist_self] using hδpos) hz_lt
    have hF_meas : ∀ᶠ x in 𝓝 z,
        AEStronglyMeasurable (F x)
          (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      exact Eventually.of_forall fun x => by
        simpa [F] using
          primePowerCorrectionMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one x
    have hF_int : Integrable (F z)
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      simpa [F, IntegrableOn] using
        primePowerCorrectionMellin_integrableOn_re_gt_half
          (s := z) (lt_of_lt_of_le hαhalf hzRe)
    have hF'_meas : AEStronglyMeasurable (F' z)
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      simpa [F'] using
        primePowerCorrectionMellinDeriv_aestronglyMeasurable_restrict_Ioi_one z
    have hbound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
        ∀ w ∈ Metric.ball z δ', ‖F' w x‖ ≤ bound x := by
      refine co_ae_on_Ioi_one_of_all ?_
      intro x hx w hw
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      have hx1 : 1 ≤ x := hx.le
      have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hwRe : α ≤ w.re := hRe w hw
      have hcorr := abs_thetaPsiPrimePowerCorrection_le (x := x) hx
      have hcpow_mono :
          x ^ (-w.re - 1) ≤ x ^ (-α - 1) := by
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hlog_le : Real.log x ≤ (1 / ε) * x ^ ε := by
        have h := Real.log_le_rpow_div hxpos.le hεpos
        calc
          Real.log x ≤ x ^ ε / ε := h
          _ = (1 / ε) * x ^ ε := by ring
      have hlogs :
          Real.log x * Real.log x
            ≤ ((1 / ε) * (1 / ε)) * x ^ (2 * ε) := by
        have hprod := mul_le_mul hlog_le hlog_le hlog_nonneg (by positivity)
        calc
          Real.log x * Real.log x
              ≤ ((1 / ε) * x ^ ε) * ((1 / ε) * x ^ ε) := hprod
          _ = ((1 / ε) * (1 / ε)) * x ^ (2 * ε) := by
            calc
              ((1 / ε) * x ^ ε) * ((1 / ε) * x ^ ε)
                  = ((1 / ε) * (1 / ε)) * (x ^ ε * x ^ ε) := by ring
              _ = ((1 / ε) * (1 / ε)) * x ^ (ε + ε) := by
                    rw [← Real.rpow_add hxpos]
              _ = ((1 / ε) * (1 / ε)) * x ^ (2 * ε) := by ring_nf
      have hsqrt_pow :
          Real.sqrt x * x ^ (-α - 1)
            = x ^ (-α - (1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        calc
          x ^ ((1 : ℝ) / 2) * x ^ (-α - 1)
              = x ^ (((1 : ℝ) / 2) + (-α - 1)) := by
                rw [← Real.rpow_add hxpos]
          _ = x ^ (-α - (1 : ℝ) / 2) := by ring_nf
      have hpow_combine :
          x ^ (2 * ε) * x ^ (-α - (1 : ℝ) / 2)
            = x ^ (-α - (1 : ℝ) / 2 + 2 * ε) := by
        rw [← Real.rpow_add hxpos]
        ring_nf
      have hlogCnorm : ‖Complex.log (x : ℂ)‖ = Real.log x := by
        have hlogCeq : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
          (Complex.ofReal_log hxpos.le).symm
        rw [hlogCeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
      have hnorm :
          ‖F' w x‖
            =
          |thetaPsiPrimePowerCorrection x|
            * (x ^ (-w.re - 1) * Real.log x) := by
        simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_neg, norm_one, mul_one, hlogCnorm]
        rw [norm_cpow_neg_s_sub_one hxpos w]
      have hkernel_nonneg : 0 ≤ x ^ (-w.re - 1) * Real.log x := by
        positivity
      have hkernel_le :
          x ^ (-w.re - 1) * Real.log x
            ≤ x ^ (-α - 1) * Real.log x := by
        exact mul_le_mul_of_nonneg_right hcpow_mono hlog_nonneg
      change ‖F' w x‖ ≤ B * x ^ (-α - (1 : ℝ) / 2 + 2 * ε)
      rw [hnorm]
      calc
        |thetaPsiPrimePowerCorrection x|
            * (x ^ (-w.re - 1) * Real.log x)
            ≤ (2 * Real.sqrt x * Real.log x)
                * (x ^ (-w.re - 1) * Real.log x) := by
              exact mul_le_mul_of_nonneg_right hcorr hkernel_nonneg
        _ ≤ (2 * Real.sqrt x * Real.log x)
                * (x ^ (-α - 1) * Real.log x) := by
              exact mul_le_mul_of_nonneg_left hkernel_le (by positivity)
        _ = 2 * (Real.log x * Real.log x)
                * (Real.sqrt x * x ^ (-α - 1)) := by ring
        _ = 2 * (Real.log x * Real.log x)
                * x ^ (-α - (1 : ℝ) / 2) := by rw [hsqrt_pow]
        _ ≤ 2 * (((1 / ε) * (1 / ε)) * x ^ (2 * ε))
                * x ^ (-α - (1 : ℝ) / 2) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogs (by norm_num : (0 : ℝ) ≤ 2))
                ((Real.rpow_pos_of_pos hxpos _).le)
        _ = B * x ^ (-α - (1 : ℝ) / 2 + 2 * ε) := by
              rw [hBdef]
              calc
                2 * (((1 / ε) * (1 / ε)) * x ^ (2 * ε))
                    * x ^ (-α - (1 : ℝ) / 2)
                    =
                  2 * ((1 / ε) * (1 / ε))
                    * (x ^ (2 * ε) * x ^ (-α - (1 : ℝ) / 2)) := by ring
                _ =
                  2 * ((1 / ε) * (1 / ε))
                    * x ^ (-α - (1 : ℝ) / 2 + 2 * ε) := by
                      rw [hpow_combine]
    have hderiv : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
        ∀ w ∈ Metric.ball z δ',
          HasDerivAt (fun y => F y x) (F' w x) w := by
      refine co_ae_on_Ioi_one_of_all ?_
      intro x hx w _hw
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      simpa [F, F'] using
        hasDerivAt_primePowerCorrectionMellin_integrand (x := x) hxpos w
    have h :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))
        (F := F) (F' := F') (x₀ := z) (s := Metric.ball z δ')
        (bound := bound) (Metric.ball_mem_nhds z hδ'pos)
        hF_meas hF_int hF'_meas hbound hbound_int hderiv
    simpa using h.2.differentiableAt
  have hDiff' : ∀ᶠ z in 𝓝 s,
      DifferentiableAt ℂ primePowerCorrectionMellin z := by
    filter_upwards [hDiff] with z hz
    have hfun :
        (fun z0 => ∫ x in Set.Ioi (1 : ℝ), F z0 x)
          = primePowerCorrectionMellin := by
      funext z0
      rfl
    rw [← hfun]
    exact hz
  exact (Complex.analyticAt_iff_eventually_differentiableAt
    (f := primePowerCorrectionMellin)).2 hDiff'

theorem primePowerCorrectionMellin_analyticOn_right_half_plane :
    AnalyticOnNhd ℂ primePowerCorrectionMellin {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  intro s hs
  exact analyticAt_primePowerCorrectionMellin (s := s) hs

/-! ## D. Exact four-sector grammatical recomposition on `Re(s)>1` -/

theorem four_grammar_sector_prime_dirichlet_recomposition_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    ∑ τ : Transform6, grammarSectorPrimeDirichlet τ s
      =
    ∑' n : ℕ, primeDirichletWeight s n := by
  classical
  let f : Transform6 → ℕ → ℂ := fun τ n =>
    (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n
  have hsector :
      ∀ τ ∈ (Finset.univ : Finset Transform6), HasSum (f τ) (∑' n : ℕ, f τ n) := by
    intro τ _
    have hsumm :
        Summable (fun n : ℕ =>
          (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n) := by
      simpa [primeDirichletWeight, mul_assoc] using
        grammarSectorPrimeDirichlet_summable_re_gt_one (τ := τ) (s := s) hs
    exact hsumm.hasSum
  have hsum :
      HasSum
        (fun n : ℕ => ∑ τ : Transform6, f τ n)
        (∑ τ : Transform6, ∑' n : ℕ, f τ n) := by
    simpa using
      (hasSum_sum (s := (Finset.univ : Finset Transform6)) hsector)
  have hprime :
      HasSum
        (fun n : ℕ => ∑ τ : Transform6, f τ n)
        (∑' n : ℕ, primeDirichletWeight s n) := by
    have hp := (primeDirichletWeight_summable_re_gt_one (s := s) hs).hasSum
    have hfun :
        (fun n : ℕ => ∑ τ : Transform6, f τ n)
          =
        (fun n : ℕ => primeDirichletWeight s n) := by
      funext n
      have hR := sum_grammarTransformIndicator_eq_one n
      have hC : (∑ τ : Transform6, (grammarTransformIndicator τ n : ℂ)) = 1 := by
        exact_mod_cast hR
      calc
        ∑ τ : Transform6, f τ n
            = (∑ τ : Transform6, (grammarTransformIndicator τ n : ℂ))
                * primeDirichletWeight s n := by
              rw [Finset.sum_mul]
        _ = primeDirichletWeight s n := by rw [hC, one_mul]
    rw [hfun]
    exact hp
  have hleft :
      (∑ τ : Transform6, grammarSectorPrimeDirichlet τ s)
        =
      ∑ τ : Transform6, ∑' n : ℕ, f τ n := by
    apply Finset.sum_congr rfl
    intro τ _
    exact grammarSectorPrimeDirichlet_eq_tsum_weight τ s
  rw [hleft]
  exact hsum.unique hprime

end RhGap

#check RhGap.rightHalf_weighted_rectangle_vanishing_iff_bounded_critical_line
#check RhGap.primePowerCorrectionMellin_integrableOn_re_gt_half
#check RhGap.primePowerCorrectionMellin_analyticOn_right_half_plane
#check RhGap.four_grammar_sector_prime_dirichlet_recomposition_re_gt_one

#print axioms RhGap.rightHalf_weighted_rectangle_vanishing_iff_bounded_critical_line
#print axioms RhGap.primePowerCorrectionMellin_integrableOn_re_gt_half
#print axioms RhGap.primePowerCorrectionMellin_analyticOn_right_half_plane
#print axioms RhGap.four_grammar_sector_prime_dirichlet_recomposition_re_gt_one
