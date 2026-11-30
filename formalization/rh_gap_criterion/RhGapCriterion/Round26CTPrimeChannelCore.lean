/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CSThetaMellinBridge

/-!
# Round 26-CT — prime channel core

Exact split of the ψ Mellin channel into the theta channel and the compiled
prime-power correction.
-/

open MeasureTheory Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

lemma thetaMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one
    (s : ℂ) :
    AEStronglyMeasurable
      (fun x : ℝ => (Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have htheta :
      AEStronglyMeasurable (fun x : ℝ => (Chebyshev.theta x : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.measurable_ofReal.comp
      Chebyshev.theta_mono.measurable).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro x hx
    exact Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
  have hcpow :
      AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    hcpow_cont.aestronglyMeasurable measurableSet_Ioi
  exact htheta.mul hcpow

theorem thetaMellin_integrableOn_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun x : ℝ => (Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  have hlt : -s.re < -1 := by linarith
  have hmaj_int :
      IntegrableOn (fun x : ℝ => Real.log 4 * x ^ (-s.re))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    (integrableOn_Ioi_rpow_of_lt hlt one_pos).const_mul (Real.log 4)
  refine MeasureTheory.Integrable.mono' hmaj_int
    (thetaMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have htheta_nonneg : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
  have htheta_bound : Chebyshev.theta x ≤ Real.log 4 * x :=
    Chebyshev.theta_le_log4_mul_x hxpos.le
  have hpow_nonneg : 0 ≤ x ^ (-s.re - 1) :=
    (Real.rpow_pos_of_pos hxpos _).le
  have hnorm :
      ‖(Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1)‖
        =
      Chebyshev.theta x * x ^ (-s.re - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htheta_nonneg,
      norm_cpow_neg_s_sub_one hxpos s]
  have hbound_mul :
      Chebyshev.theta x * x ^ (-s.re - 1)
        ≤
      (Real.log 4 * x) * x ^ (-s.re - 1) :=
    mul_le_mul_of_nonneg_right htheta_bound hpow_nonneg
  have hpow :
      (Real.log 4 * x) * x ^ (-s.re - 1)
        =
      Real.log 4 * x ^ (-s.re) := by
    have hxpow : x * x ^ (-s.re - 1) = x ^ (-s.re) := by
      calc
        x * x ^ (-s.re - 1)
            = x ^ 1 * x ^ (-s.re - 1) := by simp [Real.rpow_one]
        _ = x ^ (1 + (-s.re - 1)) :=
            (Real.rpow_add hxpos (1 : ℝ) (-s.re - 1)).symm
        _ = x ^ (-s.re) := by ring_nf
    calc
      (Real.log 4 * x) * x ^ (-s.re - 1)
          = Real.log 4 * (x * x ^ (-s.re - 1)) := by ring
      _ = Real.log 4 * x ^ (-s.re) := by rw [hxpow]
  rw [hnorm]
  exact hbound_mul.trans_eq hpow

theorem psiMellin_eq_thetaMellin_add_primePowerCorrection
    {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
      =
    thetaMellin s + primePowerCorrectionMellin s := by
  have htheta_int :=
    thetaMellin_integrableOn_re_gt_one (s := s) hs
  have hcorr_int :
      IntegrableOn
        (fun x : ℝ =>
          (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    primePowerCorrectionMellin_integrableOn_re_gt_half
      (s := s) (by linarith : (1 : ℝ) / 2 < s.re)
  calc
    (∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
        =
      ∫ x in Set.Ioi (1 : ℝ),
        ((Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1)
          + (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          unfold thetaPsiPrimePowerCorrection
          push_cast
          ring
    _ =
      (∫ x in Set.Ioi (1 : ℝ),
        (Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1))
      +
      ∫ x in Set.Ioi (1 : ℝ),
        (thetaPsiPrimePowerCorrection x : ℂ) * (x : ℂ) ^ (-s - 1) := by
          exact MeasureTheory.integral_add htheta_int hcorr_int
    _ = thetaMellin s + primePowerCorrectionMellin s := by
          rfl

end RhGap

#check RhGap.psiMellin_eq_thetaMellin_add_primePowerCorrection

#print axioms RhGap.psiMellin_eq_thetaMellin_add_primePowerCorrection
