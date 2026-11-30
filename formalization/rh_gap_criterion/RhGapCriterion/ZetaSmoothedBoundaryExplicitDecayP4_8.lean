/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaSmoothedBoundaryRemainderP4_7

/-!
# P4.8 explicit vertical boundary decay

This append-only module promotes the right-line logarithmic-derivative bound
already used locally in `integrable_zetaPerronIntegrand_vertical`, adds an
explicit inverse-square Perron-kernel bound on the right vertical line, and
records the direct truncated-left-vertical estimate from the P4.4e majorant.

It does not start finite-height unsmoothing.
-/

open Complex Set Filter MeasureTheory intervalIntegral ArithmeticFunction LSeries.notation
open scoped Topology Interval

noncomputable section

namespace RhGap

/-- The right-line absolute von Mangoldt-series constant already present locally
in `integrable_zetaPerronIntegrand_vertical`. -/
noncomputable def rightVerticalLogDerivConstant (σR : ℝ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term ↗Λ (σR : ℂ) n‖

theorem rightVerticalLogDerivConstant_nonneg (σR : ℝ) :
    0 ≤ rightVerticalLogDerivConstant σR := by
  unfold rightVerticalLogDerivConstant
  exact tsum_nonneg fun n => norm_nonneg _

theorem right_vertical_negLogDeriv_uniform_bound
    {σR : ℝ} (hσR : 1 < σR) (t : ℝ) :
    ‖-logDeriv riemannZeta ((σR : ℂ) + t * Complex.I)‖
      ≤ rightVerticalLogDerivConstant σR := by
  have hs_t : 1 < (((σR : ℂ) + t * Complex.I).re) := by
    simp [hσR]
  have hsum_base : Summable fun n : ℕ ↦ ‖LSeries.term ↗Λ (σR : ℂ) n‖ :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσR])).norm
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term ↗Λ (((σR : ℂ) + t * Complex.I)) n‖ =
        ‖LSeries.term ↗Λ (σR : ℂ) n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne',
        norm_div, norm_div, norm_natCast_cpow_of_pos hn, norm_natCast_cpow_of_pos hn]
      simp
  have hsum_t : Summable fun n : ℕ ↦
      ‖LSeries.term ↗Λ (((σR : ℂ) + t * Complex.I)) n‖ := by
    simpa [hterm_norm] using hsum_base
  calc
    ‖-logDeriv riemannZeta ((σR : ℂ) + t * Complex.I)‖
        = ‖LSeries ↗Λ (((σR : ℂ) + t * Complex.I))‖ := by
            rw [negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt hs_t]
    _ = ‖∑' n : ℕ, LSeries.term ↗Λ (((σR : ℂ) + t * Complex.I)) n‖ := by rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term ↗Λ (((σR : ℂ) + t * Complex.I)) n‖ :=
            norm_tsum_le_tsum_norm hsum_t
    _ = rightVerticalLogDerivConstant σR := by
            simp [rightVerticalLogDerivConstant, hterm_norm]

theorem norm_perron_f_right_vertical_le_inv_sq
    {x σR t : ℝ}
    (hx : 0 < x)
    (ht : 1 ≤ |t|) :
    ‖Perron.f x ((σR : ℂ) + t * Complex.I)‖
      ≤ x ^ σR / t ^ 2 := by
  have habs_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_pos.mp habs_pos)
  have habs_sq_pos : 0 < |t| ^ 2 := sq_pos_of_pos habs_pos
  have hxpow_nonneg : 0 ≤ x ^ σR := Real.rpow_nonneg hx.le σR
  have hs_norm : |t| ≤ ‖(σR : ℂ) + t * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((σR : ℂ) + t * Complex.I)
  have hs1_norm : |t| ≤ ‖((σR : ℂ) + t * Complex.I) + 1‖ := by
    simpa [add_assoc, add_comm, add_left_comm] using
      Complex.abs_im_le_norm (((σR : ℂ) + t * Complex.I) + 1)
  have hden :
      |t| ^ 2 ≤ ‖(σR : ℂ) + t * Complex.I‖ *
        ‖((σR : ℂ) + t * Complex.I) + 1‖ := by
    nlinarith [hs_norm, hs1_norm, habs_pos,
      norm_nonneg ((σR : ℂ) + t * Complex.I),
      norm_nonneg (((σR : ℂ) + t * Complex.I) + 1)]
  have hdenpos :
      0 < ‖(σR : ℂ) + t * Complex.I‖ *
        ‖((σR : ℂ) + t * Complex.I) + 1‖ :=
    lt_of_lt_of_le habs_sq_pos hden
  rw [Perron.f, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [ofReal_re, add_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
    add_zero]
  calc
    x ^ σR /
        (‖(σR : ℂ) + t * Complex.I‖ *
          ‖((σR : ℂ) + t * Complex.I) + 1‖)
        ≤ x ^ σR / (|t| ^ 2) := by
          exact div_le_div₀ hxpow_nonneg le_rfl habs_sq_pos hden
    _ = x ^ σR / t ^ 2 := by
          rw [sq_abs]

theorem norm_zetaPerronIntegrand_right_vertical_le
    {x σR t : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (ht : 1 ≤ |t|) :
    ‖zetaPerronIntegrand x
        ((σR : ℂ) + t * Complex.I)‖
      ≤
    rightVerticalLogDerivConstant σR
      * x ^ σR / t ^ 2 := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlog := right_vertical_negLogDeriv_uniform_bound (σR := σR) hσR t
  have hker := norm_perron_f_right_vertical_le_inv_sq (x := x) (σR := σR) (t := t) hxpos ht
  have hlog_nonneg : 0 ≤ rightVerticalLogDerivConstant σR :=
    rightVerticalLogDerivConstant_nonneg σR
  calc
    ‖zetaPerronIntegrand x (((σR : ℂ) + t * Complex.I))‖
        = ‖-logDeriv riemannZeta (((σR : ℂ) + t * Complex.I))‖ *
            ‖Perron.f x (((σR : ℂ) + t * Complex.I))‖ := by
            simp [zetaPerronIntegrand]
    _ ≤ rightVerticalLogDerivConstant σR * (x ^ σR / t ^ 2) := by
          exact mul_le_mul hlog hker (norm_nonneg _) hlog_nonneg
    _ = rightVerticalLogDerivConstant σR * x ^ σR / t ^ 2 := by
          ring

noncomputable def explicitRightVerticalTailDecay
    (x σR T : ℝ) : ℝ :=
  ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖
    * rightVerticalLogDerivConstant σR
    * x ^ σR / T

theorem explicitRightVerticalTailDecay_nonneg
    {x σR T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    0 ≤ explicitRightVerticalTailDecay x σR T := by
  unfold explicitRightVerticalTailDecay
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (norm_nonneg _)
        (rightVerticalLogDerivConstant_nonneg σR))
      (Real.rpow_nonneg hx.le σR))
    hT

private theorem integral_Ici_inv_sq_le_inv {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Set.Ici T, (1 : ℝ) / t ^ 2) ≤ 1 / T := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hpow :
      (∫ t in Set.Ioi T, t ^ (-2 : ℝ)) = 1 / T := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hTpos]
    rw [show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num]
    rw [Real.rpow_neg hTpos.le, Real.rpow_one]
    ring
  have hcongr :
      (∫ t in Set.Ioi T, (1 : ℝ) / t ^ 2) =
        ∫ t in Set.Ioi T, t ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have htpos : 0 < t := hTpos.trans ht
    change (1 : ℝ) / t ^ 2 = t ^ (-2 : ℝ)
    rw [div_eq_mul_inv, one_mul]
    rw [show (t : ℝ) ^ 2 = t ^ (2 : ℝ) by
      rw [← Real.rpow_natCast t 2]; norm_num]
    rw [← Real.rpow_neg htpos.le]
  linarith [hcongr.trans hpow]

private theorem integral_Iic_inv_sq_le_inv {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Set.Iic (-T), (1 : ℝ) / t ^ 2) ≤ 1 / T := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hneg :
      (∫ t in Set.Iic (-T), (1 : ℝ) / t ^ 2) =
        ∫ u in Set.Ioi T, (1 : ℝ) / u ^ 2 := by
    calc
      (∫ t in Set.Iic (-T), (1 : ℝ) / t ^ 2)
          = ∫ t in Set.Iic (-T), (-t)⁻¹ * (-t)⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Iic ?_
          intro t ht
          ring_nf
      _ = ∫ u in Set.Ioi T, u⁻¹ * u⁻¹ := by
          simpa [neg_neg, pow_two] using
            (integral_comp_neg_Iic (c := -T)
              (f := fun u : ℝ => u⁻¹ * u⁻¹))
      _ = ∫ u in Set.Ioi T, (1 : ℝ) / u ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro u hu
          ring_nf
  rw [hneg]
  have hci := integral_Ici_inv_sq_le_inv hT
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi] at hci
  exact hci

private theorem right_tail_envelope_upper_le_explicit
    {x σR T : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hT : 1 ≤ T) :
    rightVerticalUpperTailIntegralEnvelope x σR T
      ≤ explicitRightVerticalTailDecay x σR T := by
  let C : ℝ := rightVerticalLogDerivConstant σR * x ^ σR
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (rightVerticalLogDerivConstant_nonneg σR)
      (Real.rpow_nonneg hxpos.le σR)
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hFint : IntegrableOn
      (fun t : ℝ => ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖)
      (Set.Ici T) :=
    (integrable_zetaPerronIntegrand_vertical (x := x) (σR := σR) hx hσR).norm.integrableOn
  have hGint : IntegrableOn (fun t : ℝ => C * ((1 : ℝ) / t ^ 2)) (Set.Ici T) := by
    have hrpow : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi T) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hTpos
    have hdiv : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi T) := by
      refine hrpow.congr_fun ?_ measurableSet_Ioi
      intro t ht
      have htpos : 0 < t := hTpos.trans ht
      change t ^ (-2 : ℝ) = (1 : ℝ) / t ^ 2
      rw [div_eq_mul_inv, one_mul]
      rw [show (t : ℝ) ^ 2 = t ^ (2 : ℝ) by
        rw [← Real.rpow_natCast t 2]; norm_num]
      rw [← Real.rpow_neg htpos.le]
    exact (hdiv.congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C
  have hmono :
      (∫ t in Set.Ici T,
        ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ∫ t in Set.Ici T, C * ((1 : ℝ) / t ^ 2) := by
    exact integral_mono_ae hFint hGint
      ((ae_restrict_iff' measurableSet_Ici).2
        (Eventually.of_forall fun t htmem => by
          have ht_abs : 1 ≤ |t| := by
            exact hT.trans (htmem.trans (le_abs_self t))
          have hpt := norm_zetaPerronIntegrand_right_vertical_le
            (x := x) (σR := σR) (t := t) hx hσR ht_abs
          dsimp [C]
          simpa [div_eq_mul_inv, mul_assoc] using hpt))
  unfold rightVerticalUpperTailIntegralEnvelope explicitRightVerticalTailDecay
  calc
    ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
        (∫ t in Set.Ici T,
          ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
            (∫ t in Set.Ici T, C * ((1 : ℝ) / t ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
    _ = ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
          (C * ∫ t in Set.Ici T, (1 : ℝ) / t ^ 2) := by
          rw [MeasureTheory.integral_const_mul]
    _ ≤ ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ * (C * (1 / T)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (integral_Ici_inv_sq_le_inv hT) hC_nonneg)
            (norm_nonneg _)
    _ = ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
          rightVerticalLogDerivConstant σR * x ^ σR / T := by
          dsimp [C]
          ring

private theorem right_tail_envelope_lower_le_explicit
    {x σR T : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hT : 1 ≤ T) :
    rightVerticalLowerTailIntegralEnvelope x σR T
      ≤ explicitRightVerticalTailDecay x σR T := by
  let C : ℝ := rightVerticalLogDerivConstant σR * x ^ σR
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (rightVerticalLogDerivConstant_nonneg σR)
      (Real.rpow_nonneg hxpos.le σR)
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hFint : IntegrableOn
      (fun t : ℝ => ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖)
      (Set.Iic (-T)) :=
    (integrable_zetaPerronIntegrand_vertical (x := x) (σR := σR) hx hσR).norm.integrableOn
  have hGint : IntegrableOn (fun t : ℝ => C * ((1 : ℝ) / t ^ 2)) (Set.Iic (-T)) := by
    have hright : IntegrableOn (fun u : ℝ => C * ((1 : ℝ) / u ^ 2)) (Set.Ioi T) := by
      have hrpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi T) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hTpos
      have hdiv : IntegrableOn (fun u : ℝ => (1 : ℝ) / u ^ 2) (Set.Ioi T) := by
        refine hrpow.congr_fun ?_ measurableSet_Ioi
        intro u hu
        have hupos : 0 < u := hTpos.trans hu
        change u ^ (-2 : ℝ) = (1 : ℝ) / u ^ 2
        rw [div_eq_mul_inv, one_mul]
        rw [show (u : ℝ) ^ 2 = u ^ (2 : ℝ) by
          rw [← Real.rpow_natCast u 2]; norm_num]
        rw [← Real.rpow_neg hupos.le]
      exact hdiv.const_mul C
    have hpre : IntegrableOn
        (fun t : ℝ => C * ((1 : ℝ) / (-t) ^ 2))
        ((fun t : ℝ => -t) ⁻¹' Set.Ioi T) := by
      simpa [Function.comp_def] using
        ((MeasurePreserving.integrableOn_comp_preimage
          (Measure.measurePreserving_neg (volume : Measure ℝ))
          (Homeomorph.neg ℝ).measurableEmbedding).2 hright)
    have hIio : IntegrableOn
        (fun t : ℝ => C * ((1 : ℝ) / t ^ 2)) (Set.Iio (-T)) := by
      have hpre' : IntegrableOn
          (fun t : ℝ => C * ((1 : ℝ) / (-t) ^ 2)) (Set.Iio (-T)) := by
        simpa using hpre
      refine hpre'.congr_fun ?_ measurableSet_Iio
      intro t ht
      ring_nf
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hmono :
      (∫ t in Set.Iic (-T),
        ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ∫ t in Set.Iic (-T), C * ((1 : ℝ) / t ^ 2) := by
    exact integral_mono_ae hFint hGint
      ((ae_restrict_iff' measurableSet_Iic).2
        (Eventually.of_forall fun t htmem => by
          have ht_abs : 1 ≤ |t| := by
            have hle : T ≤ |t| := by
              have hneg_le : T ≤ -t := by
                simpa [neg_neg] using neg_le_neg (Set.mem_Iic.mp htmem)
              have hneg_nonneg : 0 ≤ -t := le_trans (le_trans zero_le_one hT) hneg_le
              rw [← abs_neg t, abs_of_nonneg hneg_nonneg]
              exact hneg_le
            exact hT.trans hle
          have hpt := norm_zetaPerronIntegrand_right_vertical_le
            (x := x) (σR := σR) (t := t) hx hσR ht_abs
          dsimp [C]
          simpa [div_eq_mul_inv, mul_assoc] using hpt))
  unfold rightVerticalLowerTailIntegralEnvelope explicitRightVerticalTailDecay
  calc
    ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
        (∫ t in Set.Iic (-T),
          ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
            (∫ t in Set.Iic (-T), C * ((1 : ℝ) / t ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
    _ = ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
          (C * ∫ t in Set.Iic (-T), (1 : ℝ) / t ^ 2) := by
          rw [MeasureTheory.integral_const_mul]
    _ ≤ ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ * (C * (1 / T)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (integral_Iic_inv_sq_le_inv hT) hC_nonneg)
            (norm_nonneg _)
    _ = ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
          rightVerticalLogDerivConstant σR * x ^ σR / T := by
          dsimp [C]
          ring

theorem norm_rightVerticalUpperTail_le_explicit_decay
    {x σR T : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hT : 1 ≤ T) :
    ‖rightVerticalUpperTail'
        (zetaPerronIntegrand x) σR T‖
      ≤ explicitRightVerticalTailDecay x σR T :=
  (norm_rightVerticalUpperTail_le_integralEnvelope x σR T).trans
    (right_tail_envelope_upper_le_explicit hx hσR hT)

theorem norm_rightVerticalLowerTail_le_explicit_decay
    {x σR T : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hT : 1 ≤ T) :
    ‖rightVerticalLowerTail'
        (zetaPerronIntegrand x) σR T‖
      ≤ explicitRightVerticalTailDecay x σR T :=
  (norm_rightVerticalLowerTail_le_integralEnvelope x σR T).trans
    (right_tail_envelope_lower_le_explicit hx hσR hT)

theorem explicitRightVerticalTailDecay_tendsto_zero
    {x σR : ℝ} :
    Tendsto (fun T : ℝ => explicitRightVerticalTailDecay x σR T) atTop (𝓝 0) := by
  unfold explicitRightVerticalTailDecay
  have h :
      Tendsto
        (fun T : ℝ =>
          (‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
            rightVerticalLogDerivConstant σR * x ^ σR) * T⁻¹)
        atTop (𝓝 ((‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
            rightVerticalLogDerivConstant σR * x ^ σR) * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  simpa [div_eq_mul_inv] using h

theorem norm_leftVerticalTruncated_le_scalarBound
    {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖VIntegral'
        (zetaPerronIntegrand x)
        (perronRectangleSigmaL N)
        (-T) T‖
      ≤ P4_4e.leftVerticalScalarBound x N := by
  let f : ℝ → ℂ := fun t => zetaPerronIntegrand x (P4_4e.sN N t)
  let A : ℝ :=
    2 * P4_4e.leftVerticalLogDerivConstant *
      ((N : ℝ) + 1) *
      x ^ (-(2 * (N : ℝ) + 1))
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by positivity) (le_of_lt P4_4e.leftVerticalLogDerivConstant_pos))
        (by positivity))
      (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hx)) _)
  have hle : -T ≤ T := by linarith
  have hf_int : IntervalIntegrable f MeasureTheory.volume (-T) T :=
    (P4_4e.left_vertical_zetaPerronIntegrand_integrable (x := x) hx (N := N) hN).intervalIntegrable
  have hnorm_int : IntervalIntegrable (fun t => ‖f t‖) MeasureTheory.volume (-T) T :=
    hf_int.norm
  have hg_int_univ : Integrable (fun t : ℝ => A * P4_4e.leftVerticalUniversalMajorant t) :=
    P4_4e.leftVerticalUniversalMajorant_integrable.const_mul A
  have hg_int : IntervalIntegrable
      (fun t : ℝ => A * P4_4e.leftVerticalUniversalMajorant t)
      MeasureTheory.volume (-T) T :=
    hg_int_univ.intervalIntegrable
  have hnorm_le :
      (∫ t in (-T)..T, ‖f t‖) ≤
        ∫ t in (-T)..T, A * P4_4e.leftVerticalUniversalMajorant t := by
    exact intervalIntegral.integral_mono_on hle hnorm_int hg_int
      (fun t ht => by
        dsimp [f, A]
        simpa [mul_assoc] using
          P4_4e.left_vertical_zetaPerronIntegrand_pointwise_bound
            (x := x) hx (N := N) hN t)
  have hpartial_le_mass :
      (∫ t in (-T)..T, A * P4_4e.leftVerticalUniversalMajorant t)
        ≤ A * P4_4e.leftVerticalUniversalMajorantMass := by
    rw [intervalIntegral.integral_of_le hle]
    calc
      (∫ t in Set.Ioc (-T) T, A * P4_4e.leftVerticalUniversalMajorant t)
          ≤ ∫ t : ℝ, A * P4_4e.leftVerticalUniversalMajorant t := by
          exact setIntegral_le_integral hg_int_univ
            (ae_of_all _ fun t => mul_nonneg hA_nonneg
              (P4_4e.leftVerticalUniversalMajorant_nonneg t))
      _ = A * P4_4e.leftVerticalUniversalMajorantMass := by
          rw [MeasureTheory.integral_const_mul]
          rfl
  have hnorm_integral :
      ‖∫ t in (-T)..T, f t‖ ≤ A * P4_4e.leftVerticalUniversalMajorantMass := by
    calc
      ‖∫ t in (-T)..T, f t‖ ≤ ∫ t in (-T)..T, ‖f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm
          (μ := MeasureTheory.volume) (f := f) hle
      _ ≤ ∫ t in (-T)..T, A * P4_4e.leftVerticalUniversalMajorant t := hnorm_le
      _ ≤ A * P4_4e.leftVerticalUniversalMajorantMass := hpartial_le_mass
  have hnorm_const : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_I]
    simp only [Complex.norm_ofNat]
    rw [Complex.norm_of_nonneg Real.pi_pos.le]
    have hden : 1 ≤ (2 : ℝ) * Real.pi * 1 := by
      nlinarith [Real.pi_gt_three]
    simpa using one_div_le_one_div_of_le zero_lt_one hden
  unfold VIntegral' VIntegral
  calc
    ‖((1 / (2 * Real.pi * Complex.I) : ℂ) •
        (Complex.I • ∫ y in (-T)..T,
          zetaPerronIntegrand x ((perronRectangleSigmaL N : ℂ) + y * Complex.I)))‖
        = ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
          ‖Complex.I • ∫ y in (-T)..T, f y‖ := by
          simp [f, P4_4e.sN]
    _ = ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
          ‖∫ y in (-T)..T, f y‖ := by
          simp
    _ ≤ 1 * (A * P4_4e.leftVerticalUniversalMajorantMass) := by
          exact mul_le_mul hnorm_const hnorm_integral (norm_nonneg _) (by positivity)
    _ = P4_4e.leftVerticalScalarBound x N := by
          simp [A, P4_4e.leftVerticalScalarBound]
          ring

theorem exists_admissible_height_full_boundary_bound
    {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧
          T < H + 1 ∧
          PerronRectangleAdmissible x σR N T ∧
          ‖smoothedPerronBoundaryRemainder x σR N T‖
            ≤
          2 * explicitRightVerticalTailDecay x σR T
            + 2 * C2 / Real.sqrt (1 + H)
            + P4_4e.leftVerticalScalarBound x N := by
  obtain ⟨C2, hC2pos, hC2⟩ :=
    horizontal_admissible_height_sqrt_bound_available
      (x := x) (σR := σR) (N := N) hx hσR hN
  refine ⟨C2, hC2pos, ?_⟩
  intro H hH
  obtain ⟨T, hHT, hTH, hadm, hHup, hHlow⟩ := hC2 H hH
  have hT1 : 1 ≤ T := by linarith
  have hTnonneg : 0 ≤ T := le_trans zero_le_one hT1
  refine ⟨T, hHT, hTH, hadm, ?_⟩
  have hbase := norm_smoothedPerronBoundaryRemainder_le x σR N T
  have hlower := norm_rightVerticalLowerTail_le_explicit_decay
    (x := x) (σR := σR) (T := T) hx hσR hT1
  have hupper := norm_rightVerticalUpperTail_le_explicit_decay
    (x := x) (σR := σR) (T := T) hx hσR hT1
  have hleft := norm_leftVerticalTruncated_le_scalarBound
    (x := x) hx (N := N) hN (T := T) hTnonneg
  calc
    ‖smoothedPerronBoundaryRemainder x σR N T‖
        ≤
      ‖rightVerticalLowerTail' (zetaPerronIntegrand x) σR T‖
        + ‖rightVerticalUpperTail' (zetaPerronIntegrand x) σR T‖
        + ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR (-T)‖
        + ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR T‖
        + ‖VIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) (-T) T‖ := hbase
    _ ≤ explicitRightVerticalTailDecay x σR T
        + explicitRightVerticalTailDecay x σR T
        + C2 / Real.sqrt (1 + H)
        + C2 / Real.sqrt (1 + H)
        + P4_4e.leftVerticalScalarBound x N := by
          gcongr
    _ =
        2 * explicitRightVerticalTailDecay x σR T
          + 2 * C2 / Real.sqrt (1 + H)
          + P4_4e.leftVerticalScalarBound x N := by
          ring

theorem exists_height_smoothed_formula_with_explicit_remainder
    {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧
          T < H + 1 ∧
          PerronRectangleAdmissible x σR N T ∧
          smoothedVonMangoldtSum x =
            (x : ℂ) / 2
            + (-logDeriv riemannZeta 0)
            + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
            + (∑ n ∈ Finset.range N, trivialZeroResidueTerm x n)
            + (∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
                -(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ)
            + smoothedPerronBoundaryRemainder x σR N T ∧
          ‖smoothedPerronBoundaryRemainder x σR N T‖
            ≤
          2 * explicitRightVerticalTailDecay x σR T
            + 2 * C2 / Real.sqrt (1 + H)
            + P4_4e.leftVerticalScalarBound x N := by
  obtain ⟨C2, hC2pos, hC2⟩ :=
    exists_admissible_height_full_boundary_bound
      (x := x) (σR := σR) (N := N) hx hσR hN
  refine ⟨C2, hC2pos, ?_⟩
  intro H hH
  obtain ⟨T, hHT, hTH, hadm, hbound⟩ := hC2 H hH
  refine ⟨T, hHT, hTH, hadm, ?_, hbound⟩
  exact smoothedVonMangoldtSum_eq_height_truncated_main_add_boundaryRemainder hadm

#print axioms RhGap.rightVerticalLogDerivConstant
#print axioms RhGap.rightVerticalLogDerivConstant_nonneg
#print axioms RhGap.right_vertical_negLogDeriv_uniform_bound
#print axioms RhGap.norm_perron_f_right_vertical_le_inv_sq
#print axioms RhGap.norm_zetaPerronIntegrand_right_vertical_le
#print axioms RhGap.explicitRightVerticalTailDecay
#print axioms RhGap.norm_rightVerticalUpperTail_le_explicit_decay
#print axioms RhGap.norm_rightVerticalLowerTail_le_explicit_decay
#print axioms RhGap.explicitRightVerticalTailDecay_tendsto_zero
#print axioms RhGap.norm_leftVerticalTruncated_le_scalarBound
#print axioms RhGap.exists_admissible_height_full_boundary_bound
#print axioms RhGap.exists_height_smoothed_formula_with_explicit_remainder

end RhGap
