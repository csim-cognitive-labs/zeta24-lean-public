/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CQThetaPrimeDirichletBridge

/-!
# Round 26-CR — theta L1 completion

Mechanical completion of the value-indexed theta Mellin layer introduced in CQ.
No new observable is introduced here.
-/

open MeasureTheory Real Complex Filter ArithmeticFunction LSeries.notation
open scoped Topology BigOperators

noncomputable section

namespace RhGap

theorem primeThetaMellinValueTerm_integrableOn
    (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (primeThetaMellinValueTerm s q)
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  let c : ℂ := ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
  have heq : primeThetaMellinValueTerm s q
      = Set.indicator (Set.Ici (q : ℝ))
          (fun x : ℝ => c * (x : ℂ) ^ (-s - 1)) := by
    funext x
    unfold primeThetaMellinValueTerm
    by_cases h : (q : ℝ) ≤ x <;> simp [Set.indicator, Set.mem_Ici, c, h]
  rw [heq, integrableOn_indicator_iff measurableSet_Ici]
  have hlt : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have hglobal :
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    integrableOn_Ioi_cpow_of_lt hlt one_pos
  have hglobal' :
      IntegrableOn (fun x : ℝ => c * (x : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    hglobal.const_mul c
  exact IntegrableOn.mono_set hglobal' Set.inter_subset_right

theorem integral_primeThetaMellinValueTerm
    (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), primeThetaMellinValueTerm s q x)
      =
    (((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
        * (q : ℂ) ^ (-s)) / s := by
  by_cases hq : q.Prime
  · let c : ℂ := ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
    have hqpos_nat : 0 < q := hq.pos
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqpos_nat
    have hqone : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hq.two_le)
    have heq : primeThetaMellinValueTerm s q
        = Set.indicator (Set.Ici (q : ℝ))
            (fun x : ℝ => c * (x : ℂ) ^ (-s - 1)) := by
      funext x
      unfold primeThetaMellinValueTerm
      by_cases h : (q : ℝ) ≤ x <;> simp [Set.indicator, Set.mem_Ici, c, h]
    rw [heq, setIntegral_indicator measurableSet_Ici]
    have hsetcongr :
        ((Set.Ioi (1 : ℝ) ∩ Set.Ici (q : ℝ) : Set ℝ))
          =ᵐ[MeasureTheory.volume]
        ((Set.Ioi (1 : ℝ) ∩ Set.Ioi (q : ℝ) : Set ℝ)) :=
      Filter.EventuallyEq.inter (ae_eq_refl _) Ioi_ae_eq_Ici.symm
    rw [setIntegral_congr_set hsetcongr, Set.Ioi_inter_Ioi, max_eq_right hqone,
      integral_const_mul,
      integral_Ioi_cpow_neg_s_sub_one (by linarith : 0 < s.re) hqpos]
    simp [c, primeIndicator, hq]
    ring
  · have hzero : primeThetaMellinValueTerm s q = fun _ : ℝ => (0 : ℂ) := by
      funext x
      unfold primeThetaMellinValueTerm
      simp [primeIndicator, hq]
    rw [hzero]
    simp [primeIndicator, hq]

theorem norm_log_mul_primeIndicator_le_vonMangoldt
    (q : ℕ) :
    ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖ ≤ Λ q := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hq : q.Prime
  · have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := by
      exact Real.log_nonneg (by
        exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hq.two_le))
    simp [primeIndicator, hq, ArithmeticFunction.vonMangoldt_apply_prime hq,
      abs_of_nonneg hlog_nonneg]
  · simp [primeIndicator, hq, vonMangoldt_nonneg]

theorem norm_primeThetaMellinValueTerm
    (q : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖primeThetaMellinValueTerm s q x‖
      =
    if (q : ℝ) ≤ x then
      ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
        * x ^ (-s.re - 1)
    else 0 := by
  unfold primeThetaMellinValueTerm
  by_cases hqx : (q : ℝ) ≤ x
  · simp only [if_pos hqx, norm_mul, norm_cpow_neg_s_sub_one hx s]
  · simp [hqx]

theorem integral_norm_primeThetaMellinValueTerm
    (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), ‖primeThetaMellinValueTerm s q x‖)
      =
    ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
      * (max (q : ℝ) 1) ^ (-s.re) / s.re := by
  have hcongr :
      (∫ x in Set.Ioi (1 : ℝ), ‖primeThetaMellinValueTerm s q x‖)
        =
      ∫ x in Set.Ioi (1 : ℝ),
        (if (q : ℝ) ≤ x then
          ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
            * x ^ (-s.re - 1)
        else 0) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact norm_primeThetaMellinValueTerm q s (lt_trans one_pos hx)
  rw [hcongr]
  have heq :
      (fun x : ℝ =>
        if (q : ℝ) ≤ x then
          ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
            * x ^ (-s.re - 1)
        else 0)
        =
      Set.indicator (Set.Ici (q : ℝ))
        (fun x : ℝ =>
          ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
            * x ^ (-s.re - 1)) := by
    funext x
    by_cases h : (q : ℝ) ≤ x <;> simp [Set.indicator, Set.mem_Ici, h]
  rw [heq, setIntegral_indicator measurableSet_Ici]
  have hsetcongr :
      ((Set.Ioi (1 : ℝ) ∩ Set.Ici (q : ℝ) : Set ℝ))
        =ᵐ[MeasureTheory.volume]
      ((Set.Ioi (1 : ℝ) ∩ Set.Ioi (q : ℝ) : Set ℝ)) :=
    Filter.EventuallyEq.inter (ae_eq_refl _) Ioi_ae_eq_Ici.symm
  rw [setIntegral_congr_set hsetcongr, Set.Ioi_inter_Ioi, max_comm, integral_const_mul,
    integral_Ioi_rpow_neg_sigma_sub_one (by linarith : 0 < s.re)
      (lt_of_lt_of_le one_pos (le_max_right _ _))]
  ring

theorem primeTheta_integral_norm_bound_by_vonMangoldt_LSeries_norm
    (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
        * (max (q : ℝ) 1) ^ (-s.re) / s.re
      ≤
    ‖LSeries.term ↗Λ (s.re : ℂ) q‖ / s.re := by
  have hσpos : 0 < s.re := by linarith
  have hcoeff :
      ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖ ≤ Λ q :=
    norm_log_mul_primeIndicator_le_vonMangoldt q
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp [primeIndicator, LSeries.term]
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
    have hqpos_real : 0 < (q : ℝ) := by exact_mod_cast hqpos
    have hpow_nonneg : 0 ≤ (q : ℝ) ^ (-s.re) :=
      (Real.rpow_pos_of_pos hqpos_real _).le
    have hnorm :
        ‖LSeries.term ↗Λ (s.re : ℂ) q‖
          =
        Λ q / (q : ℝ) ^ s.re := by
      rw [LSeries.term_of_ne_zero hqpos.ne', norm_div, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg]
      congr 1
      rw [← Complex.ofReal_natCast q,
        Complex.norm_cpow_eq_rpow_re_of_pos hqpos_real, Complex.ofReal_re]
    rw [max_eq_left hq1, hnorm, Real.rpow_neg hqpos_real.le]
    have hmain :
        ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
            * ((q : ℝ) ^ s.re)⁻¹
          ≤
        Λ q * ((q : ℝ) ^ s.re)⁻¹ := by
      exact mul_le_mul_of_nonneg_right hcoeff
        (inv_nonneg.mpr (Real.rpow_pos_of_pos hqpos_real _).le)
    calc
      ‖((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)‖
          * ((q : ℝ) ^ s.re)⁻¹ / s.re
          ≤ (Λ q * ((q : ℝ) ^ s.re)⁻¹) / s.re :=
            div_le_div_of_nonneg_right hmain hσpos.le
      _ = (Λ q / (q : ℝ) ^ s.re) / s.re := by ring

/-- L1 summability of the value-indexed theta Mellin terms on `Ioi 1`. -/
theorem summable_integral_norm_primeThetaMellinValueTerm
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : ℕ =>
      ∫ x in Set.Ioi (1 : ℝ), ‖primeThetaMellinValueTerm s q x‖) := by
  refine Summable.of_nonneg_of_le
    (fun q => integral_nonneg fun x => norm_nonneg _)
    ?_
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (s.re : ℂ)) (by simpa using hs)).norm.div_const s.re)
  intro q
  rw [integral_norm_primeThetaMellinValueTerm (q := q) (s := s) hs]
  exact primeTheta_integral_norm_bound_by_vonMangoldt_LSeries_norm (q := q) (s := s) hs

end RhGap

#check RhGap.summable_integral_norm_primeThetaMellinValueTerm

#print axioms RhGap.summable_integral_norm_primeThetaMellinValueTerm
