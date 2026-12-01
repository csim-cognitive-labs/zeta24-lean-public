/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26M57ScaleInjectionEnergy
import RhGapCriterion.Round26ADiscreteMellinBridge
import RhGapCriterion.ZetaReflectionMultiplicity
import RhGapCriterion.ZetaZeroHeightTruncation
import RhGapCriterion.Round25M53MellinZetaIdentity

/-!
# Round 26 / Round 27 terminal closure wrappers

This file contains the Round 27 reflection mechanism in a form that is immediately reusable once
Round 26 supplies the left-half bound
`∀ ρ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2`.

It deliberately does not assert the still-open Round 26-B4 theorem
`Subexponential thetaScaleFourMellinEnergy`.
-/

noncomputable section

namespace RhGap

open Complex

/-! ## Round 26-B4 local scale-four cell algebra -/

noncomputable def thetaScaleFourCellConstant (m j : ℕ) : ℝ :=
  correctedTAtPrime m - correctedTAtPrime j - (p m : ℝ) + (p j : ℝ)

theorem thetaScaleFourDefectReal_on_prime_scale_cell
    {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) {t : ℝ}
    (htm1 : (p m : ℝ) ≤ t) (htm2 : t < (p (m + 1) : ℝ))
    (htj1 : (p j : ℝ) ≤ t / 4) (htj2 : t / 4 < (p (j + 1) : ℝ)) :
    thetaScaleFourDefectReal t =
      (3 / 4) * t + thetaScaleFourCellConstant m j := by
  have ht :=
    thetaErrorReal_between_primes (m := m) hm htm1 htm2
  have ht4 :=
    thetaErrorReal_between_primes (m := j) hj htj1 htj2
  unfold thetaScaleFourDefectReal thetaScaleFourCellConstant
  rw [ht, ht4]
  ring

theorem affine_mellin_cell_integral_exact
    {a b α C : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, (α * t + C) ^ 2 / t ^ 2)
      =
    α ^ 2 * (b - a)
      + (2 * α * C) * (Real.log b - Real.log a)
      + C ^ 2 * (1 / a - 1 / b) := by
  let F : ℝ → ℝ :=
    (fun t => α ^ 2 * t) + (fun t => (2 * α * C) * Real.log t) - fun t => C ^ 2 * t⁻¹
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F ((α * t + C) ^ 2 / t ^ 2) t := by
    intro t ht
    have htpos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with h | h <;> linarith
    have htne : t ≠ 0 := ne_of_gt htpos
    have h1 : HasDerivAt (fun x : ℝ => α ^ 2 * x) (α ^ 2) t :=
      by simpa using (hasDerivAt_id t).const_mul (α ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => (2 * α * C) * Real.log x)
        ((2 * α * C) * t⁻¹) t :=
      (Real.hasDerivAt_log htne).const_mul (2 * α * C)
    have h3 : HasDerivAt (fun x : ℝ => C ^ 2 * x⁻¹)
        (C ^ 2 * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv htne).const_mul (C ^ 2)
    have hF : HasDerivAt F
        (α ^ 2 + (2 * α * C) * t⁻¹ - C ^ 2 * (-(t ^ 2)⁻¹)) t :=
      (h1.add h2).sub h3
    convert hF using 1
    field_simp [htne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (α * t + C) ^ 2 / t ^ 2)
      MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => (α * t + C) ^ 2 / t ^ 2) (Set.uIcc a b) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro t ht
        have htpos : 0 < t := by
          rcases Set.mem_uIcc.mp ht with h | h <;> linarith
        exact pow_ne_zero 2 (ne_of_gt htpos)
    exact hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := F)
    (f' := fun t : ℝ => (α * t + C) ^ 2 / t ^ 2) hderiv hint
  rw [hFTC]
  simp [F]
  field_simp [ne_of_gt ha, ne_of_gt hb]
  ring

/-! ## Round 26-B4 continuous scale-four subpartition skeleton -/

/-- Inner scale-four breakpoints inside a fixed `windowBreak` cell. The prime-side
breakpoint is `4 * p (j+1)`, clamped into the outer cell. -/
noncomputable def scaleSubBreak (U : ℝ) (i j : ℕ) : ℝ :=
  max (windowBreak U i)
    (min (4 * (p (j + 1) : ℝ)) (windowBreak U (i + 1)))

theorem scaleSubBreak_step_nonneg (U : ℝ) (i j : ℕ) :
    scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := by
  unfold scaleSubBreak
  apply max_le_max_left
  apply min_le_min_right
  have hp : (p (j + 1) : ℝ) ≤ (p (j + 1 + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 1 + 1)
  nlinarith

theorem scaleSubBreak_bounds (U : ℝ) (i j : ℕ) :
    windowBreak U i ≤ scaleSubBreak U i j ∧
      scaleSubBreak U i j ≤ windowBreak U (i + 1) := by
  constructor
  · exact le_max_left _ _
  · unfold scaleSubBreak
    apply max_le
    · exact windowBreak_step_nonneg U i
    · exact min_le_right _ _

theorem scaleSubBreak_left_eq {U : ℝ} (hU : Real.log 12 ≤ U) (i : ℕ) :
    scaleSubBreak U i 0 = windowBreak U i := by
  unfold scaleSubBreak
  have h12 : (12 : ℝ) ≤ Real.exp U := by
    have h := Real.exp_le_exp.mpr hU
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 12)] at h
  have hp1 : (p (0 + 1) : ℝ) = 3 := by exact_mod_cast p_one
  have hbreak : 4 * (p (0 + 1) : ℝ) ≤ windowBreak U i := by
    rw [hp1]
    nlinarith [h12, windowBreak_ge U i]
  have hmin : min (4 * (p (0 + 1) : ℝ)) (windowBreak U (i + 1)) ≤ windowBreak U i :=
    le_trans (min_le_left _ _) hbreak
  exact max_eq_left hmin

theorem scaleSubBreak_right_eq (U : ℝ) (i : ℕ) :
    scaleSubBreak U i (canonicalTHorizon U) = windowBreak U (i + 1) := by
  unfold scaleSubBreak
  have hdom : Real.exp U ≤ (p (canonicalTHorizon U + 1) : ℝ) :=
    canonicalTHorizon_dominates U
  have hright : windowBreak U (i + 1) ≤ 4 * (p (canonicalTHorizon U + 1) : ℝ) := by
    have htwo := windowBreak_le_two U (i + 1)
    nlinarith [hdom, Real.exp_pos U]
  have hmin : min (4 * (p (canonicalTHorizon U + 1) : ℝ))
      (windowBreak U (i + 1)) = windowBreak U (i + 1) :=
    min_eq_right hright
  rw [hmin]
  exact max_eq_right (windowBreak_step_nonneg U i)

theorem scaleSubBreak_nontrivial_bounds {U : ℝ} {i j : ℕ}
    (_hij : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    windowBreak U i ≤ scaleSubBreak U i j ∧
      scaleSubBreak U i (j + 1) ≤ windowBreak U (i + 1) :=
  ⟨(scaleSubBreak_bounds U i j).1, (scaleSubBreak_bounds U i (j + 1)).2⟩

theorem windowBreak_nontrivial_prime_bounds
    {U : ℝ} {i : ℕ}
    (h :
      windowBreak U i < windowBreak U (i + 1)) :
    (p (i + 1) : ℝ) ≤ windowBreak U i
      ∧
    windowBreak U (i + 1) ≤ (p (i + 2) : ℝ) := by
  have hle : (p (i + 1) : ℝ) ≤ (p (i + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : i + 1 ≤ i + 2)
  have hX : Real.exp U ≤ 2 * Real.exp U := by
    nlinarith [Real.exp_pos U]
  simpa [windowBreak, Nat.add_assoc] using
    clamp_diff_pos_bounds (p (i + 1) : ℝ) (p (i + 2) : ℝ)
      (Real.exp U) (2 * Real.exp U) hle hX h

theorem scaleSubBreak_nontrivial_prime_bounds
    {U : ℝ} {i j : ℕ}
    (h :
      scaleSubBreak U i j
        < scaleSubBreak U i (j + 1)) :
    4 * (p (j + 1) : ℝ)
        ≤ scaleSubBreak U i j
      ∧
    scaleSubBreak U i (j + 1)
        ≤ 4 * (p (j + 2) : ℝ) := by
  have hle : 4 * (p (j + 1) : ℝ) ≤ 4 * (p (j + 2) : ℝ) := by
    have hp : (p (j + 1) : ℝ) ≤ (p (j + 2) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 2)
    nlinarith
  have hX : windowBreak U i ≤ windowBreak U (i + 1) :=
    windowBreak_step_nonneg U i
  simpa [scaleSubBreak, Nat.add_assoc] using
    clamp_diff_pos_bounds (4 * (p (j + 1) : ℝ)) (4 * (p (j + 2) : ℝ))
      (windowBreak U i) (windowBreak U (i + 1)) hle hX h

theorem scaleSubBreak_mem_window (U : ℝ) (i j : ℕ) :
    scaleSubBreak U i j ∈ Set.Icc (Real.exp U) (2 * Real.exp U) := by
  constructor
  · exact le_trans (windowBreak_ge U i) (scaleSubBreak_bounds U i j).1
  · exact le_trans (scaleSubBreak_bounds U i j).2 (windowBreak_le_two U (i + 1))

theorem scaleSubBreak_intervalIntegrable {U : ℝ} (hU : Real.log 4 ≤ U) (i j : ℕ) :
    IntervalIntegrable (fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) := by
  exact (thetaScaleFourDefectReal_intervalIntegrable hU).mono_set (by
    intro t ht
    rw [Set.uIcc_of_le (scaleSubBreak_step_nonneg U i j)] at ht
    rw [Set.uIcc_of_le (by nlinarith [Real.exp_pos U] : Real.exp U ≤ 2 * Real.exp U)]
    exact ⟨le_trans (scaleSubBreak_mem_window U i j).1 ht.1,
      le_trans ht.2 (scaleSubBreak_mem_window U i (j + 1)).2⟩)

theorem thetaScaleFourMellinEnergy_eq_double_partition_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U =
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          ∫ t in scaleSubBreak U i j..scaleSubBreak U i (j + 1),
            (thetaScaleFourDefectReal t) ^ 2 / t ^ 2 := by
  have hU4 : Real.log 4 ≤ U := by
    have hlog : Real.log 4 ≤ Real.log 12 :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith
  set N : ℕ := canonicalTHorizon (U + Real.log 2) with hNdef
  set M : ℕ := canonicalTHorizon U with hMdef
  have hinner : ∀ i,
      ∑ j ∈ Finset.range M,
          ∫ t in scaleSubBreak U i j..scaleSubBreak U i (j + 1),
            (thetaScaleFourDefectReal t) ^ 2 / t ^ 2
        = ∫ t in windowBreak U i..windowBreak U (i + 1),
            (thetaScaleFourDefectReal t) ^ 2 / t ^ 2 := by
    intro i
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      (a := scaleSubBreak U i) (n := M)
      (fun j _ => scaleSubBreak_intervalIntegrable hU4 i j)
    rw [scaleSubBreak_left_eq hU i, hMdef] at hsum
    rw [scaleSubBreak_right_eq U i] at hsum
    exact hsum
  have houter := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
    (a := windowBreak U) (n := N)
    (fun i _ =>
      (thetaScaleFourDefectReal_intervalIntegrable hU4).mono_set (by
        intro t ht
        rw [Set.uIcc_of_le (windowBreak_step_nonneg U i)] at ht
        rw [Set.uIcc_of_le (by nlinarith [Real.exp_pos U] : Real.exp U ≤ 2 * Real.exp U)]
        exact ⟨le_trans (windowBreak_ge U i) ht.1,
          le_trans ht.2 (windowBreak_le_two U (i + 1))⟩))
  rw [windowBreak_zero_eq (by
    have hlog : Real.log 3 ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
    linarith : Real.log 3 ≤ U)] at houter
  rw [hNdef, windowBreak_horizon_eq U] at houter
  unfold thetaScaleFourMellinEnergy
  rw [← houter, ← hNdef]
  exact Finset.sum_congr rfl (fun i _ => (hinner i).symm)

theorem scale_subcell_energy_exact
    {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : 0 < b)
    (hma : (p m : ℝ) ≤ a) (hmb : b ≤ (p (m + 1) : ℝ))
    (hja : (p j : ℝ) ≤ a / 4) (hjb : b / 4 ≤ (p (j + 1) : ℝ)) :
    (∫ t in a..b, (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      =
    (9 / 16) * (b - a)
      + (3 / 2) * thetaScaleFourCellConstant m j * (Real.log b - Real.log a)
      + (thetaScaleFourCellConstant m j) ^ 2 * (1 / a - 1 / b) := by
  have hcongr :
      (∫ t in a..b, (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
        =
      ∫ t in a..b, (((3 / 4) * t + thetaScaleFourCellConstant m j) ^ 2 / t ^ 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    have htma : (p m : ℝ) ≤ t := le_trans hma ht.1.le
    have htmb : t < (p (m + 1) : ℝ) := lt_of_lt_of_le ht.2 hmb
    have htja : (p j : ℝ) ≤ t / 4 := by
      exact le_trans hja ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr ht.1.le)
    have htjb : t / 4 < (p (j + 1) : ℝ) := by
      exact lt_of_lt_of_le
        ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr ht.2) hjb
    have hcell := thetaScaleFourDefectReal_on_prime_scale_cell hm hj htma htmb htja htjb
    simp [hcell]
  rw [hcongr]
  have hexact := affine_mellin_cell_integral_exact
    (a := a) (b := b) (α := (3 / 4 : ℝ)) (C := thetaScaleFourCellConstant m j) ha hb
  rw [hexact]
  ring

/-- Transparent name for the complete affine cell energy. This is deliberately the full
quadratic form in the cell constant; its three algebraic groups are not separate targets. -/
noncomputable def scaleCellQuadraticForm (a b C : ℝ) : ℝ :=
  (9 / 16) * (b - a)
    + (3 / 2) * C * (Real.log b - Real.log a)
    + C ^ 2 * (1 / a - 1 / b)

theorem scaleCellQuadraticForm_innovation_expansion
    (a b I E : ℝ) :
    scaleCellQuadraticForm a b (I + E)
      =
        I^2 * (1/a - 1/b)
      + I *
          ((3/2) * (Real.log b - Real.log a)
            + 2 * E * (1/a - 1/b))
      + ((9/16) * (b-a)
          + (3/2) * E * (Real.log b - Real.log a)
          + E^2 * (1/a - 1/b)) := by
  unfold scaleCellQuadraticForm
  ring

theorem scale_subcell_energy_eq_quadratic_form
    {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : 0 < b)
    (hma : (p m : ℝ) ≤ a) (hmb : b ≤ (p (m + 1) : ℝ))
    (hja : (p j : ℝ) ≤ a / 4) (hjb : b / 4 ≤ (p (j + 1) : ℝ)) :
    (∫ t in a..b, (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      = scaleCellQuadraticForm a b (thetaScaleFourCellConstant m j) := by
  rw [scale_subcell_energy_exact hm hj hab ha hb hma hmb hja hjb]
  rfl

theorem scaleCellQuadraticForm_same (a C : ℝ) :
    scaleCellQuadraticForm a a C = 0 := by
  unfold scaleCellQuadraticForm
  ring

theorem scale_subcell_energy_exact_indexed
    {U : ℝ} {i j : ℕ}
    (hU : Real.log 12 ≤ U)
    (hcell :
      scaleSubBreak U i j
        < scaleSubBreak U i (j + 1)) :
    (∫ t in
        scaleSubBreak U i j..
        scaleSubBreak U i (j + 1),
        (thetaScaleFourDefectReal t)^2 / t^2)
      =
    scaleCellQuadraticForm
      (scaleSubBreak U i j)
      (scaleSubBreak U i (j + 1))
      (thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  have _hU12 : Real.log 12 ≤ U := hU
  have hstep : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := hcell.le
  have hleftMem := scaleSubBreak_mem_window U i j
  have hrightMem := scaleSubBreak_mem_window U i (j + 1)
  have ha : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) hleftMem.1
  have hb : 0 < scaleSubBreak U i (j + 1) :=
    lt_of_lt_of_le (Real.exp_pos U) hrightMem.1
  have houter :
      windowBreak U i < windowBreak U (i + 1) := by
    have hbounds := scaleSubBreak_nontrivial_bounds hcell
    linarith
  have houterPrime := windowBreak_nontrivial_prime_bounds houter
  have hinnerPrime := scaleSubBreak_nontrivial_prime_bounds hcell
  exact scale_subcell_energy_eq_quadratic_form
    (m := i + 1) (j := j + 1)
    (hm := by omega) (hj := by omega)
    (hab := hstep) (ha := ha) (hb := hb)
    (hma := le_trans houterPrime.1 (scaleSubBreak_bounds U i j).1)
    (hmb := by
      exact le_trans (scaleSubBreak_bounds U i (j + 1)).2
        (by simpa [Nat.add_assoc] using houterPrime.2))
    (hja := by nlinarith [hinnerPrime.1])
    (hjb := by nlinarith [hinnerPrime.2])

theorem scale_subcell_energy_exact_indexed_or_degenerate
    {U : ℝ} {i j : ℕ}
    (hU : Real.log 12 ≤ U) :
    (∫ t in
        scaleSubBreak U i j..
        scaleSubBreak U i (j + 1),
        (thetaScaleFourDefectReal t)^2 / t^2)
      =
    scaleCellQuadraticForm
      (scaleSubBreak U i j)
      (scaleSubBreak U i (j + 1))
      (thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  rcases eq_or_lt_of_le (scaleSubBreak_step_nonneg U i j) with heq | hlt
  · rw [heq, intervalIntegral.integral_same, scaleCellQuadraticForm_same]
  · exact scale_subcell_energy_exact_indexed hU hlt

theorem thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      =
      ∑ i ∈ Finset.range
          (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range
          (canonicalTHorizon U),
          scaleCellQuadraticForm
            (scaleSubBreak U i j)
            (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  rw [thetaScaleFourMellinEnergy_eq_double_partition_sum hU]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact scale_subcell_energy_exact_indexed_or_degenerate hU

theorem sum_Ico_forward_difference (F : ℕ → ℝ) {j m : ℕ} (hjm : j ≤ m) :
    ∑ n ∈ Finset.Ico j m, (F (n + 1) - F n) = F m - F j := by
  rw [Finset.sum_Ico_eq_sub _ hjm, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

theorem scaleSubBreak_nontrivial_inner_index_le_outer_index
    {U : ℝ} {i j : ℕ}
    (h :
      scaleSubBreak U i j
        < scaleSubBreak U i (j + 1)) :
    j ≤ i := by
  have houter :
      windowBreak U i < windowBreak U (i + 1) := by
    have hbounds := scaleSubBreak_nontrivial_bounds h
    linarith
  have houterPrime := windowBreak_nontrivial_prime_bounds houter
  have hinnerPrime := scaleSubBreak_nontrivial_prime_bounds h
  have hp4le : 4 * (p (j + 1) : ℝ) ≤ (p (i + 2) : ℝ) := by
    linarith [(scaleSubBreak_bounds U i j).2, hinnerPrime.1, houterPrime.2]
  have hpjpos : 0 < (p (j + 1) : ℝ) := by
    have hp2 := two_le_p_real (j + 1)
    linarith
  have hpjlt : (p (j + 1) : ℝ) < (p (i + 2) : ℝ) := by
    nlinarith
  by_contra hji
  have hidx : i + 2 ≤ j + 1 := by omega
  have hpmono : (p (i + 2) : ℝ) ≤ (p (j + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone hidx
  linarith

theorem R_difference_eq_aT_block
    {j i : ℕ} (hji : j ≤ i) :
    R (i + 1) - R (j + 1)
      =
    ∑ n ∈ Finset.Ico (j + 1) (i + 1), aT n := by
  rw [Finset.sum_Ico_eq_sub _ (by omega : j + 1 ≤ i + 1)]
  unfold R aT
  ring

theorem aT_block_eq_innovation_block_plus_coboundary
    {j i : ℕ} (hji : j ≤ i) :
    ∑ n ∈ Finset.Ico (j + 1) (i + 1), aT n
      =
    (∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n)
      + (phiOf (i + 1) - phiOf (j + 1)) := by
  have hcongr :
      ∑ n ∈ Finset.Ico (j + 1) (i + 1), aT n
        =
      ∑ n ∈ Finset.Ico (j + 1) (i + 1),
        (innovationJ n + (phiOf (n + 1) - phiOf n)) := by
    apply Finset.sum_congr rfl
    intro n _
    exact aT_eq_innovationJ_add_coboundary n
  rw [hcongr, Finset.sum_add_distrib,
    sum_Ico_forward_difference phiOf (by omega : j + 1 ≤ i + 1)]

theorem sum_Ico_eq_sum_range_indicator
    {N a b : ℕ} (hbN : b ≤ N) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico a b, f m
      =
    ∑ m ∈ Finset.range N, if m ∈ Finset.Ico a b then f m else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hm
    have hmb : m < b := (Finset.mem_Ico.mp hm).2
    exact ⟨by omega, hm⟩
  · intro hm
    exact hm.2

theorem weighted_dynamic_innovation_pair_fubini
    (U : ℝ) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          *
        ((∑ m ∈ Finset.Ico (j + 1) (i + 1), innovationJ m)
          *
        (∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n)))
      =
    ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        innovationJ m * innovationJ n *
          (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            ∑ j ∈ Finset.range (canonicalTHorizon U),
              (if m ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
                *
              (if n ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
                *
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  classical
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  set M : ℕ := canonicalTHorizon U
  let W : ℕ → ℕ → ℝ := fun i j =>
    1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)
  let B : ℕ → ℕ → Finset ℕ := fun i j => Finset.Ico (j + 1) (i + 1)
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range M,
      W i j
          *
        ((∑ m ∈ B i j, innovationJ m)
          *
        (∑ n ∈ B i j, innovationJ n))
        =
      ∑ m ∈ Finset.range N,
        ∑ n ∈ Finset.range N,
          innovationJ m * innovationJ n *
            ((if m ∈ B i j then (1 : ℝ) else 0)
              * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
    intro i hi j _hj
    have hiN : i + 1 ≤ N := by
      rw [Finset.mem_range] at hi
      omega
    rw [sum_Ico_eq_sum_range_indicator (N := N) (a := j + 1) (b := i + 1) hiN
        innovationJ]
    change
      W i j
          *
        ((∑ m ∈ Finset.range N, if m ∈ B i j then innovationJ m else 0)
          *
        (∑ n ∈ Finset.range N, if n ∈ B i j then innovationJ n else 0))
        =
      ∑ m ∈ Finset.range N,
        ∑ n ∈ Finset.range N,
          innovationJ m * innovationJ n *
            ((if m ∈ B i j then (1 : ℝ) else 0)
              * (if n ∈ B i j then (1 : ℝ) else 0) * W i j)
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hm : m ∈ B i j <;> by_cases hn : n ∈ B i j <;> simp [hm, hn]; ring
  change
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      W i j
        *
      ((∑ m ∈ B i j, innovationJ m)
        *
      (∑ n ∈ B i j, innovationJ n)))
      =
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      innovationJ m * innovationJ n *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
          (if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j)
  rw [Finset.sum_congr rfl (fun i hi =>
    Finset.sum_congr rfl (fun j hj => hterm i hi j hj))]
  calc
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        innovationJ m * innovationJ n *
          ((if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j))
      =
    ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range N,
      ∑ j ∈ Finset.range M, ∑ n ∈ Finset.range N,
        innovationJ m * innovationJ n *
          ((if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ =
    ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range N,
      ∑ j ∈ Finset.range M, ∑ n ∈ Finset.range N,
        innovationJ m * innovationJ n *
          ((if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
        rw [Finset.sum_comm]
    _ =
    ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range N,
      ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range M,
        innovationJ m * innovationJ n *
          ((if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ =
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
        innovationJ m * innovationJ n *
          ((if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.sum_comm]
    _ =
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      innovationJ m * innovationJ n *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
          (if m ∈ B i j then (1 : ℝ) else 0)
            * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        refine Finset.sum_congr rfl (fun n _ => ?_)
        calc
          (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
              innovationJ m * innovationJ n *
                ((if m ∈ B i j then (1 : ℝ) else 0)
                  * (if n ∈ B i j then (1 : ℝ) else 0) * W i j))
            =
          ∑ i ∈ Finset.range N,
              innovationJ m * innovationJ n *
                (∑ j ∈ Finset.range M,
                  (if m ∈ B i j then (1 : ℝ) else 0)
                    * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
          _ =
          innovationJ m * innovationJ n *
            (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
              (if m ∈ B i j then (1 : ℝ) else 0)
                * (if n ∈ B i j then (1 : ℝ) else 0) * W i j) := by
              rw [Finset.mul_sum]

theorem thetaScaleFourCellConstant_eq_innovation_block_plus_explicit
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    thetaScaleFourCellConstant m j =
      (∑ n ∈ Finset.Ico j m, innovationJ n)
        + (phiOf m - phiOf j)
        - (∑ n ∈ Finset.Ico j m, (Real.log (p (n + 1)) - Real.log (p n)))
        - ((p m : ℝ) - (p j : ℝ)) := by
  have hcorr_tel :
      ∑ n ∈ Finset.Ico j m, (correctedTAtPrime (n + 1) - correctedTAtPrime n)
        = correctedTAtPrime m - correctedTAtPrime j :=
    sum_Ico_forward_difference correctedTAtPrime hjm
  have hcorr_inc :
      ∑ n ∈ Finset.Ico j m, (correctedTAtPrime (n + 1) - correctedTAtPrime n)
        =
      ∑ n ∈ Finset.Ico j m,
        (aT n - (Real.log (p (n + 1)) - Real.log (p n))) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnmem := Finset.mem_Ico.mp hn
    have hn1 : 1 ≤ n := le_trans hj hnmem.1
    exact correctedTAtPrime_increment hn1
  have haT_split :
      ∑ n ∈ Finset.Ico j m, aT n
        =
      (∑ n ∈ Finset.Ico j m, innovationJ n) + (phiOf m - phiOf j) := by
    have hcongr :
        ∑ n ∈ Finset.Ico j m, aT n
          =
        ∑ n ∈ Finset.Ico j m, (innovationJ n + (phiOf (n + 1) - phiOf n)) := by
      apply Finset.sum_congr rfl
      intro n _
      exact aT_eq_innovationJ_add_coboundary n
    rw [hcongr, Finset.sum_add_distrib, sum_Ico_forward_difference phiOf hjm]
  unfold thetaScaleFourCellConstant
  rw [← hcorr_tel, hcorr_inc, Finset.sum_sub_distrib, haT_split]
  ring

theorem thetaScaleFourCellConstant_eq_R_difference
    {i j : ℕ} :
    thetaScaleFourCellConstant (i + 1) (j + 1)
      =
        (R (i + 1) - R (j + 1))
        +
        (RChebyshevCorrection (i + 1)
          - RChebyshevCorrection (j + 1))
        -
        ((p (i + 1) : ℝ) - (p (j + 1) : ℝ)) := by
  unfold thetaScaleFourCellConstant
  rw [correctedTAtPrime_eq_R_add_RChebyshevCorrection (i + 1) (by omega),
    correctedTAtPrime_eq_R_add_RChebyshevCorrection (j + 1) (by omega)]
  ring

theorem thetaScaleFourDefectReal_eq_R_block_plus_local_correction
    {i j : ℕ} {t : ℝ}
    (htm1 : (p (i + 1) : ℝ) ≤ t)
    (htm2 : t < (p (i + 2) : ℝ))
    (htj1 : (p (j + 1) : ℝ) ≤ t / 4)
    (htj2 : t / 4 < (p (j + 2) : ℝ)) :
    thetaScaleFourDefectReal t
      =
        (R (i + 1) - R (j + 1))
        +
        ((t - (p (i + 1) : ℝ)) - (t / 4 - (p (j + 1) : ℝ)))
        +
        (RChebyshevCorrection (i + 1)
          - RChebyshevCorrection (j + 1)) := by
  rw [thetaScaleFourDefectReal_on_prime_scale_cell
    (m := i + 1) (j := j + 1)
    (hm := by omega) (hj := by omega)
    (htm1 := htm1) (htm2 := by simpa [Nat.add_assoc] using htm2)
    (htj1 := htj1) (htj2 := by simpa [Nat.add_assoc] using htj2),
    thetaScaleFourCellConstant_eq_R_difference]
  ring

/-- The explicit non-innovation correction in the complete scale-four cell constant.
Keeping it as one term prevents premature diagonalization of the quadratic form. -/
noncomputable def scaleCellExplicitCorrection (j m : ℕ) : ℝ :=
  (phiOf m - phiOf j)
    - (∑ n ∈ Finset.Ico j m, (Real.log (p (n + 1)) - Real.log (p n)))
    - ((p m : ℝ) - (p j : ℝ))

/-- The complete centered cell constant after telescoping the coboundary and isolating the
innovation block. -/
noncomputable def scaleCellCenteredConstant (j m : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico j m, innovationJ n) + scaleCellExplicitCorrection j m

noncomputable def dynamicInnovationBlock (i j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n

noncomputable def scaleCellCompleteInnovationCrossCoefficient (U : ℝ) (i j : ℕ) : ℝ :=
  (3 / 2) *
      (Real.log (scaleSubBreak U i (j + 1))
        - Real.log (scaleSubBreak U i j))
    + 2 * scaleCellExplicitCorrection (j + 1) (i + 1)
      * (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))

noncomputable def dynamicCompleteLinearKernel (U : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ j ∈ Finset.range (canonicalTHorizon U),
      (if n ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
        * scaleCellCompleteInnovationCrossCoefficient U i j

theorem scale_cell_complete_innovation_cross_coefficient
    (U : ℝ) (i j : ℕ) :
    scaleCellQuadraticForm
      (scaleSubBreak U i j)
      (scaleSubBreak U i (j + 1))
      (dynamicInnovationBlock i j + scaleCellExplicitCorrection (j + 1) (i + 1))
      =
        (dynamicInnovationBlock i j)^2
          * (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      + dynamicInnovationBlock i j
          * scaleCellCompleteInnovationCrossCoefficient U i j
      + ((9/16) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
          + (3/2) * scaleCellExplicitCorrection (j + 1) (i + 1)
              * (Real.log (scaleSubBreak U i (j + 1))
                - Real.log (scaleSubBreak U i j))
          + (scaleCellExplicitCorrection (j + 1) (i + 1))^2
              * (1 / scaleSubBreak U i j
                - 1 / scaleSubBreak U i (j + 1))) := by
  rw [scaleCellQuadraticForm_innovation_expansion]
  unfold scaleCellCompleteInnovationCrossCoefficient
  ring

theorem weighted_dynamic_innovation_linear_fubini
    (U : ℝ) (H : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n) * H i j)
      =
    ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      innovationJ n *
        (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            (if n ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
              * H i j) := by
  classical
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  set M : ℕ := canonicalTHorizon U
  let B : ℕ → ℕ → Finset ℕ := fun i j => Finset.Ico (j + 1) (i + 1)
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range M,
      (∑ n ∈ B i j, innovationJ n) * H i j
        =
      ∑ n ∈ Finset.range N,
        innovationJ n * ((if n ∈ B i j then (1 : ℝ) else 0) * H i j) := by
    intro i hi j _hj
    have hiN : i + 1 ≤ N := by
      rw [Finset.mem_range] at hi
      omega
    rw [sum_Ico_eq_sum_range_indicator (N := N) (a := j + 1) (b := i + 1) hiN
        innovationJ]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∈ Finset.Ico (j + 1) (i + 1)
    · simp [B, hn]
    · simp [B, hn]
  change
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      (∑ n ∈ B i j, innovationJ n) * H i j)
      =
    ∑ n ∈ Finset.range N,
      innovationJ n *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
          (if n ∈ B i j then (1 : ℝ) else 0) * H i j)
  rw [Finset.sum_congr rfl (fun i hi =>
    Finset.sum_congr rfl (fun j hj => hterm i hi j hj))]
  calc
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      ∑ n ∈ Finset.range N,
        innovationJ n * ((if n ∈ B i j then (1 : ℝ) else 0) * H i j))
      =
    ∑ i ∈ Finset.range N, ∑ n ∈ Finset.range N,
      ∑ j ∈ Finset.range M,
        innovationJ n * ((if n ∈ B i j then (1 : ℝ) else 0) * H i j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ =
    ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range N,
      ∑ j ∈ Finset.range M,
        innovationJ n * ((if n ∈ B i j then (1 : ℝ) else 0) * H i j) := by
        rw [Finset.sum_comm]
    _ =
    ∑ n ∈ Finset.range N,
      innovationJ n *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
          (if n ∈ B i j then (1 : ℝ) else 0) * H i j) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]

theorem weighted_dynamic_complete_innovation_linear_fubini
    (U : ℝ) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        dynamicInnovationBlock i j * scaleCellCompleteInnovationCrossCoefficient U i j)
      =
    ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      innovationJ n * dynamicCompleteLinearKernel U n := by
  simpa [dynamicInnovationBlock, dynamicCompleteLinearKernel] using
    weighted_dynamic_innovation_linear_fubini U
      (fun i j => scaleCellCompleteInnovationCrossCoefficient U i j)

noncomputable def dynamicPairKernel (U : ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ j ∈ Finset.range (canonicalTHorizon U),
      (if m ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
        *
      (if n ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
        *
      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))

noncomputable def dynamicPairwiseInnovationForm (U : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      innovationJ m * innovationJ n * dynamicPairKernel U m n

noncomputable def dynamicLinearInnovationForm (U : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    innovationJ n * dynamicCompleteLinearKernel U n

noncomputable def dynamicLocalResidualForm (U : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ j ∈ Finset.range (canonicalTHorizon U),
      ((9 / 16) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
        + (3 / 2) * scaleCellExplicitCorrection (j + 1) (i + 1)
            * (Real.log (scaleSubBreak U i (j + 1))
              - Real.log (scaleSubBreak U i j))
        + (scaleCellExplicitCorrection (j + 1) (i + 1)) ^ 2
            * (1 / scaleSubBreak U i j
              - 1 / scaleSubBreak U i (j + 1)))

theorem dynamic_pairwise_innovation_form_eq_cell_sum
    (U : ℝ) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (dynamicInnovationBlock i j) ^ 2
          * (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      =
    dynamicPairwiseInnovationForm U := by
  have h := weighted_dynamic_innovation_pair_fubini U
  simpa [dynamicPairwiseInnovationForm, dynamicPairKernel, dynamicInnovationBlock,
    pow_two, mul_assoc, mul_left_comm, mul_comm] using h

theorem dynamic_linear_innovation_form_eq_cell_sum
    (U : ℝ) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        dynamicInnovationBlock i j
          * scaleCellCompleteInnovationCrossCoefficient U i j)
      =
    dynamicLinearInnovationForm U := by
  simpa [dynamicLinearInnovationForm] using
    weighted_dynamic_complete_innovation_linear_fubini U

theorem scale_cell_complete_recomposition
    (U : ℝ) (i j : ℕ) :
    scaleCellQuadraticForm
      (scaleSubBreak U i j)
      (scaleSubBreak U i (j + 1))
      (thetaScaleFourCellConstant (i + 1) (j + 1))
      =
        (dynamicInnovationBlock i j) ^ 2
          * (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      + dynamicInnovationBlock i j
          * scaleCellCompleteInnovationCrossCoefficient U i j
      + ((9 / 16) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
          + (3 / 2) * scaleCellExplicitCorrection (j + 1) (i + 1)
              * (Real.log (scaleSubBreak U i (j + 1))
                - Real.log (scaleSubBreak U i j))
          + (scaleCellExplicitCorrection (j + 1) (i + 1)) ^ 2
              * (1 / scaleSubBreak U i j
                - 1 / scaleSubBreak U i (j + 1))) := by
  by_cases hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)
  · have hji : j ≤ i := scaleSubBreak_nontrivial_inner_index_le_outer_index hcell
    rw [thetaScaleFourCellConstant_eq_innovation_block_plus_explicit
      (j := j + 1) (m := i + 1) (by omega) (by omega)]
    have hC :
        (∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n
            + (phiOf (i + 1) - phiOf (j + 1))
            - ∑ n ∈ Finset.Ico (j + 1) (i + 1),
                (Real.log (p (n + 1)) - Real.log (p n))
            - ((p (i + 1) : ℝ) - (p (j + 1) : ℝ)))
          =
        dynamicInnovationBlock i j
          + scaleCellExplicitCorrection (j + 1) (i + 1) := by
      unfold dynamicInnovationBlock scaleCellExplicitCorrection
      ring
    rw [hC, scale_cell_complete_innovation_cross_coefficient]
  · have hstep := scaleSubBreak_step_nonneg U i j
    have heq : scaleSubBreak U i (j + 1) = scaleSubBreak U i j :=
      le_antisymm (le_of_not_gt hcell) hstep
    rw [heq, scaleCellQuadraticForm_same]
    unfold scaleCellCompleteInnovationCrossCoefficient
    rw [heq]
    ring

theorem thetaScaleFourMellinEnergy_eq_complete_recomposition
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      =
    dynamicPairwiseInnovationForm U
      + dynamicLinearInnovationForm U
      + dynamicLocalResidualForm U := by
  rw [thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum hU]
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ =>
      scale_cell_complete_recomposition U i j))]
  simp_rw [Finset.sum_add_distrib]
  rw [dynamic_pairwise_innovation_form_eq_cell_sum U,
    dynamic_linear_innovation_form_eq_cell_sum U]
  unfold dynamicLocalResidualForm
  simp_rw [Finset.sum_add_distrib]

theorem pair_indicator_rectangle_reduction
    {U : ℝ} {m n i j : ℕ}
    (hj : j ∈ Finset.range (canonicalTHorizon U)) :
    (m ∈ Finset.Ico (j + 1) (i + 1)
        ∧ n ∈ Finset.Ico (j + 1) (i + 1))
      ↔
    max m n ≤ i
      ∧ j < min (canonicalTHorizon U) (min m n) := by
  rw [Finset.mem_range] at hj
  simp only [Finset.mem_Ico]
  omega

theorem sum_range_indicator_ge_eq_sum_Ico
    (N q : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, (if q ≤ i then f i else 0))
      =
    ∑ i ∈ Finset.Ico q N, f i := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext i
    simp [Finset.mem_Ico]
    omega
  · intro i _
    rfl

theorem sum_range_indicator_lt_eq_sum_range
    {M r : ℕ} (hrM : r ≤ M) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range M, (if j < r then f j else 0))
      =
    ∑ j ∈ Finset.range r, f j := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext j
    simp
    omega
  · intro j _
    rfl

theorem dynamicPairKernel_eq_rectangular
    (U : ℝ) (m n : ℕ) :
    dynamicPairKernel U m n
      =
    ∑ i ∈ Finset.Ico (max m n) (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (min (canonicalTHorizon U) (min m n)),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
  unfold dynamicPairKernel
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  set M : ℕ := canonicalTHorizon U
  set q : ℕ := max m n
  set r : ℕ := min M (min m n)
  let W : ℕ → ℕ → ℝ :=
    fun i j => 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range M,
      (if m ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
        *
      (if n ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
        *
      W i j
        =
      (if q ≤ i then if j < r then W i j else 0 else 0) := by
    intro i _ j hj
    have hrect :
        (m ∈ Finset.Ico (j + 1) (i + 1)
            ∧ n ∈ Finset.Ico (j + 1) (i + 1))
          ↔ q ≤ i ∧ j < r := by
      simpa [q, r, M] using
        pair_indicator_rectangle_reduction
          (U := U) (m := m) (n := n) (i := i) (j := j) hj
    by_cases h : q ≤ i ∧ j < r
    · have hm : m ∈ Finset.Ico (j + 1) (i + 1) := (hrect.mpr h).1
      have hn : n ∈ Finset.Ico (j + 1) (i + 1) := (hrect.mpr h).2
      simp [hm, hn, h.1, h.2]
    · have hnot :
          ¬ (m ∈ Finset.Ico (j + 1) (i + 1)
              ∧ n ∈ Finset.Ico (j + 1) (i + 1)) := by
        intro hp
        exact h (hrect.mp hp)
      by_cases hm : m ∈ Finset.Ico (j + 1) (i + 1)
      · have hn : n ∉ Finset.Ico (j + 1) (i + 1) := by
          intro hn
          exact hnot ⟨hm, hn⟩
        by_cases hqi : q ≤ i
        · have hjr : ¬ j < r := by
            intro hjr
            exact h ⟨hqi, hjr⟩
          simp [hm, hn, hqi, hjr]
        · simp [hm, hn, hqi]
      · by_cases hqi : q ≤ i
        · have hjr : ¬ j < r := by
            intro hjr
            exact h ⟨hqi, hjr⟩
          simp [hm, hqi, hjr]
        · simp [hm, hqi]
  calc
    (∑ i ∈ Finset.range N,
      ∑ j ∈ Finset.range M,
        (if m ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
          *
        (if n ∈ Finset.Ico (j + 1) (i + 1) then (1 : ℝ) else 0)
          *
        W i j)
        =
      ∑ i ∈ Finset.range N,
        ∑ j ∈ Finset.range M,
          (if q ≤ i then if j < r then W i j else 0 else 0) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        refine Finset.sum_congr rfl (fun j hj => ?_)
        exact hterm i hi j hj
    _ =
      ∑ i ∈ Finset.range N,
        (if q ≤ i then ∑ j ∈ Finset.range r, W i j else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : q ≤ i
        · simp [hi, sum_range_indicator_lt_eq_sum_range
            (M := M) (r := r) (by simp [r]) (W i)]
        · simp [hi]
    _ =
      ∑ i ∈ Finset.Ico q N,
        ∑ j ∈ Finset.range r, W i j := by
        simpa using
          sum_range_indicator_ge_eq_sum_Ico
            N q (fun i => ∑ j ∈ Finset.range r, W i j)
    _ =
      ∑ i ∈ Finset.Ico (max m n) (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (min (canonicalTHorizon U) (min m n)),
          (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
        simp [N, M, q, r, W]

theorem dynamic_kernel_inner_telescoping
    (U : ℝ) (i r : ℕ) :
    (∑ j ∈ Finset.range r,
      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      =
    1 / scaleSubBreak U i 0 - 1 / scaleSubBreak U i r := by
  have h :=
    Finset.sum_range_sub (fun j => 1 / scaleSubBreak U i j) r
  have hneg :
      (∑ j ∈ Finset.range r,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        =
      -∑ j ∈ Finset.range r,
        (1 / scaleSubBreak U i (j + 1) - 1 / scaleSubBreak U i j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hneg, h]
  ring

theorem dynamic_kernel_inner_telescoping_left_endpoint
    {U : ℝ} (hU : Real.log 12 ≤ U) (i r : ℕ) :
    (∑ j ∈ Finset.range r,
      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      =
    1 / windowBreak U i - 1 / scaleSubBreak U i r := by
  rw [dynamic_kernel_inner_telescoping U i r, scaleSubBreak_left_eq hU i]

theorem clamped_inverse_step_eq_potential_diff
    {w : ℕ → ℝ} (hmono : Monotone w) (T : ℝ) {i N : ℕ}
    (hiN : i + 1 ≤ N) :
    1 / w i - 1 / max (w i) (min T (w (i + 1)))
      =
    (1 / w i - 1 / max (w i) (min T (w N)))
      - (1 / w (i + 1) - 1 / max (w (i + 1)) (min T (w N))) := by
  have hle_i : w i ≤ w (i + 1) := hmono (by omega)
  have hle_N : w (i + 1) ≤ w N := hmono hiN
  by_cases hTN : T ≤ w N
  · have hC : min T (w N) = T := min_eq_left hTN
    have hstep : min T (w (i + 1)) = min (min T (w N)) (w (i + 1)) := by
      rw [hC]
    rw [hstep]
    by_cases hTi : T ≤ w i
    · have hTnext : T ≤ w (i + 1) := le_trans hTi hle_i
      rw [hC, min_eq_left hTnext,
        max_eq_left hTi, max_eq_left hTnext]
      ring
    · have hiT : w i ≤ T := le_of_not_ge hTi
      by_cases hTnext : T ≤ w (i + 1)
      · rw [hC, min_eq_left hTnext,
          max_eq_right hiT, max_eq_left hTnext]
        ring
      · have hnextT : w (i + 1) ≤ T := le_of_not_ge hTnext
        rw [hC, min_eq_right hnextT, max_eq_right hle_i,
          max_eq_right hiT, max_eq_right hnextT]
        ring
  · have hNT : w N ≤ T := le_of_not_ge hTN
    have hnextT : w (i + 1) ≤ T := le_trans hle_N hNT
    have hiT : w i ≤ T := le_trans hle_i hnextT
    rw [min_eq_right hnextT, min_eq_right hNT,
      max_eq_right hle_i, max_eq_right (le_trans hle_i hle_N),
      max_eq_right hle_N]
    ring

theorem clamped_inverse_telescoping
    {w : ℕ → ℝ} (hmono : Monotone w) (T : ℝ) {q N : ℕ}
    (hqN : q ≤ N) :
    (∑ i ∈ Finset.Ico q N,
      (1 / w i - 1 / max (w i) (min T (w (i + 1)))))
      =
    1 / w q - 1 / max (w q) (min T (w N)) := by
  let A : ℕ → ℝ := fun i => 1 / w i - 1 / max (w i) (min T (w N))
  have hterm : ∀ i ∈ Finset.Ico q N,
      1 / w i - 1 / max (w i) (min T (w (i + 1)))
        = A i - A (i + 1) := by
    intro i hi
    have hiN : i + 1 ≤ N := by
      rw [Finset.mem_Ico] at hi
      omega
    simpa [A] using clamped_inverse_step_eq_potential_diff hmono T hiN
  rw [Finset.sum_congr rfl hterm]
  have hforward := sum_Ico_forward_difference A hqN
  have hback :
      ∑ i ∈ Finset.Ico q N, (A i - A (i + 1)) = A q - A N := by
    have hneg :
        ∑ i ∈ Finset.Ico q N, (A i - A (i + 1))
          =
        -∑ i ∈ Finset.Ico q N, (A (i + 1) - A i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hneg, hforward]
    ring
  rw [hback]
  have hCN : min T (w N) ≤ w N := min_le_right T (w N)
  have hAN : A N = 0 := by
    rw [show A N = 1 / w N - 1 / max (w N) (min T (w N)) by rfl,
      max_eq_left hCN]
    ring
  rw [hAN]
  ring

theorem windowBreak_clamped_inverse_telescoping
    (U T : ℝ) {q N : ℕ} (hqN : q ≤ N) :
    (∑ i ∈ Finset.Ico q N,
      (1 / windowBreak U i
        - 1 / max (windowBreak U i) (min T (windowBreak U (i + 1)))))
      =
    1 / windowBreak U q - 1 / max (windowBreak U q) (min T (windowBreak U N)) := by
  exact clamped_inverse_telescoping (w := windowBreak U)
    (monotone_nat_of_le_succ (windowBreak_step_nonneg U))
    T hqN

theorem dynamic_pair_kernel_rectangular_second_telescoping
    (U : ℝ) {q r N : ℕ} (hqN : q ≤ N) :
    (∑ i ∈ Finset.Ico q N,
      (1 / windowBreak U i - 1 / scaleSubBreak U i r))
      =
    1 / windowBreak U q
      - 1 / max (windowBreak U q)
          (min (4 * (p (r + 1) : ℝ)) (windowBreak U N)) := by
  simpa [scaleSubBreak] using
    windowBreak_clamped_inverse_telescoping
      (U := U) (T := 4 * (p (r + 1) : ℝ)) (q := q) (N := N) hqN

theorem dynamic_pair_kernel_rectangular_second_telescoping_horizon
    (U : ℝ) {q r : ℕ}
    (hqN : q ≤ canonicalTHorizon (U + Real.log 2)) :
    (∑ i ∈ Finset.Ico q (canonicalTHorizon (U + Real.log 2)),
      (1 / windowBreak U i - 1 / scaleSubBreak U i r))
      =
    1 / windowBreak U q
      - 1 / max (windowBreak U q)
          (min (4 * (p (r + 1) : ℝ)) (2 * Real.exp U)) := by
  rw [dynamic_pair_kernel_rectangular_second_telescoping U hqN,
    windowBreak_horizon_eq U]

noncomputable def dynamicPairKernelClosedForm (U : ℝ) (m n : ℕ) : ℝ :=
  let M : ℕ := canonicalTHorizon U
  let q : ℕ := max m n
  let r : ℕ := min M (min m n)
  1 / windowBreak U q
    - 1 / max (windowBreak U q)
        (min (4 * (p (r + 1) : ℝ)) (2 * Real.exp U))

noncomputable def dynamicPairwiseInnovationClosedForm (U : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n

noncomputable def dynamicPairwiseInnovationScale4SupportedForm (U : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ n ∈ (Finset.range (canonicalTHorizon (U + Real.log 2))).filter
        (fun n =>
          max (p (m + 1) : ℝ) (p (n + 1) : ℝ)
            < 4 * min (p (m + 1) : ℝ) (p (n + 1) : ℝ)),
      innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n

theorem dynamicPairKernel_eq_closedForm
    {U : ℝ} (hU : Real.log 12 ≤ U) {m n : ℕ}
    (hmN : m < canonicalTHorizon (U + Real.log 2))
    (hnN : n < canonicalTHorizon (U + Real.log 2)) :
    dynamicPairKernel U m n = dynamicPairKernelClosedForm U m n := by
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  set M : ℕ := canonicalTHorizon U
  set q : ℕ := max m n
  set r : ℕ := min M (min m n)
  have hqN : q ≤ N := by
    simp [q, N]
    omega
  calc
    dynamicPairKernel U m n
        =
      ∑ i ∈ Finset.Ico q N,
        ∑ j ∈ Finset.range r,
          (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
        simpa [N, M, q, r] using dynamicPairKernel_eq_rectangular U m n
    _ =
      ∑ i ∈ Finset.Ico q N,
        (1 / windowBreak U i - 1 / scaleSubBreak U i r) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact dynamic_kernel_inner_telescoping_left_endpoint hU i r
    _ =
      dynamicPairKernelClosedForm U m n := by
        simpa [dynamicPairKernelClosedForm, N, M, q, r] using
          dynamic_pair_kernel_rectangular_second_telescoping_horizon
            (U := U) (q := q) (r := r) hqN

theorem dynamicPairwiseInnovationForm_eq_closedForm
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    dynamicPairwiseInnovationForm U = dynamicPairwiseInnovationClosedForm U := by
  unfold dynamicPairwiseInnovationForm dynamicPairwiseInnovationClosedForm
  refine Finset.sum_congr rfl (fun m hm => ?_)
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [dynamicPairKernel_eq_closedForm hU]
  · exact Finset.mem_range.mp hm
  · exact Finset.mem_range.mp hn

theorem thetaScaleFourMellinEnergy_eq_complete_closed_recomposition
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      =
    dynamicPairwiseInnovationClosedForm U
      + dynamicLinearInnovationForm U
      + dynamicLocalResidualForm U := by
  rw [thetaScaleFourMellinEnergy_eq_complete_recomposition hU,
    dynamicPairwiseInnovationForm_eq_closedForm hU]

theorem p_succ_max_eq_max (m n : ℕ) :
    (p (max m n + 1) : ℝ)
      = max (p (m + 1) : ℝ) (p (n + 1) : ℝ) := by
  rcases le_total m n with hmn | hnm
  · have hmax : max m n = n := max_eq_right hmn
    have hp : (p (m + 1) : ℝ) ≤ (p (n + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : m + 1 ≤ n + 1)
    rw [hmax, max_eq_right hp]
  · have hmax : max m n = m := max_eq_left hnm
    have hp : (p (n + 1) : ℝ) ≤ (p (m + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : n + 1 ≤ m + 1)
    rw [hmax, max_eq_left hp]

theorem p_succ_min_eq_min (m n : ℕ) :
    (p (min m n + 1) : ℝ)
      = min (p (m + 1) : ℝ) (p (n + 1) : ℝ) := by
  rcases le_total m n with hmn | hnm
  · have hmin : min m n = m := min_eq_left hmn
    have hp : (p (m + 1) : ℝ) ≤ (p (n + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : m + 1 ≤ n + 1)
    rw [hmin, min_eq_left hp]
  · have hmin : min m n = n := min_eq_right hnm
    have hp : (p (n + 1) : ℝ) ≤ (p (m + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : n + 1 ≤ m + 1)
    rw [hmin, min_eq_right hp]

theorem inverse_clamped_difference_nonneg
    {a c : ℝ} (ha : 0 < a) :
    0 ≤ 1 / a - 1 / max a c := by
  have hbpos : 0 < max a c := lt_of_lt_of_le ha (le_max_left a c)
  have hinv : 1 / max a c ≤ 1 / a :=
    one_div_le_one_div_of_le ha (le_max_left a c)
  linarith

theorem inverse_clamped_difference_pos_lt_clamp
    {a c : ℝ} (_ha : 0 < a)
    (hpos : 0 < 1 / a - 1 / max a c) :
    a < c := by
  have hle : a ≤ max a c := le_max_left a c
  have hlt : a < max a c := by
    by_contra hnot
    have hba : max a c ≤ a := le_of_not_gt hnot
    have hb : max a c = a := le_antisymm hba hle
    rw [hb] at hpos
    linarith
  by_contra hnot
  have hc : c ≤ a := le_of_not_gt hnot
  rw [max_eq_left hc] at hlt
  exact (lt_irrefl a hlt).elim

theorem windowBreak_prime_le_of_lt_two
    {U : ℝ} {q : ℕ} (hW : windowBreak U q < 2 * Real.exp U) :
    (p (q + 1) : ℝ) ≤ windowBreak U q := by
  unfold windowBreak at *
  by_cases hp : (p (q + 1) : ℝ) ≤ 2 * Real.exp U
  · rw [min_eq_left hp]
    exact le_max_right _ _
  · have h2p : 2 * Real.exp U ≤ (p (q + 1) : ℝ) := le_of_not_ge hp
    have hmin : min (p (q + 1) : ℝ) (2 * Real.exp U) = 2 * Real.exp U :=
      min_eq_right h2p
    have hmax : max (Real.exp U) (2 * Real.exp U) = 2 * Real.exp U := by
      exact max_eq_right (by nlinarith [Real.exp_pos U])
    rw [hmin, hmax] at hW
    exact False.elim ((lt_irrefl (2 * Real.exp U)) hW)

theorem dynamicPairKernel_scale4_support
    {U : ℝ} (hU : Real.log 12 ≤ U) {m n : ℕ}
    (hmN : m < canonicalTHorizon (U + Real.log 2))
    (hnN : n < canonicalTHorizon (U + Real.log 2))
    (hK : 0 < dynamicPairKernel U m n) :
    max (p (m + 1) : ℝ) (p (n + 1) : ℝ)
      <
    4 * min (p (m + 1) : ℝ) (p (n + 1) : ℝ) := by
  set M : ℕ := canonicalTHorizon U
  set q : ℕ := max m n
  set r : ℕ := min M (min m n)
  have hclosed := dynamicPairKernel_eq_closedForm hU hmN hnN
  rw [hclosed] at hK
  have hWpos : 0 < windowBreak U q :=
    lt_of_lt_of_le (Real.exp_pos U) (windowBreak_ge U q)
  have hlt_clamp :
      windowBreak U q
        <
      min (4 * (p (r + 1) : ℝ)) (2 * Real.exp U) := by
    simpa [dynamicPairKernelClosedForm, q, r, M] using
      inverse_clamped_difference_pos_lt_clamp hWpos hK
  have hWltT : windowBreak U q < 4 * (p (r + 1) : ℝ) :=
    lt_of_lt_of_le hlt_clamp (min_le_left _ _)
  have hWltTwo : windowBreak U q < 2 * Real.exp U :=
    lt_of_lt_of_le hlt_clamp (min_le_right _ _)
  have hpqW : (p (q + 1) : ℝ) ≤ windowBreak U q :=
    windowBreak_prime_le_of_lt_two hWltTwo
  have hpqT : (p (q + 1) : ℝ) < 4 * (p (r + 1) : ℝ) :=
    lt_of_le_of_lt hpqW hWltT
  have hrmin : r ≤ min m n := by
    simp [r]
  have hprmin : (p (r + 1) : ℝ) ≤ (p (min m n + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : r + 1 ≤ min m n + 1)
  calc
    max (p (m + 1) : ℝ) (p (n + 1) : ℝ)
        = (p (q + 1) : ℝ) := by
        simp [q, p_succ_max_eq_max]
    _ < 4 * (p (r + 1) : ℝ) := hpqT
    _ ≤ 4 * (p (min m n + 1) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hprmin (by norm_num)
    _ = 4 * min (p (m + 1) : ℝ) (p (n + 1) : ℝ) := by
        rw [p_succ_min_eq_min]

theorem dynamicPairKernelClosedForm_nonneg
    (U : ℝ) (m n : ℕ) :
    0 ≤ dynamicPairKernelClosedForm U m n := by
  unfold dynamicPairKernelClosedForm
  apply inverse_clamped_difference_nonneg
  exact lt_of_lt_of_le (Real.exp_pos U) (windowBreak_ge U (max m n))

theorem dynamicPairKernel_nonneg
    {U : ℝ} (hU : Real.log 12 ≤ U) {m n : ℕ}
    (hmN : m < canonicalTHorizon (U + Real.log 2))
    (hnN : n < canonicalTHorizon (U + Real.log 2)) :
    0 ≤ dynamicPairKernel U m n := by
  rw [dynamicPairKernel_eq_closedForm hU hmN hnN]
  exact dynamicPairKernelClosedForm_nonneg U m n

theorem dynamicPairKernel_eq_zero_of_not_scale4_support
    {U : ℝ} (hU : Real.log 12 ≤ U) {m n : ℕ}
    (hmN : m < canonicalTHorizon (U + Real.log 2))
    (hnN : n < canonicalTHorizon (U + Real.log 2))
    (hnot :
      ¬ max (p (m + 1) : ℝ) (p (n + 1) : ℝ)
          < 4 * min (p (m + 1) : ℝ) (p (n + 1) : ℝ)) :
    dynamicPairKernel U m n = 0 := by
  have hnonneg := dynamicPairKernel_nonneg hU hmN hnN
  have hnotpos : ¬ 0 < dynamicPairKernel U m n := by
    intro hK
    exact hnot (dynamicPairKernel_scale4_support hU hmN hnN hK)
  exact le_antisymm (le_of_not_gt hnotpos) hnonneg

theorem dynamicPairwiseInnovationClosedForm_eq_scale4_supported
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    dynamicPairwiseInnovationClosedForm U
      =
    dynamicPairwiseInnovationScale4SupportedForm U := by
  classical
  unfold dynamicPairwiseInnovationClosedForm dynamicPairwiseInnovationScale4SupportedForm
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  by_cases hsupp :
      max (p (m + 1) : ℝ) (p (n + 1) : ℝ)
        < 4 * min (p (m + 1) : ℝ) (p (n + 1) : ℝ)
  · simp [hsupp]
  · have hmN : m < canonicalTHorizon (U + Real.log 2) := Finset.mem_range.mp hm
    have hnN : n < canonicalTHorizon (U + Real.log 2) := Finset.mem_range.mp hn
    have hzero : dynamicPairKernelClosedForm U m n = 0 := by
      rw [← dynamicPairKernel_eq_closedForm hU hmN hnN]
      exact dynamicPairKernel_eq_zero_of_not_scale4_support hU hmN hnN hsupp
    simp [hsupp, hzero]

theorem thetaScaleFourMellinEnergy_eq_complete_supported_recomposition
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      =
    dynamicPairwiseInnovationScale4SupportedForm U
      + dynamicLinearInnovationForm U
      + dynamicLocalResidualForm U := by
  rw [thetaScaleFourMellinEnergy_eq_complete_closed_recomposition hU,
    dynamicPairwiseInnovationClosedForm_eq_scale4_supported hU]

/-! ## Complete supported grammar partition of the terminal B4 form -/

noncomputable def supportedCompleteScale4Form (U : ℝ) : ℝ :=
  dynamicPairwiseInnovationScale4SupportedForm U
    + dynamicLinearInnovationForm U
    + dynamicLocalResidualForm U

noncomputable def dynamicPairwiseSupportedGrammarClassContribution
    (U : ℝ) (κ : Transform6 × Transform6) : ℝ :=
  ∑ mn ∈
    ((Finset.range (canonicalTHorizon (U + Real.log 2)) ×ˢ
      Finset.range (canonicalTHorizon (U + Real.log 2))).filter
        (fun mn =>
          max (p (mn.1 + 1) : ℝ) (p (mn.2 + 1) : ℝ)
            < 4 * min (p (mn.1 + 1) : ℝ) (p (mn.2 + 1) : ℝ))).filter
        (fun mn => canonicalGrammarPairClass mn = κ),
      innovationJ mn.1 * innovationJ mn.2 * dynamicPairKernelClosedForm U mn.1 mn.2

noncomputable def dynamicLinearGrammarClassContribution
    (U : ℝ) (κ : Transform6 × Transform6) : ℝ :=
  ∑ n ∈ (Finset.range (canonicalTHorizon (U + Real.log 2))).filter
      (fun n => canonicalGrammarPairClass (n, n) = κ),
    innovationJ n * dynamicCompleteLinearKernel U n

noncomputable def dynamicLocalResidualCellTerm (U : ℝ) (i j : ℕ) : ℝ :=
  (9 / 16) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
    + (3 / 2) * scaleCellExplicitCorrection (j + 1) (i + 1)
        * (Real.log (scaleSubBreak U i (j + 1))
          - Real.log (scaleSubBreak U i j))
    + (scaleCellExplicitCorrection (j + 1) (i + 1)) ^ 2
        * (1 / scaleSubBreak U i j
          - 1 / scaleSubBreak U i (j + 1))

noncomputable def dynamicLocalResidualGrammarClassContribution
    (U : ℝ) (κ : Transform6 × Transform6) : ℝ :=
  ∑ ij ∈
    (Finset.range (canonicalTHorizon (U + Real.log 2)) ×ˢ
      Finset.range (canonicalTHorizon U)).filter
        (fun ij => canonicalGrammarPairClass (ij.2 + 1, ij.1 + 1) = κ),
      dynamicLocalResidualCellTerm U ij.1 ij.2

noncomputable def completeSupportedGrammarClassContribution
    (U : ℝ) (κ : Transform6 × Transform6) : ℝ :=
  dynamicPairwiseSupportedGrammarClassContribution U κ
    + dynamicLinearGrammarClassContribution U κ
    + dynamicLocalResidualGrammarClassContribution U κ

theorem dynamicPairwiseInnovationScale4SupportedForm_eq_sum_grammar_pair_classes
    (U : ℝ) :
    ∑ κ : Transform6 × Transform6,
      dynamicPairwiseSupportedGrammarClassContribution U κ
      =
    dynamicPairwiseInnovationScale4SupportedForm U := by
  classical
  unfold dynamicPairwiseSupportedGrammarClassContribution
    dynamicPairwiseInnovationScale4SupportedForm
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  let supp : ℕ × ℕ → Prop := fun mn =>
    max (p (mn.1 + 1) : ℝ) (p (mn.2 + 1) : ℝ)
      < 4 * min (p (mn.1 + 1) : ℝ) (p (mn.2 + 1) : ℝ)
  let term : ℕ × ℕ → ℝ := fun mn =>
    innovationJ mn.1 * innovationJ mn.2 * dynamicPairKernelClosedForm U mn.1 mn.2
  have hfiber := Finset.sum_fiberwise
    ((Finset.range N ×ˢ Finset.range N).filter supp)
    canonicalGrammarPairClass term
  rw [hfiber]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_filter]

theorem dynamicLinearInnovationForm_eq_sum_grammar_pair_classes
    (U : ℝ) :
    ∑ κ : Transform6 × Transform6,
      dynamicLinearGrammarClassContribution U κ
      =
    dynamicLinearInnovationForm U := by
  classical
  unfold dynamicLinearGrammarClassContribution dynamicLinearInnovationForm
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  let cls : ℕ → Transform6 × Transform6 := fun n => canonicalGrammarPairClass (n, n)
  let term : ℕ → ℝ := fun n => innovationJ n * dynamicCompleteLinearKernel U n
  exact Finset.sum_fiberwise (Finset.range N) cls term

theorem dynamicLocalResidualForm_eq_sum_grammar_pair_classes
    (U : ℝ) :
    ∑ κ : Transform6 × Transform6,
      dynamicLocalResidualGrammarClassContribution U κ
      =
    dynamicLocalResidualForm U := by
  classical
  unfold dynamicLocalResidualGrammarClassContribution dynamicLocalResidualForm
    dynamicLocalResidualCellTerm
  set N : ℕ := canonicalTHorizon (U + Real.log 2)
  set M : ℕ := canonicalTHorizon U
  let cls : ℕ × ℕ → Transform6 × Transform6 :=
    fun ij => canonicalGrammarPairClass (ij.2 + 1, ij.1 + 1)
  let term : ℕ × ℕ → ℝ := fun ij =>
    (9 / 16) * (scaleSubBreak U ij.1 (ij.2 + 1) - scaleSubBreak U ij.1 ij.2)
      + (3 / 2) * scaleCellExplicitCorrection (ij.2 + 1) (ij.1 + 1)
          * (Real.log (scaleSubBreak U ij.1 (ij.2 + 1))
            - Real.log (scaleSubBreak U ij.1 ij.2))
      + (scaleCellExplicitCorrection (ij.2 + 1) (ij.1 + 1)) ^ 2
          * (1 / scaleSubBreak U ij.1 ij.2
            - 1 / scaleSubBreak U ij.1 (ij.2 + 1))
  have hfiber := Finset.sum_fiberwise (Finset.range N ×ˢ Finset.range M) cls term
  rw [hfiber, Finset.sum_product]

theorem supportedCompleteScale4Form_eq_sum_grammar_pair_classes
    (U : ℝ) :
    ∑ κ : Transform6 × Transform6,
      completeSupportedGrammarClassContribution U κ
      =
    supportedCompleteScale4Form U := by
  unfold completeSupportedGrammarClassContribution supportedCompleteScale4Form
  simp_rw [Finset.sum_add_distrib]
  rw [dynamicPairwiseInnovationScale4SupportedForm_eq_sum_grammar_pair_classes U,
    dynamicLinearInnovationForm_eq_sum_grammar_pair_classes U,
    dynamicLocalResidualForm_eq_sum_grammar_pair_classes U]

theorem thetaScaleFourMellinEnergy_eq_complete_supported_grammar_partition
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      =
    ∑ κ : Transform6 × Transform6,
      completeSupportedGrammarClassContribution U κ := by
  rw [thetaScaleFourMellinEnergy_eq_complete_supported_recomposition hU]
  simpa [supportedCompleteScale4Form] using
    (supportedCompleteScale4Form_eq_sum_grammar_pair_classes U).symm

theorem scaleCellExplicitCorrection_eq_endpoint_form
    {j m : ℕ} (hjm : j ≤ m) :
    scaleCellExplicitCorrection j m
      =
      (phiOf m - phiOf j)
        - (Real.log (p m) - Real.log (p j))
        - ((p m : ℝ) - (p j : ℝ)) := by
  unfold scaleCellExplicitCorrection
  rw [sum_Ico_forward_difference (fun n => Real.log (p n)) hjm]

theorem affine_plus_explicitCorrection_eq_local_residual
    {j m : ℕ} (hjm : j ≤ m) (t : ℝ) :
    (3/4 : ℝ) * t + scaleCellExplicitCorrection j m
      =
      ((t - (p m : ℝ)) - (t/4 - (p j : ℝ)))
        + (phiOf m - phiOf j)
        - (Real.log (p m) - Real.log (p j)) := by
  rw [scaleCellExplicitCorrection_eq_endpoint_form hjm]
  ring

theorem thetaScaleFourCellConstant_eq_centered_constant
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    thetaScaleFourCellConstant m j = scaleCellCenteredConstant j m := by
  rw [thetaScaleFourCellConstant_eq_innovation_block_plus_explicit hj hjm]
  unfold scaleCellCenteredConstant scaleCellExplicitCorrection
  ring

theorem scaleCellQuadraticForm_eq_centered_constant
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (a b : ℝ) :
    scaleCellQuadraticForm a b (thetaScaleFourCellConstant m j)
      = scaleCellQuadraticForm a b (scaleCellCenteredConstant j m) := by
  rw [thetaScaleFourCellConstant_eq_centered_constant hj hjm]

theorem thetaScaleFourDefectReal_eq_centered_cell_discrepancy
    {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) {t : ℝ}
    (htm1 : (p m : ℝ) ≤ t) (htm2 : t < (p (m + 1) : ℝ))
    (htj1 : (p j : ℝ) ≤ t / 4) (htj2 : t / 4 < (p (j + 1) : ℝ)) :
    thetaScaleFourDefectReal t =
      (3 / 4) * t + scaleCellCenteredConstant j m := by
  rw [thetaScaleFourDefectReal_on_prime_scale_cell hm hj htm1 htm2 htj1 htj2,
    thetaScaleFourCellConstant_eq_centered_constant hj hjm]

theorem thetaScaleFourDefectReal_eq_innovation_block_plus_local_residual
    {i j : ℕ} {t : ℝ}
    (hji : j ≤ i)
    (htm1 : (p (i + 1) : ℝ) ≤ t)
    (htm2 : t < (p (i + 2) : ℝ))
    (htj1 : (p (j + 1) : ℝ) ≤ t / 4)
    (htj2 : t / 4 < (p (j + 2) : ℝ)) :
    thetaScaleFourDefectReal t
      =
      (∑ n ∈ Finset.Ico (j+1) (i+1), innovationJ n)
        +
      (
        ((t - (p (i+1) : ℝ))
          - (t/4 - (p (j+1) : ℝ)))
        + (phiOf (i+1) - phiOf (j+1))
        - (Real.log (p (i+1)) - Real.log (p (j+1)))
      ) := by
  rw [thetaScaleFourDefectReal_eq_centered_cell_discrepancy
    (m := i + 1) (j := j + 1)
    (hm := by omega) (hj := by omega) (hjm := by omega)
    (htm1 := htm1) (htm2 := by simpa [Nat.add_assoc] using htm2)
    (htj1 := htj1) (htj2 := by simpa [Nat.add_assoc] using htj2)]
  unfold scaleCellCenteredConstant
  have hres :=
    affine_plus_explicitCorrection_eq_local_residual
      (j := j + 1) (m := i + 1) (by omega) t
  rw [show
      (3 / 4 : ℝ) * t
          + ((∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n)
            + scaleCellExplicitCorrection (j + 1) (i + 1))
        =
      (∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n)
          + ((3 / 4 : ℝ) * t
            + scaleCellExplicitCorrection (j + 1) (i + 1)) by
      ring, hres]

noncomputable def scaleCellLocalResidual (j m : ℕ) (t : ℝ) : ℝ :=
  ((t - (p m : ℝ)) - (t / 4 - (p j : ℝ)))
    + (phiOf m - phiOf j)
    - (Real.log (p m) - Real.log (p j))

theorem scaleCellLocalResidual_eq_affine_plus_explicitCorrection
    {j m : ℕ} (hjm : j ≤ m) (t : ℝ) :
    scaleCellLocalResidual j m t
      =
    (3 / 4 : ℝ) * t + scaleCellExplicitCorrection j m := by
  rw [affine_plus_explicitCorrection_eq_local_residual hjm t]
  rfl

theorem thetaScaleFourDefectReal_eq_dynamicInnovationBlock_add_localResidual
    {i j : ℕ} {t : ℝ}
    (hji : j ≤ i)
    (htm1 : (p (i + 1) : ℝ) ≤ t)
    (htm2 : t < (p (i + 2) : ℝ))
    (htj1 : (p (j + 1) : ℝ) ≤ t / 4)
    (htj2 : t / 4 < (p (j + 2) : ℝ)) :
    thetaScaleFourDefectReal t
      =
      dynamicInnovationBlock i j
        + scaleCellLocalResidual (j + 1) (i + 1) t := by
  rw [thetaScaleFourDefectReal_eq_innovation_block_plus_local_residual
    hji htm1 htm2 htj1 htj2]
  rfl

theorem scaleCellLocalResidual_mellin_energy_exact
    {j m : ℕ} (hjm : j ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, (scaleCellLocalResidual j m t) ^ 2 / t ^ 2)
      =
    (9 / 16) * (b - a)
      + (3 / 2) * scaleCellExplicitCorrection j m
          * (Real.log b - Real.log a)
      + (scaleCellExplicitCorrection j m) ^ 2
          * (1 / a - 1 / b) := by
  have hfun :
      (fun t : ℝ => (scaleCellLocalResidual j m t) ^ 2 / t ^ 2)
        =
      (fun t : ℝ =>
        (((3 / 4 : ℝ) * t + scaleCellExplicitCorrection j m) ^ 2) / t ^ 2) := by
    funext t
    rw [scaleCellLocalResidual_eq_affine_plus_explicitCorrection hjm t]
  rw [hfun]
  have h :=
    affine_mellin_cell_integral_exact
      (a := a) (b := b) (α := (3 / 4 : ℝ))
      (C := scaleCellExplicitCorrection j m) ha hb
  rw [h]
  ring

theorem sum_Ico_aT_eq_prime_gap_sub_log_block
    {j m : ℕ} (hjm : j ≤ m) :
    ∑ n ∈ Finset.Ico j m, aT n
      =
      ((p m : ℝ) - (p j : ℝ))
        - ∑ n ∈ Finset.Ico j m, Real.log (p n) := by
  unfold aT
  rw [Finset.sum_sub_distrib]
  have hgap :
      ∑ n ∈ Finset.Ico j m, (g n : ℝ)
        = (p m : ℝ) - (p j : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ico j m,
        (g n : ℝ) = (p (n + 1) : ℝ) - (p n : ℝ) := by
      intro n _hn
      unfold g
      norm_num
    rw [Finset.sum_congr rfl hterm,
      sum_Ico_forward_difference (fun n => (p n : ℝ)) hjm]
  rw [hgap]

theorem sum_Ico_log_succ_eq_sub_left_add_endpoint
    {j m : ℕ} (hjm : j ≤ m) :
    ∑ n ∈ Finset.Ico (j + 1) (m + 1), Real.log (p n)
      =
      (∑ n ∈ Finset.Ico j m, Real.log (p n))
        + (Real.log (p m) - Real.log (p j)) := by
  have hlogdiff :
      ∑ n ∈ Finset.Ico j m, (Real.log (p (n + 1)) - Real.log (p n))
        = Real.log (p m) - Real.log (p j) :=
    sum_Ico_forward_difference (fun n => Real.log (p n)) hjm
  have hshift :
      ∑ n ∈ Finset.Ico (j + 1) (m + 1), Real.log (p n)
        =
      ∑ n ∈ Finset.Ico j m, Real.log (p (n + 1)) := by
    simpa using
      (Finset.sum_Ico_add' (fun n => Real.log (p n)) j m 1).symm
  rw [hshift]
  calc
    ∑ n ∈ Finset.Ico j m, Real.log (p (n + 1))
        =
      ∑ n ∈ Finset.Ico j m,
        (Real.log (p n) + (Real.log (p (n + 1)) - Real.log (p n))) := by
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ =
      (∑ n ∈ Finset.Ico j m, Real.log (p n))
        + ∑ n ∈ Finset.Ico j m,
          (Real.log (p (n + 1)) - Real.log (p n)) := by
        rw [Finset.sum_add_distrib]
    _ =
      (∑ n ∈ Finset.Ico j m, Real.log (p n))
        + (Real.log (p m) - Real.log (p j)) := by
        rw [hlogdiff]

theorem scaleCellCenteredConstant_eq_neg_prime_log_block
    {j m : ℕ} (_hj : 1 ≤ j) (hjm : j ≤ m) :
    scaleCellCenteredConstant j m
      =
      - ∑ n ∈ Finset.Ico (j + 1) (m + 1), Real.log (p n) := by
  have haT_split :
      ∑ n ∈ Finset.Ico j m, innovationJ n
        =
      (∑ n ∈ Finset.Ico j m, aT n) - (phiOf m - phiOf j) := by
    have hcongr :
        ∑ n ∈ Finset.Ico j m, aT n
          =
        ∑ n ∈ Finset.Ico j m, (innovationJ n + (phiOf (n + 1) - phiOf n)) := by
      apply Finset.sum_congr rfl
      intro n _
      exact aT_eq_innovationJ_add_coboundary n
    rw [hcongr, Finset.sum_add_distrib, sum_Ico_forward_difference phiOf hjm]
    ring
  rw [scaleCellCenteredConstant, scaleCellExplicitCorrection_eq_endpoint_form hjm,
    haT_split, sum_Ico_aT_eq_prime_gap_sub_log_block hjm,
    sum_Ico_log_succ_eq_sub_left_add_endpoint hjm]
  ring_nf

theorem scaleBlockPairEnergy_eq_weighted_innovation_pair_sum
    (X : ℝ) (my mx : ℕ) :
    scaleBlockPairEnergy X my mx =
      ∑ m ∈ Finset.Ico my mx, ∑ n ∈ Finset.Ico my mx,
        innovationJ m * innovationJ n
          * max (X - max ((p (m + 1) : ℝ)) ((p (n + 1) : ℝ))) 0 := by
  unfold scaleBlockPairEnergy energyTerm
  rfl

theorem scale_block_cross_term_eq_pair_sum (x y : ℝ) :
    scaleBlockInnovationSum x * scaleBlockInnovationSum y
      =
      ∑ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
        ∑ n ∈ (Finset.range (Nat.floor y + 1)).filter (scaleBlockIndex y),
          innovationJ m * innovationJ n := by
  unfold scaleBlockInnovationSum
  rw [Finset.sum_mul_sum]

theorem scale_block_cross_term_class_partition
    {K : Type*} [DecidableEq K] [Fintype K]
    (x y : ℝ) (κ : ℕ × ℕ → K) :
    ∑ k : K,
        ∑ mn ∈
          ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
            (Finset.range (Nat.floor y + 1)).filter (scaleBlockIndex y)).filter
              (fun mn => κ mn = k),
          innovationJ mn.1 * innovationJ mn.2
      =
      scaleBlockInnovationSum x * scaleBlockInnovationSum y := by
  have hfiber := Finset.sum_fiberwise
    ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
      (Finset.range (Nat.floor y + 1)).filter (scaleBlockIndex y))
    κ (fun mn : ℕ × ℕ => innovationJ mn.1 * innovationJ mn.2)
  rw [hfiber, Finset.sum_product]
  exact (scale_block_cross_term_eq_pair_sum x y).symm

theorem centered_pairwise_energy_scale_recurrence
    (x : ℝ) (q qPrevious : ℝ)
    (hscale : q = scaleBlockInnovationSum x + qPrevious / 2) :
    q ^ 2
      =
      (∑ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
        ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
          innovationJ m * innovationJ n)
        + qPrevious ^ 2 / 4
        + scaleBlockInnovationSum x * qPrevious := by
  rw [← scale_block_innovation_square_eq_pair_sum x]
  exact normalized_scale_square_identity_v2 q (scaleBlockInnovationSum x) qPrevious hscale

theorem theta_scale_four_normalized_square_identity_v2 (t : ℝ) (ht : t ≠ 0) :
    (thetaErrorReal t / t) ^ 2
      =
      (thetaScaleFourDefectReal t / t) ^ 2
        + (2 * thetaErrorReal (t / 4) / t) ^ 2 / 4
        + (thetaScaleFourDefectReal t / t) * (2 * thetaErrorReal (t / 4) / t) := by
  have hscale :
      thetaErrorReal t / t =
        thetaScaleFourDefectReal t / t + (2 * thetaErrorReal (t / 4) / t) / 2 := by
    rw [thetaErrorReal_eq_scaleFourDefect_add_previous t]
    field_simp [ht]
  exact normalized_scale_square_identity_v2
    (thetaErrorReal t / t)
    (thetaScaleFourDefectReal t / t)
    (2 * thetaErrorReal (t / 4) / t)
    hscale

theorem theta_scale_four_global_signed_cross_identity
    {U : ℝ} (hU : Real.log 4 ≤ U) :
    (∫ t in Real.exp U..(2 * Real.exp U),
        (thetaScaleFourDefectReal t / t) * (2 * thetaErrorReal (t / 4) / t))
      =
      thetaMellinLocalEnergy U
        - thetaScaleFourMellinEnergy U
        - (1 / 4) * thetaMellinLocalEnergy (U - Real.log 4) := by
  have hU0 : (0 : ℝ) ≤ U := le_trans (Real.log_nonneg (by norm_num)) hU
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  let E : ℝ → ℝ := fun t => (thetaErrorReal t / t) ^ 2
  let D : ℝ → ℝ := fun t => (thetaScaleFourDefectReal t / t) ^ 2
  let P : ℝ → ℝ := fun t => (2 * thetaErrorReal (t / 4) / t) ^ 2 / 4
  let X : ℝ → ℝ :=
    fun t => (thetaScaleFourDefectReal t / t) * (2 * thetaErrorReal (t / 4) / t)
  have hE : IntervalIntegrable E MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := by
    simpa [E, div_pow] using thetaErrorReal_intervalIntegrable hU0
  have hD : IntervalIntegrable D MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := by
    simpa [D, div_pow] using thetaScaleFourDefectReal_intervalIntegrable hU
  have hPraw :
      IntervalIntegrable (fun t => (thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
        MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
    thetaErrorReal_shift_intervalIntegrable hU
  have hPeq : Set.EqOn P (fun t => (thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
      (Set.uIoc (Real.exp U) (2 * Real.exp U)) := by
    intro t ht
    simp [P]
    ring
  have hP : IntervalIntegrable P MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
    (IntervalIntegrable.congr (a := Real.exp U) (b := 2 * Real.exp U)
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (f := fun t => (thetaErrorReal (t / 4)) ^ 2 / t ^ 2) (g := P)
      (by
        intro t ht
        exact (hPeq ht).symm)) hPraw
  have hXeq : Set.EqOn X (fun t => E t - D t - P t)
      (Set.uIoc (Real.exp U) (2 * Real.exp U)) := by
    intro t ht
    have htIoc : t ∈ Set.Ioc (Real.exp U) (2 * Real.exp U) := by
      simpa [Set.uIoc_of_le hab] using ht
    have htpos : 0 < t := lt_trans (Real.exp_pos U) htIoc.1
    have hsq := theta_scale_four_normalized_square_identity_v2 t (ne_of_gt htpos)
    simp [E, D, P, X] at hsq ⊢
    linarith
  have hX : IntervalIntegrable X MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
    (IntervalIntegrable.congr (a := Real.exp U) (b := 2 * Real.exp U)
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (f := fun t => E t - D t - P t) (g := X)
      (by
        intro t ht
        exact (hXeq ht).symm)) ((hE.sub hD).sub hP)
  have hXint :
      (∫ t in Real.exp U..(2 * Real.exp U), X t)
        =
        (∫ t in Real.exp U..(2 * Real.exp U), E t)
          - (∫ t in Real.exp U..(2 * Real.exp U), D t)
          - ∫ t in Real.exp U..(2 * Real.exp U), P t := by
    rw [← intervalIntegral.integral_sub hE hD,
      ← intervalIntegral.integral_sub (hE.sub hD) hP]
    apply intervalIntegral.integral_congr_Ioc_of_le hab
    intro t ht
    exact hXeq (by simpa [Set.uIoc_of_le hab] using ht)
  have hPint :
      (∫ t in Real.exp U..(2 * Real.exp U), P t)
        = (1 / 4) * thetaMellinLocalEnergy (U - Real.log 4) := by
    have hPcongr :
        (∫ t in Real.exp U..(2 * Real.exp U), P t)
          =
          ∫ t in Real.exp U..(2 * Real.exp U),
            (thetaErrorReal (t / 4)) ^ 2 / t ^ 2 := by
      apply intervalIntegral.integral_congr_Ioc_of_le hab
      intro t ht
      exact hPeq (by simpa [Set.uIoc_of_le hab] using ht)
    rw [hPcongr, thetaErrorReal_shift_integral_eq_quarter_mellin]
  calc
    (∫ t in Real.exp U..(2 * Real.exp U),
        (thetaScaleFourDefectReal t / t) * (2 * thetaErrorReal (t / 4) / t))
        = ∫ t in Real.exp U..(2 * Real.exp U), X t := rfl
    _ = (∫ t in Real.exp U..(2 * Real.exp U), E t)
          - (∫ t in Real.exp U..(2 * Real.exp U), D t)
          - ∫ t in Real.exp U..(2 * Real.exp U), P t := hXint
    _ = thetaMellinLocalEnergy U
          - thetaScaleFourMellinEnergy U
          - (1 / 4) * thetaMellinLocalEnergy (U - Real.log 4) := by
        rw [hPint]
        simp [E, D, thetaMellinLocalEnergy, thetaScaleFourMellinEnergy, div_pow]

theorem scale_block_cross_term_reindexed_pair_sum (x : ℝ) :
    scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4)
      =
      ∑ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
        ∑ n ∈ (Finset.range (Nat.floor (x / 4) + 1)).filter (scaleBlockIndex (x / 4)),
          innovationJ m * innovationJ n := by
  exact scale_block_cross_term_eq_pair_sum x (x / 4)

theorem scale_block_cross_term_reindexed_class_partition
    {K : Type*} [DecidableEq K] [Fintype K]
    (x : ℝ) (κ : ℕ × ℕ → K) :
    ∑ k : K,
        ∑ mn ∈
          ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
            (Finset.range (Nat.floor (x / 4) + 1)).filter
              (scaleBlockIndex (x / 4))).filter
              (fun mn => κ mn = k),
          innovationJ mn.1 * innovationJ mn.2
      =
      scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4) := by
  exact scale_block_cross_term_class_partition x (x / 4) κ

theorem innovationJ_pair_explicit_expansion
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (τm : Transform6) (km : ℤ) (τn : Transform6) (kn : ℤ),
      transformOf (p m % 6) (p (m + 1) % 6) = τm ∧
      transformOf (p n % 6) (p (n + 1) % 6) = τn ∧
      innovationJ m * innovationJ n =
        36 * (km : ℝ) * (kn : ℝ)
          + 18 * (km : ℝ)
              * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          + 18 * (kn : ℝ)
              * (grammarCrossV2 (p m % 6) (p (m + 1) % 6) : ℝ)
          + 9
              * (grammarCrossV2 (p m % 6) (p (m + 1) % 6) : ℝ)
              * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          - 6 * (km : ℝ) * Real.log (p n)
          - 6 * (kn : ℝ) * Real.log (p m)
          - 3
              * (grammarCrossV2 (p m % 6) (p (m + 1) % 6) : ℝ)
              * Real.log (p n)
          - 3
              * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
              * Real.log (p m)
          + Real.log (p m) * Real.log (p n) := by
  obtain ⟨τm, km, hτm, hJm⟩ := innovationJ_eq_explicit_form hm
  obtain ⟨τn, kn, hτn, hJn⟩ := innovationJ_eq_explicit_form hn
  refine ⟨τm, km, τn, kn, hτm, hτn, ?_⟩
  rw [hJm, hJn]
  ring

theorem scale_block_cross_term_reindexed_pairwise_explicit_exists
    (x : ℝ)
    (hx : ∀ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x), 2 ≤ m)
    (hx4 : ∀ n ∈ (Finset.range (Nat.floor (x / 4) + 1)).filter
        (scaleBlockIndex (x / 4)), 2 ≤ n) :
    ∃ pairTerm : ℕ → ℕ → ℝ,
      (∀ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
        ∀ n ∈ (Finset.range (Nat.floor (x / 4) + 1)).filter
            (scaleBlockIndex (x / 4)),
          ∃ (τm : Transform6) (km : ℤ) (τn : Transform6) (kn : ℤ),
            transformOf (p m % 6) (p (m + 1) % 6) = τm ∧
            transformOf (p n % 6) (p (n + 1) % 6) = τn ∧
            pairTerm m n =
              36 * (km : ℝ) * (kn : ℝ)
                + 18 * (km : ℝ)
                    * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
                + 18 * (kn : ℝ)
                    * (grammarCrossV2 (p m % 6) (p (m + 1) % 6) : ℝ)
                + 9
                    * (grammarCrossV2 (p m % 6) (p (m + 1) % 6) : ℝ)
                    * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
                - 6 * (km : ℝ) * Real.log (p n)
                - 6 * (kn : ℝ) * Real.log (p m)
                - 3
                    * (grammarCrossV2 (p m % 6) (p (m + 1) % 6) : ℝ)
                    * Real.log (p n)
                - 3
                    * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
                    * Real.log (p m)
                + Real.log (p m) * Real.log (p n))
        ∧
      scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4)
        =
        ∑ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
          ∑ n ∈ (Finset.range (Nat.floor (x / 4) + 1)).filter
              (scaleBlockIndex (x / 4)),
            pairTerm m n := by
  refine ⟨fun m n => innovationJ m * innovationJ n, ?_, ?_⟩
  · intro m hm n hn
    exact innovationJ_pair_explicit_expansion (hx m hm) (hx4 n hn)
  · exact scale_block_cross_term_reindexed_pair_sum x

theorem scaleBlockInnovationSum_eq_cumulative_sub_boundary
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary : ℝ, |boundary| ≤ 1 ∧
      scaleBlockInnovationSum x =
        fullATCumulative x - fullATCumulative (x / 4) - boundary := by
  obtain ⟨boundary, hboundary, hsum⟩ :=
    scale_block_aT_eq_innovation_sum_add_boundary x hx0
  refine ⟨boundary, hboundary, ?_⟩
  rw [hsum]
  unfold scaleBlockInnovationSum
  ring_nf

theorem scaleBlockInnovationProduct_eq_cumulative_endpoint_product
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary boundaryPrevious : ℝ,
      |boundary| ≤ 1 ∧ |boundaryPrevious| ≤ 1 ∧
      scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4)
        =
        (fullATCumulative x - fullATCumulative (x / 4) - boundary)
          * (fullATCumulative (x / 4) - fullATCumulative (x / 16) - boundaryPrevious) := by
  have hx40 : 0 ≤ x / 4 := by linarith
  obtain ⟨boundary, hboundary, hx⟩ :=
    scaleBlockInnovationSum_eq_cumulative_sub_boundary x hx0
  obtain ⟨boundaryPrevious, hboundaryPrevious, hx4⟩ :=
    scaleBlockInnovationSum_eq_cumulative_sub_boundary (x / 4) hx40
  refine ⟨boundary, boundaryPrevious, hboundary, hboundaryPrevious, ?_⟩
  rw [hx, hx4]
  ring

theorem scale_four_endpoint_cross_polarization
    (A B C : ℝ) :
    2 * ((A - B) * (B - C))
      = (A - C) ^ 2 - (A - B) ^ 2 - (B - C) ^ 2 := by
  ring

theorem scale_four_endpoint_product_with_boundaries
    (A B C boundary boundaryPrevious : ℝ) :
    (A - B - boundary) * (B - C - boundaryPrevious)
      =
      (A - B) * (B - C)
        - boundaryPrevious * (A - B)
        - boundary * (B - C)
        + boundary * boundaryPrevious := by
  ring

theorem scale_four_endpoint_boundary_abs_bounds
    {A B C boundary boundaryPrevious : ℝ}
    (hboundary : |boundary| ≤ 1) (hboundaryPrevious : |boundaryPrevious| ≤ 1) :
    |boundaryPrevious * (A - B)| ≤ |A - B|
      ∧ |boundary * (B - C)| ≤ |B - C|
      ∧ |boundary * boundaryPrevious| ≤ 1 := by
  constructor
  · rw [abs_mul]
    calc
      |boundaryPrevious| * |A - B| ≤ 1 * |A - B| :=
        mul_le_mul_of_nonneg_right hboundaryPrevious (abs_nonneg _)
      _ = |A - B| := by ring
  constructor
  · rw [abs_mul]
    calc
      |boundary| * |B - C| ≤ 1 * |B - C| :=
        mul_le_mul_of_nonneg_right hboundary (abs_nonneg _)
      _ = |B - C| := by ring
  · rw [abs_mul]
    calc
      |boundary| * |boundaryPrevious| ≤ 1 * 1 :=
        mul_le_mul hboundary hboundaryPrevious (abs_nonneg _) (by norm_num)
      _ = 1 := by ring

theorem boundary_linear_abs_le_quadratic
    {boundary z : ℝ} (hboundary : |boundary| ≤ 1) :
    |boundary * z| ≤ (z ^ 2 + 1) / 2 := by
  have hlin : |boundary * z| ≤ |z| := by
    rw [abs_mul]
    calc
      |boundary| * |z| ≤ 1 * |z| :=
        mul_le_mul_of_nonneg_right hboundary (abs_nonneg _)
      _ = |z| := by ring
  have hquad : |z| ≤ (z ^ 2 + 1) / 2 := by
    have hsq := sq_nonneg (|z| - 1)
    nlinarith [sq_abs z, abs_nonneg z]
  exact le_trans hlin hquad

theorem gramWindowWeight_mul_boundary_linear_abs_le_quadratic
    (U : ℝ) (j : ℕ) {boundary z : ℝ} (hboundary : |boundary| ≤ 1) :
    gramWindowWeight 2 (U + Real.log 2) j * |boundary * z|
      ≤ gramWindowWeight 2 (U + Real.log 2) j * ((z ^ 2 + 1) / 2) :=
  mul_le_mul_of_nonneg_left
    (boundary_linear_abs_le_quadratic hboundary)
    (gramWindowWeight_nonneg (by norm_num : (1 : ℝ) ≤ 2) (U + Real.log 2) j)

theorem normalized_weighted_boundary_linear_abs_le_half_square_add_half_mass
    (U : ℝ) (N : ℕ) (boundary z : ℕ → ℝ)
    (hboundary : ∀ j ∈ Finset.range N, |boundary j| ≤ 1) :
    Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range N,
          gramWindowWeight 2 (U + Real.log 2) j * |boundary j * z j|)
      ≤
      (1 / 2) *
          (Real.exp (-2 * (U + Real.log 2)) *
            (∑ j ∈ Finset.range N,
              gramWindowWeight 2 (U + Real.log 2) j * (z j) ^ 2))
        + (1 / 2) *
          (Real.exp (-2 * (U + Real.log 2)) *
            (∑ j ∈ Finset.range N,
              gramWindowWeight 2 (U + Real.log 2) j)) := by
  set V : ℝ := U + Real.log 2
  have hsum :
      (∑ j ∈ Finset.range N,
          gramWindowWeight 2 V j * |boundary j * z j|)
        ≤
        ∑ j ∈ Finset.range N,
          gramWindowWeight 2 V j * (((z j) ^ 2 + 1) / 2) := by
    apply Finset.sum_le_sum
    intro j hj
    simpa [V] using
      gramWindowWeight_mul_boundary_linear_abs_le_quadratic
        U j (hboundary j hj)
  calc
    Real.exp (-2 * V) *
        (∑ j ∈ Finset.range N,
          gramWindowWeight 2 V j * |boundary j * z j|)
        ≤
        Real.exp (-2 * V) *
          (∑ j ∈ Finset.range N,
            gramWindowWeight 2 V j * (((z j) ^ 2 + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ =
      (1 / 2) *
          (Real.exp (-2 * V) *
            (∑ j ∈ Finset.range N,
              gramWindowWeight 2 V j * (z j) ^ 2))
        + (1 / 2) *
          (Real.exp (-2 * V) *
            (∑ j ∈ Finset.range N,
              gramWindowWeight 2 V j)) := by
        simp_rw [show ∀ j,
          gramWindowWeight 2 V j * (((z j) ^ 2 + 1) / 2)
            =
          (1 / 2) * (gramWindowWeight 2 V j * (z j) ^ 2)
            + (1 / 2) * gramWindowWeight 2 V j by
          intro j
          ring]
        rw [Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring_nf

theorem boundary_linear_terms_absorbed_scale4
    (U : ℝ) (K4 : ℕ → ℕ) (boundaryPrevious : ℕ → ℝ)
    (hboundaryPrevious :
      ∀ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        |boundaryPrevious j| ≤ 1) :
    Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            |boundaryPrevious j * (R (j + 1) - R (K4 j))|)
      ≤
      (1 / 2) *
          (Real.exp (-2 * (U + Real.log 2)) *
            (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              gramWindowWeight 2 (U + Real.log 2) j *
                (R (j + 1) - R (K4 j)) ^ 2))
        + (1 / 2) *
          (Real.exp (-2 * (U + Real.log 2)) *
            (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              gramWindowWeight 2 (U + Real.log 2) j)) := by
  exact normalized_weighted_boundary_linear_abs_le_half_square_add_half_mass
    U (canonicalTHorizon (U + Real.log 2)) boundaryPrevious
    (fun j => R (j + 1) - R (K4 j)) hboundaryPrevious

theorem boundary_linear_terms_absorbed_scale4_previous
    (U : ℝ) (K4 K16 : ℕ → ℕ) (boundary : ℕ → ℝ)
    (hboundary :
      ∀ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        |boundary j| ≤ 1) :
    Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            |boundary j * (R (K4 j) - R (K16 j))|)
      ≤
      (1 / 2) *
          (Real.exp (-2 * (U + Real.log 2)) *
            (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              gramWindowWeight 2 (U + Real.log 2) j *
                (R (K4 j) - R (K16 j)) ^ 2))
        + (1 / 2) *
          (Real.exp (-2 * (U + Real.log 2)) *
            (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              gramWindowWeight 2 (U + Real.log 2) j)) := by
  exact normalized_weighted_boundary_linear_abs_le_half_square_add_half_mass
    U (canonicalTHorizon (U + Real.log 2)) boundary
    (fun j => R (K4 j) - R (K16 j)) hboundary

theorem normalized_weighted_boundary_product_abs_le_mass
    (U : ℝ) (N : ℕ) (boundary boundaryPrevious : ℕ → ℝ)
    (hboundary : ∀ j ∈ Finset.range N, |boundary j| ≤ 1)
    (hboundaryPrevious : ∀ j ∈ Finset.range N, |boundaryPrevious j| ≤ 1) :
    Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range N,
          gramWindowWeight 2 (U + Real.log 2) j *
            |boundary j * boundaryPrevious j|)
      ≤
      Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range N,
          gramWindowWeight 2 (U + Real.log 2) j) := by
  set V : ℝ := U + Real.log 2
  have hsum :
      (∑ j ∈ Finset.range N,
          gramWindowWeight 2 V j * |boundary j * boundaryPrevious j|)
        ≤
        ∑ j ∈ Finset.range N,
          gramWindowWeight 2 V j := by
    apply Finset.sum_le_sum
    intro j hj
    have hprod : |boundary j * boundaryPrevious j| ≤ 1 := by
      rw [abs_mul]
      calc
        |boundary j| * |boundaryPrevious j| ≤ 1 * 1 :=
          mul_le_mul (hboundary j hj) (hboundaryPrevious j hj)
            (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    calc
      gramWindowWeight 2 V j * |boundary j * boundaryPrevious j|
          ≤ gramWindowWeight 2 V j * 1 :=
            mul_le_mul_of_nonneg_left hprod
              (gramWindowWeight_nonneg (by norm_num : (1 : ℝ) ≤ 2) V j)
      _ = gramWindowWeight 2 V j := by ring
  exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

theorem scaleBlockInnovationProduct_eq_polarized_cumulative_with_boundaries
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary boundaryPrevious : ℝ,
      |boundary| ≤ 1 ∧ |boundaryPrevious| ≤ 1 ∧
      scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4)
        =
        (1 / 2) *
          ((fullATCumulative x - fullATCumulative (x / 16)) ^ 2
            - (fullATCumulative x - fullATCumulative (x / 4)) ^ 2
            - (fullATCumulative (x / 4) - fullATCumulative (x / 16)) ^ 2)
          - boundaryPrevious * (fullATCumulative x - fullATCumulative (x / 4))
          - boundary * (fullATCumulative (x / 4) - fullATCumulative (x / 16))
          + boundary * boundaryPrevious := by
  obtain ⟨boundary, boundaryPrevious, hboundary, hboundaryPrevious, hprod⟩ :=
    scaleBlockInnovationProduct_eq_cumulative_endpoint_product x hx0
  refine ⟨boundary, boundaryPrevious, hboundary, hboundaryPrevious, ?_⟩
  rw [hprod]
  ring

theorem weighted_scale_four_endpoint_cross_polarization
    (X : ℝ) (N : ℕ) (A B C : ℕ → ℝ) :
    2 * (∑ j ∈ Finset.range N,
        gramWeight X j * ((A j - B j) * (B j - C j)))
      =
      (∑ j ∈ Finset.range N, gramWeight X j * (A j - C j) ^ 2)
        - (∑ j ∈ Finset.range N, gramWeight X j * (A j - B j) ^ 2)
        - (∑ j ∈ Finset.range N, gramWeight X j * (B j - C j) ^ 2) := by
  rw [Finset.mul_sum]
  calc
    (∑ j ∈ Finset.range N, 2 * (gramWeight X j * ((A j - B j) * (B j - C j))))
        =
        ∑ j ∈ Finset.range N,
          gramWeight X j *
            ((A j - C j) ^ 2 - (A j - B j) ^ 2 - (B j - C j) ^ 2) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ =
      (∑ j ∈ Finset.range N, gramWeight X j * (A j - C j) ^ 2)
        - (∑ j ∈ Finset.range N, gramWeight X j * (A j - B j) ^ 2)
        - (∑ j ∈ Finset.range N, gramWeight X j * (B j - C j) ^ 2) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

theorem VTkernel_cross_polarization
    (a b c : ℕ → ℝ) (X : ℝ) (N : ℕ)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    2 * (∑ j ∈ Finset.range N,
        gramWeight X j *
          (((∑ m ∈ Finset.range (j + 1), a m)
              - (∑ m ∈ Finset.range (j + 1), b m))
            *
            ((∑ m ∈ Finset.range (j + 1), b m)
              - (∑ m ∈ Finset.range (j + 1), c m))))
      =
      VTkernel (fun m => a m - c m) X N
        - VTkernel (fun m => a m - b m) X N
        - VTkernel (fun m => b m - c m) X N := by
  rw [VTkernel_eq_sum_weighted_cumulative_sq (fun m => a m - c m) X N hX,
    VTkernel_eq_sum_weighted_cumulative_sq (fun m => a m - b m) X N hX,
    VTkernel_eq_sum_weighted_cumulative_sq (fun m => b m - c m) X N hX]
  simp_rw [Finset.sum_sub_distrib]
  exact weighted_scale_four_endpoint_cross_polarization X N
    (fun j => ∑ m ∈ Finset.range (j + 1), a m)
    (fun j => ∑ m ∈ Finset.range (j + 1), b m)
    (fun j => ∑ m ∈ Finset.range (j + 1), c m)

theorem weighted_cross_term_VTkernel_identity
    (a b c : ℕ → ℝ) (X : ℝ) (N : ℕ)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    (∑ j ∈ Finset.range N,
        gramWeight X j *
          (((∑ m ∈ Finset.range (j + 1), a m)
              - (∑ m ∈ Finset.range (j + 1), b m))
            *
            ((∑ m ∈ Finset.range (j + 1), b m)
              - (∑ m ∈ Finset.range (j + 1), c m))))
      =
      (1 / 2) *
        (VTkernel (fun m => a m - c m) X N
          - VTkernel (fun m => a m - b m) X N
          - VTkernel (fun m => b m - c m) X N) := by
  have h := VTkernel_cross_polarization a b c X N hX
  linarith

theorem weighted_cross_term_gramWindow_identity
    (a b c : ℕ → ℝ) (U : ℝ) :
    (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        gramWindowWeight 2 (U + Real.log 2) j *
          (((∑ m ∈ Finset.range (j + 1), a m)
              - (∑ m ∈ Finset.range (j + 1), b m))
            *
            ((∑ m ∈ Finset.range (j + 1), b m)
              - (∑ m ∈ Finset.range (j + 1), c m))))
      =
      (1 / 2) *
        ((VTkernel (fun m => a m - c m) (Real.exp (U + Real.log 2))
            (canonicalTHorizon (U + Real.log 2))
          - VTkernel (fun m => a m - b m) (Real.exp (U + Real.log 2))
            (canonicalTHorizon (U + Real.log 2))
          - VTkernel (fun m => b m - c m) (Real.exp (U + Real.log 2))
            (canonicalTHorizon (U + Real.log 2)))
          -
          (VTkernel (fun m => a m - c m) (Real.exp (U + Real.log 2) / 2)
              (canonicalTHorizon (U + Real.log 2))
            - VTkernel (fun m => a m - b m) (Real.exp (U + Real.log 2) / 2)
              (canonicalTHorizon (U + Real.log 2))
            - VTkernel (fun m => b m - c m) (Real.exp (U + Real.log 2) / 2)
              (canonicalTHorizon (U + Real.log 2)))) := by
  set V : ℝ := U + Real.log 2
  set N : ℕ := canonicalTHorizon V
  let T : ℕ → ℝ := fun j =>
    (((∑ m ∈ Finset.range (j + 1), a m)
        - (∑ m ∈ Finset.range (j + 1), b m))
      *
      ((∑ m ∈ Finset.range (j + 1), b m)
        - (∑ m ∈ Finset.range (j + 1), c m)))
  have hhigh : Real.exp V ≤ (p (N + 1) : ℝ) := by
    simpa [N] using canonicalTHorizon_dominates V
  have hlow : Real.exp V / 2 ≤ (p (N + 1) : ℝ) := by
    simpa [N] using canonicalTHorizon_dominates_div (by norm_num : (1 : ℝ) ≤ 2) V
  have hH := weighted_cross_term_VTkernel_identity a b c (Real.exp V) N hhigh
  have hL := weighted_cross_term_VTkernel_identity a b c (Real.exp V / 2) N hlow
  have hsum :
      (∑ j ∈ Finset.range N, gramWindowWeight 2 V j * T j)
        =
      (∑ j ∈ Finset.range N, gramWeight (Real.exp V) j * T j)
        - ∑ j ∈ Finset.range N, gramWeight (Real.exp V / 2) j * T j := by
    unfold gramWindowWeight T
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  change (∑ j ∈ Finset.range N, gramWindowWeight 2 V j * T j)
      =
      (1 / 2) *
        ((VTkernel (fun m => a m - c m) (Real.exp V) N
          - VTkernel (fun m => a m - b m) (Real.exp V) N
          - VTkernel (fun m => b m - c m) (Real.exp V) N)
          -
          (VTkernel (fun m => a m - c m) (Real.exp V / 2) N
            - VTkernel (fun m => a m - b m) (Real.exp V / 2) N
            - VTkernel (fun m => b m - c m) (Real.exp V / 2) N))
  rw [hsum, hH, hL]
  ring

theorem m49_exp_neg_two_shift_eq (U : ℝ) :
    Real.exp (-2 * (U + Real.log 2)) = (1 / 4) * Real.exp (-2 * U) := by
  have hpow : Real.exp (2 * Real.log 2) = (4 : ℝ) := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [show -2 * (U + Real.log 2) = -2 * U + -(2 * Real.log 2) by ring,
    Real.exp_add, Real.exp_neg, hpow]
  ring

theorem weighted_cross_term_gramWindow_identity_normalized
    (a b c : ℕ → ℝ) (U : ℝ) :
    Real.exp (-2 * (U + Real.log 2)) *
      (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        gramWindowWeight 2 (U + Real.log 2) j *
          (((∑ m ∈ Finset.range (j + 1), a m)
              - (∑ m ∈ Finset.range (j + 1), b m))
            *
            ((∑ m ∈ Finset.range (j + 1), b m)
              - (∑ m ∈ Finset.range (j + 1), c m))))
      =
      ((1 / 4) * Real.exp (-2 * U)) *
        ((1 / 2) *
          ((VTkernel (fun m => a m - c m) (Real.exp (U + Real.log 2))
              (canonicalTHorizon (U + Real.log 2))
            - VTkernel (fun m => a m - b m) (Real.exp (U + Real.log 2))
              (canonicalTHorizon (U + Real.log 2))
            - VTkernel (fun m => b m - c m) (Real.exp (U + Real.log 2))
              (canonicalTHorizon (U + Real.log 2)))
            -
            (VTkernel (fun m => a m - c m) (Real.exp (U + Real.log 2) / 2)
                (canonicalTHorizon (U + Real.log 2))
              - VTkernel (fun m => a m - b m) (Real.exp (U + Real.log 2) / 2)
                (canonicalTHorizon (U + Real.log 2))
              - VTkernel (fun m => b m - c m) (Real.exp (U + Real.log 2) / 2)
                (canonicalTHorizon (U + Real.log 2))))) := by
  rw [weighted_cross_term_gramWindow_identity a b c U, m49_exp_neg_two_shift_eq U]

theorem normalized_gramWindowWeight_sum_shift_le_exp_neg (U : ℝ) :
    Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j)
      ≤ Real.exp (-U) := by
  set V : ℝ := U + Real.log 2
  have hsum : (∑ j ∈ Finset.range (canonicalTHorizon V), gramWindowWeight 2 V j)
      ≤ Real.exp V :=
    gramWindowWeight_sum_le_exp (by norm_num : (1 : ℝ) ≤ 2) V
  have hstep :
      Real.exp (-2 * V) *
          (∑ j ∈ Finset.range (canonicalTHorizon V), gramWindowWeight 2 V j)
        ≤ Real.exp (-2 * V) * Real.exp V :=
    mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
  have heq : Real.exp (-2 * V) * Real.exp V = Real.exp (-V) := by
    rw [← Real.exp_add]
    ring_nf
  have hV : Real.exp (-V) ≤ Real.exp (-U) := by
    apply Real.exp_le_exp.mpr
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [V]
    linarith
  exact le_trans hstep (by rw [heq]; exact hV)

theorem normalized_gramWindowWeight_sum_shift_subexponential :
    Subexponential (fun U =>
      Real.exp (-2 * (U + Real.log 2)) *
        (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j)) := by
  apply subexponential_of_nonpos_rate _ 1 (-1) (by norm_num) (by norm_num)
  intro U hU
  have h := normalized_gramWindowWeight_sum_shift_le_exp_neg U
  simpa [show (-1 : ℝ) * U = -U by ring] using h

theorem scaleBlockPairEnergy_eq_VTkernel_sub_rest
    (X : ℝ) (my mx N : ℕ) (hmxN : mx ≤ N) :
    scaleBlockPairEnergy X my mx
      =
      VTkernel innovationJ X N
        - ∑ mn ∈ (Finset.range N ×ˢ Finset.range N) \ (Finset.Ico my mx ×ˢ Finset.Ico my mx),
            energyTerm innovationJ X mn.1 mn.2 := by
  have h := VTkernel_eq_scaleBlockPairEnergy_add_rest X my mx N hmxN
  linarith

theorem zero_reconstructed_scale_block_pair_energy_eq_VTkernel_sub_rest
    (X : ℝ) (my mx N : ℕ) (hmxN : mx ≤ N) :
    scaleBlockPairEnergyFrom zerosPrimePosition zerosPrimeGap X my mx
      =
      VTkernel innovationJ X N
        - ∑ mn ∈ (Finset.range N ×ˢ Finset.range N) \ (Finset.Ico my mx ×ˢ Finset.Ico my mx),
            energyTerm innovationJ X mn.1 mn.2 := by
  rw [zero_reconstructed_scale_block_pair_energy_eq_canonical,
    scaleBlockPairEnergy_eq_VTkernel_sub_rest X my mx N hmxN]

theorem fullATCumulative_weighted_scale_four_endpoint_cross_polarization
    (X : ℝ) (N : ℕ) :
    2 * (∑ j ∈ Finset.range N,
        gramWeight X j *
          ((fullATCumulative (p (j + 1) : ℝ)
              - fullATCumulative ((p (j + 1) : ℝ) / 4))
            *
            (fullATCumulative ((p (j + 1) : ℝ) / 4)
              - fullATCumulative ((p (j + 1) : ℝ) / 16))))
      =
      (∑ j ∈ Finset.range N,
        gramWeight X j *
          (fullATCumulative (p (j + 1) : ℝ)
            - fullATCumulative ((p (j + 1) : ℝ) / 16)) ^ 2)
        - (∑ j ∈ Finset.range N,
          gramWeight X j *
            (fullATCumulative (p (j + 1) : ℝ)
              - fullATCumulative ((p (j + 1) : ℝ) / 4)) ^ 2)
        - (∑ j ∈ Finset.range N,
          gramWeight X j *
            (fullATCumulative ((p (j + 1) : ℝ) / 4)
              - fullATCumulative ((p (j + 1) : ℝ) / 16)) ^ 2) := by
  exact weighted_scale_four_endpoint_cross_polarization X N
    (fun j => fullATCumulative (p (j + 1) : ℝ))
    (fun j => fullATCumulative ((p (j + 1) : ℝ) / 4))
    (fun j => fullATCumulative ((p (j + 1) : ℝ) / 16))

theorem fullATCumulative_eq_R_zero_of_lt_first_jump {y : ℝ}
    (hy : y < (p 1 : ℝ)) :
    fullATCumulative y = R 0 := by
  have hset : (Finset.range (Nat.floor y + 1)).filter
      (fun n => ((p (n + 1) : ℝ) ≤ y)) = Finset.range 0 := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.not_lt_zero]
    constructor
    · rintro ⟨_hn, hp_le⟩
      have hp1n : p 1 ≤ p (n + 1) := p_strictMono.monotone (by omega)
      have hp1n' : (p 1 : ℝ) ≤ (p (n + 1) : ℝ) := by exact_mod_cast hp1n
      linarith
    · intro hfalse
      cases hfalse
  change ∑ n ∈ (Finset.range (Nat.floor y + 1)).filter
      (fun n => ((p (n + 1) : ℝ) ≤ y)), aT n = R 0
  rw [hset]
  rfl

theorem fullATCumulative_eq_R_of_prime_bracket {y : ℝ} {k : ℕ}
    (_hy0 : 0 ≤ y)
    (hlo : (p (k + 1) : ℝ) ≤ y)
    (hhi : y < (p (k + 2) : ℝ)) :
    fullATCumulative y = R (k + 1) := by
  have hset : (Finset.range (Nat.floor y + 1)).filter
      (fun n => ((p (n + 1) : ℝ) ≤ y)) = Finset.range (k + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_hnrange, hp_le⟩
      by_contra hnot
      push_neg at hnot
      have hidx : k + 2 ≤ n + 1 := by omega
      have hpmono : p (k + 2) ≤ p (n + 1) := p_strictMono.monotone hidx
      have hpmono' : (p (k + 2) : ℝ) ≤ (p (n + 1) : ℝ) := by exact_mod_cast hpmono
      linarith
    · intro hn
      have hnle : n ≤ k := Nat.lt_succ_iff.mp hn
      have hn_le_y : (n : ℝ) ≤ y := by
        have hnle' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnle
        have hk_le_pk : (k : ℝ) ≤ (p (k + 1) : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ k) (le_p (k + 1)))
        linarith
      refine ⟨?_, ?_⟩
      · have hnfloor : n ≤ Nat.floor y := Nat.le_floor hn_le_y
        omega
      · have hidx : n + 1 ≤ k + 1 := by omega
        have hpmono : p (n + 1) ≤ p (k + 1) := p_strictMono.monotone hidx
        have hpmono' : (p (n + 1) : ℝ) ≤ (p (k + 1) : ℝ) := by exact_mod_cast hpmono
        linarith
  change ∑ n ∈ (Finset.range (Nat.floor y + 1)).filter
      (fun n => ((p (n + 1) : ℝ) ≤ y)), aT n = R (k + 1)
  rw [hset]
  rfl

theorem fullATCumulative_prime_div_four_eq_R_of_prime_bracket
    (j k : ℕ)
    (hlo : (p (k + 1) : ℝ) ≤ (p (j + 1) : ℝ) / 4)
    (hhi : (p (j + 1) : ℝ) / 4 < (p (k + 2) : ℝ)) :
    fullATCumulative ((p (j + 1) : ℝ) / 4) = R (k + 1) := by
  have hy0 : 0 ≤ (p (j + 1) : ℝ) / 4 := by
    positivity
  exact fullATCumulative_eq_R_of_prime_bracket hy0 hlo hhi

theorem fullATCumulative_prime_div_sixteen_eq_R_of_prime_bracket
    (j k : ℕ)
    (hlo : (p (k + 1) : ℝ) ≤ (p (j + 1) : ℝ) / 16)
    (hhi : (p (j + 1) : ℝ) / 16 < (p (k + 2) : ℝ)) :
    fullATCumulative ((p (j + 1) : ℝ) / 16) = R (k + 1) := by
  have hy0 : 0 ≤ (p (j + 1) : ℝ) / 16 := by
    positivity
  exact fullATCumulative_eq_R_of_prime_bracket hy0 hlo hhi

theorem fullATCumulative_reindexed_of_lt_prime
    (j : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hylt : y < (p (j + 1) : ℝ)) :
    ∃ K : ℕ,
      fullATCumulative y = R K ∧
        (K = 0 ∨ (1 ≤ K ∧ (p K : ℝ) ≤ y ∧ y < (p (K + 1) : ℝ))) := by
  by_cases hfirst : y < (p 1 : ℝ)
  · exact ⟨0, fullATCumulative_eq_R_zero_of_lt_first_jump hfirst, Or.inl rfl⟩
  · have hp1le : (p 1 : ℝ) ≤ y := le_of_not_gt hfirst
    let P : ℕ → Prop := fun n => (p (n + 1) : ℝ) ≤ y
    let n : ℕ := Nat.findGreatest P j
    have hP0 : P 0 := by
      simpa [P] using hp1le
    have hnP : P n := by
      dsimp [n]
      exact Nat.findGreatest_spec (P := P) (m := 0) (n := j) (Nat.zero_le j) hP0
    have hnle : n ≤ j := by
      dsimp [n]
      exact Nat.findGreatest_le (P := P) j
    have hnj : n < j := by
      by_contra hnot
      have hjle : j ≤ n := le_of_not_gt hnot
      have hneq : n = j := le_antisymm hnle hjle
      have hPj : P j := by
        simpa [hneq] using hnP
      have hpjy : (p (j + 1) : ℝ) ≤ y := by
        simpa [P] using hPj
      linarith
    have hnotPsucc : ¬ P (n + 1) :=
      Nat.findGreatest_is_greatest (P := P) (n := j)
        (k := n + 1) (Nat.lt_succ_self n) (by omega)
    have hhi : y < (p (n + 2) : ℝ) := by
      by_contra hnot
      have hp : (p (n + 2) : ℝ) ≤ y := le_of_not_gt hnot
      exact hnotPsucc (by simpa [P] using hp)
    refine ⟨n + 1, ?_, Or.inr ?_⟩
    · exact fullATCumulative_eq_R_of_prime_bracket hy0 (by simpa [P] using hnP) hhi
    · exact ⟨by omega, by simpa [P] using hnP, by simpa [Nat.add_assoc] using hhi⟩

theorem fullATCumulative_prime_div_four_reindexed_with_bracket
    (j : ℕ) :
    ∃ K : ℕ,
      fullATCumulative ((p (j + 1) : ℝ) / 4) = R K ∧
        (K = 0 ∨
          (1 ≤ K ∧ (p K : ℝ) ≤ (p (j + 1) : ℝ) / 4 ∧
            (p (j + 1) : ℝ) / 4 < (p (K + 1) : ℝ))) := by
  have hy0 : 0 ≤ (p (j + 1) : ℝ) / 4 := by
    positivity
  have hylt : (p (j + 1) : ℝ) / 4 < (p (j + 1) : ℝ) := by
    have hp : 0 < (p (j + 1) : ℝ) := by
      have := two_le_p_real (j + 1)
      linarith
    nlinarith
  exact fullATCumulative_reindexed_of_lt_prime j hy0 hylt

theorem fullATCumulative_prime_div_sixteen_reindexed_with_bracket
    (j : ℕ) :
    ∃ K : ℕ,
      fullATCumulative ((p (j + 1) : ℝ) / 16) = R K ∧
        (K = 0 ∨
          (1 ≤ K ∧ (p K : ℝ) ≤ (p (j + 1) : ℝ) / 16 ∧
            (p (j + 1) : ℝ) / 16 < (p (K + 1) : ℝ))) := by
  have hy0 : 0 ≤ (p (j + 1) : ℝ) / 16 := by
    positivity
  have hylt : (p (j + 1) : ℝ) / 16 < (p (j + 1) : ℝ) := by
    have hp : 0 < (p (j + 1) : ℝ) := by
      have := two_le_p_real (j + 1)
      linarith
    nlinarith
  exact fullATCumulative_reindexed_of_lt_prime j hy0 hylt

theorem fullATCumulative_prime_div_four_reindexed
    (j : ℕ) :
    ∃ K : ℕ,
      fullATCumulative ((p (j + 1) : ℝ) / 4) = R K := by
  obtain ⟨K, hK, _⟩ := fullATCumulative_prime_div_four_reindexed_with_bracket j
  exact ⟨K, hK⟩

theorem fullATCumulative_prime_div_sixteen_reindexed
    (j : ℕ) :
    ∃ K : ℕ,
      fullATCumulative ((p (j + 1) : ℝ) / 16) = R K := by
  obtain ⟨K, hK, _⟩ := fullATCumulative_prime_div_sixteen_reindexed_with_bracket j
  exact ⟨K, hK⟩

theorem fullATCumulative_prime_div_four_reindexed_family
    (N : ℕ) :
    ∃ K : ℕ → ℕ,
      ∀ j ∈ Finset.range N,
        fullATCumulative ((p (j + 1) : ℝ) / 4) = R (K j) ∧
          (K j = 0 ∨
            (1 ≤ K j ∧ (p (K j) : ℝ) ≤ (p (j + 1) : ℝ) / 4 ∧
              (p (j + 1) : ℝ) / 4 < (p (K j + 1) : ℝ))) := by
  classical
  let K : ℕ → ℕ := fun j =>
    Classical.choose (fullATCumulative_prime_div_four_reindexed_with_bracket j)
  refine ⟨K, ?_⟩
  intro j _hj
  exact Classical.choose_spec (fullATCumulative_prime_div_four_reindexed_with_bracket j)

theorem fullATCumulative_prime_div_sixteen_reindexed_family
    (N : ℕ) :
    ∃ K : ℕ → ℕ,
      ∀ j ∈ Finset.range N,
        fullATCumulative ((p (j + 1) : ℝ) / 16) = R (K j) ∧
          (K j = 0 ∨
            (1 ≤ K j ∧ (p (K j) : ℝ) ≤ (p (j + 1) : ℝ) / 16 ∧
              (p (j + 1) : ℝ) / 16 < (p (K j + 1) : ℝ))) := by
  classical
  let K : ℕ → ℕ := fun j =>
    Classical.choose (fullATCumulative_prime_div_sixteen_reindexed_with_bracket j)
  refine ⟨K, ?_⟩
  intro j _hj
  exact Classical.choose_spec (fullATCumulative_prime_div_sixteen_reindexed_with_bracket j)

theorem fullATCumulative_prime_div_four_weighted_square_sum_reindexed
    (U : ℝ) :
    ∃ K : ℕ → ℕ,
      (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            (fullATCumulative (p (j + 1) : ℝ)
              - fullATCumulative ((p (j + 1) : ℝ) / 4)) ^ 2)
        =
        ∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            (R (j + 1) - R (K j)) ^ 2 := by
  classical
  obtain ⟨K, hK⟩ :=
    fullATCumulative_prime_div_four_reindexed_family
      (canonicalTHorizon (U + Real.log 2))
  refine ⟨K, ?_⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [fullATCumulative_at_prime_eq_R, (hK j hj).1]

theorem fullATCumulative_prime_div_sixteen_weighted_square_sum_reindexed
    (U : ℝ) :
    ∃ K : ℕ → ℕ,
      (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            (fullATCumulative (p (j + 1) : ℝ)
              - fullATCumulative ((p (j + 1) : ℝ) / 16)) ^ 2)
        =
        ∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            (R (j + 1) - R (K j)) ^ 2 := by
  classical
  obtain ⟨K, hK⟩ :=
    fullATCumulative_prime_div_sixteen_reindexed_family
      (canonicalTHorizon (U + Real.log 2))
  refine ⟨K, ?_⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [fullATCumulative_at_prime_eq_R, (hK j hj).1]

theorem fullATCumulative_div_four_div_sixteen_weighted_square_sum_reindexed
    (U : ℝ) :
    ∃ K4 K16 : ℕ → ℕ,
      (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            (fullATCumulative ((p (j + 1) : ℝ) / 4)
              - fullATCumulative ((p (j + 1) : ℝ) / 16)) ^ 2)
        =
        ∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          gramWindowWeight 2 (U + Real.log 2) j *
            (R (K4 j) - R (K16 j)) ^ 2 := by
  classical
  obtain ⟨K4, hK4⟩ :=
    fullATCumulative_prime_div_four_reindexed_family
      (canonicalTHorizon (U + Real.log 2))
  obtain ⟨K16, hK16⟩ :=
    fullATCumulative_prime_div_sixteen_reindexed_family
      (canonicalTHorizon (U + Real.log 2))
  refine ⟨K4, K16, ?_⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [(hK4 j hj).1, (hK16 j hj).1]

theorem fullATCumulative_at_prime_eq_corrected_sub_RChebyshevCorrection
    (m : ℕ) (hm : 1 ≤ m) :
    fullATCumulative (p m : ℝ)
      = correctedTAtPrime m - RChebyshevCorrection m := by
  rw [fullATCumulative_at_prime_eq_R,
    correctedTAtPrime_eq_R_add_RChebyshevCorrection m hm]
  ring

theorem fullATCumulative_at_prime_eq_p_sub_chebyshev_sub_RChebyshevCorrection
    (m : ℕ) (hm : 1 ≤ m) :
    fullATCumulative (p m : ℝ)
      = (p m : ℝ) - chebyshevθ (p m) - RChebyshevCorrection m := by
  rw [fullATCumulative_at_prime_eq_corrected_sub_RChebyshevCorrection m hm,
    correctedTAtPrime_eq_p_sub_chebyshev m hm]

theorem thetaScaleFourMellinEnergy_rate_one_source_bound
    {U : ℝ} (hU : Real.log 4 ≤ U) :
    thetaScaleFourMellinEnergy U
      ≤ (25 / 4) * (Real.log 4) ^ 2 * Real.exp U := by
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hbound : ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      (thetaScaleFourDefectReal t) ^ 2 / t ^ 2 ≤ (25 / 4) * (Real.log 4) ^ 2 := by
    intro t ht
    have h1 := thetaScaleFourDefectReal_bound_on_window hU t ht
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht.1
    have ht2 : 0 < t ^ 2 := by positivity
    have hsq : (thetaScaleFourDefectReal t) ^ 2
        ≤ ((5 / 2) * Real.log 4 * Real.exp U) ^ 2 := by
      have h1' := abs_le.mp h1
      nlinarith [h1'.1, h1'.2]
    have htexp : (Real.exp U) ^ 2 ≤ t ^ 2 := by nlinarith [Real.exp_pos U, ht.1]
    rw [div_le_iff₀ ht2]
    calc
      (thetaScaleFourDefectReal t) ^ 2
          ≤ ((5 / 2) * Real.log 4 * Real.exp U) ^ 2 := hsq
      _ = (25 / 4) * (Real.log 4) ^ 2 * (Real.exp U) ^ 2 := by ring
      _ ≤ (25 / 4) * (Real.log 4) ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_left htexp (by positivity)
  calc
    thetaScaleFourMellinEnergy U
        = ∫ t in Real.exp U..(2 * Real.exp U),
            (thetaScaleFourDefectReal t) ^ 2 / t ^ 2 := rfl
    _ ≤ ∫ _t in Real.exp U..(2 * Real.exp U),
          ((25 / 4) * (Real.log 4) ^ 2 : ℝ) :=
        intervalIntegral.integral_mono_on hab
          (thetaScaleFourDefectReal_intervalIntegrable hU)
          intervalIntegrable_const hbound
    _ = (2 * Real.exp U - Real.exp U) * ((25 / 4) * (Real.log 4) ^ 2) := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
    _ = (25 / 4) * (Real.log 4) ^ 2 * Real.exp U := by ring

/-! ## Round 27: reflection preserves non-trivial zeros -/

theorem isNontrivialZetaZero_zetaReflect
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (zetaReflect ρ) := by
  have hstrip := isNontrivialZetaZero_re_mem_Ioo hρ
  have hz : riemannZeta (zetaReflect ρ) = 0 :=
    riemannZeta_zetaReflect_eq_zero hρ.1 hstrip.1
  refine ⟨hz, ?_, zetaZero_ne_one hz⟩
  intro htriv
  rcases htriv with ⟨n, hn⟩
  have hre := congrArg Complex.re hn
  simp [zetaReflect] at hre
  have hnnonneg : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
  have hpos : 0 < (zetaReflect ρ).re := by
    simpa [zetaReflect] using sub_pos.mpr hstrip.2
  have hpos' : 0 < 1 - ρ.re := by simpa [zetaReflect] using hpos
  nlinarith [hpos', hre, hnnonneg]

theorem round27_right_half_bound_from_left_half_bound
    (hleft :
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → 1 / 2 ≤ ρ.re := by
  intro ρ hρ
  have hreflect := hleft (zetaReflect ρ) (isNontrivialZetaZero_zetaReflect hρ)
  simp [zetaReflect] at hreflect
  linarith

theorem round27_from_left_half_bound
    (hleft :
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  intro ρ hρ
  have hle := hleft ρ hρ
  have hge := round27_right_half_bound_from_left_half_bound hleft ρ hρ
  linarith

theorem riemann_hypothesis_from_left_half_bound
    (hleft :
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2) :
    RiemannHypothesis := by
  intro ρ hzero hnottrivial hne_one
  exact round27_from_left_half_bound hleft ρ ⟨hzero, hnottrivial, hne_one⟩

/-! ## Conditional terminal chain from the exact Round 26-B4 target -/

theorem unconditional_theta_mellin_energy_subexponential_from_scale_four
    (hD : Subexponential thetaScaleFourMellinEnergy) :
    Subexponential thetaMellinLocalEnergy := by
  exact theta_scale_four_energy_subexponential_implies_theta_mellin hD

theorem all_nontrivial_zeros_re_le_half_from_scale_four
    (hD : Subexponential thetaScaleFourMellinEnergy) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2 := by
  exact theta_mellin_subexponential_excludes_right_nontrivial_zeros
    (unconditional_theta_mellin_energy_subexponential_from_scale_four hD)

theorem round27_all_nontrivial_zeros_on_critical_line_from_scale_four
    (hD : Subexponential thetaScaleFourMellinEnergy) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  exact round27_from_left_half_bound
    (all_nontrivial_zeros_re_le_half_from_scale_four hD)

theorem riemann_hypothesis_from_scale_four_subexponential
    (hD : Subexponential thetaScaleFourMellinEnergy) :
    RiemannHypothesis := by
  exact riemann_hypothesis_from_left_half_bound
    (all_nontrivial_zeros_re_le_half_from_scale_four hD)

end RhGap

/-! ## Axiom audit for the conditional Round 27 mechanism -/

#print axioms RhGap.thetaScaleFourDefectReal_on_prime_scale_cell
#print axioms RhGap.affine_mellin_cell_integral_exact
#print axioms RhGap.scale_subcell_energy_eq_quadratic_form
#print axioms RhGap.windowBreak_nontrivial_prime_bounds
#print axioms RhGap.scaleSubBreak_nontrivial_prime_bounds
#print axioms RhGap.scale_subcell_energy_exact_indexed
#print axioms RhGap.scale_subcell_energy_exact_indexed_or_degenerate
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum
#print axioms RhGap.dynamicPairKernel_eq_closedForm
#print axioms RhGap.dynamicPairKernel_scale4_support
#print axioms RhGap.dynamicPairwiseInnovationForm_eq_closedForm
#print axioms RhGap.dynamicPairKernelClosedForm_nonneg
#print axioms RhGap.dynamicPairKernel_eq_zero_of_not_scale4_support
#print axioms RhGap.dynamicPairwiseInnovationClosedForm_eq_scale4_supported
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_complete_supported_recomposition
#print axioms RhGap.supportedCompleteScale4Form_eq_sum_grammar_pair_classes
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_complete_supported_grammar_partition
#print axioms RhGap.scaleSubBreak_nontrivial_inner_index_le_outer_index
#print axioms RhGap.R_difference_eq_aT_block
#print axioms RhGap.aT_block_eq_innovation_block_plus_coboundary
#print axioms RhGap.weighted_dynamic_innovation_pair_fubini
#print axioms RhGap.thetaScaleFourCellConstant_eq_R_difference
#print axioms RhGap.thetaScaleFourDefectReal_eq_R_block_plus_local_correction
#print axioms RhGap.thetaScaleFourCellConstant_eq_centered_constant
#print axioms RhGap.scaleCellQuadraticForm_eq_centered_constant
#print axioms RhGap.thetaScaleFourDefectReal_eq_centered_cell_discrepancy
#print axioms RhGap.scale_block_cross_term_eq_pair_sum
#print axioms RhGap.scale_block_cross_term_class_partition
#print axioms RhGap.centered_pairwise_energy_scale_recurrence
#print axioms RhGap.theta_scale_four_normalized_square_identity_v2
#print axioms RhGap.theta_scale_four_global_signed_cross_identity
#print axioms RhGap.scale_block_cross_term_reindexed_pair_sum
#print axioms RhGap.scale_block_cross_term_reindexed_class_partition
#print axioms RhGap.innovationJ_pair_explicit_expansion
#print axioms RhGap.scale_block_cross_term_reindexed_pairwise_explicit_exists
#print axioms RhGap.scaleBlockInnovationSum_eq_cumulative_sub_boundary
#print axioms RhGap.scaleBlockInnovationProduct_eq_cumulative_endpoint_product
#print axioms RhGap.scale_four_endpoint_cross_polarization
#print axioms RhGap.scale_four_endpoint_product_with_boundaries
#print axioms RhGap.scale_four_endpoint_boundary_abs_bounds
#print axioms RhGap.scaleBlockInnovationProduct_eq_polarized_cumulative_with_boundaries
#print axioms RhGap.weighted_scale_four_endpoint_cross_polarization
#print axioms RhGap.VTkernel_cross_polarization
#print axioms RhGap.weighted_cross_term_VTkernel_identity
#print axioms RhGap.weighted_cross_term_gramWindow_identity
#print axioms RhGap.m49_exp_neg_two_shift_eq
#print axioms RhGap.weighted_cross_term_gramWindow_identity_normalized
#print axioms RhGap.normalized_gramWindowWeight_sum_shift_le_exp_neg
#print axioms RhGap.normalized_gramWindowWeight_sum_shift_subexponential
#print axioms RhGap.scaleBlockPairEnergy_eq_VTkernel_sub_rest
#print axioms RhGap.zero_reconstructed_scale_block_pair_energy_eq_VTkernel_sub_rest
#print axioms RhGap.fullATCumulative_weighted_scale_four_endpoint_cross_polarization
#print axioms RhGap.fullATCumulative_eq_R_zero_of_lt_first_jump
#print axioms RhGap.fullATCumulative_eq_R_of_prime_bracket
#print axioms RhGap.fullATCumulative_prime_div_four_eq_R_of_prime_bracket
#print axioms RhGap.fullATCumulative_prime_div_sixteen_eq_R_of_prime_bracket
#print axioms RhGap.fullATCumulative_reindexed_of_lt_prime
#print axioms RhGap.fullATCumulative_prime_div_four_reindexed_with_bracket
#print axioms RhGap.fullATCumulative_prime_div_sixteen_reindexed_with_bracket
#print axioms RhGap.fullATCumulative_prime_div_four_reindexed
#print axioms RhGap.fullATCumulative_prime_div_sixteen_reindexed
#print axioms RhGap.fullATCumulative_prime_div_four_reindexed_family
#print axioms RhGap.fullATCumulative_prime_div_sixteen_reindexed_family
#print axioms RhGap.fullATCumulative_prime_div_four_weighted_square_sum_reindexed
#print axioms RhGap.fullATCumulative_prime_div_sixteen_weighted_square_sum_reindexed
#print axioms RhGap.fullATCumulative_div_four_div_sixteen_weighted_square_sum_reindexed
#print axioms RhGap.fullATCumulative_at_prime_eq_corrected_sub_RChebyshevCorrection
#print axioms RhGap.fullATCumulative_at_prime_eq_p_sub_chebyshev_sub_RChebyshevCorrection
#print axioms RhGap.boundary_linear_abs_le_quadratic
#print axioms RhGap.gramWindowWeight_mul_boundary_linear_abs_le_quadratic
#print axioms RhGap.normalized_weighted_boundary_linear_abs_le_half_square_add_half_mass
#print axioms RhGap.boundary_linear_terms_absorbed_scale4
#print axioms RhGap.boundary_linear_terms_absorbed_scale4_previous
#print axioms RhGap.normalized_weighted_boundary_product_abs_le_mass
#print axioms RhGap.thetaScaleFourMellinEnergy_rate_one_source_bound
#print axioms RhGap.isNontrivialZetaZero_zetaReflect
#print axioms RhGap.round27_right_half_bound_from_left_half_bound
#print axioms RhGap.round27_from_left_half_bound
#print axioms RhGap.riemann_hypothesis_from_left_half_bound
#print axioms RhGap.unconditional_theta_mellin_energy_subexponential_from_scale_four
#print axioms RhGap.all_nontrivial_zeros_re_le_half_from_scale_four
#print axioms RhGap.round27_all_nontrivial_zeros_on_critical_line_from_scale_four
#print axioms RhGap.riemann_hypothesis_from_scale_four_subexponential
