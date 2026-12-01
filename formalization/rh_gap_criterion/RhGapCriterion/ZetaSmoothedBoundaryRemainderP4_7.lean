/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaSmoothedExplicitFormulaP4_6
import RhGapCriterion.ZetaRightVerticalTailsP4_5
import RhGapCriterion.ZetaLeftVerticalPerronVanishingP4_4e
import RhGapCriterion.ZetaHorizontalPerronVanishingP4_4d

/-!
# P4.7 smoothed Perron boundary remainder

This module names the five boundary terms in the finite-height smoothed Perron
formula and records the exact quantitative interfaces currently available.
It does not introduce a new zero notion, energy, or terminal route.
-/

open Complex Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace RhGap

/-- The canonical five-term boundary remainder in the finite-height smoothed
Perron formula. -/
noncomputable def smoothedPerronBoundaryRemainder
    (x σR : ℝ) (N : ℕ) (T : ℝ) : ℂ :=
  rightVerticalLowerTail' (zetaPerronIntegrand x) σR T
  + rightVerticalUpperTail' (zetaPerronIntegrand x) σR T
  - HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR (-T)
  + HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR T
  + VIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) (-T) T

/-- Integral-norm envelope for the upper right vertical tail. This is an honest
tail interface, but it is not yet a closed velocity estimate in `T`. -/
noncomputable def rightVerticalUpperTailIntegralEnvelope
    (x σR T : ℝ) : ℝ :=
  ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
    ∫ t in Set.Ici T,
      ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖

/-- Integral-norm envelope for the lower right vertical tail. This is an honest
tail interface, but it is not yet a closed velocity estimate in `T`. -/
noncomputable def rightVerticalLowerTailIntegralEnvelope
    (x σR T : ℝ) : ℝ :=
  ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ *
    ∫ t in Set.Iic (-T),
      ‖zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)‖

theorem smoothedVonMangoldtSum_eq_height_truncated_main_add_boundaryRemainder
    {x σR : ℝ} {N : ℕ} {T : ℝ}
    (h : PerronRectangleAdmissible x σR N T) :
    smoothedVonMangoldtSum x =
      (x : ℂ) / 2
      + (-logDeriv riemannZeta 0)
      + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
      + (∑ n ∈ Finset.range N, trivialZeroResidueTerm x n)
      + (∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
          -(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ)
      + smoothedPerronBoundaryRemainder x σR N T := by
  rw [smoothedVonMangoldtSum_eq_height_truncated_residues_and_boundary_terms h]
  simp [smoothedPerronBoundaryRemainder, sub_eq_add_neg, add_assoc]

private theorem norm_five_boundary_terms_le (a b c d e : ℂ) :
    ‖a + b - c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 : ‖a + b - c + d + e‖ ≤ ‖a + b - c + d‖ + ‖e‖ := by
    simpa [sub_eq_add_neg, add_assoc] using norm_add_le (a + b + -c + d) e
  have h2 : ‖a + b - c + d‖ ≤ ‖a + b - c‖ + ‖d‖ := by
    simpa [sub_eq_add_neg, add_assoc] using norm_add_le (a + b + -c) d
  have h3 : ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := by
    simpa [sub_eq_add_neg, norm_neg, add_assoc] using norm_add_le (a + b) (-c)
  have h4 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  linarith

theorem norm_smoothedPerronBoundaryRemainder_le
    (x σR : ℝ) (N : ℕ) (T : ℝ) :
    ‖smoothedPerronBoundaryRemainder x σR N T‖
      ≤
    ‖rightVerticalLowerTail' (zetaPerronIntegrand x) σR T‖
      + ‖rightVerticalUpperTail' (zetaPerronIntegrand x) σR T‖
      + ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR (-T)‖
      + ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR T‖
      + ‖VIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) (-T) T‖ := by
  unfold smoothedPerronBoundaryRemainder
  exact norm_five_boundary_terms_le _ _ _ _ _

theorem norm_rightVerticalUpperTail_le_integralEnvelope
    (x σR T : ℝ) :
    ‖rightVerticalUpperTail' (zetaPerronIntegrand x) σR T‖
      ≤ rightVerticalUpperTailIntegralEnvelope x σR T := by
  let f : ℝ → ℂ :=
    fun t => zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)
  have hnorm :
      ‖∫ t in Set.Ici T, f t‖ ≤ ∫ t in Set.Ici T, ‖f t‖ :=
    MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ici T)) f
  unfold rightVerticalUpperTail' rightVerticalUpperTailIntegralEnvelope
  dsimp [f] at hnorm ⊢
  rw [norm_mul, norm_mul, norm_I, one_mul]
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

theorem norm_rightVerticalLowerTail_le_integralEnvelope
    (x σR T : ℝ) :
    ‖rightVerticalLowerTail' (zetaPerronIntegrand x) σR T‖
      ≤ rightVerticalLowerTailIntegralEnvelope x σR T := by
  let f : ℝ → ℂ :=
    fun t => zetaPerronIntegrand x ((σR : ℂ) + (t : ℂ) * Complex.I)
  have hnorm :
      ‖∫ t in Set.Iic (-T), f t‖ ≤ ∫ t in Set.Iic (-T), ‖f t‖ :=
    MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Iic (-T))) f
  unfold rightVerticalLowerTail' rightVerticalLowerTailIntegralEnvelope
  dsimp [f] at hnorm ⊢
  rw [norm_mul, norm_mul, norm_I, one_mul]
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

theorem left_vertical_full_boundary_bound_available
    {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 1 ≤ N) :
    ‖VerticalIntegral'
        (zetaPerronIntegrand x)
        (perronRectangleSigmaL N)‖
      ≤ P4_4e.leftVerticalScalarBound x N :=
  P4_4e.left_vertical_full_norm_le hx hN

theorem horizontal_admissible_height_sqrt_bound_available
    {x σR : ℝ} {N : ℕ}
    (hx : 1 < x) (hσR : 1 < σR) (hN : 1 ≤ N) :
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧ T < H + 1 ∧ PerronRectangleAdmissible x σR N T ∧
          ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR T‖
            ≤ C2 / Real.sqrt (1 + H) ∧
          ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR (-T)‖
            ≤ C2 / Real.sqrt (1 + H) :=
  P4_4d.zetaPerron_horizontal_integrals_sqrt_bound hx hσR hN

theorem right_vertical_tails_tendsto_zero_available
    {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR) :
    Tendsto
      (fun T : ℝ =>
        rightVerticalLowerTail'
          (zetaPerronIntegrand x)
          σR
          T)
      atTop
      (𝓝 0) ∧
    Tendsto
      (fun T : ℝ =>
        rightVerticalUpperTail'
          (zetaPerronIntegrand x)
          σR
          T)
      atTop
      (𝓝 0) :=
  right_vertical_tails_tendsto_zero hx hσR

#print axioms RhGap.smoothedPerronBoundaryRemainder
#print axioms RhGap.rightVerticalUpperTailIntegralEnvelope
#print axioms RhGap.rightVerticalLowerTailIntegralEnvelope
#print axioms RhGap.smoothedVonMangoldtSum_eq_height_truncated_main_add_boundaryRemainder
#print axioms RhGap.norm_smoothedPerronBoundaryRemainder_le
#print axioms RhGap.norm_rightVerticalUpperTail_le_integralEnvelope
#print axioms RhGap.norm_rightVerticalLowerTail_le_integralEnvelope
#print axioms RhGap.left_vertical_full_boundary_bound_available
#print axioms RhGap.horizontal_admissible_height_sqrt_bound_available
#print axioms RhGap.right_vertical_tails_tendsto_zero_available

end RhGap
