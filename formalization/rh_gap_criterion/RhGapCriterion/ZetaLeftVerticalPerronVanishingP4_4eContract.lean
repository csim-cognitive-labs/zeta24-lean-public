/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaLeftVerticalPerronVanishingP4_4e

/-!
# Contract for P4.4e left-vertical digamma support
-/

open Complex BigOperators Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace RhGap

namespace P4_4e

example (N : ℕ) (t : ℝ) :
    sN N t = (perronRectangleSigmaL N : ℂ) + t * Complex.I :=
  sN_eq N t

example {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    riemannZeta ((perronRectangleSigmaL N : ℂ) + t * Complex.I) ≠ 0 :=
  left_vertical_riemannZeta_ne_zero hN t

example {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    riemannZeta (1 - sN N t) ≠ 0 :=
  left_vertical_reflected_riemannZeta_ne_zero hN t

example {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    -deriv riemannZeta (sN N t) /
        riemannZeta (sN N t)
      =
    ((-Real.log Real.pi : ℝ) : ℂ)
      + deriv riemannZeta (1 - sN N t) /
          riemannZeta (1 - sN N t)
      + (1 / 2 : ℂ) *
          (Complex.digamma (sN N t / 2) +
            Complex.digamma ((1 - sN N t) / 2)) :=
  left_vertical_negLogDeriv_functional_identity hN t

example {N : ℕ} (hN : 1 ≤ N) :
    ∀ t : ℝ,
      ‖deriv riemannZeta (1 - sN N t) /
          riemannZeta (1 - sN N t)‖
        ≤ ‖deriv riemannZeta (4 : ℂ) / riemannZeta (4 : ℂ)‖ :=
  left_vertical_reflected_logDeriv_uniform_bound hN

example (N : ℕ) (t : ℝ) :
    (((perronRectangleSigmaL N : ℂ) + t * Complex.I) / 2) =
      leftDigammaPoint N t :=
  perron_left_div_two_eq_leftDigammaPoint N t

example (N : ℕ) (t : ℝ) :
    leftDigammaPoint N t + ((N + 1 : ℕ) : ℂ) =
      (1 / 2 : ℂ) + (t / 2) * Complex.I :=
  leftDigammaPoint_shift N t

example (N : ℕ) (t : ℝ) :
    ∀ k : ℕ, k < N + 1 → ∀ m : ℕ,
      leftDigammaPoint N t + (k : ℂ) ≠ -(m : ℂ) :=
  leftDigammaPoint_no_poles_in_range N t

example (N : ℕ) (t : ℝ) :
    Complex.digamma (leftDigammaPoint N t) =
      Complex.digamma (leftDigammaPoint N t + ((N + 1 : ℕ) : ℂ)) -
        ∑ k ∈ Finset.range (N + 1),
          (leftDigammaPoint N t + (k : ℂ))⁻¹ :=
  leftDigammaPoint_digamma_eq_shift_sub_sum N t

example {N k : ℕ} (t : ℝ) (hk : k < N + 1) :
    (1 / 2 : ℝ) ≤ |(leftDigammaPoint N t + (k : ℂ)).re| :=
  leftDigammaPoint_abs_re_ge_half t hk

example {N k : ℕ} (t : ℝ) (hk : k < N + 1) :
    ‖(leftDigammaPoint N t + (k : ℂ))⁻¹‖ ≤ (2 : ℝ) :=
  leftDigammaPoint_inv_norm_le_two t hk

example (N : ℕ) (t : ℝ) :
    ‖∑ k ∈ Finset.range (N + 1),
        (leftDigammaPoint N t + (k : ℂ))⁻¹‖
      ≤ 2 * ((N : ℝ) + 1) :=
  leftDigammaPoint_inv_sum_norm_le N t

example {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ,
        ‖Complex.digamma
          ((((perronRectangleSigmaL N : ℂ)
             + t * Complex.I) / 2))‖
          ≤ C * ((N : ℝ) + 1) * Real.log (|t| + 2) :=
  left_vertical_shifted_digamma_bound hN

example :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        ∀ t : ℝ,
          ‖Complex.digamma (sN N t / 2)‖
            ≤ C * ((N : ℝ) + 1) * Real.log (|t| + 2) :=
  left_vertical_shifted_digamma_bound_uniform

example (t : ℝ) :
    reflectedDigammaBase t = 1 - (t / 2) * Complex.I :=
  rfl

example (N : ℕ) (t : ℝ) :
    (1 - sN N t) / 2 =
      reflectedDigammaBase t + (N : ℂ) :=
  one_sub_sN_div_two_eq_reflectedDigammaBase_add_nat N t

example (t : ℝ) (k : ℕ) :
    (reflectedDigammaBase t + (k : ℂ)).re =
      (k : ℝ) + 1 :=
  reflectedDigammaBase_add_nat_re t k

example (t : ℝ) (k m : ℕ) :
    reflectedDigammaBase t + (k : ℂ) ≠ -(m : ℂ) :=
  reflectedDigammaBase_add_nat_ne_neg_nat t k m

example (N : ℕ) (t : ℝ) :
    ∀ k : ℕ, k < N →
      ∀ m : ℕ,
        reflectedDigammaBase t + (k : ℂ) ≠ -(m : ℂ) :=
  reflectedDigammaBase_no_poles_in_range N t

example (N : ℕ) (t : ℝ) :
    Complex.digamma
        (reflectedDigammaBase t + (N : ℂ))
      =
    Complex.digamma (reflectedDigammaBase t)
      +
    ∑ k ∈ Finset.range N,
      (reflectedDigammaBase t + (k : ℂ))⁻¹ :=
  reflected_digamma_add_nat_identity N t

example {N k : ℕ} (t : ℝ) (hk : k < N) :
    ‖(reflectedDigammaBase t + (k : ℂ))⁻¹‖ ≤ 1 :=
  reflectedDigammaBase_inv_norm_le_one t hk

example (N : ℕ) (t : ℝ) :
    ‖∑ k ∈ Finset.range N,
        (reflectedDigammaBase t + (k : ℂ))⁻¹‖
      ≤ (N : ℝ) :=
  reflectedDigammaBase_inv_sum_norm_le N t

example :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ,
        ‖Complex.digamma (reflectedDigammaBase t)‖
          ≤ C * Real.log (|t| + 2) :=
  reflectedDigammaBase_norm_bound

example :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ,
        ∀ t : ℝ,
          ‖Complex.digamma ((1 - sN N t) / 2)‖
            ≤ C * ((N : ℝ) + 1) * Real.log (|t| + 2) :=
  left_vertical_reflected_digamma_bound_uniform

example (t : ℝ) :
    Real.log (|t| + 2)
      ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) :=
  log_abs_add_two_le_four_mul_sqrt t

example :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        ∀ t : ℝ,
          ‖-deriv riemannZeta (sN N t) /
              riemannZeta (sN N t)‖
            ≤
          C * ((N : ℝ) + 1) *
            (1 + |t|) ^ (1 / 2 : ℝ) :=
  left_vertical_negLogDeriv_uniform_sqrt_bound

example {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ,
        ‖-deriv riemannZeta (sN N t) /
            riemannZeta (sN N t)‖
          ≤
        C * ((N : ℝ) + 1) *
          (1 + |t|) ^ (1 / 2 : ℝ) :=
  left_vertical_negLogDeriv_rpow_bound hN

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) :
    ‖Perron.f x (sN N t)‖
      ≤
    2 * x ^ (-(2 * (N : ℝ) + 1)) /
      (1 + t ^ 2) :=
  perron_kernel_left_vertical_bound hx hN t

example :
    0 < leftVerticalLogDerivConstant :=
  leftVerticalLogDerivConstant_pos

example (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖-deriv riemannZeta (sN N t) /
        riemannZeta (sN N t)‖
      ≤
    leftVerticalLogDerivConstant *
      ((N : ℝ) + 1) *
      (1 + |t|) ^ (1 / 2 : ℝ) :=
  leftVerticalLogDerivConstant_spec N hN t

example (t : ℝ) :
    0 ≤ leftVerticalUniversalMajorant t :=
  leftVerticalUniversalMajorant_nonneg t

example (t : ℝ) :
    leftVerticalUniversalMajorant t
      ≤ 2 * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) :=
  leftVerticalUniversalMajorant_le t

example :
    Integrable leftVerticalUniversalMajorant :=
  leftVerticalUniversalMajorant_integrable

example :
    0 ≤ leftVerticalUniversalMajorantMass :=
  leftVerticalUniversalMajorantMass_nonneg

example {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    sN N t ≠ -1 :=
  sN_ne_neg_one hN t

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    AnalyticAt ℂ
      (zetaPerronIntegrand x)
      (sN N t) :=
  analyticAt_zetaPerronIntegrand_left hx hN t

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N) :
    Continuous
      (fun t : ℝ =>
        zetaPerronIntegrand x (sN N t)) :=
  continuous_left_vertical_zetaPerronIntegrand hx hN

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) :
    ‖zetaPerronIntegrand x (sN N t)‖
      ≤
    2 * leftVerticalLogDerivConstant *
      ((N : ℝ) + 1) *
      x ^ (-(2 * (N : ℝ) + 1)) *
      leftVerticalUniversalMajorant t :=
  left_vertical_zetaPerronIntegrand_pointwise_bound hx hN t

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable
      (fun t : ℝ =>
        zetaPerronIntegrand x (sN N t)) :=
  left_vertical_zetaPerronIntegrand_integrable hx hN

example {x : ℝ} (hx : 1 < x)
    (N : ℕ) :
    0 ≤ leftVerticalScalarBound x N :=
  leftVerticalScalarBound_nonneg hx N

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖VerticalIntegral'
        (zetaPerronIntegrand x)
        (perronRectangleSigmaL N)‖
      ≤ leftVerticalScalarBound x N :=
  left_vertical_full_norm_le hx hN

example {x : ℝ} (hx : 1 < x)
    {N : ℕ} (hN : 1 ≤ N)
    {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) :
    Tendsto
      (fun n =>
        VIntegral'
          (zetaPerronIntegrand x)
          (perronRectangleSigmaL N)
          (-T n) (T n))
      atTop
      (𝓝
        (VerticalIntegral'
          (zetaPerronIntegrand x)
          (perronRectangleSigmaL N))) :=
  left_vertical_truncated_tendsto_full hx hN hT

example {x : ℝ} (hx : 1 < x)
    (N : ℕ) :
    x ^ (-(2 * (N : ℝ) + 1))
      =
    x ^ (-1 : ℝ) *
      (x ^ (-2 : ℝ)) ^ N :=
  leftVertical_rpow_geometric_rewrite hx N

example {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun N : ℕ =>
        leftVerticalScalarBound x (N + 1))
      atTop
      (𝓝 0) :=
  left_vertical_scalar_bound_tendsto_zero hx

example {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun N : ℕ =>
        VerticalIntegral'
          (zetaPerronIntegrand x)
          (perronRectangleSigmaL (N + 1)))
      atTop
      (𝓝 0) :=
  left_vertical_boundary_tendsto_zero hx

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ T : ℕ → ℝ,
      (∀ n, PerronRectangleAdmissible x σR N (T n)) ∧
      Tendsto
        (fun n =>
          HIntegral' (zetaPerronIntegrand x)
            (perronRectangleSigmaL N) σR (T n))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n =>
          HIntegral' (zetaPerronIntegrand x)
            (perronRectangleSigmaL N) σR (-(T n)))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n =>
          VIntegral' (zetaPerronIntegrand x)
            (perronRectangleSigmaL N) (-(T n)) (T n))
        atTop
        (𝓝
          (VerticalIntegral'
            (zetaPerronIntegrand x)
            (perronRectangleSigmaL N))) :=
  exists_admissible_heights_all_left_boundary_limits hx hσR hN

end P4_4e

end RhGap
