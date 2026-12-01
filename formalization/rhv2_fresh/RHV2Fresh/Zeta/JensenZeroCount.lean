/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.ZeroDensityBasic
import Mathlib.Analysis.Complex.JensenFormula

/-!
# RHV2 Fresh — Jensen bound on the multiplicity-weighted zero count

CANDIDATE / AUDIT / NOT_ACTIVE_ROUTE.

This module bounds the **multiplicity-weighted** number of zeros of `riemannZeta` in the
Jensen disc `closedBall (2 + (T + 1/2) I) 1.6` by `O(log T)`, via Mathlib's Jensen inequality
`AnalyticOnNhd.sum_divisor_le`. The polynomial growth bound on `riemannZeta` in the vertical
strip `1/10 ≤ Re s ≤ 4` is taken as an **explicit hypothesis** `hUpper`; it is proved separately
(in `RHV2Fresh.Zeta.ZetaGrowthBound`, owned by another agent) and is not built into any
conclusion here.

No other hypothesis is added, and the conclusion keeps the multiplicity-weighted
`MeromorphicOn.divisor` formulation throughout — it is never replaced by a `Finset.card` of
distinct points.
-/

namespace RHV2Fresh

open Complex Filter Set Topology Metric

noncomputable section

/-! ## Geometry of the Jensen disc -/

/-- **G2 (real part).** On the closed disc of radius `1.9` centred at `2 + (T+1/2) I`, the real
part of every point lies in `[1/10, 4]`. -/
theorem lem_jensenSphere_reBounds {T : ℝ} {z : ℂ}
    (hz : z ∈ closedBall ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I) (1.9 : ℝ)) :
    (1 : ℝ) / 10 ≤ z.re ∧ z.re ≤ 4 := by
  have hdist : dist z ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I) ≤ (1.9 : ℝ) := hz
  rw [Complex.dist_eq] at hdist
  have hb : |(z - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I)).re| ≤
      ‖z - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I)‖ :=
    Complex.abs_re_le_norm _
  have hreeq : (z - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I)).re = z.re - 2 := by
    simp
  rw [hreeq] at hb
  have hrediff : |z.re - 2| ≤ 1.9 := hb.trans hdist
  have := abs_le.mp hrediff
  constructor <;> linarith [this.1, this.2]

/-- **G1/G2 (imaginary part).** On the closed disc of radius `1.9` centred at `2 + (T+1/2) I`
with `T ≥ 4`, the imaginary part of every point lies in `[T + 1/2 - 1.9, T + 1/2 + 1.9]`; in
particular it is bounded below by `2.6 > 0`. -/
theorem lem_jensenSphere_imBound {T : ℝ} (_hT : 4 ≤ T) {z : ℂ}
    (hz : z ∈ closedBall ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I) (1.9 : ℝ)) :
    T + 1 / 2 - 1.9 ≤ z.im ∧ z.im ≤ T + 1 / 2 + 1.9 := by
  have hdist : dist z ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I) ≤ (1.9 : ℝ) := hz
  rw [Complex.dist_eq] at hdist
  have hb : |(z - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I)).im| ≤
      ‖z - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I)‖ :=
    Complex.abs_im_le_norm _
  have himeq : (z - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I)).im = z.im - (T + 1 / 2) := by
    simp
  rw [himeq] at hb
  have himdiff : |z.im - (T + 1 / 2)| ≤ 1.9 := hb.trans hdist
  have := abs_le.mp himdiff
  constructor <;> linarith [this.1, this.2]

/-- **G1.** `riemannZeta` is analytic on the whole closed Jensen disc of outer radius `1.9`,
because that disc is entirely to the right of the ordinate `2.6 > 0`, hence avoids the pole at
`1` (whose imaginary part is `0`). -/
theorem lem_jensenDisc_analytic (T : ℝ) (hT : 4 ≤ T) :
    AnalyticOnNhd ℂ riemannZeta
      (closedBall ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I) (1.9 : ℝ)) := by
  apply thm_riemannZeta_analyticAwayFromPole.mono
  intro z hz
  have him := (lem_jensenSphere_imBound hT hz).1
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hzeq
  have hz0 : z.im = 0 := by rw [hzeq]; simp
  linarith

/-! ## Assembly: the Jensen bound -/

variable {CBound : ℝ} {ABound : ℕ}

/-- The target Jensen bound: the multiplicity-weighted zero count of `riemannZeta` in the
Jensen disc `closedBall (2 + (T + 1/2) I) 1.6` is `O(log T)`, given a polynomial growth bound
`hUpper` on `riemannZeta` in the vertical strip `1/10 ≤ Re s ≤ 4`, `2 ≤ |Im s|`. -/
theorem thm_jensen_zeroCount_le_log
    (hCBound : 0 < CBound)
    (hUpper : ∀ s : ℂ, (1 : ℝ) / 10 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ CBound * (1 + |s.im|) ^ ABound) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 4 ≤ T →
      ∑ᶠ u, (MeromorphicOn.divisor riemannZeta
                (closedBall (2 + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I) |(1.6 : ℝ)|) u : ℝ)
        ≤ K * Real.log T := by
  -- Fixed positive constants independent of `T`.
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL0 : 0 < Real.log (1.9 / 1.6) := Real.log_pos (by norm_num)
  set C0 : ℝ := Real.log (CBound + 1) + Real.log 3 with hC0_def
  have hC0pos : 0 < C0 := by
    have h1 : 0 < Real.log (CBound + 1) := Real.log_pos (by linarith)
    have h2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  set K : ℝ := (2 * (ABound : ℝ) + C0 / Real.log 4) / Real.log (1.9 / 1.6) with hK_def
  have hKpos : 0 < K := by
    have hnum : 0 < 2 * (ABound : ℝ) + C0 / Real.log 4 := by
      have : 0 ≤ 2 * (ABound : ℝ) := by positivity
      have hpos : 0 < C0 / Real.log 4 := div_pos hC0pos hlog4
      linarith
    exact div_pos hnum hL0
  refine ⟨K, hKpos, fun T hT => ?_⟩
  set c : ℂ := 2 + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I with hc_def
  -- The bounding constant `M` on the outer sphere.
  have hT34 : (0 : ℝ) ≤ T + 3.4 := by linarith
  have hMprod_nonneg : 0 ≤ CBound * (T + 3.4) ^ ABound :=
    mul_nonneg hCBound.le (pow_nonneg hT34 ABound)
  set M : ℝ := CBound * (T + 3.4) ^ ABound + 1 with hM_def
  have hM_ge_one : 1 ≤ M := by rw [hM_def]; linarith
  -- The bound at the centre.
  have hc_norm_ge : (1 : ℝ) / 3 ≤ ‖riemannZeta c‖ := by
    have := thm_zeta_norm_ge_third_on_re_two (T + 1 / 2)
    simpa [hc_def] using this
  have hc_ne : riemannZeta c ≠ 0 := norm_pos_iff.mp (by linarith)
  -- The bound on the outer sphere `|R| = 1.9`.
  have hRabs : |(1.9 : ℝ)| = (1.9 : ℝ) := by norm_num
  have hrabs : |(1.6 : ℝ)| = (1.6 : ℝ) := by norm_num
  have h₁f : AnalyticOnNhd ℂ riemannZeta (closedBall c |(1.9 : ℝ)|) := by
    rw [hRabs]; exact lem_jensenDisc_analytic T hT
  have f_bound : ∀ z ∈ sphere c |(1.9 : ℝ)|, ‖riemannZeta z‖ ≤ M := by
    intro z hz
    rw [hRabs] at hz
    have hzc : z ∈ closedBall c (1.9 : ℝ) := sphere_subset_closedBall hz
    obtain ⟨hre1, hre2⟩ := lem_jensenSphere_reBounds (T := T) hzc
    obtain ⟨him1, him2⟩ := lem_jensenSphere_imBound hT hzc
    have him_pos : (2.6 : ℝ) ≤ z.im := by linarith
    have habsim : |z.im| = z.im := abs_of_pos (by linarith)
    have h2im : (2 : ℝ) ≤ |z.im| := by rw [habsim]; linarith
    have hzbound := hUpper z hre1 hre2 h2im
    have hstep : (1 + |z.im|) ≤ T + 3.4 := by rw [habsim]; linarith
    have hpow_le : (1 + |z.im|) ^ ABound ≤ (T + 3.4) ^ ABound :=
      pow_le_pow_left₀ (by positivity) hstep ABound
    have : CBound * (1 + |z.im|) ^ ABound ≤ CBound * (T + 3.4) ^ ABound :=
      mul_le_mul_of_nonneg_left hpow_le hCBound.le
    calc ‖riemannZeta z‖ ≤ CBound * (1 + |z.im|) ^ ABound := hzbound
      _ ≤ CBound * (T + 3.4) ^ ABound := this
      _ ≤ M := by rw [hM_def]; linarith
  have jensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := (1.6 : ℝ)) (R := (1.9 : ℝ))
    (M := M) (f := riemannZeta)
    (by rw [hrabs]; norm_num) (by rw [hrabs, hRabs]; norm_num) hM_ge_one h₁f hc_ne f_bound
  -- `jensen`'s LHS is the coercion of the whole (`ℤ`-valued) finite sum; the goal's LHS is the
  -- finite sum of the coerced (`ℝ`-valued) summands. These agree by `map_finsum`, since the
  -- divisor has finite support on the compact closed ball.
  have heq : ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (closedBall c |(1.6 : ℝ)|) u : ℤ) : ℝ) =
      ∑ᶠ u, (MeromorphicOn.divisor riemannZeta (closedBall c |(1.6 : ℝ)|) u : ℝ) :=
    map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor riemannZeta (closedBall c |(1.6 : ℝ)|)).finiteSupport
        (isCompact_closedBall c |(1.6 : ℝ)|))
  rw [← heq]
  refine jensen.trans ?_
  -- Bound `log (M / ‖f c‖) / log (R / r)` by `K * log T`.
  have hMpos : 0 < M := by linarith
  have hnormcpos : 0 < ‖riemannZeta c‖ := by linarith
  have hlogM_div : Real.log (M / ‖riemannZeta c‖) = Real.log M - Real.log ‖riemannZeta c‖ :=
    Real.log_div (by linarith) (by linarith)
  have hlog_c_lb : Real.log (1 / 3 : ℝ) ≤ Real.log ‖riemannZeta c‖ :=
    Real.log_le_log (by norm_num) hc_norm_ge
  have hlog3 : Real.log (1 / 3 : ℝ) = - Real.log 3 := by
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]
  -- Bound `log M` via `M ≤ (CBound + 1) * (T + 3.4) ^ ABound`.
  have hTge1 : (1 : ℝ) ≤ T + 3.4 := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (T + 3.4) ^ ABound := one_le_pow₀ hTge1
  have hM_le : M ≤ (CBound + 1) * (T + 3.4) ^ ABound := by
    have : CBound * (T + 3.4) ^ ABound + 1 ≤
        CBound * (T + 3.4) ^ ABound + (T + 3.4) ^ ABound := by linarith
    calc M = CBound * (T + 3.4) ^ ABound + 1 := hM_def
      _ ≤ CBound * (T + 3.4) ^ ABound + (T + 3.4) ^ ABound := this
      _ = (CBound + 1) * (T + 3.4) ^ ABound := by ring
  have hlogM_le : Real.log M ≤ Real.log (CBound + 1) + (ABound : ℝ) * Real.log (T + 3.4) := by
    have hstep : Real.log M ≤ Real.log ((CBound + 1) * (T + 3.4) ^ ABound) :=
      Real.log_le_log hMpos hM_le
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hstep
    exact hstep
  -- Bound `log (T + 3.4) ≤ 2 log T`.
  have hTpos : (0 : ℝ) < T := by linarith
  have hT34_le_Tsq : T + 3.4 ≤ T ^ 2 := by nlinarith
  have hlogT34 : Real.log (T + 3.4) ≤ 2 * Real.log T := by
    have hstep : Real.log (T + 3.4) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hT34_le_Tsq
    rwa [Real.log_pow] at hstep
    -- Real.log_pow : log (x ^ n) = n * log x, with n = 2 cast to ℝ as (2:ℝ)
  have hABound_nonneg : (0 : ℝ) ≤ (ABound : ℝ) := by positivity
  have hlogT34' : (ABound : ℝ) * Real.log (T + 3.4) ≤ (ABound : ℝ) * (2 * Real.log T) :=
    mul_le_mul_of_nonneg_left hlogT34 hABound_nonneg
  have hlogT_ge : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogTpos : 0 < Real.log T := lt_of_lt_of_le hlog4 hlogT_ge
  have hC0_le : C0 ≤ (C0 / Real.log 4) * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog4]
    have := mul_le_mul_of_nonneg_left hlogT_ge hC0pos.le
    linarith
  have hfinal : Real.log (M / ‖riemannZeta c‖) ≤
      (2 * (ABound : ℝ) + C0 / Real.log 4) * Real.log T := by
    have h1 : Real.log (M / ‖riemannZeta c‖) ≤ Real.log M + Real.log 3 := by
      rw [hlogM_div]
      have : - Real.log ‖riemannZeta c‖ ≤ Real.log 3 := by
        have := hlog_c_lb
        rw [hlog3] at this
        linarith
      linarith
    have h2 : Real.log M + Real.log 3 ≤
        Real.log (CBound + 1) + (ABound : ℝ) * Real.log (T + 3.4) + Real.log 3 := by
      linarith
    have h3 : Real.log (CBound + 1) + (ABound : ℝ) * Real.log (T + 3.4) + Real.log 3 ≤
        Real.log (CBound + 1) + (ABound : ℝ) * (2 * Real.log T) + Real.log 3 := by
      linarith
    have h4 : Real.log (CBound + 1) + (ABound : ℝ) * (2 * Real.log T) + Real.log 3 =
        2 * (ABound : ℝ) * Real.log T + C0 := by
      rw [hC0_def]; ring
    have h5 : 2 * (ABound : ℝ) * Real.log T + C0 ≤
        2 * (ABound : ℝ) * Real.log T + (C0 / Real.log 4) * Real.log T := by
      linarith
    have h6 : 2 * (ABound : ℝ) * Real.log T + (C0 / Real.log 4) * Real.log T =
        (2 * (ABound : ℝ) + C0 / Real.log 4) * Real.log T := by ring
    calc Real.log (M / ‖riemannZeta c‖)
        ≤ Real.log M + Real.log 3 := h1
      _ ≤ Real.log (CBound + 1) + (ABound : ℝ) * Real.log (T + 3.4) + Real.log 3 := h2
      _ ≤ Real.log (CBound + 1) + (ABound : ℝ) * (2 * Real.log T) + Real.log 3 := h3
      _ = 2 * (ABound : ℝ) * Real.log T + C0 := h4
      _ ≤ 2 * (ABound : ℝ) * Real.log T + (C0 / Real.log 4) * Real.log T := h5
      _ = (2 * (ABound : ℝ) + C0 / Real.log 4) * Real.log T := h6
  rw [hK_def, div_mul_eq_mul_div, le_div_iff₀ hL0]
  calc Real.log (M / ‖riemannZeta c‖) / Real.log (1.9 / 1.6) * Real.log (1.9 / 1.6)
      = Real.log (M / ‖riemannZeta c‖) := by field_simp
    _ ≤ (2 * (ABound : ℝ) + C0 / Real.log 4) * Real.log T := hfinal
    _ = (2 * (ABound : ℝ) + C0 / Real.log 4) * Real.log T := by ring

end

end RHV2Fresh
