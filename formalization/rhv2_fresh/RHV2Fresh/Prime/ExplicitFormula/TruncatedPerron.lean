/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.PerronPrincipalParts
import RHV2Fresh.Prime.ExplicitFormula.FreshRectangleResidue

/-!
# RHV2 Fresh — the truncated Perron formula for a single ratio (piece "P1")

This module proves, from Mathlib primitives and the repo's own rectangle
residue machinery in `FreshRectangleResidue.lean`, the classical truncated
Perron inversion estimate for the single ratio kernel `y^s/s`:

  cTruncatedPerron y c T = (1/(2*pi*i)) * integral_{c-iT}^{c+iT} y^s/s ds

satisfies

  |cTruncatedPerron y c T - 1|   <= y^c / (pi*T*log y)          (y > 1)
  |cTruncatedPerron y c T|       <= y^c / (pi*T*|log y|)        (0 < y < 1)
  |cTruncatedPerron 1 c T - 1/2| <= c / (pi*T)                  (y = 1)

Mathlib has no Perron inversion theorem; this file supplies it, reusing the
repo's `thm_freshRectangleIntegral_finiteSimplePoles_of_localBigO` residue
theorem for the y != 1 cases and a direct antiderivative computation for
y = 1.

No sorry, no admit, no new axiom.
-/

namespace RHV2Fresh

noncomputable section

open Complex Filter Set Topology intervalIntegral Asymptotics
open scoped Interval

/-- The truncated Perron integral of the single ratio kernel `y^s/s`,
centered on the vertical line `Re s = c`, cut off at height `T`. -/
noncomputable def cTruncatedPerron (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * cFreshVIntegral (fun s => (y : ℂ) ^ s / s) c (-T) T

/-! ## Common analytic facts about the kernel `y^s` -/

/-- For `y != 0`, the entire function `s -> y^s` is analytic at every point. -/
private lemma fresh_cpow_const_analyticAt {y : ℝ} (hy0 : y ≠ 0) (p : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (y : ℂ) ^ s) p := by
  have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hEq : (fun s : ℂ => (y : ℂ) ^ s) =
      fun s : ℂ => Complex.exp (Complex.log y * s) := by
    funext s
    rw [Complex.cpow_def_of_ne_zero hy0']
  rw [hEq]
  exact (analyticAt_const.mul analyticAt_id).cexp

/-- The kernel `y^s/s` is holomorphic on any set avoiding the origin. -/
private lemma fresh_perronKernel_differentiableOn_offZero
    {y : ℝ} (hy0 : y ≠ 0) {U : Set ℂ} (hU : (0 : ℂ) ∉ U) :
    DifferentiableOn ℂ (fun s => (y : ℂ) ^ s / s) U := by
  intro s hs
  have hsne : s ≠ 0 := fun h => hU (h ▸ hs)
  exact ((fresh_cpow_const_analyticAt hy0 s).differentiableAt.div
    differentiableAt_id hsne).differentiableWithinAt

/-- The principal part of `y^s/s` at the pole `0` is exactly `1/(s-0)`. -/
private lemma fresh_perronKernel_sub_principal_isBigO {y : ℝ} (hy0 : y ≠ 0) :
    ((fun s : ℂ => (y : ℂ) ^ s / s) - fun s => (1 : ℂ) / (s - 0))
      =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
  set F : ℂ → ℂ := fun s => (y : ℂ) ^ s with hFdef
  have hF : AnalyticAt ℂ F (0 : ℂ) := fresh_cpow_const_analyticAt hy0 0
  have hDQ := thm_analytic_differenceQuotient_isBigO hF
  have hEqFun :
      ((fun s : ℂ => (y : ℂ) ^ s / s) - fun s => (1 : ℂ) / (s - 0)) =
        fun s => (F s - F 0) / (s - 0) := by
    funext s
    by_cases hs : s = 0
    · simp [hs, F]
    · simp only [Pi.sub_apply, sub_zero, hFdef]
      have hF0 : (y : ℂ) ^ (0 : ℂ) = 1 := Complex.cpow_zero _
      rw [hF0]
      field_simp
  rw [hEqFun]
  exact hDQ

/-! ## Real antiderivative of `y^sigma` on the real line -/

private lemma fresh_continuous_rpow_const_base {y : ℝ} (hy : 0 < y) :
    Continuous (fun t : ℝ => y ^ t) := by
  have hEq : (fun t : ℝ => y ^ t) = fun t => Real.exp (Real.log y * t) := by
    funext t
    rw [Real.rpow_def_of_pos hy]
  rw [hEq]
  fun_prop

private lemma fresh_hasDerivAt_rpow_const_base {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y ^ s) (Real.log y * y ^ t) t := by
  simpa using (hasDerivAt_id' (𝕜 := ℝ) (x := t)).const_rpow hy

private lemma fresh_hasDerivAt_rpow_div_log
    {y : ℝ} (hy : 0 < y) (hy1 : Real.log y ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y ^ s / Real.log y) (y ^ t) t := by
  have h := (fresh_hasDerivAt_rpow_const_base hy t).div_const (Real.log y)
  have hEq : Real.log y * y ^ t / Real.log y = y ^ t := by field_simp
  rwa [hEq] at h

private lemma fresh_integral_rpow_base
    {y : ℝ} (hy : 0 < y) (hy1 : Real.log y ≠ 0) (a b : ℝ) :
    ∫ σ in a..b, y ^ σ = (y ^ b - y ^ a) / Real.log y := by
  have hderiv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => y ^ s / Real.log y) (y ^ σ) σ :=
    fun σ _ => fresh_hasDerivAt_rpow_div_log hy hy1 σ
  have hcont : IntervalIntegrable (fun σ : ℝ => y ^ σ) MeasureTheory.volume a b :=
    (fresh_continuous_rpow_const_base hy).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, sub_div]

/-- `arctan x <= x` for `x >= 0`. Not present in Mathlib under this name;
proved here from the derivative bound `arctan' <= 1`. -/
private lemma fresh_arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : Monotone (fun t : ℝ => t - Real.arctan t) := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_id.sub Real.differentiable_arctan
    · intro t
      have hd : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv]
      have hpos : (0:ℝ) < 1 + t ^ 2 := by positivity
      rw [sub_nonneg, div_le_one hpos]
      nlinarith [sq_nonneg t]
  have h0 := hmono hx
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

/-! ## Norm bounds on the horizontal and vertical contour pieces -/

/-- On the horizontal segment at height `h`, the kernel `y^s/s` is bounded by
`y^sigma / |h|`. -/
private lemma fresh_H_norm_le_integral
    {y : ℝ} (hy : 0 < y) {a b h : ℝ} (hab : a ≤ b) (hh : h ≠ 0) :
    ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) a b h‖ ≤ ∫ σ in a..b, y ^ σ / |h| := by
  unfold cFreshHIntegral
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · apply Filter.Eventually.of_forall
    intro σ _
    have hpt : ((σ : ℂ) + (h : ℂ) * Complex.I).re = σ := by simp
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hpt]
    have hbound : |h| ≤ ‖(σ : ℂ) + (h : ℂ) * Complex.I‖ := by
      have habs := Complex.abs_im_le_norm ((σ : ℂ) + (h : ℂ) * Complex.I)
      simpa using habs
    exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hy σ).le (abs_pos.mpr hh) hbound
  · exact ((fresh_continuous_rpow_const_base hy).div_const |h|).intervalIntegrable a b

/-- On the vertical segment at abscissa `x`, the kernel `y^s/s` is bounded by
the constant `y^x / |x|`. -/
private lemma fresh_V_norm_le_integral
    {y : ℝ} (hy : 0 < y) {x a b : ℝ} (hab : a ≤ b) (hx : x ≠ 0) :
    ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) x a b‖ ≤ ∫ _t in a..b, y ^ x / |x| := by
  unfold cFreshVIntegral
  rw [norm_mul, Complex.norm_I, one_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · apply Filter.Eventually.of_forall
    intro t _
    have hpt : ((x : ℂ) + (t : ℂ) * Complex.I).re = x := by simp
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hpt]
    have hbound : |x| ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
      have habs := Complex.abs_re_le_norm ((x : ℂ) + (t : ℂ) * Complex.I)
      simpa using habs
    exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hy x).le (abs_pos.mpr hx) hbound
  · exact continuous_const.intervalIntegrable a b

/-! ## The rectangle identity for `y != 1` -/

/-- For every `A > 0`, the residue theorem on the rectangle
`(-A - Ti) .. (c + Ti)` (case `y > 1`, pole enclosed) or the rectangle
`(c - Ti) .. (A + Ti)` (case `y < 1`, no pole) turns
`cTruncatedPerron y c T` into a boundary-integral remainder. This lemma
packages the `y > 1` rectangle identity. -/
private lemma fresh_truncatedPerron_gt_one_rectangleIdentity
    {y c T : ℝ} (hy0 : y ≠ 0) (hc : 0 < c) (hT : 0 < T)
    {A : ℝ} (hA : 0 < A) :
    cTruncatedPerron y c T - 1 =
      (1 / (2 * Real.pi * Complex.I)) *
        (cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T -
          cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T) +
          cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c T) := by
  set f : ℂ → ℂ := fun s => (y : ℂ) ^ s / s with hfdef
  set z : ℂ := (⟨-A, -T⟩ : ℂ) with hzdef
  set w : ℂ := (⟨c, T⟩ : ℂ) with hwdef
  have hzre : z.re = -A := rfl
  have hzim : z.im = -T := rfl
  have hwre : w.re = c := rfl
  have hwim : w.im = T := rfl
  have hRe : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have hIm : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hInterior : ∀ p ∈ ({0} : Finset ℂ), Rectangle z w ∈ 𝓝 p := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    rw [rectangle_mem_nhds_iff, mem_reProdIm, hzre, hzim, hwre, hwim,
      Complex.zero_re, Complex.zero_im]
    exact ⟨mem_uIoo_of_lt (by linarith) hc, mem_uIoo_of_lt (by linarith) hT⟩
  have hHoloOff : PFreshHolomorphicOn f (Rectangle z w \ (({0} : Finset ℂ) : Set ℂ)) :=
    fresh_perronKernel_differentiableOn_offZero hy0 (by simp)
  have hLocalPrincipal : ∀ p ∈ ({0} : Finset ℂ),
      (f - fun s => (1 : ℂ) / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact fresh_perronKernel_sub_principal_isBigO hy0
  have hRes :=
    thm_freshRectangleIntegral_finiteSimplePoles_of_localBigO
      ({0} : Finset ℂ) (fun _ => (1 : ℂ)) hRe hIm hInterior hHoloOff hLocalPrincipal
  simp only [Finset.sum_singleton] at hRes
  unfold cFreshRectangleIntegralNormalized cFreshRectangleIntegral at hRes
  rw [hzre, hzim, hwre, hwim] at hRes
  have hCT : cTruncatedPerron y c T =
      (1 / (2 * Real.pi * Complex.I)) * cFreshVIntegral f c (-T) T := rfl
  rw [hCT]
  linear_combination hRes

private lemma fresh_norm_inv_two_pi_I : ‖(1 : ℂ) / (2 * Real.pi * Complex.I)‖ = 1 / (2 * Real.pi) := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, h2, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

/-- **Truncated Perron formula, `y > 1`.** -/
theorem thm_truncatedPerron_gt_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖cTruncatedPerron y c T - 1‖ ≤ y ^ c / (Real.pi * T * Real.log y) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hy0' : y ≠ 0 := hy0.ne'
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set L : ℝ := y ^ c / (Real.pi * T * Real.log y) with hLdef
  set g : ℝ → ℝ := fun A => (T * (y ^ (-A) / A) + y ^ c / (T * Real.log y)) / Real.pi
    with hgdef
  have hBoundA : ∀ A : ℝ, 0 < A → ‖cTruncatedPerron y c T - 1‖ ≤ g A := by
    intro A hA
    rw [fresh_truncatedPerron_gt_one_rectangleIdentity hy0' hc hT hA, norm_mul,
      fresh_norm_inv_two_pi_I]
    have hAne : A ≠ 0 := hA.ne'
    have hnegAne : -A ≠ 0 := neg_ne_zero.mpr hAne
    have hTne : T ≠ 0 := hT.ne'
    have hnegTne : -T ≠ 0 := neg_ne_zero.mpr hTne
    have hab1 : (-A : ℝ) ≤ T := by linarith
    have hab2 : (-A : ℝ) ≤ c := by linarith
    have hV : ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T‖ ≤
        2 * T * (y ^ (-A) / A) := by
      have hb := fresh_V_norm_le_integral hy0 (x := -A) (a := -T) (b := T)
        (by linarith) hnegAne
      rw [intervalIntegral.integral_const] at hb
      rw [abs_neg, abs_of_pos hA] at hb
      calc ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T‖
          ≤ (T - -T) • (y ^ (-A) / A) := hb
        _ = 2 * T * (y ^ (-A) / A) := by rw [smul_eq_mul]; ring
    have hX : ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T)‖ ≤
        y ^ c / (T * Real.log y) := by
      have hb := fresh_H_norm_le_integral hy0 (a := -A) (b := c) (h := -T) hab2 hnegTne
      rw [abs_neg, abs_of_pos hT] at hb
      have hInt : (∫ σ in (-A : ℝ)..c, y ^ σ / T) = (y ^ c - y ^ (-A)) / (T * Real.log y) := by
        rw [intervalIntegral.integral_div, fresh_integral_rpow_base hy0 hlogy.ne' (-A) c,
          div_div, mul_comm (Real.log y) T]
      rw [hInt] at hb
      have hpos : (0:ℝ) < y ^ (-A) := Real.rpow_pos_of_pos hy0 _
      have hposT : (0:ℝ) < T * Real.log y := by positivity
      calc ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T)‖
          ≤ (y ^ c - y ^ (-A)) / (T * Real.log y) := hb
        _ ≤ y ^ c / (T * Real.log y) :=
            div_le_div_of_nonneg_right (by linarith) hposT.le
    have hY : ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c T‖ ≤
        y ^ c / (T * Real.log y) := by
      have hb := fresh_H_norm_le_integral hy0 (a := -A) (b := c) (h := T) hab2 hTne
      rw [abs_of_pos hT] at hb
      have hInt : (∫ σ in (-A : ℝ)..c, y ^ σ / T) = (y ^ c - y ^ (-A)) / (T * Real.log y) := by
        rw [intervalIntegral.integral_div, fresh_integral_rpow_base hy0 hlogy.ne' (-A) c,
          div_div, mul_comm (Real.log y) T]
      rw [hInt] at hb
      have hpos : (0:ℝ) < y ^ (-A) := Real.rpow_pos_of_pos hy0 _
      have hposT : (0:ℝ) < T * Real.log y := by positivity
      calc ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c T‖
          ≤ (y ^ c - y ^ (-A)) / (T * Real.log y) := hb
        _ ≤ y ^ c / (T * Real.log y) :=
            div_le_div_of_nonneg_right (by linarith) hposT.le
    have hTri :
        ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T -
            cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T) +
            cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c T‖ ≤
        2 * T * (y ^ (-A) / A) + y ^ c / (T * Real.log y) + y ^ c / (T * Real.log y) := by
      have h1 := norm_add_le
        (cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T -
          cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T))
        (cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c T)
      have h2 := norm_sub_le
        (cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T)
        (cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T))
      linarith
    calc 1 / (2 * Real.pi) *
          ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) (-A) (-T) T -
              cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c (-T) +
              cFreshHIntegral (fun s => (y : ℂ) ^ s / s) (-A) c T‖
        ≤ 1 / (2 * Real.pi) *
            (2 * T * (y ^ (-A) / A) + y ^ c / (T * Real.log y) + y ^ c / (T * Real.log y)) :=
          mul_le_mul_of_nonneg_left hTri (by positivity)
      _ = g A := by rw [hgdef]; ring
  have hTendsto : Filter.Tendsto g Filter.atTop (nhds L) := by
    have hExpDecay : Filter.Tendsto (fun A : ℝ => y ^ (-A)) Filter.atTop (nhds 0) := by
      have hEq : (fun A : ℝ => y ^ (-A)) = fun A => Real.exp (-(A * Real.log y)) := by
        funext A
        rw [Real.rpow_def_of_pos hy0]
        congr 1
        ring
      rw [hEq]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.atTop_mul_const hlogy)
    have hInvA : Filter.Tendsto (fun A : ℝ => A⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hProd : Filter.Tendsto (fun A : ℝ => y ^ (-A) / A) Filter.atTop (nhds 0) := by
      have := hExpDecay.mul hInvA
      simpa [div_eq_mul_inv] using this
    have hFirst : Filter.Tendsto (fun A : ℝ => T * (y ^ (-A) / A)) Filter.atTop (nhds 0) := by
      simpa using hProd.const_mul T
    have hSum : Filter.Tendsto
        (fun A : ℝ => T * (y ^ (-A) / A) + y ^ c / (T * Real.log y))
        Filter.atTop (nhds (0 + y ^ c / (T * Real.log y))) :=
      hFirst.add tendsto_const_nhds
    rw [hgdef]
    have hFinal := hSum.div_const Real.pi
    rw [hLdef]
    convert hFinal using 2
    field_simp
    ring
  have hEventually : ∀ᶠ A : ℝ in Filter.atTop, ‖cTruncatedPerron y c T - 1‖ ≤ g A := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with A hA
    exact hBoundA A hA
  exact ge_of_tendsto hTendsto hEventually

/-! ## The rectangle identity for `0 < y < 1` -/

/-- For every `A > c`, the residue theorem on the rectangle `(c - Ti) .. (A + Ti)`
(no pole inside, since the whole rectangle has real part `>= c > 0`) turns
`cTruncatedPerron y c T` directly into a boundary-integral remainder, with no
residue term. -/
private lemma fresh_truncatedPerron_lt_one_rectangleIdentity
    {y c T : ℝ} (hy0 : y ≠ 0) (hc : 0 < c) (hT : 0 < T)
    {A : ℝ} (hcA : c < A) :
    cTruncatedPerron y c T =
      (1 / (2 * Real.pi * Complex.I)) *
        (cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T) -
          cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T +
          cFreshVIntegral (fun s => (y : ℂ) ^ s / s) A (-T) T) := by
  set f : ℂ → ℂ := fun s => (y : ℂ) ^ s / s with hfdef
  set z : ℂ := (⟨c, -T⟩ : ℂ) with hzdef
  set w : ℂ := (⟨A, T⟩ : ℂ) with hwdef
  have hzre : z.re = c := rfl
  have hzim : z.im = -T := rfl
  have hwre : w.re = A := rfl
  have hwim : w.im = T := rfl
  have hRe : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have hIm : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hU : (0 : ℂ) ∉ Rectangle z w \ ((∅ : Finset ℂ) : Set ℂ) := by
    intro hmem
    have hmemR := hmem.1
    rw [Rectangle, mem_reProdIm] at hmemR
    rw [hzre, hwre, Complex.zero_re] at hmemR
    rw [Set.uIcc_of_le (by linarith : c ≤ A)] at hmemR
    have h1 := hmemR.1
    rw [Set.mem_Icc] at h1
    linarith [h1.1]
  have hHoloOff : PFreshHolomorphicOn f (Rectangle z w \ ((∅ : Finset ℂ) : Set ℂ)) :=
    fresh_perronKernel_differentiableOn_offZero hy0 hU
  have hRes :=
    thm_freshRectangleIntegral_finiteSimplePoles_of_localBigO
      (∅ : Finset ℂ) (fun _ => (0 : ℂ)) hRe hIm
      (by simp)
      hHoloOff
      (by simp)
  simp only [Finset.sum_empty] at hRes
  unfold cFreshRectangleIntegralNormalized cFreshRectangleIntegral at hRes
  rw [hzre, hzim, hwre, hwim] at hRes
  have hCT : cTruncatedPerron y c T =
      (1 / (2 * Real.pi * Complex.I)) * cFreshVIntegral f c (-T) T := rfl
  rw [hCT]
  linear_combination -hRes

/-- **Truncated Perron formula, `0 < y < 1`.** -/
theorem thm_truncatedPerron_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    ‖cTruncatedPerron y c T‖ ≤ y ^ c / (Real.pi * T * |Real.log y|) := by
  have hy0' : y ≠ 0 := hy0.ne'
  have hlogy : Real.log y < 0 := Real.log_neg hy0 hy
  have habs : |Real.log y| = -Real.log y := abs_of_neg hlogy
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set L : ℝ := y ^ c / (Real.pi * T * |Real.log y|) with hLdef
  set g : ℝ → ℝ := fun A => (T * (y ^ A / A) + y ^ c / (T * |Real.log y|)) / Real.pi
    with hgdef
  have hBoundA : ∀ A : ℝ, c < A → ‖cTruncatedPerron y c T‖ ≤ g A := by
    intro A hcA
    rw [fresh_truncatedPerron_lt_one_rectangleIdentity hy0' hc hT hcA, norm_mul,
      fresh_norm_inv_two_pi_I]
    have hApos : (0 : ℝ) < A := by linarith
    have hAne : A ≠ 0 := hApos.ne'
    have hTne : T ≠ 0 := hT.ne'
    have hnegTne : -T ≠ 0 := neg_ne_zero.mpr hTne
    have hcA' : c ≤ A := hcA.le
    have hV : ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) A (-T) T‖ ≤
        2 * T * (y ^ A / A) := by
      have hb := fresh_V_norm_le_integral hy0 (x := A) (a := -T) (b := T)
        (by linarith) hAne
      rw [intervalIntegral.integral_const] at hb
      rw [abs_of_pos hApos] at hb
      calc ‖cFreshVIntegral (fun s => (y : ℂ) ^ s / s) A (-T) T‖
          ≤ (T - -T) • (y ^ A / A) := hb
        _ = 2 * T * (y ^ A / A) := by rw [smul_eq_mul]; ring
    have hInt : (∫ σ in c..A, y ^ σ / T) = (y ^ c - y ^ A) / (T * |Real.log y|) := by
      rw [intervalIntegral.integral_div, fresh_integral_rpow_base hy0 hlogy.ne c A, habs]
      field_simp
      ring
    have hX : ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T)‖ ≤
        y ^ c / (T * |Real.log y|) := by
      have hb := fresh_H_norm_le_integral hy0 (a := c) (b := A) (h := -T) hcA' hnegTne
      rw [abs_neg, abs_of_pos hT] at hb
      rw [hInt] at hb
      have hposA : (0 : ℝ) < y ^ A := Real.rpow_pos_of_pos hy0 _
      have hposlog : (0 : ℝ) < |Real.log y| := abs_pos.mpr hlogy.ne
      have hposT : (0 : ℝ) < T * |Real.log y| := mul_pos hT hposlog
      calc ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T)‖
          ≤ (y ^ c - y ^ A) / (T * |Real.log y|) := hb
        _ ≤ y ^ c / (T * |Real.log y|) :=
            div_le_div_of_nonneg_right (by linarith) hposT.le
    have hY : ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T‖ ≤
        y ^ c / (T * |Real.log y|) := by
      have hb := fresh_H_norm_le_integral hy0 (a := c) (b := A) (h := T) hcA' hTne
      rw [abs_of_pos hT] at hb
      rw [hInt] at hb
      have hposA : (0 : ℝ) < y ^ A := Real.rpow_pos_of_pos hy0 _
      have hposlog : (0 : ℝ) < |Real.log y| := abs_pos.mpr hlogy.ne
      have hposT : (0 : ℝ) < T * |Real.log y| := mul_pos hT hposlog
      calc ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T‖
          ≤ (y ^ c - y ^ A) / (T * |Real.log y|) := hb
        _ ≤ y ^ c / (T * |Real.log y|) :=
            div_le_div_of_nonneg_right (by linarith) hposT.le
    have hTri :
        ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T) -
            cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T +
            cFreshVIntegral (fun s => (y : ℂ) ^ s / s) A (-T) T‖ ≤
        y ^ c / (T * |Real.log y|) + y ^ c / (T * |Real.log y|) + 2 * T * (y ^ A / A) := by
      have h1 := norm_add_le
        (cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T) -
          cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T)
        (cFreshVIntegral (fun s => (y : ℂ) ^ s / s) A (-T) T)
      have h2 := norm_sub_le
        (cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T))
        (cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T)
      linarith
    calc 1 / (2 * Real.pi) *
          ‖cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A (-T) -
              cFreshHIntegral (fun s => (y : ℂ) ^ s / s) c A T +
              cFreshVIntegral (fun s => (y : ℂ) ^ s / s) A (-T) T‖
        ≤ 1 / (2 * Real.pi) *
            (y ^ c / (T * |Real.log y|) + y ^ c / (T * |Real.log y|) +
              2 * T * (y ^ A / A)) :=
          mul_le_mul_of_nonneg_left hTri (by positivity)
      _ = g A := by rw [hgdef]; ring
  have hTendsto : Filter.Tendsto g Filter.atTop (nhds L) := by
    have hExpDecay : Filter.Tendsto (fun A : ℝ => y ^ A) Filter.atTop (nhds 0) := by
      have hEq : (fun A : ℝ => y ^ A) = fun A => Real.exp (Real.log y * A) := by
        funext A
        rw [Real.rpow_def_of_pos hy0]
      rw [hEq]
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hlogy)
    have hInvA : Filter.Tendsto (fun A : ℝ => A⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hProd : Filter.Tendsto (fun A : ℝ => y ^ A / A) Filter.atTop (nhds 0) := by
      have := hExpDecay.mul hInvA
      simpa [div_eq_mul_inv] using this
    have hFirst : Filter.Tendsto (fun A : ℝ => T * (y ^ A / A)) Filter.atTop (nhds 0) := by
      simpa using hProd.const_mul T
    have hSum : Filter.Tendsto
        (fun A : ℝ => T * (y ^ A / A) + y ^ c / (T * |Real.log y|))
        Filter.atTop (nhds (0 + y ^ c / (T * |Real.log y|))) :=
      hFirst.add tendsto_const_nhds
    rw [hgdef]
    have hFinal := hSum.div_const Real.pi
    rw [hLdef]
    convert hFinal using 2
    field_simp
    ring
  have hEventually : ∀ᶠ A : ℝ in Filter.atTop, ‖cTruncatedPerron y c T‖ ≤ g A := by
    filter_upwards [Filter.eventually_gt_atTop c] with A hA
    exact hBoundA A hA
  exact ge_of_tendsto hTendsto hEventually

/-! ## The case `y = 1`: direct antiderivative computation -/

/-- The reflection identity `1/(c+tI) + 1/(c-tI) = 2c/(c^2+t^2)`, obtained purely
from `z + conj z = 2 re z` and `z * conj z = normSq z`, without ever expanding
`I^2 = -1` by hand. -/
private lemma fresh_reciprocal_reflection_sum {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (1 : ℂ) / ((c : ℂ) + t * Complex.I) + (1 : ℂ) / ((c : ℂ) - t * Complex.I) =
      ((2 * c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hzre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
  have hzne : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = (0 : ℂ).re := congrArg Complex.re h
    rw [hzre, Complex.zero_re] at hre
    exact hc.ne' hre
  have hwre : ((c : ℂ) - (t : ℂ) * Complex.I).re = c := by simp
  have hwne : ((c : ℂ) - (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre : ((c : ℂ) - (t : ℂ) * Complex.I).re = (0 : ℂ).re := congrArg Complex.re h
    rw [hwre, Complex.zero_re] at hre
    exact hc.ne' hre
  have hconjz : (starRingEnd ℂ) ((c : ℂ) + (t : ℂ) * Complex.I) =
      (c : ℂ) - (t : ℂ) * Complex.I := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hnormSq : Complex.normSq ((c : ℂ) + (t : ℂ) * Complex.I) = c ^ 2 + t ^ 2 :=
    Complex.normSq_add_mul_I c t
  have hmulconj : ((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) - (t : ℂ) * Complex.I) =
      ((c ^ 2 + t ^ 2 : ℝ) : ℂ) := by
    rw [← hconjz, Complex.mul_conj, hnormSq]
  rw [div_add_div _ _ hzne hwne, one_mul, mul_one]
  rw [show (c : ℂ) - (t : ℂ) * Complex.I + ((c : ℂ) + (t : ℂ) * Complex.I) =
      ((2 * c : ℝ) : ℂ) from by push_cast; ring]
  rw [hmulconj, Complex.ofReal_div]

/-- **Truncated Perron formula, `y = 1`.** -/
theorem thm_truncatedPerron_eq_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖cTruncatedPerron 1 c T - 1 / 2‖ ≤ c / (Real.pi * T) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcne : c ≠ 0 := hc.ne'
  -- Step 1: the raw kernel at `y = 1` collapses to `1/s`.
  have hfeq : (fun s : ℂ => ((1 : ℝ) : ℂ) ^ s / s) = fun s : ℂ => 1 / s := by
    funext s
    rw [Complex.ofReal_one, Complex.one_cpow]
  have hCT : cTruncatedPerron 1 c T =
      (1 / (2 * Real.pi * Complex.I)) * cFreshVIntegral (fun s => 1 / s) c (-T) T := by
    show (1 / (2 * Real.pi * Complex.I)) *
        cFreshVIntegral (fun s => ((1 : ℝ) : ℂ) ^ s / s) c (-T) T = _
    rw [hfeq]
  -- Step 2: reduce to a purely real integral via the reflection identity.
  have hreflect :
      (∫ t in (-T : ℝ)..T, (1 : ℂ) / ((c : ℂ) + t * Complex.I)) =
        ∫ t in (-T : ℝ)..T, (1 : ℂ) / ((c : ℂ) - t * Complex.I) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => (1 : ℂ) / ((c : ℂ) - t * Complex.I)) (a := -T) (b := T)
    simp only [neg_neg, Complex.ofReal_neg, neg_mul, sub_neg_eq_add] at h
    exact h
  have hintegrableP : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + t * Complex.I))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    intro h
    have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = (0 : ℂ).re := congrArg Complex.re h
    simp at hre
    exact hc.ne' hre
  have hintegrableM : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) - t * Complex.I))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    intro h
    have hre : ((c : ℂ) - (t : ℂ) * Complex.I).re = (0 : ℂ).re := congrArg Complex.re h
    simp at hre
    exact hc.ne' hre
  have hsplit :
      (2 : ℂ) * ∫ t in (-T : ℝ)..T, (1 : ℂ) / ((c : ℂ) + t * Complex.I) =
        ∫ t in (-T : ℝ)..T, ((2 * c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    have hadd := intervalIntegral.integral_add hintegrableP hintegrableM
    have hpointwise : (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + t * Complex.I) +
        (1 : ℂ) / ((c : ℂ) - t * Complex.I)) =
        fun t : ℝ => ((2 * c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      funext t
      exact fresh_reciprocal_reflection_sum hc t
    rw [hpointwise] at hadd
    rw [hadd, ← hreflect, two_mul]
  have hordinaryIntegral :
      (∫ t in (-T : ℝ)..T, 2 * c / (c ^ 2 + t ^ 2)) = 4 * Real.arctan (T / c) := by
    have h := integral_inv_sq_add_sq (a := -T) (b := T) hcne
    have heq1 : (∫ t in (-T : ℝ)..T, 2 * c / (c ^ 2 + t ^ 2)) =
        (2 * c) * ∫ t in (-T : ℝ)..T, (c ^ 2 + t ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      exact intervalIntegral.integral_const_mul (2 * c) (fun t => (c ^ 2 + t ^ 2)⁻¹)
    rw [heq1, h, neg_div, Real.arctan_neg, sub_neg_eq_add, ← mul_assoc]
    have hcc : 2 * c * c⁻¹ = 2 := by field_simp
    rw [hcc]
    ring
  have hCastIntegral :
      (∫ t in (-T : ℝ)..T, ((2 * c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) =
        ((4 * Real.arctan (T / c) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, hordinaryIntegral]
  have hVreal :
      cFreshVIntegral (fun s => 1 / s) c (-T) T =
        Complex.I * ((4 * Real.arctan (T / c) : ℝ) : ℂ) / 2 := by
    show Complex.I * ∫ t in (-T : ℝ)..T, (1 : ℂ) / ((c : ℂ) + t * Complex.I) =
        Complex.I * ((4 * Real.arctan (T / c) : ℝ) : ℂ) / 2
    have hval : ∫ t in (-T : ℝ)..T, (1 : ℂ) / ((c : ℂ) + t * Complex.I) =
        ((4 * Real.arctan (T / c) : ℝ) : ℂ) / 2 := by
      have hthis : (2 : ℂ) *
          (∫ t in (-T : ℝ)..T, (1 : ℂ) / ((c : ℂ) + t * Complex.I)) =
            ((4 * Real.arctan (T / c) : ℝ) : ℂ) := by
        rw [hsplit, hCastIntegral]
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      rw [eq_div_iff h2, mul_comm]
      exact hthis
    rw [hval]
    ring
  have hfinal : cTruncatedPerron 1 c T =
      ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) := by
    rw [hCT, hVreal]
    have hπne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have hIne : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
    ring
  rw [hfinal]
  have hnormeq : ‖((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) - 1 / 2‖ =
      |Real.arctan (T / c) / Real.pi - 1 / 2| := by
    have : ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) - 1 / 2 =
        ((Real.arctan (T / c) / Real.pi - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [hnormeq]
  have harctanInv : Real.arctan (T / c) = Real.pi / 2 - Real.arctan (c / T) := by
    have hTc : (c / T)⁻¹ = T / c := by
      rw [inv_div]
    rw [← hTc]
    exact Real.arctan_inv_of_pos (by positivity)
  have heqDiff : Real.arctan (T / c) / Real.pi - 1 / 2 =
      -(Real.arctan (c / T) / Real.pi) := by
    rw [harctanInv]
    field_simp
    ring
  rw [heqDiff, abs_neg, abs_of_nonneg (by positivity)]
  have harctanBound : Real.arctan (c / T) ≤ c / T := fresh_arctan_le_self (by positivity)
  calc Real.arctan (c / T) / Real.pi ≤ (c / T) / Real.pi :=
        div_le_div_of_nonneg_right harctanBound hπ.le
    _ = c / (Real.pi * T) := by rw [div_div, mul_comm]

end

end RHV2Fresh
