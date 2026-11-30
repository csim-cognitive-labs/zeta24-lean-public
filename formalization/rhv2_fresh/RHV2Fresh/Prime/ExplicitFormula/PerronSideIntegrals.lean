/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.PerronBoundaryDecay

/-!
# RHV2 Fresh — the safe left vertical and far-left horizontal contributions vanish

ACTIVE_ROUTE — M9a (master joint #3), contract §4.3 E/F of the V3 Lean master.

This module turns the pointwise majorants of `PerronBoundaryDecay.lean` into genuine INTEGRAL
statements, and then into `Tendsto ... (nhds 0)`.  Producing a pointwise bound is not producing a
side of the contour: the quantitative gate demanded by the master is

~~~text
BOUND ON INTEGRAND → INTEGRAL BOUND → RHS AS A FUNCTION OF R → PROVE RHS → 0
~~~

and it is run here for both sides.

* **P5, left vertical** `Re s = -L(R)`, `Im s ∈ [-H(R), H(R)]`.  The linear majorant suffices:
  the integrand is at most `2 C x ^ (-L(R))` uniformly, the side has length `2 H(R)`, and since
  `L(R) = 2⌊H(R)⌋ + 1 ≥ H(R)` the product `H(R) x ^ (-H(R))` decays exponentially.

* **P4b, far-left horizontal** `Re s ∈ [-L(R), -1]`, `Im s = ±H(R)`.  Here the linear majorant
  is NOT enough — see the correction recorded in contract §4.3 D.  With the sublinear bound the
  integrand is at most `2 C x ^ sigma / √(H(R))`, and `∫ x ^ sigma` over `(-∞, -1]` is the finite
  constant `1 / (x log x)`, so the whole side is `O(1 / √(H(R)))`.

No `sorry`, no `admit`, no new `axiom`.  No zero-free premise.
-/

noncomputable section

namespace RHV2Fresh

open Complex Filter MeasureTheory
open scoped Topology

/-! ## The elementary weight integral `∫ x ^ sigma` -/

/-- `x ^ u / log x` is an antiderivative of `x ^ u` for a fixed base `x > 1`. -/
private lemma hasDerivAt_rpow_antideriv {x : ℝ} (hx : 1 < x) (sigma : ℝ) :
    HasDerivAt (fun u : ℝ => x ^ u / Real.log x) (x ^ sigma) sigma := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hfun : (fun u : ℝ => x ^ u / Real.log x)
      = fun u : ℝ => Real.exp (Real.log x * u) / Real.log x := by
    funext u
    rw [Real.rpow_def_of_pos hx0]
  rw [hfun]
  have h1 : HasDerivAt (fun u : ℝ => Real.log x * u) (Real.log x) sigma := by
    simpa using (hasDerivAt_id sigma).const_mul (Real.log x)
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (Real.log x * u))
      (Real.exp (Real.log x * sigma) * Real.log x) sigma :=
    (Real.hasDerivAt_exp _).comp sigma h1
  have h3 := h2.div_const (Real.log x)
  have heq : Real.exp (Real.log x * sigma) * Real.log x / Real.log x = x ^ sigma := by
    rw [mul_div_assoc, div_self hlog.ne', mul_one, Real.rpow_def_of_pos hx0]
  rwa [heq] at h3

private lemma continuous_rpow_base {x : ℝ} (hx : 1 < x) :
    Continuous (fun sigma : ℝ => x ^ sigma) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hfun : (fun sigma : ℝ => x ^ sigma)
      = fun sigma : ℝ => Real.exp (Real.log x * sigma) := by
    funext sigma
    rw [Real.rpow_def_of_pos hx0]
  rw [hfun]
  fun_prop

/-- The exact weight integral. -/
theorem lem_integral_rpow_base {x : ℝ} (hx : 1 < x) (a b : ℝ) :
    (∫ sigma in a..b, x ^ sigma) = (x ^ b - x ^ a) / Real.log x := by
  have hint : IntervalIntegrable (fun sigma : ℝ => x ^ sigma) volume a b :=
    (continuous_rpow_base hx).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun sigma _ => hasDerivAt_rpow_antideriv hx sigma) hint]
  ring

/-- **The far-left weight is uniformly bounded.**  However far left the contour goes, the total
weight `∫ x ^ sigma` over `[a, -1]` never exceeds the fixed constant `1 / (x log x)`.  This is
precisely why a majorant with no decaying prefactor cannot close P4b, and why the `1/√(H(R))`
prefactor supplied by the sublinear bound does. -/
theorem lem_integral_rpow_base_le {x : ℝ} (hx : 1 < x) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -1) :
    (∫ sigma in a..b, x ^ sigma) ≤ 1 / (x * Real.log x) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [lem_integral_rpow_base hx]
  have hxb : x ^ b ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hb
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hinv : x ^ (-1 : ℝ) = 1 / x := by
    rw [Real.rpow_neg_one, one_div]
  have hxx : x ^ b ≤ 1 / x := by rwa [hinv] at hxb
  have hnum : x ^ b - x ^ a ≤ 1 / x := by linarith
  calc (x ^ b - x ^ a) / Real.log x ≤ (1 / x) / Real.log x := by gcongr
    _ = 1 / (x * Real.log x) := by field_simp

/-! ## P5 — the safe left vertical side -/

/-- Exponential decay of `H * x ^ (-H)`. -/
private lemma tendsto_mul_rpow_neg_self {x : ℝ} (hx : 1 < x) :
    Tendsto (fun H : ℝ => H * x ^ (-H)) atTop (nhds 0) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hcomp : Tendsto (fun H : ℝ => Real.log x * H) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hlog tendsto_id
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcomp
  have hscaled := hbase.const_mul (Real.log x)⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr fun H => ?_
  change (Real.log x)⁻¹ * ((Real.log x * H) ^ (1 : ℕ) * Real.exp (-(Real.log x * H)))
      = H * x ^ (-H)
  rw [Real.rpow_def_of_pos hx0, pow_one]
  field_simp

/-- **P5 integral bound.**  The whole left vertical side, compact central segment included. -/
theorem thm_safeLeftVertical_integral_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x R : ℝ), 1 < x → 1 ≤ R →
      ‖cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x)
          (-(rSafeLeftAbscissa R)) (-(rSafeContourHeight R)) (rSafeContourHeight R)‖ ≤
        C * (rSafeContourHeight R * x ^ (-(rSafeContourHeight R))) := by
  obtain ⟨C, hC, hbound⟩ := thm_unsmoothedZetaPerronIntegrand_norm_le_safeLeftVertical
  refine ⟨4 * C, by positivity, fun x R hx hR => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hLeft : rSafeContourHeight R ≤ rSafeLeftAbscissa R :=
    le_of_lt (thm_safeLeftAbscissa_gt_safeContourHeight R)
  -- transport the pointwise bound to the safe height exponent
  have hpow : x ^ (-(rSafeLeftAbscissa R)) ≤ x ^ (-(rSafeContourHeight R)) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hconst : ∀ t ∈ Set.uIoc (-(rSafeContourHeight R)) (rSafeContourHeight R),
      ‖cUnsmoothedZetaPerronIntegrand x
        ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * C * x ^ (-(rSafeContourHeight R)) := by
    intro t _
    calc ‖cUnsmoothedZetaPerronIntegrand x
            ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 2 * C * x ^ (-(rSafeLeftAbscissa R)) := hbound x R t hx hR
      _ ≤ 2 * C * x ^ (-(rSafeContourHeight R)) := by
          have : (0 : ℝ) ≤ 2 * C := by positivity
          exact mul_le_mul_of_nonneg_left hpow this
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  unfold cFreshVIntegral
  rw [norm_mul, Complex.norm_I, one_mul]
  have hlen : |rSafeContourHeight R - -(rSafeContourHeight R)| = 2 * rSafeContourHeight R := by
    rw [show rSafeContourHeight R - -(rSafeContourHeight R) = 2 * rSafeContourHeight R by ring,
      abs_of_nonneg (by linarith)]
  rw [hlen] at hint
  have hcast : ((-(rSafeLeftAbscissa R) : ℝ) : ℂ) = (-(rSafeLeftAbscissa R) : ℂ) := by
    push_cast; ring
  rw [hcast]
  calc ‖∫ t in (-(rSafeContourHeight R))..(rSafeContourHeight R),
          cUnsmoothedZetaPerronIntegrand x
            ((-(rSafeLeftAbscissa R) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * C * x ^ (-(rSafeContourHeight R)) * (2 * rSafeContourHeight R) := hint
    _ = 4 * C * (rSafeContourHeight R * x ^ (-(rSafeContourHeight R))) := by ring

/-- **P5 closed.**  The safe left vertical contribution tends to zero. -/
theorem thm_safeLeftVertical_tendsto_zero (x : ℝ) (hx : 1 < x) :
    Tendsto
      (fun R : ℝ =>
        ‖cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x)
          (-(rSafeLeftAbscissa R)) (-(rSafeContourHeight R)) (rSafeContourHeight R)‖)
      atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := thm_safeLeftVertical_integral_norm_le
  have hmajor : Tendsto
      (fun R : ℝ => C * (rSafeContourHeight R * x ^ (-(rSafeContourHeight R))))
      atTop (nhds 0) := by
    have h := (tendsto_mul_rpow_neg_self hx).comp thm_safeContourHeight_tendsto_atTop
    have := h.const_mul C
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) ?_ hmajor
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact hbound x R hx hR

/-! ## P4b — the safe far-left horizontal side

This is the side whose closure needs the sublinear majorant.  With the linear one the integral
bound is `2 C / (x log x)`, a constant independent of `R`; with the sublinear one the same
computation carries a factor `1/√|Im s|`, which does tend to zero. -/

/-- **P4b integral bound**, stated on either horizontal line at once through `|h|`. -/
theorem thm_farLeftHorizontal_integral_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x a h : ℝ), 1 < x → 1 ≤ |h| → a ≤ -1 →
      ‖∫ sigma in a..(-1), cUnsmoothedZetaPerronIntegrand x
          ((sigma : ℂ) + (h : ℂ) * Complex.I)‖ ≤
        C / (Real.sqrt |h| * (x * Real.log x)) := by
  obtain ⟨C, hC, hbound⟩ := thm_unsmoothedZetaPerronIntegrand_norm_le_left_sublinear_decay
  refine ⟨2 * C, by positivity, fun x a h hx hh ha => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hsq : 0 < Real.sqrt |h| := Real.sqrt_pos.mpr (by linarith)
  set f : ℝ → ℂ := fun sigma : ℝ =>
    cUnsmoothedZetaPerronIntegrand x ((sigma : ℂ) + (h : ℂ) * Complex.I) with hfdef
  set g : ℝ → ℝ := fun sigma : ℝ => 2 * C * (x ^ sigma / Real.sqrt |h|) with hgdef
  -- the pointwise majorant, on the segment
  have hpt : ∀ sigma : ℝ, sigma ≤ -1 → ‖f sigma‖ ≤ g sigma := by
    intro sigma hsigma
    have hs := hbound x ((sigma : ℂ) + (h : ℂ) * Complex.I) hx
      (by simpa using hsigma) (by simpa using hh)
    simpa [hfdef, hgdef] using hs
  -- integrability of `f` on `[a, -1]`
  have hcontIic := thm_unsmoothedZetaPerronIntegrand_continuousOn_safeHorizontal_left
    x 0 h hx0 hh
  have hsub : Set.Icc a (-1 : ℝ) ⊆ Set.Iic (-1 : ℝ) := fun u hu => hu.2
  have hcont : ContinuousOn f (Set.Icc a (-1)) := (hcontIic.mono hsub)
  have hfint : IntervalIntegrable f volume a (-1) :=
    hcont.intervalIntegrable_of_Icc ha
  have hgint : IntervalIntegrable g volume a (-1) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_rpow_base hx).div_const _ |>.const_mul _
  calc ‖∫ sigma in a..(-1), f sigma‖
      ≤ ∫ sigma in a..(-1), ‖f sigma‖ :=
        intervalIntegral.norm_integral_le_integral_norm ha
    _ ≤ ∫ sigma in a..(-1), g sigma :=
        intervalIntegral.integral_mono_on ha hfint.norm hgint
          (fun sigma hsigma => hpt sigma hsigma.2)
    _ = (2 * C / Real.sqrt |h|) * ∫ sigma in a..(-1), x ^ sigma := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun sigma _ => ?_
        simp only [hgdef]
        field_simp
    _ ≤ (2 * C / Real.sqrt |h|) * (1 / (x * Real.log x)) := by
        have hnn : (0 : ℝ) ≤ 2 * C / Real.sqrt |h| := by positivity
        exact mul_le_mul_of_nonneg_left
          (lem_integral_rpow_base_le hx ha (le_refl _)) hnn
    _ = 2 * C / (Real.sqrt |h| * (x * Real.log x)) := by
        field_simp

/-- **P4b closed.**  Both safe far-left horizontal contributions tend to zero. -/
theorem thm_safeFarLeftHorizontal_tendsto_zero (x : ℝ) (hx : 1 < x) (eps : ℝ)
    (heps : eps = 1 ∨ eps = -1) :
    Tendsto
      (fun R : ℝ =>
        ‖∫ sigma in (-(rSafeLeftAbscissa R))..(-1),
          cUnsmoothedZetaPerronIntegrand x
            ((sigma : ℂ) + ((eps * rSafeContourHeight R : ℝ) : ℂ) * Complex.I)‖)
      atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := thm_farLeftHorizontal_integral_norm_le
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  -- the majorant `C / (√(H R) * (x log x))` tends to zero
  have hmajor : Tendsto
      (fun R : ℝ => C / (Real.sqrt (rSafeContourHeight R) * (x * Real.log x)))
      atTop (nhds 0) := by
    have hsqrt : Tendsto (fun R : ℝ => Real.sqrt (rSafeContourHeight R)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp thm_safeContourHeight_tendsto_atTop
    have hden : Tendsto
        (fun R : ℝ => Real.sqrt (rSafeContourHeight R) * (x * Real.log x)) atTop atTop :=
      hsqrt.atTop_mul_const (by positivity)
    have hinv := hden.inv_tendsto_atTop
    have hscaled := hinv.const_mul C
    rw [mul_zero] at hscaled
    exact hscaled.congr fun R => by rw [div_eq_mul_inv]; rfl
  refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) ?_ hmajor
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hHeight : 1 ≤ rSafeContourHeight R :=
    hR.trans (le_of_lt (thm_safeContourHeight_gt R))
  have hLeft : rSafeContourHeight R ≤ rSafeLeftAbscissa R :=
    le_of_lt (thm_safeLeftAbscissa_gt_safeContourHeight R)
  have habs : |eps * rSafeContourHeight R| = rSafeContourHeight R := by
    rcases heps with rfl | rfl <;>
      simp [abs_of_nonneg (by linarith : (0:ℝ) ≤ rSafeContourHeight R)]
  have hge : 1 ≤ |eps * rSafeContourHeight R| := by rw [habs]; exact hHeight
  have hle : -(rSafeLeftAbscissa R) ≤ -1 := by linarith
  have := hbound x (-(rSafeLeftAbscissa R)) (eps * rSafeContourHeight R) hx hge hle
  rwa [habs] at this

end RHV2Fresh
