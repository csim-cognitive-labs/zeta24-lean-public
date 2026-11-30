/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# RHV2 Fresh — vertical decay of `Complex.Gamma`

ACTIVE_ROUTE — M9a (master joint #3), contract §4.3 B of the V3 Lean master.

The central horizontal side P4a needs a majorant for `zeta` on a LEFT strip `Re s ∈ [-3, 0]`,
which the functional equation reduces to the vertical decay of `Gamma`:

~~~text
‖Gamma w‖ ≤ C (1 + |Im w|) ^ A * exp (-pi * |Im w| / 2)   on a right strip
~~~

Mathlib has no asymptotic expansion for `Complex.Gamma` (its `Stirling.lean` is about
factorials), so we do NOT go through Stirling.  Instead the reflection formula plus Schwarz
symmetry give the decay EXACTLY on two vertical lines, and Phragmén–Lindelöf interpolates.

This file establishes the exact edge values.

No `sorry`, no `admit`, no new `axiom`.
-/

noncomputable section

namespace RHV2Fresh

open Complex

/-- On the critical line `Re w = 1/2` the reflection formula collapses to the modulus of a
single value, because `1 - w` is exactly the conjugate of `w`:

`‖Gamma (1/2 + i t)‖ ^ 2 = pi / cosh (pi t)`.

This is exact, elementary, and already exhibits the `exp (-pi |t| / 2)` decay. -/
theorem lem_normSq_Gamma_half_add_mul_I (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  set w : ℂ := 1 / 2 + (t : ℂ) * Complex.I with hwdef
  -- `1 - w` is the conjugate of `w`
  have hconj : (starRingEnd ℂ) w = 1 - w := by
    rw [hwdef]
    apply Complex.ext <;> simp <;> norm_num
  -- the reflection formula, read through `Gamma_conj`
  have hrefl : Complex.Gamma w * Complex.Gamma (1 - w) = ↑Real.pi / Complex.sin (↑Real.pi * w) :=
    Complex.Gamma_mul_Gamma_one_sub w
  have hstar : Complex.Gamma w * Complex.Gamma (1 - w)
      = (Complex.normSq (Complex.Gamma w) : ℂ) := by
    rw [← hconj, Complex.Gamma_conj, Complex.mul_conj]
  -- the sine factor is `cosh (pi t)`
  have hsin : Complex.sin (↑Real.pi * w) = (Real.cosh (Real.pi * t) : ℂ) := by
    have harg : (Real.pi : ℂ) * w = (Real.pi : ℂ) / 2 + (Real.pi * t : ℝ) * Complex.I := by
      rw [hwdef]; push_cast; ring
    rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, Complex.sin_mul_I]
    rw [← Complex.ofReal_cosh]
    ring
  rw [hstar, hsin] at hrefl
  have hcosh : (0 : ℝ) < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hreal : (Complex.normSq (Complex.Gamma w) : ℂ)
      = ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    rw [hrefl]
    push_cast
    rw [div_eq_div_iff (by exact_mod_cast hcosh.ne') (by exact_mod_cast hcosh.ne')]
  have hcast : Complex.normSq (Complex.Gamma w) = Real.pi / Real.cosh (Real.pi * t) := by
    exact_mod_cast hreal
  rw [← Complex.normSq_eq_norm_sq] at *
  exact hcast

/-- The same statement as a norm bound with the exponential made explicit. -/
theorem lem_norm_Gamma_half_add_mul_I_le (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      2 * Real.pi * Real.exp (-(Real.pi * |t|)) := by
  rw [lem_normSq_Gamma_half_add_mul_I t, Real.exp_neg]
  have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [← Real.cosh_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos]
    rw [Real.cosh_eq]
    have hneg : (0 : ℝ) < Real.exp (-(Real.pi * |t|)) := Real.exp_pos _
    linarith
  have hE : (0 : ℝ) < Real.exp (Real.pi * |t|) := Real.exp_pos _
  have hhalf : (0 : ℝ) < Real.exp (Real.pi * |t|) / 2 := by positivity
  calc Real.pi / Real.cosh (Real.pi * t)
      ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hhalf hcosh
    _ = 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ := by
        field_simp


/-! ==========================================================================
Tour 3a completion — vertical-strip decay on 1/2 <= Re w <= 4
============================================================================

The proof stays on the elementary route fixed by the V3 master:

* the exact Re w = 1/2 identity above;
* Euler-integral bounds for Gamma on the closed strip;
* four applications of Gamma(w+1)=w Gamma(w);
* the bounded Phragmen-Lindelof normalizer
      Gamma(w) * cos(pi*w/2) / (w+5)^4
  on 1/2 <= Re w <= 9/2;
* an elementary lower bound for the complex cosine when |Im w| is large.

No Stirling asymptotic, zero-free region or external analytic premise is used.
-/

open Set Filter Asymptotics
open scoped Topology

/-- Euler's integral gives the elementary majorant
norm Gamma z <= Gamma(Re z) in the right half-plane. -/
private theorem lem_norm_Gamma_le_realGamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [Set.mem_Ioi] at hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.sub_re, Complex.one_re]

/-- A completely elementary real-Gamma bound on [1,2]. -/
private theorem lem_realGamma_le_two_on_one_two {x : ℝ}
    (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    Real.Gamma x ≤ 2 := by
  have hx0 : 0 < x := by linarith
  have hΓ2 : Real.Gamma 2 = 1 := by norm_num
  rw [Real.Gamma_eq_integral hx0]
  have key :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) * t ^ ((1 : ℝ) - 1) +
            Real.exp (-t) * t ^ ((2 : ℝ) - 1)) := by
    refine MeasureTheory.setIntegral_mono_on
      (Real.GammaIntegral_convergent hx0)
      ((Real.GammaIntegral_convergent one_pos).add
        (Real.GammaIntegral_convergent two_pos))
      measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    have he : (0 : ℝ) ≤ Real.exp (-t) := (Real.exp_pos _).le
    rcases le_total t 1 with htle | htge
    · have hpow : t ^ (x - 1) ≤ t ^ ((1 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht htle (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hpow he,
        mul_nonneg he (Real.rpow_nonneg ht.le ((2 : ℝ) - 1))]
    · have hpow : t ^ (x - 1) ≤ t ^ ((2 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le htge (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hpow he,
        mul_nonneg he (Real.rpow_nonneg ht.le ((1 : ℝ) - 1))]
  calc
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1))
        ≤ ∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-t) * t ^ ((1 : ℝ) - 1) +
              Real.exp (-t) * t ^ ((2 : ℝ) - 1)) := key
    _ = Real.Gamma 1 + Real.Gamma 2 := by
      rw [MeasureTheory.integral_add
        (Real.GammaIntegral_convergent one_pos)
        (Real.GammaIntegral_convergent two_pos),
        Real.Gamma_eq_integral one_pos, Real.Gamma_eq_integral two_pos]
    _ = 2 := by rw [Real.Gamma_one, hΓ2]; norm_num

/-- Repeated recurrence gives a crude uniform real-Gamma bound on [1,n+2].
Only n=3 is consumed below. -/
private theorem lem_realGamma_le_two_mul_factorial :
    ∀ (n : ℕ) {x : ℝ}, 1 ≤ x → x ≤ n + 2 →
      Real.Gamma x ≤ 2 * ((n + 1).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro x h1 h2
      push_cast at h2
      simpa using lem_realGamma_le_two_on_one_two h1 (by linarith)
  | succ m ih =>
      intro x h1 h2
      rcases le_total x ((m : ℝ) + 2) with hle | hge
      · refine (ih h1 hle).trans ?_
        have hf :
            ((m + 1).factorial : ℝ) ≤
              (((m + 1) + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        linarith
      · have hx1ne : x - 1 ≠ 0 := by
          push_cast at h2
          nlinarith
        have hrec :
            Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
          have h := Real.Gamma_add_one hx1ne
          simpa using h
        have hih :
            Real.Gamma (x - 1) ≤ 2 * ((m + 1).factorial : ℝ) := by
          refine ih (by nlinarith) ?_
          push_cast at h2
          linarith
        have hxb : x - 1 ≤ (m : ℝ) + 2 := by
          push_cast at h2
          linarith
        have hΓnn : 0 ≤ Real.Gamma (x - 1) :=
          (Real.Gamma_pos_of_pos (by nlinarith)).le
        rw [hrec]
        calc
          (x - 1) * Real.Gamma (x - 1)
              ≤ ((m : ℝ) + 2) * (2 * ((m + 1).factorial : ℝ)) :=
            mul_le_mul hxb hih hΓnn (by positivity)
          _ = 2 * ((((m + 1) + 1)).factorial : ℝ) := by
            rw [Nat.factorial_succ (m + 1)]
            push_cast
            ring

/-- Weak strip growth used only for the Phragmen-Lindelof admissibility
hypothesis. It is not the final decay estimate. -/
private theorem lem_norm_Gamma_le_48_on_half_nineHalf_strip
    {z : ℂ} (hzlo : (1 / 2 : ℝ) ≤ z.re) (hzhi : z.re ≤ 9 / 2) :
    ‖Complex.Gamma z‖ ≤ 48 := by
  have hzpos : 0 < z.re := lt_of_lt_of_le (by norm_num) hzlo
  refine (lem_norm_Gamma_le_realGamma hzpos).trans ?_
  rcases le_total z.re 1 with hle | hge
  · have hrec := Real.Gamma_add_one (by linarith : z.re ≠ 0)
    have hnext : Real.Gamma (z.re + 1) ≤ 2 :=
      lem_realGamma_le_two_on_one_two (by linarith) (by linarith)
    have hnonneg : 0 ≤ Real.Gamma z.re :=
      (Real.Gamma_pos_of_pos hzpos).le
    nlinarith
  · have h :=
      lem_realGamma_le_two_mul_factorial 3 hge (by
        norm_num at hzhi ⊢
        linarith)
    norm_num at h ⊢
    exact h

/-- Elementary complex-cosine upper bound. -/
private theorem lem_norm_complexCos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hcos :
      Complex.cos z =
        (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := by
    simp [Complex.cos]
  have htri :
      ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ ≤
        ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖ :=
    norm_add_le _ _
  have hdiv :
      ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖ ≤
        (‖Complex.exp (z * Complex.I)‖ +
          ‖Complex.exp (-z * Complex.I)‖) / 2 := by
    have h :
        ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 ≤
          (‖Complex.exp (z * Complex.I)‖ +
            ‖Complex.exp (-z * Complex.I)‖) / 2 :=
      div_le_div_of_nonneg_right htri (by norm_num)
    simpa [Complex.norm_div, Complex.norm_ofNat] using h
  have h1 :
      ‖Complex.exp (z * Complex.I)‖ = Real.exp (-(z.im)) := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
  have h2 :
      ‖Complex.exp (-(z * Complex.I))‖ = Real.exp z.im := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
  have habs1 : Real.exp (-(z.im)) ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (neg_le_abs z.im)
  have habs2 : Real.exp z.im ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (le_abs_self z.im)
  have hsum :
      (‖Complex.exp (z * Complex.I)‖ +
          ‖Complex.exp (-(z * Complex.I))‖) / 2 ≤
        Real.exp |z.im| := by
    have h :
        ‖Complex.exp (z * Complex.I)‖ +
            ‖Complex.exp (-(z * Complex.I))‖ ≤
          Real.exp |z.im| + Real.exp |z.im| := by
      simpa [h1, h2] using add_le_add habs1 habs2
    have h' :
        (‖Complex.exp (z * Complex.I)‖ +
            ‖Complex.exp (-(z * Complex.I))‖) / 2 ≤
          (Real.exp |z.im| + Real.exp |z.im|) / 2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    simpa [two_mul] using h'
  have :
      ‖Complex.cos z‖ ≤
        (‖Complex.exp (z * Complex.I)‖ +
          ‖Complex.exp (-(z * Complex.I))‖) / 2 := by
    simpa [hcos] using hdiv
  exact this.trans hsum

/-- The critical-line square estimate implies an unsquared exponential
majorant with a deliberately coarse constant. -/
theorem lem_norm_Gamma_half_add_mul_I_decay (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
      2 * Real.pi *
        Real.exp (-(Real.pi * |t| / 2)) := by
  have h0 := lem_norm_Gamma_half_add_mul_I_le t
  let G : ℝ := ‖Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I)‖
  let B : ℝ := 2 * Real.pi * Real.exp (-(Real.pi * |t| / 2))
  have hG0 : 0 ≤ G := norm_nonneg _
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hcoef : 2 * Real.pi ≤ 4 * Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have hexp0 : 0 ≤ Real.exp (-(Real.pi * |t|)) :=
    (Real.exp_pos _).le
  have hsq : G ^ 2 ≤ B ^ 2 := by
    calc
      G ^ 2
          ≤ 2 * Real.pi * Real.exp (-(Real.pi * |t|)) := by
            simpa [G] using h0
      _ ≤ 4 * Real.pi ^ 2 * Real.exp (-(Real.pi * |t|)) :=
        mul_le_mul_of_nonneg_right hcoef hexp0
      _ = B ^ 2 := by
        dsimp [B]
        rw [pow_two, pow_two, ← Real.exp_add]
        ring_nf
  nlinarith

/-- Normalized analytic function used by the vertical-strip
Phragmen-Lindelof theorem. The shift +5 keeps the denominator zero outside
the whole closed strip. -/
noncomputable def cGammaVerticalStripNormalizer (w : ℂ) : ℂ :=
  Complex.Gamma w *
      Complex.cos ((Real.pi : ℂ) * w / 2) /
    (w + 5) ^ 4

/-- The normalizer is analytic on the open strip and continuous on its closure. -/
private theorem lem_gammaVerticalStripNormalizer_diffContOnCl :
    DiffContOnCl ℂ cGammaVerticalStripNormalizer
      (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (9 / 2 : ℝ)) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hclosed :
      closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (9 / 2 : ℝ)) ⊆
        Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) (9 / 2 : ℝ) :=
    closure_minimal
      (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (Set.isClosed_Icc.preimage Complex.continuous_re)
  have hzIcc := hclosed hz
  change z.re ∈ Set.Icc (1 / 2 : ℝ) (9 / 2 : ℝ) at hzIcc
  have hpole : ∀ n : ℕ, z ≠ -n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hGamma : DifferentiableAt ℂ Complex.Gamma z :=
    Complex.differentiableAt_Gamma z hpole
  have hCos :
      DifferentiableAt ℂ
        (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w / 2)) z := by
    fun_prop
  have hDen :
      DifferentiableAt ℂ (fun w : ℂ => (w + 5) ^ 4) z := by
    fun_prop
  have hden_ne : (z + 5) ^ 4 ≠ 0 := by
    apply pow_ne_zero
    intro hz5
    have hre := congrArg Complex.re hz5
    simp at hre
    linarith
  exact ((hGamma.mul hCos).div hDen hden_ne).differentiableWithinAt

/-- On the whole interpolation strip the normalizer has at most ordinary
exponential growth in |Im w|, hence satisfies the weaker double-exponential
growth hypothesis required by Phragmen-Lindelof. -/
private theorem lem_gammaVerticalStripNormalizer_isBigO :
    ∃ c < Real.pi / ((9 / 2 : ℝ) - (1 / 2 : ℝ)), ∃ B,
      cGammaVerticalStripNormalizer
        =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (9 / 2 : ℝ))]
        (fun z : ℂ =>
          Real.exp (B * Real.exp (c * |z.im|))) := by
  refine ⟨(1 / 2 : ℝ), ?_, (100 : ℝ), ?_⟩
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    norm_num
    nlinarith
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    simp only [Filter.eventually_inf_principal, Filter.eventually_comap,
      Function.comp_apply, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    intro z hzT hzstrip
    have hzlo : (1 / 2 : ℝ) ≤ z.re := le_of_lt hzstrip.1
    have hzhi : z.re ≤ 9 / 2 := le_of_lt hzstrip.2
    have hGamma := lem_norm_Gamma_le_48_on_half_nineHalf_strip hzlo hzhi
    have hCos0 :=
      lem_norm_complexCos_le_exp_abs_im ((Real.pi : ℂ) * z / 2)
    have him :
        |(((Real.pi : ℂ) * z / 2).im)| =
          Real.pi * |z.im| / 2 := by
      simp [abs_mul, abs_of_pos Real.pi_pos]
      ring
    rw [him] at hCos0
    have hden_base : 1 ≤ ‖z + 5‖ := by
      have hre : (1 : ℝ) ≤ |(z + 5).re| := by
        simp
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact hre.trans (Complex.abs_re_le_norm (z + 5))
    have hden : 1 ≤ ‖(z + 5) ^ 4‖ := by
      rw [norm_pow]
      exact one_le_pow₀ hden_base
    have hnorm :
        ‖cGammaVerticalStripNormalizer z‖ ≤
          48 * Real.exp (Real.pi * |z.im| / 2) := by
      rw [cGammaVerticalStripNormalizer, norm_div, norm_mul]
      have hnum :
          ‖Complex.Gamma z‖ *
              ‖Complex.cos ((Real.pi : ℂ) * z / 2)‖ ≤
            48 * Real.exp (Real.pi * |z.im| / 2) :=
        mul_le_mul hGamma hCos0 (norm_nonneg _) (by norm_num)
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
        (by nlinarith [hnum])
    have hpi2 : Real.pi / 2 ≤ 2 := by
      linarith [Real.pi_le_four]
    have hx0 : 0 ≤ |z.im| := abs_nonneg _
    have hexp_linear :
        48 * Real.exp (Real.pi * |z.im| / 2) ≤
          Real.exp (48 + 2 * |z.im|) := by
      have h48 : (48 : ℝ) ≤ Real.exp 48 := by
        have h := Real.add_one_le_exp (48 : ℝ)
        linarith
      have he :
          Real.exp (Real.pi * |z.im| / 2) ≤
            Real.exp (2 * |z.im|) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc
        48 * Real.exp (Real.pi * |z.im| / 2)
            ≤ Real.exp 48 * Real.exp (2 * |z.im|) :=
          mul_le_mul h48 he (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (48 + 2 * |z.im|) := by rw [Real.exp_add]
    have hinner :
        48 + 2 * |z.im| ≤
          100 * Real.exp ((1 / 2 : ℝ) * |z.im|) := by
      have hexplower :
          1 + (1 / 2 : ℝ) * |z.im| ≤
            Real.exp ((1 / 2 : ℝ) * |z.im|) :=
        Real.add_one_le_exp _
      have hscaled :
          100 + 50 * |z.im| ≤
            100 * Real.exp ((1 / 2 : ℝ) * |z.im|) := by
        nlinarith
      nlinarith
    exact hnorm.trans (hexp_linear.trans
      (Real.exp_le_exp.mpr hinner))

/-- Left boundary bound for the normalized Phragmen-Lindelof function. -/
private theorem lem_gammaVerticalStripNormalizer_left
    (z : ℂ) (hz : z.re = 1 / 2) :
    ‖cGammaVerticalStripNormalizer z‖ ≤ 2 * Real.pi := by
  have hzform :
      z = (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz]
  have hGamma :
      ‖Complex.Gamma z‖ ≤
        2 * Real.pi *
          Real.exp (-(Real.pi * |z.im| / 2)) := by
    rw [hzform]
    exact lem_norm_Gamma_half_add_mul_I_decay z.im
  have hCos0 :=
    lem_norm_complexCos_le_exp_abs_im ((Real.pi : ℂ) * z / 2)
  have him :
      |(((Real.pi : ℂ) * z / 2).im)| =
        Real.pi * |z.im| / 2 := by
    simp [abs_mul, abs_of_pos Real.pi_pos]
    ring
  rw [him] at hCos0
  have hprod :
      ‖Complex.Gamma z‖ *
          ‖Complex.cos ((Real.pi : ℂ) * z / 2)‖ ≤
        2 * Real.pi := by
    calc
      ‖Complex.Gamma z‖ *
          ‖Complex.cos ((Real.pi : ℂ) * z / 2)‖
          ≤ (2 * Real.pi *
              Real.exp (-(Real.pi * |z.im| / 2))) *
              Real.exp (Real.pi * |z.im| / 2) :=
        mul_le_mul hGamma hCos0 (norm_nonneg _) (by positivity)
      _ = 2 * Real.pi := by
        rw [← Real.exp_add]
        ring_nf
        simp
  have hden_base : 1 ≤ ‖z + 5‖ := by
    have hre : (1 : ℝ) ≤ |(z + 5).re| := by
      simp [hz]
      norm_num
    exact hre.trans (Complex.abs_re_le_norm (z + 5))
  have hden : 1 ≤ ‖(z + 5) ^ 4‖ := by
    rw [norm_pow]
    exact one_le_pow₀ hden_base
  rw [cGammaVerticalStripNormalizer, norm_div, norm_mul]
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
    (by nlinarith [hprod, mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hden])

/-- Four exact recurrences transport Gamma from Re=1/2 to Re=9/2. -/
private theorem lem_Gamma_nineHalf_recurrence (t : ℝ) :
    Complex.Gamma ((9 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      ((7 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  let u : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hu0 : u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have hu1 : u + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have hu2 : u + 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have hu3 : u + 3 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have h0 := Complex.Gamma_add_one u hu0
  have h1 := Complex.Gamma_add_one (u + 1) hu1
  have h2 := Complex.Gamma_add_one (u + 2) hu2
  have h3 := Complex.Gamma_add_one (u + 3) hu3
  change Complex.Gamma (u + 4) =
    u * (u + 1) * (u + 2) * (u + 3) * Complex.Gamma u
  rw [h3, h2, h1, h0]
  ring

/-- On the right boundary each recurrence factor is no larger than the
normalizing base z+5. -/
private theorem lem_nineHalf_recurrence_factor_le_normalizer
    (t a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 7 / 2) :
    ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ≤
      ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
  have hsq :
      ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 ≤
        ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith [sq_nonneg a, sq_nonneg t]
  nlinarith [norm_nonneg ((a : ℂ) + (t : ℂ) * Complex.I),
    norm_nonneg ((19 / 2 : ℂ) + (t : ℂ) * Complex.I)]

/-- Right boundary bound for the normalized function. -/
private theorem lem_gammaVerticalStripNormalizer_right
    (z : ℂ) (hz : z.re = 9 / 2) :
    ‖cGammaVerticalStripNormalizer z‖ ≤ 2 * Real.pi := by
  let t : ℝ := z.im
  have hzform : z = (9 / 2 : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz, t]
  have hrec := lem_Gamma_nineHalf_recurrence t
  have hGamma0 :=
    lem_norm_Gamma_half_add_mul_I_decay t
  have hCos0 :=
    lem_norm_complexCos_le_exp_abs_im
      ((Real.pi : ℂ) *
        ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)
  have him :
      |(((Real.pi : ℂ) *
        ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2).im)| =
        Real.pi * |t| / 2 := by
    simp [abs_mul, abs_of_pos Real.pi_pos]
    ring
  rw [him] at hCos0
  have hbase0 :=
    lem_nineHalf_recurrence_factor_le_normalizer t (1 / 2) (by norm_num) (by norm_num)
  have hbase1 :=
    lem_nineHalf_recurrence_factor_le_normalizer t (3 / 2) (by norm_num) (by norm_num)
  have hbase2 :=
    lem_nineHalf_recurrence_factor_le_normalizer t (5 / 2) (by norm_num) (by norm_num)
  have hbase3 :=
    lem_nineHalf_recurrence_factor_le_normalizer t (7 / 2) (by norm_num) (by norm_num)
  let D : ℝ := ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖
  have hD0 : 0 < D := by
    have hre : (0 : ℝ) < |(((19 / 2 : ℂ) + (t : ℂ) * Complex.I).re)| := by
      simp
      norm_num
    exact lt_of_lt_of_le hre (Complex.abs_re_le_norm _)
  have hprodFactors :
      ‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖((7 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        D ^ 4 := by
    dsimp [D]
    calc
      _ ≤
          ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖ *
          ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖ *
          ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖ *
          ‖(19 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
        gcongr
      _ = D ^ 4 := by dsimp [D]; ring
  have hCosPeriodic :
      Complex.cos ((Real.pi : ℂ) * z / 2) =
        Complex.cos ((Real.pi : ℂ) *
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2) := by
    rw [hzform]
    have harg :
        (Real.pi : ℂ) *
            ((9 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2 =
          (Real.pi : ℂ) *
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2 +
            (2 * Real.pi : ℂ) := by
      ring
    rw [harg, Complex.cos_add]
    simp
  have hdecayCancel :
      ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖Complex.cos ((Real.pi : ℂ) *
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ≤
        2 * Real.pi := by
    calc
      _ ≤
          (2 * Real.pi * Real.exp (-(Real.pi * |t| / 2))) *
            Real.exp (Real.pi * |t| / 2) :=
        mul_le_mul hGamma0 hCos0 (norm_nonneg _) (by positivity)
      _ = 2 * Real.pi := by
        rw [← Real.exp_add]
        ring_nf
        simp
  have hnum :
      ‖Complex.Gamma z‖ *
          ‖Complex.cos ((Real.pi : ℂ) * z / 2)‖ ≤
        (2 * Real.pi) * D ^ 4 := by
    rw [hzform, hrec, hCosPeriodic]
    simp only [norm_mul]
    calc
      _ =
          (‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖((7 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) *
          (‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖Complex.cos ((Real.pi : ℂ) *
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)‖) := by ring
      _ ≤ D ^ 4 * (2 * Real.pi) :=
        mul_le_mul hprodFactors hdecayCancel (by positivity) (by positivity)
      _ = (2 * Real.pi) * D ^ 4 := by ring
  have hden :
      ‖(z + 5) ^ 4‖ = D ^ 4 := by
    rw [hzform, norm_pow]
    congr 1
    dsimp [D]
    congr 1 <;> ring
  rw [cGammaVerticalStripNormalizer, norm_div, norm_mul, hden]
  exact (div_le_iff₀ (pow_pos hD0 4)).2
    (by nlinarith [hnum, mul_nonneg (by positivity : 0 ≤ 2 * Real.pi)
      (pow_nonneg hD0.le 4)])

/-- Phragmen-Lindelof gives a uniform bound for the normalized function on the
whole closed interpolation strip. -/
theorem lem_gammaVerticalStripNormalizer_le
    (z : ℂ)
    (hzlo : (1 / 2 : ℝ) ≤ z.re)
    (hzhi : z.re ≤ 9 / 2) :
    ‖cGammaVerticalStripNormalizer z‖ ≤ 2 * Real.pi :=
  PhragmenLindelof.vertical_strip
    lem_gammaVerticalStripNormalizer_diffContOnCl
    lem_gammaVerticalStripNormalizer_isBigO
    lem_gammaVerticalStripNormalizer_left
    lem_gammaVerticalStripNormalizer_right
    hzlo hzhi

/-- For positive imaginary part, the exponential definition of cosine gives
the lower bound needed to recover Gamma from the normalized function. -/
private theorem lem_exp_im_div_four_le_norm_cos
    (z : ℂ) (hz : 1 ≤ z.im) :
    Real.exp z.im / 4 ≤ ‖Complex.cos z‖ := by
  let A : ℂ := Complex.exp (z * Complex.I)
  let B : ℂ := Complex.exp (-(z * Complex.I))
  have hA : ‖A‖ = Real.exp (-z.im) := by
    dsimp [A]
    simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hB : ‖B‖ = Real.exp z.im := by
    dsimp [B]
    simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hB_le : ‖B‖ ≤ ‖A + B‖ + ‖A‖ := by
    have h := norm_sub_le (A + B) A
    simpa [add_sub_cancel_left] using h
  have hege2 : (2 : ℝ) ≤ Real.exp z.im := by
    have h := Real.add_one_le_exp z.im
    linarith
  have hA_le_one : ‖A‖ ≤ 1 := by
    rw [hA]
    exact (Real.exp_le_one_iff).2 (by linarith)
  have hsum :
      Real.exp z.im / 2 ≤ ‖A + B‖ := by
    rw [hB] at hB_le
    linarith
  have hcos :
      ‖Complex.cos z‖ = ‖A + B‖ / 2 := by
    dsimp [A, B]
    rw [Complex.cos, norm_div]
    norm_num
  rw [hcos]
  linarith

/-- Positive-imaginary-part form of the final Gamma decay estimate. -/
private theorem lem_gammaVerticalStrip_decay_of_im_ge_two
    (w : ℂ)
    (hwlo : (1 / 2 : ℝ) ≤ w.re)
    (hwhi : w.re ≤ 4)
    (him : 2 ≤ w.im) :
    ‖Complex.Gamma w‖ ≤
      (8 * Real.pi * 9 ^ 4) *
        (1 + |w.im|) ^ (4 : ℕ) *
        Real.exp (-(Real.pi * |w.im| / 2)) := by
  have hPL :=
    lem_gammaVerticalStripNormalizer_le w hwlo
      (hwhi.trans (by norm_num : (4 : ℝ) ≤ 9 / 2))
  have hcosLower :
      Real.exp (Real.pi * |w.im| / 2) / 4 ≤
        ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ := by
    have him0 : 0 ≤ w.im := by linarith
    have himArg :
        (((Real.pi : ℂ) * w / 2).im) =
          Real.pi * w.im / 2 := by simp; ring
    have hargge : 1 ≤ (((Real.pi : ℂ) * w / 2).im) := by
      rw [himArg]
      nlinarith [Real.pi_gt_three]
    have h :=
      lem_exp_im_div_four_le_norm_cos
        ((Real.pi : ℂ) * w / 2) hargge
    rw [himArg, abs_of_nonneg him0]
    simpa using h
  have hdenBase :
      ‖w + 5‖ ≤ 9 * (1 + |w.im|) := by
    have htri :
        ‖w + 5‖ ≤ |(w + 5).re| + |(w + 5).im| := by
      have hsq :
          ‖w + 5‖ ^ 2 ≤
            (|(w + 5).re| + |(w + 5).im|) ^ 2 := by
        rw [← Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg ((w + 5).re),
          sq_nonneg ((w + 5).im),
          abs_nonneg ((w + 5).re),
          abs_nonneg ((w + 5).im)]
      nlinarith [norm_nonneg (w + 5),
        abs_nonneg ((w + 5).re), abs_nonneg ((w + 5).im)]
    have hre :
        |(w + 5).re| ≤ 9 := by
      simp
      rw [abs_of_nonneg (by linarith)]
      linarith
    have himEq : |(w + 5).im| = |w.im| := by simp
    rw [himEq] at htri
    nlinarith [abs_nonneg w.im]
  have hdenPow :
      ‖(w + 5) ^ 4‖ ≤
        9 ^ 4 * (1 + |w.im|) ^ (4 : ℕ) := by
    rw [norm_pow]
    have hp := pow_le_pow_left₀ (norm_nonneg _) hdenBase 4
    simpa [mul_pow] using hp
  have hdenPos : 0 < ‖(w + 5) ^ 4‖ := by
    have hbase : w + 5 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    positivity
  have hnum :
      ‖Complex.Gamma w‖ *
          ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤
        (2 * Real.pi) * ‖(w + 5) ^ 4‖ := by
    rw [cGammaVerticalStripNormalizer, norm_div, norm_mul] at hPL
    exact (div_le_iff₀ hdenPos).mp hPL
  have hstep :
      ‖Complex.Gamma w‖ *
          (Real.exp (Real.pi * |w.im| / 2) / 4) ≤
        (2 * Real.pi) *
          (9 ^ 4 * (1 + |w.im|) ^ (4 : ℕ)) := by
    exact (mul_le_mul_of_nonneg_left hcosLower (norm_nonneg _)).trans
      (hnum.trans (mul_le_mul_of_nonneg_left hdenPow (by positivity)))
  have hexppos : 0 < Real.exp (Real.pi * |w.im| / 2) := Real.exp_pos _
  have hcancel :=
    mul_le_mul_of_nonneg_right hstep
      (show 0 ≤ 4 * Real.exp (-(Real.pi * |w.im| / 2)) by positivity)
  have hExpCancel :
      Real.exp (Real.pi * |w.im| / 2) *
          Real.exp (-(Real.pi * |w.im| / 2)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc
    ‖Complex.Gamma w‖
        = ‖Complex.Gamma w‖ *
            (Real.exp (Real.pi * |w.im| / 2) / 4) *
            (4 * Real.exp (-(Real.pi * |w.im| / 2))) := by
          field_simp [ne_of_gt hexppos]
          rw [hExpCancel]
          ring
    _ ≤
        ((2 * Real.pi) *
          (9 ^ 4 * (1 + |w.im|) ^ (4 : ℕ))) *
          (4 * Real.exp (-(Real.pi * |w.im| / 2))) := hcancel
    _ =
        (8 * Real.pi * 9 ^ 4) *
          (1 + |w.im|) ^ (4 : ℕ) *
          Real.exp (-(Real.pi * |w.im| / 2)) := by ring

/-- Tour 3a parent output.
Uniform vertical decay of Gamma on the exact strip consumed by Tour 3b.
The exponent is explicit (A=4) and the height threshold is explicit
(|Im w| >= 2). -/
theorem gammaVerticalStrip_decay :
    ∃ (C : ℝ) (A : ℕ), 0 < C ∧
      ∀ w : ℂ,
        (1 / 2 : ℝ) ≤ w.re →
        w.re ≤ 4 →
        2 ≤ |w.im| →
        ‖Complex.Gamma w‖ ≤
          C * (1 + |w.im|) ^ A *
            Real.exp (-(Real.pi * |w.im| / 2)) := by
  refine ⟨8 * Real.pi * 9 ^ 4, 4, ?_, ?_⟩
  · positivity
  · intro w hwlo hwhi him
    by_cases hsign : 0 ≤ w.im
    · have himpos : 2 ≤ w.im := by
        simpa [abs_of_nonneg hsign] using him
      exact lem_gammaVerticalStrip_decay_of_im_ge_two w hwlo hwhi himpos
    · let wc : ℂ := conj w
      have hwcre : wc.re = w.re := by simp [wc]
      have hwcim : wc.im = -w.im := by simp [wc]
      have hwcabs : |wc.im| = |w.im| := by simp [wc]
      have hwcpos : 2 ≤ wc.im := by
        rw [hwcim]
        rw [abs_of_nonpos (le_of_not_ge hsign)] at him
        simpa using him
      have h :=
        lem_gammaVerticalStrip_decay_of_im_ge_two wc
          (by simpa [hwcre] using hwlo)
          (by simpa [hwcre] using hwhi) hwcpos
      have hGamma :
          ‖Complex.Gamma wc‖ = ‖Complex.Gamma w‖ := by
        dsimp [wc]
        rw [Complex.Gamma_conj, Complex.norm_conj]
      rw [hGamma, hwcabs] at h
      exact h

#check lem_norm_Gamma_half_add_mul_I_decay
#check cGammaVerticalStripNormalizer
#check lem_gammaVerticalStripNormalizer_le
#check gammaVerticalStrip_decay

end RHV2Fresh
