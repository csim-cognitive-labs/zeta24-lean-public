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


/-!
## Kernel-validation boundary (Tour 3a)

Everything above this line is kernel-validated at the pinned Mathlib revision.

The remaining Tour 3a declarations
(`lem_norm_Gamma_half_add_mul_I_decay`, `cGammaVerticalStripNormalizer`,
`lem_gammaVerticalStripNormalizer_*`, `lem_Gamma_nineHalf_recurrence`,
`lem_exp_im_div_four_le_norm_cos`, `lem_gammaVerticalStrip_decay_of_im_ge_two`,
`gammaVerticalStrip_decay`) were produced in source but REJECTED by the kernel.
Their unmodified source is preserved, out of the build graph, in
`quarantine/GammaVerticalDecay_Tour3a_unvalidated_source.lean`, and the exact
defect ledger is recorded in `docs/RHV2_STRATEGIE_LEAN.md`, Tour 3a.

No `sorry`, no `admit`, no new `axiom` is used to bridge this boundary: the
unvalidated bodies are simply absent from the active library.
-/

#check lem_normSq_Gamma_half_add_mul_I
#check lem_norm_Gamma_half_add_mul_I_le

end RHV2Fresh
