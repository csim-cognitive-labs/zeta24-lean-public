/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.TruncatedPerron
import RHV2Fresh.Prime.ZetaLogDerivativeBridge
import RHV2Fresh.Prime.ExplicitFormula.RightContinuousRecovery
import RHV2Fresh.Prime.ExplicitFormula.SafePerronContour
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# RHV2 Fresh — pieces "P2/P3": the right vertical side converges to the psi midpoint

This module proves the truncated-Perron convergence of the right vertical contour
side to the psi midpoint, for a *fixed* `x`.  Since `x` is fixed and the right
abscissa is the fixed value `c = 2`, the whole error term is `B(x) / T` for some
`B(x)` depending on `x` however badly it likes: no uniformity in `x` is required
or used.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

noncomputable section

open Complex Filter Set Topology ArithmeticFunction TopologicalSpace
open scoped LSeries.notation Interval

/-! ## A small `cpow` division identity -/

/-- `(a/b : ℝ)^r = a^r / b^r` as complex numbers, for `a, b ≥ 0`. -/
theorem lem_ofReal_div_cpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℂ) :
    (((a / b : ℝ) : ℂ)) ^ r = (a : ℂ) ^ r / (b : ℂ) ^ r := by
  rw [Complex.ofReal_div]
  exact Complex.div_cpow_ofReal_nonneg ha hb r

/-! ## Step 1 — the psi midpoint as an explicit finite sum -/

/-- At a positive integer point `x = (n : ℝ)`, `Chebyshev.psi` is constant equal to
`Chebyshev.psi (x - 1)` on the left-open interval `(x - 1, x)`, hence its left limit
there is `Chebyshev.psi (x - 1)`. -/
theorem lem_chebyshevPsi_tendsto_nhdsLT_atInteger
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto Chebyshev.psi (nhdsWithin (n : ℝ) (Set.Iio (n : ℝ)))
      (nhds (Chebyshev.psi ((n : ℝ) - 1))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (n : ℝ) - 1 < (n : ℝ) by linarith)] with y hy
  have hynonneg : (0 : ℝ) ≤ y := by
    have : (0:ℝ) ≤ (n:ℝ) - 1 := by
      have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    linarith [hy.1]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : (1:ℕ) ≤ n := hn
    push_cast [Nat.cast_sub this]
    ring
  have hfloorY : ⌊y⌋₊ = n - 1 := by
    refine (Nat.floor_eq_iff hynonneg).mpr ⟨?_, ?_⟩
    · rw [hcast]; exact hy.1.le
    · have hlt : y < (n:ℝ) := hy.2
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [hcast]; ring
      rw [this]; exact hlt
  have hfloorXm1 : ⌊(n:ℝ) - 1⌋₊ = n - 1 := by
    rw [← hcast, Nat.floor_natCast]
  exact thm_chebyshevPsi_of_floor_eq (hfloorXm1.trans hfloorY.symm)

/-- **Step 1.**  The master's midpoint convention `(psi x + psi(x-0))/2` unfolds to an
explicit finite sum over the positive integers `n ≤ x`, with the top term at a genuine
integer `x` halved. -/
theorem thm_psiMidpoint_eq_sum (x : ℝ) (hx : 1 < x) :
    (1 / 2) * (Chebyshev.psi x + limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (if (n : ℝ) = x then (1 / 2) * ArithmeticFunction.vonMangoldt n
            else ArithmeticFunction.vonMangoldt n) := by
  have hxnonneg : (0:ℝ) ≤ x := by linarith
  rcases lt_or_eq_of_le (Nat.floor_le hxnonneg) with hStrict | hEq
  · -- `x` is not a positive integer.
    have hSum : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (if (n : ℝ) = x then (1 / 2) * ArithmeticFunction.vonMangoldt n
          else ArithmeticFunction.vonMangoldt n))
        = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hnle : n ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hn).2
      have : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnle
      have hne : (n : ℝ) ≠ x := by linarith
      simp [hne]
    rw [hSum]
    show (1/2) * (Chebyshev.psi x + limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi) = Chebyshev.psi x
    rw [thm_psi0_eq_psi_off_integers hxnonneg hStrict]
  · -- `x` is a positive integer.
    set n := ⌊x⌋₊ with hndef
    have hxeq : (n : ℝ) = x := hEq
    have hn1lt : 1 < n := by
      have h : (1:ℝ) < (n:ℝ) := by rw [hxeq]; exact hx
      exact_mod_cast h
    have hn1 : 1 ≤ n := hn1lt.le
    have hnpos : 0 < n := by omega
    have hxm1 : x - 1 = ((n - 1 : ℕ) : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        push_cast [Nat.cast_sub hn1]; ring
      rw [hcast, hxeq]
    -- The left limit is `psi (x - 1)`.
    have hLimEq : limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi = Chebyshev.psi (x - 1) := by
      have hTendsto : Tendsto Chebyshev.psi (nhdsWithin x (Set.Iio x)) (nhds (Chebyshev.psi (x - 1))) := by
        rw [← hxeq] at *
        simpa using lem_chebyshevPsi_tendsto_nhdsLT_atInteger hn1
      exact hTendsto.limUnder_eq
    rw [hLimEq]
    -- Split off the top term of the finite sums.
    have hnsucc : n = (n - 1) + 1 := (Nat.succ_pred_eq_of_pos hnpos).symm
    have hSplitPsi : Chebyshev.psi x
        = (∑ k ∈ Finset.Ioc 0 (n - 1), ArithmeticFunction.vonMangoldt k)
          + ArithmeticFunction.vonMangoldt n := by
      show (∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k) = _
      conv_lhs => rw [hnsucc]
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), Nat.sub_add_cancel hn1]
    have hPsiXm1 : Chebyshev.psi (x - 1) = ∑ k ∈ Finset.Ioc 0 (n - 1), ArithmeticFunction.vonMangoldt k := by
      rw [hxm1]
      show (∑ k ∈ Finset.Ioc 0 ⌊((n - 1 : ℕ) : ℝ)⌋₊, ArithmeticFunction.vonMangoldt k) = _
      rw [Nat.floor_natCast]
    have hSumRHS : (∑ k ∈ Finset.Ioc 0 n,
        (if (k : ℝ) = x then (1 / 2) * ArithmeticFunction.vonMangoldt k
          else ArithmeticFunction.vonMangoldt k))
        = (∑ k ∈ Finset.Ioc 0 (n - 1), ArithmeticFunction.vonMangoldt k)
          + (1 / 2) * ArithmeticFunction.vonMangoldt n := by
      conv_lhs => rw [hnsucc]
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]
      congr 1
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkle : k ≤ n - 1 := (Finset.mem_Ioc.mp hk).2
        have : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hkle
        have hne : (k : ℝ) ≠ x := by
          rw [← hxm1] at this
          linarith
        simp [hne]
      · rw [← hnsucc, if_pos hxeq]
    show (1 / 2) * (Chebyshev.psi x + Chebyshev.psi (x - 1))
        = ∑ k ∈ Finset.Ioc 0 n,
            (if (k : ℝ) = x then (1 / 2) * ArithmeticFunction.vonMangoldt k
              else ArithmeticFunction.vonMangoldt k)
    rw [hSplitPsi, hPsiXm1, hSumRHS]
    ring

/-! ## Step 2 — the integrand as a sum of Perron kernels -/

/-- Termwise identity turning an `LSeries` term of `Λ` at `s`, multiplied by the ordinary
Perron kernel `x^s/s`, into a `Λ`-weighted Perron kernel at the ratio `x/n`. -/
private theorem lem_term_vonMangoldt_mul_kernel
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n * ((x : ℂ) ^ s / s)
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (((x / n : ℝ) : ℂ) ^ s / s) := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    simp [LSeries.term_zero, ArithmeticFunction.map_zero]
  · rw [LSeries.term_of_ne_zero hn]
    have hnR : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    rw [lem_ofReal_div_cpow hx.le hnR s]
    push_cast
    ring

/-- **Step 2.**  For `Re s > 1`, the unsmoothed zeta Perron integrand decomposes as a
`Λ`-weighted sum of the elementary Perron kernels at the ratios `x / n`. -/
theorem thm_unsmoothedZetaPerronIntegrand_eq_tsum
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    cUnsmoothedZetaPerronIntegrand x s
      = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (((x / n : ℝ) : ℂ) ^ s / s) := by
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hL : L (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s
      = -deriv riemannZeta s / riemannZeta s :=
    thm_M9a_vonMangoldt_LSeries_eq_negLogDerivZeta hs
  have hNegLogDeriv : -logDeriv riemannZeta s
      = L (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [logDeriv_apply, ← neg_div, hL]
  show -logDeriv riemannZeta s * cUnsmoothedPerronKernel x s = _
  unfold cUnsmoothedPerronKernel
  rw [hNegLogDeriv]
  show (∑' n, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n) * ((x:ℂ)^s/s) = _
  rw [← tsum_mul_right]
  exact tsum_congr (lem_term_vonMangoldt_mul_kernel hx hsne)

/-! ## Step 3 — the sum/integral interchange on the right vertical side -/

/-- The point `2 + t*I` on the fixed right vertical line never vanishes. -/
private theorem lem_two_add_mul_I_ne_zero (t : ℝ) : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- The real part of `2 + t*I` is the constant `2`. -/
private theorem lem_two_add_mul_I_re (t : ℝ) : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by
  simp

/-- The point `2 + t*I` always lies to the right of the Perron abscissa of absolute
convergence. -/
private theorem lem_one_lt_two_add_mul_I_re (t : ℝ) :
    (1 : ℝ) < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by
  rw [lem_two_add_mul_I_re]; norm_num

/-- The norm of `2 + t*I` is always at least `2`. -/
private theorem lem_two_le_norm_two_add_mul_I (t : ℝ) :
    (2 : ℝ) ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ := by
  have h := Complex.abs_re_le_norm ((2 : ℂ) + (t : ℂ) * Complex.I)
  rw [lem_two_add_mul_I_re] at h
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rwa [h2] at h

/-- **Majorant lemma.** For fixed `x`, the sequence `Λ n * (x/n)^2` is summable: this is
exactly the (real, nonnegative) norm of the `L`-series of `Λ` at the real point `2`, which
converges absolutely since `2 > 1`. -/
theorem lem_perronMajorant_summable (x : ℝ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (x / n) ^ 2) := by
  have hLS : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 :=
    LSeriesSummable_vonMangoldt (by norm_num : (1:ℝ) < (2:ℂ).re)
  have hNorm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) := hLS.norm
  have hEq : ∀ n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖
      = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    · have hcast : ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [LSeries.term_of_ne_zero hn, norm_div, hcast,
        Complex.norm_cpow_eq_rpow_re_of_pos
          (show (0:ℝ) < ((n:ℕ):ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn),
        Complex.re_ofNat, Real.rpow_two, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hSum : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) := by
    have := hNorm
    simp only [hEq] at this
    exact this
  have hEq2 : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n * (x / n) ^ 2
      = x ^ 2 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    intro n; rw [div_pow]; ring
  have := hSum.mul_left (x ^ 2)
  simpa only [← hEq2] using this

/-- The `n`-th Perron kernel term appearing on the right vertical contour, as a continuous
function of the height `t`. -/
private theorem lem_freshPerronTerm_continuous (x : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
  have hExp : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hPow : Continuous (fun t : ℝ =>
      ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hExp.const_cpow (Or.inr (fun t => lem_two_add_mul_I_ne_zero t))
  have hDiv : Continuous (fun t : ℝ =>
      ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hPow.div hExp (fun t => lem_two_add_mul_I_ne_zero t)
  exact continuous_const.mul hDiv

/-- Pointwise norm bound for the `n`-th Perron kernel term on the fixed right vertical
line: since `‖2+tI‖ ≥ 2`, the term's norm is dominated by half the majorant. -/
private theorem lem_freshPerronTerm_norm_le (x : ℝ) (hx : 1 < x) (n : ℕ) (t : ℝ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / 2 := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    simp [ArithmeticFunction.map_zero]
  · have hxpos : (0 : ℝ) < x := by linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hyPos : (0 : ℝ) < x / n := div_pos hxpos hnpos
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hyPos, lem_two_add_mul_I_re,
      Real.rpow_two, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (lem_two_le_norm_two_add_mul_I t)

/-- Integrated norm bound for the `n`-th Perron kernel term over the finite window `[-T,T]`. -/
private theorem lem_freshPerronTerm_integral_norm_le (x : ℝ) (hx : 1 < x) (n : ℕ)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T : ℝ)..T,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
            (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              ((2 : ℂ) + (t : ℂ) * Complex.I))‖)
      ≤ T * (ArithmeticFunction.vonMangoldt n * (x / n) ^ 2) := by
  have hcontNorm : Continuous (fun t : ℝ =>
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
            ((2 : ℂ) + (t : ℂ) * Complex.I))‖) :=
    (lem_freshPerronTerm_continuous x n).norm
  have hbound := lem_freshPerronTerm_norm_le x hx n
  calc (∫ t in (-T : ℝ)..T,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
            (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              ((2 : ℂ) + (t : ℂ) * Complex.I))‖)
      ≤ ∫ _t in (-T : ℝ)..T, (ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / 2) := by
        apply intervalIntegral.integral_mono_on (by linarith : (-T:ℝ) ≤ T)
          (hcontNorm.intervalIntegrable (-T) T) (continuous_const.intervalIntegrable (-T) T)
        intro t _
        exact hbound t
    _ = T * (ArithmeticFunction.vonMangoldt n * (x / n) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Step 3, core interchange.** For a fixed `x` and a fixed positive truncation height
`T`, the sum over `n` and the integral over the finite window `[-T,T]` may be exchanged in
the unsmoothed zeta Perron integrand along the right vertical line `Re s = 2`. -/
private theorem lem_rightVertical_integral_tsum_interchange (x : ℝ) (hx : 1 < x)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T : ℝ)..T, cUnsmoothedZetaPerronIntegrand x ((2 : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n : ℕ, ∫ t in (-T : ℝ)..T,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hTT : (-T : ℝ) ≤ T := by linarith
  have hpt : ∀ t : ℝ, cUnsmoothedZetaPerronIntegrand x ((2 : ℂ) + (t : ℂ) * Complex.I)
      = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
            ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    fun t => thm_unsmoothedZetaPerronIntegrand_eq_tsum (show (0:ℝ) < x by linarith)
      (lem_one_lt_two_add_mul_I_re t)
  simp_rw [hpt, intervalIntegral.integral_of_le hTT]
  have hInt : ∀ n : ℕ, MeasureTheory.Integrable
      (fun t : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I)))
      (MeasureTheory.volume.restrict (Set.Ioc (-T) T)) :=
    fun n => ((lem_freshPerronTerm_continuous x n).intervalIntegrable (-T) T).1
  have hSummableInt : Summable (fun n : ℕ =>
      ∫ t, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I))‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))) := by
    apply Summable.of_nonneg_of_le
      (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _))
      (fun n => ?_) ((lem_perronMajorant_summable x).mul_left T)
    have hb := lem_freshPerronTerm_integral_norm_le x hx n hT
    rwa [← intervalIntegral.integral_of_le hTT]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hInt hSummableInt).symm

/-- **Step 3.** The right vertical Perron integral, for a fixed `x` and a fixed positive
truncation height `T`, equals the `Λ`-weighted sum of the single-ratio truncated Perron
values `cTruncatedPerron (x/n) 2 T`. -/
theorem thm_rightVertical_eq_tsum_truncatedPerron (x : ℝ) (hx : 1 < x) {T : ℝ} (hT : 0 < T) :
    (1 / (2 * Real.pi * Complex.I)) * cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2 (-T) T
      = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T := by
  unfold cFreshVIntegral
  simp only [Complex.ofReal_ofNat]
  have hStep : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T)
      = ∑' n : ℕ, (1 / (2 * Real.pi * Complex.I)) *
          (Complex.I * ∫ t in (-T : ℝ)..T,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
                ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
    apply tsum_congr
    intro n
    unfold cTruncatedPerron cFreshVIntegral
    simp only [Complex.ofReal_ofNat]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hStep, tsum_mul_left, tsum_mul_left,
    ← lem_rightVertical_integral_tsum_interchange x hx hT]

/-! ## Step 4 — the termwise error and the final assembly -/

/-- The psi-midpoint's Perron target, termwise: the halved von Mangoldt weight exactly at
`n = x`, the full weight strictly before, and nothing strictly after. -/
noncomputable def rPerronTarget (x : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) = x then (1 / 2) * ArithmeticFunction.vonMangoldt n
  else if (n : ℝ) < x then ArithmeticFunction.vonMangoldt n else 0

/-- The termwise truncated-Perron error majorant: the degenerate `y = 1` bound exactly at
`n = x`, and the generic `y ≠ 1` bound (already carrying the correct sign of `log(x/n)`
inside the absolute value) elsewhere. -/
noncomputable def rPerronErrorMajorant (x : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) = x then 2 * ArithmeticFunction.vonMangoldt n / Real.pi
  else ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * |Real.log (x / n)|)

theorem lem_perronErrorMajorant_nonneg (x : ℝ) (n : ℕ) : 0 ≤ rPerronErrorMajorant x n := by
  unfold rPerronErrorMajorant
  split_ifs <;> positivity

/-- **Termwise error bound.** Applying the correct case of the single-ratio truncated
Perron estimate at `y = x/n`. -/
private theorem lem_perronTerm_error_le (x : ℝ) (hx : 1 < x) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
        - (rPerronTarget x n : ℂ)‖
      ≤ rPerronErrorMajorant x n / T := by
  unfold rPerronTarget rPerronErrorMajorant
  rcases eq_or_ne n 0 with hn0 | hn0
  · subst hn0
    simp [ArithmeticFunction.map_zero]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rcases lt_trichotomy (n : ℝ) x with hlt | heq | hgt
    · have hy1 : 1 < x / n := (one_lt_div hnR).mpr hlt
      have hb := thm_truncatedPerron_gt_one hy1 (by norm_num : (0:ℝ) < 2) hT
      rw [Real.rpow_two] at hb
      have hne : (n : ℝ) ≠ x := ne_of_lt hlt
      simp only [if_neg hne, if_pos hlt]
      have hlogpos : 0 < Real.log (x / n) := Real.log_pos hy1
      rw [abs_of_pos hlogpos]
      calc ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
              - (ArithmeticFunction.vonMangoldt n : ℂ)‖
          = ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖cTruncatedPerron (x / n) 2 T - 1‖ := by
            rw [← norm_mul, mul_sub, mul_one]
        _ ≤ ArithmeticFunction.vonMangoldt n * ((x / n) ^ 2 / (Real.pi * T * Real.log (x / n))) := by
            rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * Real.log (x / n)) / T := by
            ring
    · have hxne : x / (n : ℝ) = 1 := by rw [← heq]; field_simp
      simp only [if_pos heq]
      have hb := thm_truncatedPerron_eq_one (show (0:ℝ) < 2 by norm_num) hT
      rw [hxne]
      calc ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron 1 2 T
              - (((1 / 2) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖
          = ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖cTruncatedPerron 1 2 T - 1 / 2‖ := by
            push_cast
            rw [← norm_mul]
            ring_nf
        _ ≤ ArithmeticFunction.vonMangoldt n * (2 / (Real.pi * T)) := by
            rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
        _ = 2 * ArithmeticFunction.vonMangoldt n / Real.pi / T := by ring
    · have hy1 : x / n < 1 := (div_lt_one hnR).mpr hgt
      have hypos : 0 < x / n := div_pos (by linarith) hnR
      have hb := thm_truncatedPerron_lt_one hypos hy1 (by norm_num : (0:ℝ) < 2) hT
      rw [Real.rpow_two] at hb
      have hne : (n : ℝ) ≠ x := ne_of_gt hgt
      simp only [if_neg hne, if_neg (not_lt.mpr hgt.le)]
      calc ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T - (0 : ℂ)‖
          = ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖cTruncatedPerron (x / n) 2 T‖ := by
            rw [sub_zero, norm_mul]
        _ ≤ ArithmeticFunction.vonMangoldt n *
              ((x / n) ^ 2 / (Real.pi * T * |Real.log (x / n)|)) := by
            rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * |Real.log (x / n)|) / T := by
            ring

/-- **Summability of the termwise error majorant.** For `n` large (`n ≥ 2x`), the ratio
`x/n ≤ 1/2` forces `|log(x/n)| ≥ log 2`, so the majorant is eventually dominated by the
(summable) sequence of `lem_perronMajorant_summable`. -/
private theorem lem_perronErrorMajorant_summable (x : ℝ) (hx : 1 < x) :
    Summable (rPerronErrorMajorant x) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  apply summable_of_isBigO_nat (lem_perronMajorant_summable x)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / (Real.pi * Real.log 2), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * x))] with n hn
  have hnR : (2 * x : ℝ) ≤ (n : ℝ) := (Nat.le_ceil (2 * x)).trans (by exact_mod_cast hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hgtx : x < (n : ℝ) := by linarith
  have hne : (n : ℝ) ≠ x := hgtx.ne'
  have hratio : x / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hnpos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hypos : 0 < x / (n : ℝ) := div_pos hxpos hnpos
  have hlogle : Real.log (x / n) ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hypos hratio
  have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have hlogneg : Real.log (x / n) < 0 := by rw [hlog12] at hlogle; linarith
  have habs : Real.log 2 ≤ |Real.log (x / n)| := by rw [abs_of_neg hlogneg]; linarith [hlog12 ▸ hlogle]
  have hnum : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 := by positivity
  have hcle : Real.pi * Real.log 2 ≤ Real.pi * |Real.log (x / n)| :=
    mul_le_mul_of_nonneg_left habs hpi.le
  have hfinal : ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * |Real.log (x / n)|)
      ≤ ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * Real.log 2) :=
    div_le_div_of_nonneg_left hnum (by positivity) hcle
  have hmajnonneg : 0 ≤ rPerronErrorMajorant x n := lem_perronErrorMajorant_nonneg x n
  rw [Real.norm_of_nonneg hmajnonneg, Real.norm_of_nonneg hnum]
  unfold rPerronErrorMajorant
  rw [if_neg hne]
  calc ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * |Real.log (x / n)|)
      ≤ ArithmeticFunction.vonMangoldt n * (x / n) ^ 2 / (Real.pi * Real.log 2) := hfinal
    _ = 1 / (Real.pi * Real.log 2) * (ArithmeticFunction.vonMangoldt n * (x / n) ^ 2) := by ring

/-- The termwise target is finitely supported (on `1 ≤ n ≤ x`), hence trivially summable. -/
private theorem lem_rPerronTarget_summable (x : ℝ) :
    Summable (fun n : ℕ => (rPerronTarget x n : ℂ)) := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1))
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  have hgt : x < (n : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h2
    linarith
  unfold rPerronTarget
  rw [if_neg hgt.ne', if_neg (not_lt.mpr hgt.le)]
  simp

/-- **Termwise complex summability** of the truncated-Perron terms, via the triangle
inequality against the (finitely supported) target and the (summable) error majorant. -/
private theorem lem_perronTerm_summable (x : ℝ) (hx : 1 < x) {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T) := by
  have hg : Summable (fun n : ℕ => ‖(rPerronTarget x n : ℂ)‖ + rPerronErrorMajorant x n / T) :=
    Summable.add (lem_rPerronTarget_summable x).norm
      ((lem_perronErrorMajorant_summable x hx).div_const T)
  apply Summable.of_norm_bounded hg
  intro n
  have hbound := lem_perronTerm_error_le x hx n hT
  have heq : (ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
      = ((ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
          - (rPerronTarget x n : ℂ)) + (rPerronTarget x n : ℂ) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have : ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
      - (rPerronTarget x n : ℂ)‖ ≤ rPerronErrorMajorant x n / T := hbound
  linarith

/-- The finite Perron target sum matches `rPerronTarget` termwise on the support range
`1 ≤ n ≤ ⌊x⌋₊`. -/
private theorem lem_finSum_eq_rPerronTarget (x : ℝ) (hx : 1 < x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (if (n : ℝ) = x then (1 / 2) * ArithmeticFunction.vonMangoldt n
          else ArithmeticFunction.vonMangoldt n))
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, rPerronTarget x n := by
  apply Finset.sum_congr rfl
  intro n hn
  have hn2 : n ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hn).2
  have hxnonneg : (0 : ℝ) ≤ x := by linarith
  have hle : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn2).trans (Nat.floor_le hxnonneg)
  unfold rPerronTarget
  by_cases heq : (n : ℝ) = x
  · rw [if_pos heq, if_pos heq]
  · rw [if_neg heq, if_neg heq, if_pos (lt_of_le_of_ne hle heq)]

/-- The psi-midpoint, cast to `ℂ`, equals the `tsum` of the (complex-cast) Perron target. -/
private theorem lem_midpoint_eq_tsum_rPerronTarget (x : ℝ) (hx : 1 < x) :
    (((1 / 2) * (Chebyshev.psi x + limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi) : ℝ) : ℂ)
      = ∑' n : ℕ, (rPerronTarget x n : ℂ) := by
  have hSupport : ∀ n ∉ Finset.Ioc 0 ⌊x⌋₊, (rPerronTarget x n : ℂ) = 0 := by
    intro n hn
    simp only [Finset.mem_Ioc, not_and, not_le] at hn
    unfold rPerronTarget
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have hgt : ⌊x⌋₊ < n := hn h0
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      push_cast at h2
      have hgtx : x < (n : ℝ) := by linarith
      rw [if_neg hgtx.ne', if_neg (not_lt.mpr hgtx.le)]
      simp
  rw [tsum_eq_sum hSupport, ← Complex.ofReal_sum]
  congr 1
  rw [thm_psiMidpoint_eq_sum x hx, lem_finSum_eq_rPerronTarget x hx]

/-- **Step 4.** The right vertical Perron integral converges to the psi midpoint with
explicit error `B(x)/T`, uniformly bounded by the fixed (`x`-dependent) constant
`B(x) = ∑' n, rPerronErrorMajorant x n`. -/
theorem thm_rightVertical_sub_psiMidpoint_le (x : ℝ) (hx : 1 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 < T →
      ‖(1 / (2 * Real.pi * Complex.I)) *
            cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2 (-T) T
          - (((1 / 2) * (Chebyshev.psi x + limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi) : ℝ) : ℂ)‖
        ≤ B / T := by
  refine ⟨∑' n : ℕ, rPerronErrorMajorant x n,
    tsum_nonneg (fun n => lem_perronErrorMajorant_nonneg x n), ?_⟩
  intro T hT
  rw [thm_rightVertical_eq_tsum_truncatedPerron x hx hT, lem_midpoint_eq_tsum_rPerronTarget x hx,
    ← (lem_perronTerm_summable x hx hT).tsum_sub (lem_rPerronTarget_summable x)]
  have hNormSummable : Summable (fun n : ℕ =>
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
          - (rPerronTarget x n : ℂ)‖) :=
    ((lem_perronTerm_summable x hx hT).sub (lem_rPerronTarget_summable x)).norm
  have hDivSummable : Summable (fun n : ℕ => rPerronErrorMajorant x n / T) :=
    (lem_perronErrorMajorant_summable x hx).div_const T
  calc ‖∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
        - (rPerronTarget x n : ℂ))‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * cTruncatedPerron (x / n) 2 T
          - (rPerronTarget x n : ℂ)‖ := norm_tsum_le_tsum_norm hNormSummable
    _ ≤ ∑' n : ℕ, rPerronErrorMajorant x n / T :=
        Summable.tsum_le_tsum (fun n => lem_perronTerm_error_le x hx n hT) hNormSummable hDivSummable
    _ = (∑' n : ℕ, rPerronErrorMajorant x n) / T := tsum_div_const

/-- **Corollary.** The real part of the right vertical Perron integral tends to the psi
midpoint as the truncation height `T → ∞`. -/
theorem thm_rightVertical_tendsto_psiMidpoint (x : ℝ) (hx : 1 < x) :
    Filter.Tendsto
      (fun T : ℝ => ((1 / (2 * Real.pi * Complex.I)) *
          cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2 (-T) T).re)
      Filter.atTop
      (nhds ((1 / 2) * (Chebyshev.psi x + limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi))) := by
  obtain ⟨B, _hBnonneg, hB⟩ := thm_rightVertical_sub_psiMidpoint_le x hx
  set midpoint : ℝ :=
    (1 / 2) * (Chebyshev.psi x + limUnder (nhdsWithin x (Set.Iio x)) Chebyshev.psi) with hmiddef
  have hBdivTendsto : Filter.Tendsto (fun T : ℝ => B / T) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.const_mul B
    simpa [div_eq_mul_inv] using h
  have hDiffTendsto : Filter.Tendsto
      (fun T : ℝ => ((1 / (2 * Real.pi * Complex.I)) *
          cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2 (-T) T).re - midpoint)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun T : ℝ => B / T) _ hBdivTendsto
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := hB T hT
    have hre : ((1 / (2 * Real.pi * Complex.I)) *
          cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2 (-T) T).re - midpoint
        = ((1 / (2 * Real.pi * Complex.I)) *
            cFreshVIntegral (cUnsmoothedZetaPerronIntegrand x) 2 (-T) T
            - ((midpoint : ℝ) : ℂ)).re := by
      simp [Complex.sub_re, Complex.ofReal_re]
    rw [Real.norm_eq_abs, hre]
    refine le_trans ?_ hb
    exact Complex.abs_re_le_norm _
  have hFinal := hDiffTendsto.add_const midpoint
  simpa using hFinal
