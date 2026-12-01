/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.ZetaZeroMultiplicity
import RhGapCriterion.P4Port.IEANTN.KadiriZeroCounting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real-axis non-vanishing of ζ via the paired Dirichlet-eta series

This file proves the mechanical convergence/positivity half of the classical
Dirichlet-eta route to `riemannZeta_real_ne_zero_Ioo_zero_one`. It does NOT
close the full theorem: the analytic-continuation step relating the paired
series to `riemannZeta` on `0 < Re(s) < 1` (via the identity theorem for
analytic functions, using a punctured-half-plane connectivity argument this
file does not construct) is left open. See the file docstring at the bottom
for the exact honest status.
-/

open scoped BigOperators

namespace RhGap

/-- The `k`-th paired term of the Dirichlet eta series, pairing up the odd term
`(2k+1)` with the even term `(2k+2)` (0-indexed: `k = 0` gives the pair `(1,2)`). -/
noncomputable def dirichletEtaPairedTerm (s : ℝ) (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) ^ (-s) - (2 * (k : ℝ) + 2) ^ (-s)

/-- **Unconditional.** Each paired term is strictly positive for `s > 0`: `x ↦ x^(-s)`
is strictly decreasing on `(0,∞)` for `s > 0`, and `2k+1 < 2k+2`. -/
theorem dirichletEtaPairedTerm_pos {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 < dirichletEtaPairedTerm s k := by
  unfold dirichletEtaPairedTerm
  have hlt : (2 * (k : ℝ) + 1) < (2 * (k : ℝ) + 2) := by linarith
  have hpos : (0:ℝ) < 2 * (k:ℝ) + 1 := by positivity
  have hrw : (2 * (k:ℝ) + 2) ^ (-s) < (2 * (k:ℝ) + 1) ^ (-s) :=
    Real.rpow_lt_rpow_of_neg hpos hlt (by linarith)
  linarith

/-- **Unconditional (MVT bound).** Each paired term is bounded by `s * (2k+1)^(-s-1)`:
`x ↦ x^(-s)` has derivative `-s x^{-s-1}` on `[2k+1, 2k+2]`, whose magnitude is
maximized (in this decreasing-magnitude family) at the left endpoint `x = 2k+1`. -/
theorem dirichletEtaPairedTerm_le {s : ℝ} (hs : 0 < s) (k : ℕ) :
    dirichletEtaPairedTerm s k ≤ s * (2 * (k : ℝ) + 1) ^ (-s - 1) := by
  set a : ℝ := 2 * (k : ℝ) + 1 with ha_def
  set b : ℝ := 2 * (k : ℝ) + 2 with hb_def
  have hab : a ≤ b := by rw [ha_def, hb_def]; linarith
  have hapos : (0:ℝ) < a := by rw [ha_def]; positivity
  have hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun x : ℝ => x ^ (-s)) (-s * x ^ (-s - 1))
      (Set.Icc a b) x := by
    intro x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le hapos hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := -s) (x := x) (Or.inl hxpos.ne')).hasDerivWithinAt
      (s := Set.Icc a b)
    simpa using hd
  have hbound : ∀ x ∈ Set.Ico a b, ‖(-s * x ^ (-s - 1) : ℝ)‖ ≤ s * a ^ (-s - 1) := by
    intro x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le hapos hx.1
    have hxa : a ≤ x := hx.1
    have hxrpow : x ^ (-s - 1) ≤ a ^ (-s - 1) :=
      Real.rpow_le_rpow_of_nonpos hapos hxa (by linarith)
    have hpos1 : (0:ℝ) < x ^ (-s - 1) := Real.rpow_pos_of_pos hxpos _
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos hpos1]
    exact mul_le_mul_of_nonneg_left hxrpow hs.le
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound b (Set.right_mem_Icc.mpr hab)
  have hval : ‖(b : ℝ) ^ (-s) - a ^ (-s)‖ ≤ s * a ^ (-s - 1) * (b - a) := hmvt
  have hba : b - a = 1 := by rw [ha_def, hb_def]; ring
  rw [hba, mul_one] at hval
  have hpair : dirichletEtaPairedTerm s k = a ^ (-s) - b ^ (-s) := rfl
  have hposdiff : 0 ≤ a ^ (-s) - b ^ (-s) := le_of_lt (dirichletEtaPairedTerm_pos hs k)
  rw [hpair]
  calc a ^ (-s) - b ^ (-s) ≤ ‖(b:ℝ) ^ (-s) - a ^ (-s)‖ := by
        rw [← norm_neg]; simpa using le_abs_self (a ^ (-s) - b ^ (-s))
    _ ≤ s * a ^ (-s - 1) := hval

/-- **Unconditional.** The paired Dirichlet-eta series is summable for every `s > 0`:
comparison with `Real.summable_one_div_nat_add_rpow` (shifted `p`-series, exponent
`s + 1 > 1`) via `dirichletEtaPairedTerm_le`. -/
theorem dirichletEtaPairedTerm_summable {s : ℝ} (hs : 0 < s) :
    Summable (dirichletEtaPairedTerm s) := by
  have hcomp : Summable (fun k : ℕ => s * (2 * (k:ℝ) + 1) ^ (-s - 1)) := by
    have hshift : Summable (fun k : ℕ => 1 / |(k:ℝ) + 1/2| ^ (s + 1)) :=
      (Real.summable_one_div_nat_add_rpow (1/2) (s + 1)).mpr (by linarith)
    have heq : (fun k : ℕ => s * (2 * (k:ℝ) + 1) ^ (-s - 1))
        = (fun k : ℕ => (s * (2:ℝ) ^ (-s - 1)) * (1 / |(k:ℝ) + 1/2| ^ (s + 1))) := by
      funext k
      have hk2 : (0:ℝ) < (k:ℝ) + 1/2 := by positivity
      have habs : |(k:ℝ) + 1/2| = (k:ℝ) + 1/2 := abs_of_pos hk2
      rw [habs]
      have hfactor : (2 * (k:ℝ) + 1) = 2 * ((k:ℝ) + 1/2) := by ring
      rw [hfactor, Real.mul_rpow (by norm_num) hk2.le]
      have hinv : ((k:ℝ) + 1/2) ^ (-s - 1) = 1 / ((k:ℝ) + 1/2) ^ (s + 1) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hk2]
        norm_num
      rw [hinv]; ring
    rw [heq]
    exact hshift.mul_left _
  exact Summable.of_nonneg_of_le (fun k => (dirichletEtaPairedTerm_pos hs k).le)
    (dirichletEtaPairedTerm_le hs) hcomp

/-- **The paired Dirichlet eta function**, `η(s) = Σ' k, ((2k+1)^{-s} - (2k+2)^{-s})`. -/
noncomputable def dirichletEtaPaired (s : ℝ) : ℝ := ∑' k : ℕ, dirichletEtaPairedTerm s k

/-- **Unconditional.** `η(s) > 0` for every real `s > 0`: sum of strictly positive terms
of a summable series. -/
theorem dirichletEtaPaired_pos {s : ℝ} (hs : 0 < s) : 0 < dirichletEtaPaired s := by
  unfold dirichletEtaPaired
  refine (dirichletEtaPairedTerm_summable hs).tsum_pos ?_ 0 (dirichletEtaPairedTerm_pos hs 0)
  exact fun k => (dirichletEtaPairedTerm_pos hs k).le

/-! ## Complex extension — groundwork for the analytic-continuation route

**Honest status of this section (see final file docstring for the complete account):**
`dirichletEtaPairedTermC_le` below is a genuine complex-variable MVT bound, proved by the
exact same technique as `dirichletEtaPairedTerm_le` (the domain of the mean-value bound is
the real interval `[a,b]`, so the real-variable `norm_image_sub_le_of_norm_deriv_le_segment'`
applies verbatim to the `ℂ`-valued function `x ↦ (x:ℂ)^(-z)`). `dirichletEtaPairedTermC_summable`
upgrades this to genuine (non-locally-uniform) summability for a FIXED `z` with `0 < z.re`.
Neither of these yet gives `SummableLocallyUniformlyOn` (which needs a bound uniform over `z`
in a neighbourhood, not just at a point) — that step, the full eta–zeta identity, and the
identity-theorem continuation to `0 < Re(s) < 1` are NOT constructed in this file: see the
docstring at the end for the precise remaining obstruction. -/

open Complex in
/-- The complex-variable analogue of `dirichletEtaPairedTerm`, written with explicit real
casts so `norm_cpow_eq_rpow_re_of_pos` / `hasDerivAt_ofReal_cpow_const` apply directly. -/
noncomputable def dirichletEtaPairedTermC (z : ℂ) (k : ℕ) : ℂ :=
  ((2 * (k : ℝ) + 1 : ℝ) : ℂ) ^ (-z) - ((2 * (k : ℝ) + 2 : ℝ) : ℂ) ^ (-z)

open Complex in
/-- **Unconditional (complex MVT bound, same technique as `dirichletEtaPairedTerm_le`).**
For `0 < z.re`, `‖dirichletEtaPairedTermC z k‖ ≤ ‖z‖ * (2k+1)^(-z.re-1)`: the real-variable
mean-value bound applies to the `ℝ → ℂ` function `x ↦ (x:ℂ)^(-z)` on `[2k+1, 2k+2]`, whose
real derivative is `-z * x^(-z-1)` (`hasDerivAt_ofReal_cpow_const`), with norm
`‖z‖ * x^(-z.re-1)` (`norm_cpow_eq_rpow_re_of_pos`), maximized at the left endpoint since
`-z.re-1 < 0`. -/
theorem dirichletEtaPairedTermC_le {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    ‖dirichletEtaPairedTermC z k‖ ≤ ‖z‖ * (2 * (k : ℝ) + 1) ^ (-z.re - 1) := by
  set a : ℝ := 2 * (k : ℝ) + 1 with ha_def
  set b : ℝ := 2 * (k : ℝ) + 2 with hb_def
  have hab : a ≤ b := by rw [ha_def, hb_def]; linarith
  have hapos : (0 : ℝ) < a := by rw [ha_def]; positivity
  have hznz : z ≠ 0 := fun h => by simp [h] at hz
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hznz
  have hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-z))
      ((-z) * (x : ℂ) ^ (-z - 1)) (Set.Icc a b) x := by
    intro x hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hapos hx.1
    have hd := (hasDerivAt_ofReal_cpow_const hxpos.ne' hnz).hasDerivWithinAt (s := Set.Icc a b)
    simpa using hd
  have hbound : ∀ x ∈ Set.Ico a b, ‖((-z) * (x : ℂ) ^ (-z - 1) : ℂ)‖ ≤ ‖z‖ * a ^ (-z.re - 1) := by
    intro x hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hapos hx.1
    have hxa : a ≤ x := hx.1
    have hxrpow : x ^ (-z.re - 1) ≤ a ^ (-z.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hapos hxa (by linarith)
    have hcpow_norm : ‖(x : ℂ) ^ (-z - 1)‖ = x ^ (-z - 1).re :=
      norm_cpow_eq_rpow_re_of_pos hxpos _
    have hre_eq : (-z - 1).re = -z.re - 1 := by simp
    rw [norm_mul, norm_neg, hcpow_norm, hre_eq]
    exact mul_le_mul_of_nonneg_left hxrpow (norm_nonneg z)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound b (Set.right_mem_Icc.mpr hab)
  have hval : ‖(b : ℂ) ^ (-z) - (a : ℂ) ^ (-z)‖ ≤ ‖z‖ * a ^ (-z.re - 1) * (b - a) := hmvt
  have hba : b - a = 1 := by rw [ha_def, hb_def]; ring
  rw [hba, mul_one] at hval
  have hpair : dirichletEtaPairedTermC z k = (a : ℂ) ^ (-z) - (b : ℂ) ^ (-z) := rfl
  rw [hpair, ← norm_neg]
  simpa using hval

open Complex in
/-- **Unconditional.** `dirichletEtaPairedTermC z` is summable for every `z` with `0 < z.re`:
comparison, via `dirichletEtaPairedTermC_le`, against the same shifted `p`-series used in
`dirichletEtaPairedTerm_summable`, now with prefactor `‖z‖` instead of `s`. This is genuine
pointwise (not yet locally uniform) summability. -/
theorem dirichletEtaPairedTermC_summable {z : ℂ} (hz : 0 < z.re) :
    Summable (dirichletEtaPairedTermC z) := by
  have hcomp : Summable (fun k : ℕ => ‖z‖ * (2 * (k : ℝ) + 1) ^ (-z.re - 1)) := by
    have hshift : Summable (fun k : ℕ => 1 / |(k : ℝ) + 1 / 2| ^ (z.re + 1)) :=
      (Real.summable_one_div_nat_add_rpow (1 / 2) (z.re + 1)).mpr (by linarith)
    have heq : (fun k : ℕ => ‖z‖ * (2 * (k : ℝ) + 1) ^ (-z.re - 1))
        = (fun k : ℕ => (‖z‖ * (2 : ℝ) ^ (-z.re - 1)) * (1 / |(k : ℝ) + 1 / 2| ^ (z.re + 1))) := by
      funext k
      have hk2 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
      have habs : |(k : ℝ) + 1 / 2| = (k : ℝ) + 1 / 2 := abs_of_pos hk2
      rw [habs]
      have hfactor : (2 * (k : ℝ) + 1) = 2 * ((k : ℝ) + 1 / 2) := by ring
      rw [hfactor, Real.mul_rpow (by norm_num) hk2.le]
      have hinv : ((k : ℝ) + 1 / 2) ^ (-z.re - 1) = 1 / ((k : ℝ) + 1 / 2) ^ (z.re + 1) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hk2]
        norm_num
      rw [hinv]; ring
    rw [heq]
    exact hshift.mul_left _
  refine Summable.of_norm_bounded hcomp ?_
  intro k
  exact dirichletEtaPairedTermC_le hz k

open Complex in
/-- **The paired Dirichlet eta function on `ℂ`.** -/
noncomputable def dirichletEtaPairedC (z : ℂ) : ℂ := ∑' k : ℕ, dirichletEtaPairedTermC z k

open Complex in
/-- **Unconditional (Weierstrass M-test on a small ball around `z₀`).** `dirichletEtaPairedC`
is differentiable at every `z₀` with `0 < z₀.re`: on the open set
`U = {w | z₀.re/2 < w.re} ∩ Metric.ball 0 (‖z₀‖+1)` (which contains `z₀`), every term is
bounded by the SINGLE summable function `k ↦ (‖z₀‖+1) * (2k+1)^(-z₀.re/2 - 1)` (via
`dirichletEtaPairedTermC_le`, using `w.re > z₀.re/2` and `‖w‖ < ‖z₀‖+1` for `w ∈ U`), so
`Complex.differentiableOn_tsum_of_summable_norm` applies directly. -/
theorem dirichletEtaPairedC_differentiableAt {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ dirichletEtaPairedC z₀ := by
  set δ : ℝ := z₀.re / 2 with hδ_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have hδpos : 0 < δ := by rw [hδ_def]; linarith
  have hRpos : 0 < R := by rw [hR_def]; positivity
  set U : Set ℂ := {w : ℂ | δ < w.re} ∩ Metric.ball 0 R with hU_def
  have hUopen : IsOpen U := IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
    Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := by
    constructor
    · show δ < z₀.re; rw [hδ_def]; linarith
    · show z₀ ∈ Metric.ball (0 : ℂ) R
      rw [Metric.mem_ball, dist_zero_right]; rw [hR_def]; linarith
  have hu : Summable (fun k : ℕ => R * (2 * (k : ℝ) + 1) ^ (-δ - 1)) := by
    have hcomp : Summable (fun k : ℕ => δ * (2 * (k : ℝ) + 1) ^ (-δ - 1)) := by
      have hshift : Summable (fun k : ℕ => 1 / |(k : ℝ) + 1 / 2| ^ (δ + 1)) :=
        (Real.summable_one_div_nat_add_rpow (1 / 2) (δ + 1)).mpr (by linarith)
      have heq : (fun k : ℕ => δ * (2 * (k : ℝ) + 1) ^ (-δ - 1))
          = (fun k : ℕ => (δ * (2 : ℝ) ^ (-δ - 1)) * (1 / |(k : ℝ) + 1 / 2| ^ (δ + 1))) := by
        funext k
        have hk2 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
        have habs : |(k : ℝ) + 1 / 2| = (k : ℝ) + 1 / 2 := abs_of_pos hk2
        rw [habs]
        have hfactor : (2 * (k : ℝ) + 1) = 2 * ((k : ℝ) + 1 / 2) := by ring
        rw [hfactor, Real.mul_rpow (by norm_num) hk2.le]
        have hinv : ((k : ℝ) + 1 / 2) ^ (-δ - 1) = 1 / ((k : ℝ) + 1 / 2) ^ (δ + 1) := by
          rw [eq_div_iff (by positivity), ← Real.rpow_add hk2]
          norm_num
        rw [hinv]; ring
      rw [heq]
      exact hshift.mul_left _
    exact hcomp.mul_left (R / δ) |>.congr (fun k => by field_simp)
  have hf : ∀ k : ℕ, DifferentiableOn ℂ (fun w => dirichletEtaPairedTermC w k) U := by
    intro k
    have hd1 : DifferentiableOn ℂ (fun w : ℂ => ((2 * (k:ℝ) + 1 : ℝ) : ℂ) ^ (-w)) U := by
      intro w _
      have hc : ((2 * (k:ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact ((differentiableAt_id.neg).const_cpow (Or.inl hc)).differentiableWithinAt
    have hd2 : DifferentiableOn ℂ (fun w : ℂ => ((2 * (k:ℝ) + 2 : ℝ) : ℂ) ^ (-w)) U := by
      intro w _
      have hc : ((2 * (k:ℝ) + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact ((differentiableAt_id.neg).const_cpow (Or.inl hc)).differentiableWithinAt
    exact hd1.sub hd2
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ U →
      ‖dirichletEtaPairedTermC w k‖ ≤ R * (2 * (k : ℝ) + 1) ^ (-δ - 1) := by
    intro k w hw
    have hwre : δ < w.re := hw.1
    have hwnorm : ‖w‖ < R := by
      have := hw.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this
    have hwrepos : 0 < w.re := lt_trans hδpos hwre
    have hbase : (1:ℝ) ≤ 2 * (k:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep1 : ‖dirichletEtaPairedTermC w k‖ ≤ ‖w‖ * (2 * (k:ℝ) + 1) ^ (-w.re - 1) :=
      dirichletEtaPairedTermC_le hwrepos k
    have hstep2 : (2 * (k:ℝ) + 1) ^ (-w.re - 1) ≤ (2 * (k:ℝ) + 1) ^ (-δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hpow_nonneg : (0:ℝ) ≤ (2 * (k:ℝ) + 1) ^ (-δ - 1) := Real.rpow_nonneg (by linarith) _
    calc ‖dirichletEtaPairedTermC w k‖
        ≤ ‖w‖ * (2 * (k:ℝ) + 1) ^ (-w.re - 1) := hstep1
      _ ≤ R * (2 * (k:ℝ) + 1) ^ (-w.re - 1) :=
          mul_le_mul_of_nonneg_right hwnorm.le (Real.rpow_nonneg (by linarith) _)
      _ ≤ R * (2 * (k:ℝ) + 1) ^ (-δ - 1) := mul_le_mul_of_nonneg_left hstep2 hRpos.le
  have hdiff : DifferentiableOn ℂ dirichletEtaPairedC U :=
    Complex.differentiableOn_tsum_of_summable_norm hu hf hUopen hF_le
  exact (hdiff.differentiableAt (hUopen.mem_nhds hz₀U))

/-! ## Step A — the eta-zeta identity for `Re(z) > 1`

Uses Mathlib's `tsum_even_add_odd` (splitting a summable `ℕ`-indexed series into its
even/odd-index subseries) applied to `g n := 1/(n+1:ℂ)^z`, whose full tsum is `riemannZeta z`
by `zeta_eq_tsum_one_div_nat_add_one_cpow`. -/

open Complex in
/-- **Unconditional (mechanical, `Re(z) > 1`).** `dirichletEtaPairedC z = (1 - 2^{1-z}) * ζ(z)`. -/
theorem dirichletEtaPairedC_eq_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    dirichletEtaPairedC z = (1 - (2:ℂ) ^ (1 - z)) * riemannZeta z := by
  set g : ℕ → ℂ := fun n => 1 / (n + 1 : ℂ) ^ z with hg_def
  have hgsummable : Summable g := by
    rw [hg_def]
    have h0 := (Complex.summable_one_div_nat_cpow (p := z)).mpr hz
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℂ) ^ z) 1).mpr h0
    simpa using h1
  have hζ : riemannZeta z = ∑' n, g n := zeta_eq_tsum_one_div_nat_add_one_cpow hz
  have heven : Summable (fun k : ℕ => g (2 * k)) :=
    hgsummable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hgsummable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : (∑' k, g (2 * k)) + ∑' k, g (2 * k + 1) = ∑' n, g n :=
    tsum_even_add_odd heven hodd
  have hrw : ∀ k : ℕ, g (2 * k + 1) = (2:ℂ) ^ (-z) * g k := by
    intro k
    have hmul : (((2:ℝ) : ℂ) * (((k:ℝ) + 1 : ℝ) : ℂ)) ^ z
        = ((2:ℝ) : ℂ) ^ z * (((k:ℝ) + 1 : ℝ) : ℂ) ^ z :=
      Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity) z
    have hbase : (((2:ℝ) : ℂ) * (((k:ℝ) + 1 : ℝ) : ℂ)) = 2 * (k : ℂ) + 2 := by push_cast; ring
    have h2c : ((2:ℝ) : ℂ) = (2 : ℂ) := by norm_num
    have hkc : (((k:ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
    rw [hbase, h2c, hkc] at hmul
    have hgoalbase : ((2 * k + 1 : ℕ) : ℂ) + 1 = 2 * (k : ℂ) + 2 := by push_cast; ring
    show (1:ℂ) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ z = (2:ℂ) ^ (-z) * (1 / ((k:ℂ) + 1) ^ z)
    rw [hgoalbase, hmul, Complex.cpow_neg, one_div, one_div, mul_inv]
  have hoddval : (∑' k : ℕ, g (2 * k + 1)) = (2:ℂ) ^ (-z) * riemannZeta z := by
    rw [tsum_congr hrw, tsum_mul_left, ← hζ]
  have hevenval : (∑' k : ℕ, g (2 * k)) = (1 - (2:ℂ) ^ (-z)) * riemannZeta z := by
    have := hsplit
    rw [hoddval, ← hζ] at this
    have hone : (∑' k, g (2 * k)) = riemannZeta z - (2:ℂ) ^ (-z) * riemannZeta z := by
      linear_combination this
    rw [hone]; ring
  have hpairval : dirichletEtaPairedC z = (∑' k, g (2 * k)) - ∑' k, g (2 * k + 1) := by
    unfold dirichletEtaPairedC dirichletEtaPairedTermC
    rw [← heven.tsum_sub hodd]
    refine tsum_congr (fun k => ?_)
    have e1 : ((2 * (k:ℝ) + 1 : ℝ) : ℂ) ^ (-z) = g (2 * k) := by
      show ((2 * (k:ℝ) + 1 : ℝ) : ℂ) ^ (-z) = 1 / (((2 * k : ℕ):ℂ) + 1) ^ z
      have hb : (((2 * k : ℕ):ℂ) + 1) = ((2 * (k:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.cpow_neg, one_div]
    have e2 : ((2 * (k:ℝ) + 2 : ℝ) : ℂ) ^ (-z) = g (2 * k + 1) := by
      show ((2 * (k:ℝ) + 2 : ℝ) : ℂ) ^ (-z) = 1 / (((2 * k + 1 : ℕ):ℂ) + 1) ^ z
      have hb : (((2 * k + 1 : ℕ):ℂ) + 1) = ((2 * (k:ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.cpow_neg, one_div]
    rw [e1, e2]
  rw [hpairval, hevenval, hoddval]
  have h2z : (2:ℂ) ^ (1 - z) = 2 * (2:ℂ) ^ (-z) := by
    rw [Complex.cpow_sub _ _ (by norm_num), Complex.cpow_one, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [h2z]; ring

/-! ## Step B — analytic continuation to `0 < s₀ < 1`, per target point

Two overlapping open convex boxes: `V1` (entirely `Re < 1`, so avoids the pole `1`) and `V2`
(entirely `Im > 0`, so avoids `1` since `1.im = 0`), both inside `{Re > 0}`, both containing a
witness allowing them to connect (`V1 ∋ s₀`, `V2 ∋ z₁ := 2+I` which has `Re > 1`), overlapping
so their union is preconnected (`IsPreconnected.union'`). -/

open Complex in
/-- **Unconditional (Step B, per target point).** Extends the `Re(z)>1` identity to the real
point `s₀ ∈ (0,1)`. -/
theorem dirichletEtaPairedC_eq_of_mem_Ioo {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) :
    dirichletEtaPairedC (s₀ : ℂ) = (1 - (2:ℂ) ^ (1 - (s₀:ℂ))) * riemannZeta (s₀:ℂ) := by
  set z₁ : ℂ := 2 + Complex.I with hz1_def
  set V1 : Set ℂ := {z : ℂ | s₀/2 < z.re} ∩ {z : ℂ | z.re < (s₀+1)/2}
      ∩ {z : ℂ | (-1:ℝ) < z.im} ∩ {z : ℂ | z.im < 1} with hV1_def
  set V2 : Set ℂ := {z : ℂ | s₀/2 < z.re} ∩ {z : ℂ | z.re < 3}
      ∩ {z : ℂ | (0:ℝ) < z.im} ∩ {z : ℂ | z.im < 2} with hV2_def
  set U : Set ℂ := V1 ∪ V2 with hU_def
  have hV1convex : Convex ℝ V1 := by
    rw [hV1_def]
    exact ((convex_halfSpace_re_gt (s₀/2)).inter (convex_halfSpace_re_lt ((s₀+1)/2))
      |>.inter (convex_halfSpace_im_gt (-1))).inter (convex_halfSpace_im_lt 1)
  have hV2convex : Convex ℝ V2 := by
    rw [hV2_def]
    exact ((convex_halfSpace_re_gt (s₀/2)).inter (convex_halfSpace_re_lt 3)
      |>.inter (convex_halfSpace_im_gt 0)).inter (convex_halfSpace_im_lt 2)
  have hV1open : IsOpen V1 := by
    rw [hV1_def]
    exact ((((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im))).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hV2open : IsOpen V2 := by
    rw [hV2_def]
    exact ((((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im))).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUopen : IsOpen U := hV1open.union hV2open
  have hs0mem1 : (s₀ : ℂ) ∈ V1 := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [Complex.ofReal_re, Complex.ofReal_im] <;> linarith
  have hz1mem2 : z₁ ∈ V2 := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rw [hz1_def]; simp) <;> linarith
  have hoverlap : (V1 ∩ V2).Nonempty := by
    refine ⟨(((s₀/2 + (s₀+1)/2)/2 : ℝ) : ℂ) + (1/2 : ℝ) * Complex.I, ⟨?_, ?_⟩⟩
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp <;> linarith
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp <;> linarith
  have hUpreconn : IsPreconnected U :=
    IsPreconnected.union' hoverlap hV1convex.isPreconnected hV2convex.isPreconnected
  have hUsubpos : U ⊆ {z : ℂ | 0 < z.re} := by
    rintro z (⟨⟨⟨h1, -⟩, -⟩, -⟩ | ⟨⟨⟨h1, -⟩, -⟩, -⟩) <;>
      · simp only [Set.mem_setOf_eq] at h1
        show (0:ℝ) < z.re; linarith
  have h1notmemV1 : (1:ℂ) ∉ V1 := by
    rintro ⟨⟨⟨-, h2⟩, -⟩, -⟩
    simp only [Set.mem_setOf_eq, Complex.one_re] at h2; linarith
  have h1notmemV2 : (1:ℂ) ∉ V2 := by
    rintro ⟨⟨⟨-, -⟩, h3⟩, -⟩
    simp only [Set.mem_setOf_eq, Complex.one_im] at h3
    exact lt_irrefl 0 h3
  have h1notmemU : (1:ℂ) ∉ U := by
    rw [hU_def]; simp only [Set.mem_union]
    exact fun h => h.elim h1notmemV1 h1notmemV2
  have hs0memU : (s₀ : ℂ) ∈ U := hU_def ▸ Or.inl hs0mem1
  have hz1memU : z₁ ∈ U := hU_def ▸ Or.inr hz1mem2
  have hfanalytic : AnalyticOnNhd ℂ dirichletEtaPairedC U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    exact (dirichletEtaPairedC_differentiableAt (hUsubpos hz)).differentiableWithinAt
  have hganalytic : AnalyticOnNhd ℂ (fun z => (1 - (2:ℂ) ^ (1 - z)) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    have hzne1 : z ≠ 1 := fun h => h1notmemU (h ▸ hz)
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (1 - z)) z :=
      ((differentiableAt_const (1:ℂ)).sub differentiableAt_id).const_cpow
        (Or.inl (two_ne_zero))
    have hzeta : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hzne1
    exact (((differentiableAt_const (1:ℂ)).sub hpow).mul hzeta).differentiableWithinAt
  have heventually : dirichletEtaPairedC =ᶠ[nhds z₁] (fun z => (1 - (2:ℂ) ^ (1 - z)) * riemannZeta z) := by
    have hopenRe1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hz1mem : z₁ ∈ {z : ℂ | 1 < z.re} := by rw [hz1_def]; simp
    filter_upwards [hopenRe1.mem_nhds hz1mem] with z hz
    exact dirichletEtaPairedC_eq_of_one_lt_re hz
  have heqU : Set.EqOn dirichletEtaPairedC (fun z => (1 - (2:ℂ) ^ (1 - z)) * riemannZeta z) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hfanalytic hganalytic hUpreconn hz1memU
      heventually
  exact heqU hs0memU

/-! ## Step C — conclusion -/

open Complex in
/-- **Unconditional.** The complex paired series at a real point equals the real one, cast. -/
theorem dirichletEtaPairedC_ofReal (s : ℝ) :
    dirichletEtaPairedC (s : ℂ) = (dirichletEtaPaired s : ℂ) := by
  unfold dirichletEtaPairedC dirichletEtaPaired
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun k => ?_)
  show dirichletEtaPairedTermC (s : ℂ) k = (dirichletEtaPairedTerm s k : ℂ)
  unfold dirichletEtaPairedTermC dirichletEtaPairedTerm
  rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ 2 * (k:ℝ) + 1),
    Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ 2 * (k:ℝ) + 2)]
  push_cast
  ring_nf

open Complex in
/-- **Unconditional.** `(riemannZeta (s:ℂ)).re < 0` for real `0 < s < 1`. -/
theorem riemannZeta_real_neg_Ioo_zero_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (riemannZeta (s : ℂ)).re < 0 := by
  have hident := dirichletEtaPairedC_eq_of_mem_Ioo hs0 hs1
  rw [dirichletEtaPairedC_ofReal] at hident
  set c : ℝ := 1 - (2:ℝ) ^ (1 - s) with hc_def
  have h2pow : (2:ℂ) ^ (1 - (s:ℂ)) = ((2:ℝ) ^ (1 - s) : ℝ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 2)]
    push_cast; ring_nf
  have hident' : (dirichletEtaPaired s : ℂ) = (c : ℂ) * riemannZeta (s : ℂ) := by
    rw [hident, h2pow, hc_def]; push_cast; ring
  have hcneg : c < 0 := by
    rw [hc_def]
    have h1 : (1:ℝ) < (2:ℝ) ^ (1 - s) := by
      have heq := Real.one_lt_rpow_iff_of_pos (x := (2:ℝ)) (by norm_num) (y := 1 - s)
      rw [heq]; exact Or.inl ⟨by norm_num, by linarith⟩
    linarith
  have hcne : c ≠ 0 := hcneg.ne
  have hcCne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
  have hzeta_eq : riemannZeta (s : ℂ) = ((dirichletEtaPaired s / c : ℝ) : ℂ) := by
    have hstep : riemannZeta (s : ℂ) = (dirichletEtaPaired s : ℂ) / (c : ℂ) := by
      rw [eq_div_iff hcCne, mul_comm]
      exact hident'.symm
    rw [hstep, Complex.ofReal_div]
  rw [hzeta_eq, Complex.ofReal_re]
  exact div_neg_of_pos_of_neg (dirichletEtaPaired_pos hs0) hcneg

/-- **Unconditional.** The main theorem: `ζ(s) ≠ 0` for real `0 < s < 1`. -/
theorem riemannZeta_real_ne_zero_Ioo_zero_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  intro h
  have := riemannZeta_real_neg_Ioo_zero_one hs0 hs1
  rw [h] at this
  simp at this

/-! ## Goal 2 — real zeros with `σ ≤ -1` are exactly the trivial zeros -/

open Complex in
/-- **Unconditional.** A non-trivial real zero cannot have `σ ≤ 0` and `σ ≠ 0`: for
`σ ≤ -1` this uses the functional equation (`Kadiri.riemannZeta_one_sub_ne_zero_of_one_le_re`) and
the real cosine zero characterization to show any such zero must be `σ = -2(n+1)` for some
`n : ℕ`, i.e. exactly `IsTrivialZetaZero`. -/
theorem riemannZeta_real_ne_zero_of_not_trivial_nonpos {σ : ℝ} (hσ : σ ≤ 0) (hσ0 : σ ≠ 0)
    (hnt : ¬ ∃ n : ℕ, σ = -2 * ((n:ℝ) + 1)) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hzero
  have hrw : ((σ:ℝ):ℂ) = 1 - (((1-σ:ℝ)) : ℂ) := by push_cast; ring
  rw [hrw] at hzero
  set w : ℝ := 1 - σ with hw_def
  have hw_re1 : (1:ℝ) ≤ (w:ℂ).re := by simp [hw_def]; linarith
  have hcos0 : Complex.cos (↑Real.pi * (w:ℂ) / 2) = 0 := by
    by_contra hne
    exact (Kadiri.riemannZeta_one_sub_ne_zero_of_one_le_re hw_re1 hne) hzero
  have hcos0' : Real.cos (Real.pi * w / 2) = 0 := by
    have heq : (↑Real.pi * (w:ℂ) / 2) = ((Real.pi * w / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_cos] at hcos0
    exact_mod_cast hcos0
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0'
  have hk2 : Real.pi * w = Real.pi * (2 * (k:ℝ) + 1) := by
    have : Real.pi * w / 2 = Real.pi * (2 * (k:ℝ) + 1) / 2 := by rw [hk]; ring
    linarith
  have heqw : w = 2 * (k:ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero hk2
  have hσeq : σ = -2 * (k:ℝ) := by rw [hw_def] at heqw; linarith
  have hkpos : 0 < k := by
    by_contra hle
    push_neg at hle
    have hknn : (k:ℝ) ≤ 0 := by exact_mod_cast hle
    have : (0:ℝ) ≤ σ := by rw [hσeq]; linarith
    rcases eq_or_lt_of_le this with heq0 | hlt0
    · exact hσ0 heq0.symm
    · linarith
  set n : ℕ := (k - 1).toNat with hn_def
  have hn' : k = (n : ℤ) + 1 := by
    have hn0 : (0:ℤ) ≤ k - 1 := by omega
    rw [hn_def, Int.toNat_of_nonneg hn0]; ring
  refine hnt ⟨n, ?_⟩
  rw [hσeq, hn']
  push_cast
  ring

/-- **Unconditional.** Nontrivial zeros have nonzero imaginary part: combines
`riemannZeta_ne_zero_of_one_le_re` (Mathlib), `Kadiri.riemannZeta_ne_zero_of_real_neg`,
`riemannZeta_real_ne_zero_Ioo_zero_one` (this file), `riemannZeta_zero` (`ζ(0)≠0`), and
`riemannZeta_real_ne_zero_of_not_trivial_nonpos` above to cover every real value a
non-trivial zero could take. -/
theorem nontrivial_zeta_zero_im_ne_zero {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    ρ.im ≠ 0 := by
  intro him
  have hρeq : ρ = (ρ.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  obtain ⟨hζ, hnt, _⟩ := hzero
  by_cases h1 : 1 ≤ ρ.re
  · exact (riemannZeta_ne_zero_of_one_le_re h1) hζ
  push_neg at h1
  by_cases h0 : ρ.re ≤ 0
  · rcases eq_or_lt_of_le h0 with h00 | h0neg
    · rw [hρeq, h00] at hζ
      simp only [Complex.ofReal_zero, riemannZeta_zero] at hζ
      norm_num at hζ
    · by_cases hm1 : (-1:ℝ) < ρ.re
      · exact (Kadiri.riemannZeta_ne_zero_of_real_neg hm1 h0) (hρeq ▸ hζ)
      · push_neg at hm1
        refine riemannZeta_real_ne_zero_of_not_trivial_nonpos h0 h0neg.ne ?_ (hρeq ▸ hζ)
        intro ⟨n, hn⟩
        exact hnt ⟨n, by rw [hρeq, hn]; push_cast; ring⟩
  · push_neg at h0
    exact riemannZeta_real_ne_zero_Ioo_zero_one h0 h1 (hρeq ▸ hζ)

end RhGap
