/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.PSeries

/-!
# RHV2 Fresh — growth bounds for `Complex.digamma` on `2 ≤ Re w`

ACTIVE_ROUTE — M9a (master joint #3), contract §4.3 D.

This file proves an unconditional, elementary LINEAR growth bound for the digamma function on
the right half-plane `2 ≤ Re w`:

`thm_digamma_norm_le_linear :
  ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ w.re → ‖Complex.digamma w‖ ≤ C * (1 + ‖w‖)`

The classical asymptotic is logarithmic (`digamma w = log w + O(1/‖w‖)`), but a genuinely LINEAR
bound is much cheaper to obtain and is all that RHV2's contour-integral consumer needs. We do NOT
attempt Stirling's asymptotic expansion.

## Route

We establish, from scratch, the Gauss series representation of `digamma` on `0 < Re s`:

`digamma s = -eulerMascheroniConstant + (∑' j : ℕ, (1/(j+1) - 1/(s+j+1))) - 1/s`

via the classical Weierstrass-limit identity for `1/Gamma`, avoiding both Stirling's expansion and
any "locally uniform convergence of `Complex.GammaSeq`" argument. Concretely:

* `gaussTerm j s := s/(j+1) - log (1 + s/(j+1))` is bounded by `‖s‖^2 / (2*(j+1)^2)` uniformly on
  `0 < Re s` (an elementary bound proved directly from `Complex.log_eq_integral`, valid without
  any smallness restriction on `‖s/(j+1)‖`), hence summable; its tsum `gaussRemainder s` is
  holomorphic on `0 < Re s` via `Complex.differentiableOn_tsum_of_summable_norm`.
* The finite partial sum identity `gaussPartial n s := s * log n - ∑_{j<n} log (1 + s/(j+1))`
  satisfies the EXACT algebraic identity `exp (gaussPartial n s) = s * Complex.GammaSeq s n` for
  every `n ≠ 0` (no limits involved).
* Letting `n → ∞` (elementary sequence limits only: `Complex.GammaSeq_tendsto_Gamma` and the
  Euler–Mascheroni limit `Real.tendsto_harmonic_sub_log`) gives the *pointwise* identity
  `exp (-eulerMascheroniConstant * s + gaussRemainder s) = s * Complex.Gamma s` on `0 < Re s`.
* Differentiating this identity (both sides are, independently, differentiable at every point of
  the open set `0 < Re s`, so equality of the functions on that open set gives equality of the
  derivatives) and dividing by `s * Complex.Gamma s` yields the exact formula for `digamma`.

The final bound then follows from `‖s + j + 1‖ ≥ (j+1)` (using `0 < Re s`) and
`∑' j : ℕ, 1/(j+1)^2 ≤ 2`.
-/

namespace RHV2Fresh

noncomputable section

open Complex Filter Topology Finset

/-! ## An elementary quadratic Taylor bound for `log (1+x)` valid for `0 ≤ Re x` -/

/-- For `0 ≤ t` and `0 ≤ Re x`, `‖(1 + t*x)⁻¹‖ ≤ 1`. -/
private lemma re_one_add_t_mul_ge_one {t : ℝ} (ht0 : 0 ≤ t) {x : ℂ} (hx : 0 ≤ x.re) :
    (1 : ℝ) ≤ (1 + (t : ℂ) * x).re := by
  have hmulre : ((t : ℂ) * x).re = t * x.re := by
    simp [Complex.mul_re]
  simp only [Complex.add_re, Complex.one_re, hmulre]
  nlinarith

private lemma norm_one_add_t_mul_inv_le_one {t : ℝ} (ht0 : 0 ≤ t) {x : ℂ} (hx : 0 ≤ x.re) :
    ‖(1 + (t : ℂ) * x)⁻¹‖ ≤ 1 := by
  have hnorm : (1 : ℝ) ≤ ‖1 + (t : ℂ) * x‖ :=
    (re_one_add_t_mul_ge_one ht0 hx).trans (Complex.re_le_norm _)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hnorm

/-- For `0 ≤ Re x`, `‖log (1+x) - x‖ ≤ ‖x‖^2 / 2`. This is the key elementary estimate: unlike
the Taylor-remainder bounds in `Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`, it needs NO
smallness hypothesis `‖x‖ < 1`, only positivity of the real part. -/
private lemma norm_log_one_add_sub_self_le_of_re_nonneg {x : ℂ} (hx : 0 ≤ x.re) :
    ‖Complex.log (1 + x) - x‖ ≤ ‖x‖ ^ 2 / 2 := by
  have hslit : (1 : ℂ) + x ∈ Complex.slitPlane := by
    left
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hlog := Complex.log_eq_integral hslit
  set I : ℂ := ∫ t : ℝ in (0 : ℝ)..1, (1 + t • x)⁻¹ with hI
  have hintegrable : IntervalIntegrable (fun t : ℝ => (1 + t • x)⁻¹) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact Complex.continuousOn_one_add_mul_inv hslit
  have hone : (1 : ℂ) = ∫ _t : ℝ in (0 : ℝ)..1, (1 : ℂ) := by simp
  have hsplit : I - 1 = ∫ t : ℝ in (0 : ℝ)..1, ((1 + t • x)⁻¹ - 1) := by
    conv_lhs => rw [hone]
    rw [hI, ← intervalIntegral.integral_sub hintegrable intervalIntegrable_const]
  have hpt : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → ‖(1 + t • x)⁻¹ - 1‖ ≤ t * ‖x‖ := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hb : ‖(1 + (t : ℂ) * x)⁻¹‖ ≤ 1 := norm_one_add_t_mul_inv_le_one ht0 hx
    have hne : (1 : ℂ) + (t : ℂ) * x ≠ 0 := by
      intro h
      have := re_one_add_t_mul_ge_one ht0 hx
      rw [h] at this
      norm_num at this
    have hrw : (1 + (t : ℂ) * x)⁻¹ - 1 = -((t : ℂ) * x) * (1 + (t : ℂ) * x)⁻¹ := by
      field_simp
      ring
    rw [Complex.real_smul, hrw, norm_mul]
    calc ‖-((t : ℂ) * x)‖ * ‖(1 + (t : ℂ) * x)⁻¹‖ ≤ ‖-((t : ℂ) * x)‖ * 1 := by gcongr
      _ = t * ‖x‖ := by
          rw [mul_one, norm_neg, norm_mul, Complex.norm_of_nonneg ht0]
  have hgbound : IntervalIntegrable (fun t : ℝ => t * ‖x‖) MeasureTheory.volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hIbound : ‖I - 1‖ ≤ ∫ t : ℝ in (0 : ℝ)..1, t * ‖x‖ := by
    rw [hsplit]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hpt) hgbound
  have hgint : (∫ t : ℝ in (0 : ℝ)..1, t * ‖x‖) = ‖x‖ / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [hgint] at hIbound
  have hfinal : Complex.log (1 + x) - x = x * (I - 1) := by
    rw [hlog]; ring
  rw [hfinal, norm_mul]
  calc ‖x‖ * ‖I - 1‖ ≤ ‖x‖ * (‖x‖ / 2) := by gcongr
    _ = ‖x‖ ^ 2 / 2 := by ring

/-! ## The Gauss series term -/

/-- One term of the classical Gauss series for `digamma`, shifted to start the index at `1`:
`gaussTerm j s = s/(j+1) - log (1 + s/(j+1))`. -/
def gaussTerm (j : ℕ) (s : ℂ) : ℂ := s / (j + 1) - Complex.log (1 + s / (j + 1))

private lemma gaussTerm_eq_neg (j : ℕ) (s : ℂ) :
    gaussTerm j s = -(Complex.log (1 + s / (j + 1)) - s / (j + 1)) := by
  unfold gaussTerm; ring

/-- The uniform quadratic bound on `gaussTerm`, valid on all of `0 < Re s`. -/
lemma norm_gaussTerm_le (j : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖gaussTerm j s‖ ≤ ‖s‖ ^ 2 / (2 * ((j : ℝ) + 1) ^ 2) := by
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hcast : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  set x : ℂ := s / (j + 1) with hx_def
  have hxre : 0 ≤ x.re := by
    rw [hx_def, hcast, Complex.div_natCast_re]
    positivity
  have hbound := norm_log_one_add_sub_self_le_of_re_nonneg hxre
  rw [gaussTerm_eq_neg, norm_neg]
  refine hbound.trans_eq ?_
  have hxnorm : ‖x‖ = ‖s‖ / ((j:ℝ)+1) := by
    rw [hx_def, norm_div, hcast, Complex.norm_natCast]
    push_cast; ring
  rw [hxnorm, div_pow]
  field_simp

private lemma summable_inv_sq_shift : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h
  simpa using h2

/-- `gaussTerm j s` is summable in `j`, for every `s` with `0 ≤ Re s`. -/
lemma summable_gaussTerm {s : ℂ} (hs : 0 ≤ s.re) : Summable (fun j : ℕ => gaussTerm j s) := by
  have hg : Summable (fun j : ℕ => ‖s‖ ^ 2 / (2 * ((j : ℝ) + 1) ^ 2)) := by
    have hb := summable_inv_sq_shift.mul_left (‖s‖ ^ 2 / 2)
    refine hb.congr fun j => ?_
    rw [mul_one_div, div_div]
  exact Summable.of_norm_bounded hg (fun j => norm_gaussTerm_le j hs)

/-- The tsum of the Gauss series terms. -/
def gaussRemainder (s : ℂ) : ℂ := ∑' j : ℕ, gaussTerm j s

/-- The exact derivative of `gaussTerm j` at a point with `0 < Re w`. -/
private lemma hasDerivAt_gaussTerm (j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (gaussTerm j) (1 / ((j : ℂ) + 1) - 1 / (w + ((j : ℂ) + 1))) w := by
  have hcast : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hjne : ((j : ℂ) + 1) ≠ 0 := by
    rw [hcast]; exact_mod_cast Nat.succ_ne_zero j
  have hdivre : (w / ((j : ℂ) + 1)).re = w.re / ((j : ℝ) + 1) := by
    rw [hcast, Complex.div_natCast_re]; push_cast; ring
  have hslit : (1 : ℂ) + w / ((j : ℂ) + 1) ∈ Complex.slitPlane := by
    left
    rw [Complex.add_re, Complex.one_re, hdivre]
    positivity
  have hwj : w + ((j : ℂ) + 1) ≠ 0 := by
    intro hc
    have hre0 : (w + ((j : ℂ) + 1)).re = 0 := by rw [hc]; simp
    have hjre : ((j : ℂ) + 1).re = (j : ℝ) + 1 := by simp
    rw [Complex.add_re, hjre] at hre0
    linarith
  have h1 : HasDerivAt (fun z : ℂ => z / ((j : ℂ) + 1)) (1 / ((j : ℂ) + 1)) w := by
    simpa using (hasDerivAt_id w).div_const ((j : ℂ) + 1)
  have h2 : HasDerivAt (fun z : ℂ => 1 + z / ((j : ℂ) + 1)) (1 / ((j : ℂ) + 1)) w := by
    simpa using h1.const_add 1
  have hne : (1 : ℂ) + w / ((j : ℂ) + 1) ≠ 0 := by
    intro hc
    apply hwj
    have : (w + ((j : ℂ) + 1)) / ((j : ℂ) + 1) = 0 := by
      rw [add_div, div_self hjne]; linear_combination hc
    exact (div_eq_zero_iff.mp this).resolve_right hjne
  have h3 : HasDerivAt (fun z : ℂ => Complex.log (1 + z / ((j : ℂ) + 1)))
      ((1 + w / ((j : ℂ) + 1))⁻¹ * (1 / ((j : ℂ) + 1))) w := by
    have := (Complex.hasDerivAt_log hslit).comp w h2
    rwa [Function.comp_def] at this
  have h4 := h1.sub h3
  have hval : (1 + w / ((j : ℂ) + 1))⁻¹ * (1 / ((j : ℂ) + 1)) = 1 / (w + ((j : ℂ) + 1)) := by
    have hwj' : ((j : ℂ) + 1 + w) ≠ 0 := by rwa [add_comm] at hwj
    field_simp
    ring
  rwa [hval] at h4

/-- The tsum of the exact term-wise derivatives of `gaussTerm`. -/
def gaussDerivSum (s : ℂ) : ℂ := ∑' j : ℕ, (1 / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1)))

/-- `gaussRemainder` is differentiable at every point of `0 < Re s`, and its derivative there is
`gaussDerivSum`. This is proved by applying the tsum-holomorphy machinery
(`Complex.differentiableOn_tsum_of_summable_norm`, `Complex.hasSum_deriv_of_summable_norm`) on a
ball around `s0` small enough to stay inside `0 < Re s`; NO "locally uniform convergence of
`Complex.GammaSeq`" is used anywhere. -/
lemma hasDerivAt_gaussRemainder {s0 : ℂ} (hs0 : 0 < s0.re) :
    HasDerivAt gaussRemainder (gaussDerivSum s0) s0 := by
  set ρ : ℝ := s0.re / 2 with hρ_def
  have hρpos : 0 < ρ := by positivity
  set U : Set ℂ := Metric.ball s0 ρ with hU_def
  have hUopen : IsOpen U := Metric.isOpen_ball
  set M : ℝ := ‖s0‖ + ρ with hM_def
  have hUre : ∀ w ∈ U, 0 < w.re := by
    intro w hw
    have hd : dist w s0 < ρ := hw
    have hle : |w.re - s0.re| ≤ dist w s0 := by
      rw [Complex.dist_eq]
      simpa using Complex.abs_re_le_norm (w - s0)
    have := (abs_lt.mp (hle.trans_lt hd)).1
    rw [hρ_def] at this
    linarith
  have hUnorm : ∀ w ∈ U, ‖w‖ ≤ M := by
    intro w hw
    have hd : dist w s0 < ρ := hw
    calc ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
          have := norm_add_le s0 (w - s0)
          simpa using this
      _ ≤ ‖s0‖ + ρ := by
          have : ‖w - s0‖ < ρ := by rwa [← Complex.dist_eq]
          linarith
      _ = M := hM_def.symm
  have hu : Summable (fun j : ℕ => M ^ 2 / (2 * ((j : ℝ) + 1) ^ 2)) := by
    have hb := summable_inv_sq_shift.mul_left (M ^ 2 / 2)
    refine hb.congr fun j => ?_
    rw [mul_one_div, div_div]
  have hf : ∀ j : ℕ, DifferentiableOn ℂ (gaussTerm j) U := fun j w hw =>
    (hasDerivAt_gaussTerm j (hUre w hw)).differentiableAt.differentiableWithinAt
  have hF_le : ∀ (j : ℕ) (w : ℂ), w ∈ U → ‖gaussTerm j w‖ ≤ M ^ 2 / (2 * ((j : ℝ) + 1) ^ 2) := by
    intro j w hw
    refine (norm_gaussTerm_le j (hUre w hw).le).trans ?_
    have hMnn : 0 ≤ M := by positivity
    have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
    gcongr
    exact hUnorm w hw
  have hmem : s0 ∈ U := Metric.mem_ball_self hρpos
  have hdiff : DifferentiableOn ℂ gaussRemainder U :=
    Complex.differentiableOn_tsum_of_summable_norm hu hf hUopen hF_le
  have hsum : HasSum (fun j : ℕ => deriv (gaussTerm j) s0) (deriv gaussRemainder s0) :=
    Complex.hasSum_deriv_of_summable_norm hu hf hUopen hF_le hmem
  have hfun_eq : (fun j : ℕ => deriv (gaussTerm j) s0) =
      fun j : ℕ => (1 / ((j : ℂ) + 1) - 1 / (s0 + ((j : ℂ) + 1))) :=
    funext fun j => (hasDerivAt_gaussTerm j hs0).deriv
  have hsum' : HasSum (fun j : ℕ => (1 / ((j : ℂ) + 1) - 1 / (s0 + ((j : ℂ) + 1))))
      (deriv gaussRemainder s0) := by
    rw [← hfun_eq]; exact hsum
  have hderiv_eq : deriv gaussRemainder s0 = gaussDerivSum s0 := by
    rw [gaussDerivSum, hsum'.tsum_eq]
  rw [← hderiv_eq]
  exact (hdiff.differentiableAt (hUopen.mem_nhds hmem)).hasDerivAt

/-! ## The exact no-limit identity `exp (gaussPartial n s) = s * Complex.GammaSeq s n` -/

/-- The `n`-th partial sum for the Weierstrass-type limit of `1/Gamma`. -/
def gaussPartial (n : ℕ) (s : ℂ) : ℂ :=
  s * Complex.log n - ∑ j ∈ Finset.range n, Complex.log (1 + s / ((j : ℂ) + 1))

private lemma one_add_div_ne_zero {n : ℕ} {s : ℂ} (hs : 0 < s.re) {j : ℕ}
    (_hj : j ∈ Finset.range n) :
    (1 : ℂ) + s / ((j : ℂ) + 1) ≠ 0 := by
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hcast : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  have hdivre : (s / ((j : ℂ) + 1)).re = s.re / ((j : ℝ) + 1) := by
    rw [hcast, Complex.div_natCast_re]; push_cast; ring
  intro hc
  have hre0 : (1 + s / ((j : ℂ) + 1)).re = 0 := by rw [hc]; simp
  rw [Complex.add_re, Complex.one_re, hdivre] at hre0
  nlinarith [div_pos hs hjpos]

/-- The exact algebraic identity relating `gaussPartial` to `Complex.GammaSeq`, valid for every
`n ≠ 0` (no limit is involved). -/
private lemma prod_range_add_one_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, (j + 1) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

lemma exp_gaussPartial {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (gaussPartial n s) = s * Complex.GammaSeq s n := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hsne : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hstep1 : Complex.exp (s * Complex.log n) = (n : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hnC, mul_comm]
  have hstep2 : Complex.exp (∑ j ∈ Finset.range n, Complex.log (1 + s / ((j : ℂ) + 1))) =
      ∏ j ∈ Finset.range n, (1 + s / ((j : ℂ) + 1)) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun j hj => Complex.exp_log (one_add_div_ne_zero hs hj)
  have heq : ∀ j ∈ Finset.range n, (1 : ℂ) + s / ((j : ℂ) + 1) =
      (s + ((j : ℂ) + 1)) / ((j : ℂ) + 1) := by
    intro j _
    have hjne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp [hjne]
    ring
  have hfactC : (∏ j ∈ Finset.range n, ((j : ℂ) + 1)) = ((Nat.factorial n : ℕ) : ℂ) := by
    rw [← prod_range_add_one_eq_factorial n]
    push_cast
    rfl
  have hstep3 : ∏ j ∈ Finset.range n, (1 + s / ((j : ℂ) + 1)) =
      (∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1))) / ((Nat.factorial n : ℕ) : ℂ) := by
    rw [Finset.prod_congr rfl heq, Finset.prod_div_distrib, hfactC]
  have hprodshift : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) =
      (∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1))) * s := by
    have := Finset.prod_range_succ' (fun j : ℕ => s + (j : ℂ)) n
    simpa using this
  have hden_ne : ∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    intro hc
    apply one_add_div_ne_zero hs hj
    field_simp [hjne]
    linear_combination hc
  have hnfact_ne : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  unfold gaussPartial
  rw [Complex.exp_sub, hstep1, hstep2, hstep3]
  unfold Complex.GammaSeq
  rw [hprodshift]
  field_simp

/-! ## The pointwise limit identity `exp (-γ*s + gaussRemainder s) = s * Complex.Gamma s` -/

private lemma harmonic_real_eq (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) := by
  unfold harmonic
  push_cast
  simp [one_div]

private lemma harmonicC_eq (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / ((j : ℂ) + 1))) = ((harmonic n : ℝ) : ℂ) := by
  rw [harmonic_real_eq]
  push_cast
  ring

/-- The exact splitting of `gaussPartial n s` into a scalar-sequence part and a Gauss-term
partial sum: `gaussPartial n s = s * (log n - harmonic n) + ∑_{j<n} gaussTerm j s`. -/
private lemma gaussPartial_eq (n : ℕ) (s : ℂ) :
    gaussPartial n s =
      s * (Complex.log n - (harmonic n : ℝ)) + ∑ j ∈ Finset.range n, gaussTerm j s := by
  have hsum_split : ∑ j ∈ Finset.range n, gaussTerm j s =
      (∑ j ∈ Finset.range n, s / ((j : ℂ) + 1)) -
        ∑ j ∈ Finset.range n, Complex.log (1 + s / ((j : ℂ) + 1)) := by
    unfold gaussTerm
    rw [Finset.sum_sub_distrib]
  have hmulsum : (∑ j ∈ Finset.range n, s / ((j : ℂ) + 1)) =
      s * ∑ j ∈ Finset.range n, (1 / ((j : ℂ) + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold gaussPartial
  rw [hsum_split, hmulsum, ← harmonicC_eq]
  ring

/-- `gaussPartial n s` tends, as `n → ∞`, to `-γ*s + gaussRemainder s`. This uses only elementary
pointwise sequence limits: `Real.tendsto_harmonic_sub_log` (the Euler–Mascheroni limit) and the
`HasSum` defining `gaussRemainder`. No local/locally-uniform convergence is used. -/
lemma tendsto_gaussPartial {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto (fun n : ℕ => gaussPartial n s) Filter.atTop
      (nhds (-(Real.eulerMascheroniConstant : ℂ) * s + gaussRemainder s)) := by
  have h1 : Filter.Tendsto (fun n : ℕ => Complex.log n - (harmonic n : ℝ)) Filter.atTop
      (nhds (-(Real.eulerMascheroniConstant : ℂ))) := by
    have hreal : Filter.Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) Filter.atTop
        (nhds (-Real.eulerMascheroniConstant)) := by
      simpa using (Real.tendsto_harmonic_sub_log).neg
    have hcont : Filter.Tendsto
        (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) : ℝ) : ℂ)) Filter.atTop
        (nhds (-(Real.eulerMascheroniConstant : ℂ))) := by
      have hh := (Complex.continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hreal
      have hnhds : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) =
          -(Real.eulerMascheroniConstant : ℂ) := by
        push_cast; ring
      rwa [hnhds] at hh
    refine hcont.congr' ?_
    filter_upwards with n
    have hlogeq : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
      have hbridge : ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hbridge]
      exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    change ((Real.log n - (harmonic n : ℝ) : ℝ) : ℂ) = Complex.log n - (harmonic n : ℝ)
    rw [hlogeq]
    push_cast
    ring
  have h2 : Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, gaussTerm j s) Filter.atTop
      (nhds (gaussRemainder s)) := (summable_gaussTerm hs.le).hasSum.tendsto_sum_nat
  have h3 := (h1.mul_const s).add h2
  refine h3.congr' ?_
  filter_upwards with n
  rw [gaussPartial_eq]
  ring

/-- The pointwise identity `exp (-γ*s + gaussRemainder s) = s * Complex.Gamma s`, valid for every
`s` with `0 < Re s`. This is obtained by letting `n → ∞` in the exact algebraic identity
`exp (gaussPartial n s) = s * Complex.GammaSeq s n` (`exp_gaussPartial`), using
`Complex.GammaSeq_tendsto_Gamma` on the right and `tendsto_gaussPartial` (composed with the
continuity of `exp`) on the left, then invoking uniqueness of limits. -/
lemma exp_key_identity {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * s + gaussRemainder s) =
      s * Complex.Gamma s := by
  have hL : Filter.Tendsto (fun n : ℕ => Complex.exp (gaussPartial n s)) Filter.atTop
      (nhds (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * s + gaussRemainder s))) :=
    (Complex.continuous_exp.tendsto _).comp (tendsto_gaussPartial hs)
  have hR : Filter.Tendsto (fun n : ℕ => s * Complex.GammaSeq s n) Filter.atTop
      (nhds (s * Complex.Gamma s)) :=
    (Complex.GammaSeq_tendsto_Gamma s).const_mul s
  have heq : (fun n : ℕ => Complex.exp (gaussPartial n s)) =ᶠ[Filter.atTop]
      fun n : ℕ => s * Complex.GammaSeq s n := by
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    exact exp_gaussPartial hn hs
  exact tendsto_nhds_unique (hL.congr' heq) hR

/-! ## The exact formula for `digamma` on `0 < Re s` -/

private lemma ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -(m : ℂ) := by
  intro hc
  have hre : s.re = -(m : ℝ) := by rw [hc]; simp
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- The exact Gauss-series formula for `digamma` on `0 < Re s`, obtained by differentiating the
pointwise identity `exp_key_identity` at `s` (both sides are independently differentiable there,
so equality of the functions on the open set `0 < Re s` gives equality of the derivatives) and
dividing by `s * Complex.Gamma s`. -/
lemma digamma_eq_gaussDerivSum {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s = -(Real.eulerMascheroniConstant : ℂ) + gaussDerivSum s - 1 / s := by
  set γC : ℂ := (Real.eulerMascheroniConstant : ℂ) with hγC_def
  have hsne : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hGamma_ne : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero (fun m => ne_neg_nat_of_re_pos hs m)
  have hGdiff : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s (fun m => ne_neg_nat_of_re_pos hs m)
  have hLHSderiv : HasDerivAt (fun z : ℂ => Complex.exp (-γC * z + gaussRemainder z))
      (Complex.exp (-γC * s + gaussRemainder s) * (-γC + gaussDerivSum s)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -γC * z) (-γC) s := by
      simpa using (hasDerivAt_id s).const_mul (-γC)
    have h2 : HasDerivAt gaussRemainder (gaussDerivSum s) s := hasDerivAt_gaussRemainder hs
    exact (h1.add h2).cexp
  have hRHSderiv : HasDerivAt (fun z : ℂ => z * Complex.Gamma z)
      (1 * Complex.Gamma s + s * deriv Complex.Gamma s) s :=
    (hasDerivAt_id s).mul hGdiff.hasDerivAt
  have hUopen : IsOpen {z : ℂ | 0 < z.re} :=
    Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have heqOn : Set.EqOn (fun z : ℂ => Complex.exp (-γC * z + gaussRemainder z))
      (fun z : ℂ => z * Complex.Gamma z) {z : ℂ | 0 < z.re} := fun z hz => exp_key_identity hz
  have heventEq : (fun z : ℂ => Complex.exp (-γC * z + gaussRemainder z)) =ᶠ[nhds s]
      (fun z : ℂ => z * Complex.Gamma z) :=
    Filter.eventually_of_mem (hUopen.mem_nhds hs) heqOn
  have hRHSderiv' : HasDerivAt (fun z : ℂ => Complex.exp (-γC * z + gaussRemainder z))
      (1 * Complex.Gamma s + s * deriv Complex.Gamma s) s :=
    hRHSderiv.congr_of_eventuallyEq heventEq
  have hderiv_unique := hLHSderiv.unique hRHSderiv'
  have hexp_eq : Complex.exp (-γC * s + gaussRemainder s) = s * Complex.Gamma s :=
    exp_key_identity hs
  rw [hexp_eq] at hderiv_unique
  have hdigamma_def : Complex.digamma s = deriv Complex.Gamma s / Complex.Gamma s := rfl
  rw [hdigamma_def]
  field_simp
  linear_combination -hderiv_unique

/-! ## Bounding `gaussDerivSum`, and the final linear bound -/

private lemma partial_sum_inv_sq_shift_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith [ih, key]

private lemma tsum_inv_sq_shift_le_two : (∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  have htendsto := summable_inv_sq_shift.hasSum.tendsto_sum_nat
  refine le_of_tendsto' htendsto fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (partial_sum_inv_sq_shift_le n hn).trans ?_
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- The exact term of `gaussDerivSum` simplifies to `s / ((j+1) * (s+j+1))`. -/
private lemma gaussDerivTerm_eq (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1)) =
      s / (((j : ℂ) + 1) * (s + ((j : ℂ) + 1))) := by
  have hjne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hsjne : s + ((j : ℂ) + 1) ≠ 0 := by
    intro hc
    have hre0 : (s + ((j : ℂ) + 1)).re = 0 := by rw [hc]; simp
    have hjre : ((j : ℂ) + 1).re = (j : ℝ) + 1 := by simp
    rw [Complex.add_re, hjre] at hre0
    linarith
  field_simp
  ring

/-- The uniform bound `‖1/(j+1) - 1/(s+j+1)‖ ≤ ‖s‖/(j+1)^2`, valid on all of `0 < Re s`. -/
private lemma norm_gaussDerivTerm_le (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1))‖ ≤ ‖s‖ / ((j : ℝ) + 1) ^ 2 := by
  rw [gaussDerivTerm_eq j hs, norm_div, norm_mul]
  have hjnorm : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
    have : ((j : ℂ) + 1) = (((j + 1 : ℕ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    push_cast; ring
  have hsjnorm : (j : ℝ) + 1 ≤ ‖s + ((j : ℂ) + 1)‖ := by
    have hre : (s + ((j : ℂ) + 1)).re = s.re + ((j : ℝ) + 1) := by
      simp [Complex.add_re]
    calc (j : ℝ) + 1 ≤ s.re + ((j : ℝ) + 1) := by linarith
      _ = (s + ((j : ℂ) + 1)).re := hre.symm
      _ ≤ ‖s + ((j : ℂ) + 1)‖ := Complex.re_le_norm _
  rw [hjnorm, sq]
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  gcongr

/-- The final norm bound on `gaussDerivSum`. -/
lemma norm_gaussDerivSum_le {s : ℂ} (hs : 0 < s.re) : ‖gaussDerivSum s‖ ≤ 2 * ‖s‖ := by
  unfold gaussDerivSum
  have hg : Summable (fun j : ℕ => ‖s‖ / ((j : ℝ) + 1) ^ 2) :=
    (summable_inv_sq_shift.mul_left ‖s‖).congr fun j => by ring
  have hnormsummable :
      Summable (fun j : ℕ => ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1))‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => norm_gaussDerivTerm_le j hs) hg
  calc ‖∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1)))‖
      ≤ ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1))‖ :=
        norm_tsum_le_tsum_norm hnormsummable
    _ ≤ ∑' j : ℕ, ‖s‖ / ((j : ℝ) + 1) ^ 2 :=
        Summable.tsum_le_tsum (fun j => norm_gaussDerivTerm_le j hs) hnormsummable hg
    _ = ‖s‖ * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun j => by ring
    _ ≤ ‖s‖ * 2 := by
        gcongr
        exact tsum_inv_sq_shift_le_two
    _ = 2 * ‖s‖ := by ring

/-! ## The final linear growth bound -/

/-- **RHV2 target.** A LINEAR growth bound for `Complex.digamma` on `2 ≤ Re w`. The classical
asymptotic is logarithmic, but a linear bound is all the RHV2 contour-integral consumer needs, and
it is obtained here elementarily, without any complex Stirling-type asymptotic expansion, from the
exact formula `digamma_eq_gaussDerivSum` and the bound `norm_gaussDerivSum_le`. -/
theorem thm_digamma_norm_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ w.re → ‖Complex.digamma w‖ ≤ C * (1 + ‖w‖) := by
  refine ⟨3, by norm_num, fun w hw => ?_⟩
  have hwpos : 0 < w.re := by linarith
  have hwne : w ≠ 0 := fun h => by rw [h] at hwpos; simp at hwpos
  have hnormw : (2 : ℝ) ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  rw [digamma_eq_gaussDerivSum hwpos]
  have h1 : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have h2 : ‖gaussDerivSum w‖ ≤ 2 * ‖w‖ := norm_gaussDerivSum_le hwpos
  have h3 : ‖(1 : ℂ) / w‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) hnormw
  calc ‖-(Real.eulerMascheroniConstant : ℂ) + gaussDerivSum w - 1 / w‖
      ≤ ‖-(Real.eulerMascheroniConstant : ℂ) + gaussDerivSum w‖ + ‖(1 : ℂ) / w‖ :=
        norm_sub_le _ _
    _ ≤ (‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖gaussDerivSum w‖) + ‖(1 : ℂ) / w‖ := by
        gcongr
        simpa only [norm_neg] using
          (norm_add_le (-(Real.eulerMascheroniConstant : ℂ)) (gaussDerivSum w))
    _ ≤ (1 + 2 * ‖w‖) + 1 / 2 := by gcongr
    _ ≤ 3 * (1 + ‖w‖) := by nlinarith

/-! ## A sublinear growth bound away from the real axis

The linear bound above is not enough for the far-left horizontal side of the M9a Perron
rectangle: there the Perron kernel only contributes `1/‖s‖`, which a linear majorant cancels
exactly, leaving an integral that stays bounded away from `0`.  What the consumer needs is a
majorant that is `o(|Im w|)` in the vertical direction.

We obtain one without any Stirling expansion, from the same exact Gauss series, by using the
SECOND lower bound available on the shifted denominator.  Besides `‖w + j + 1‖ ≥ j + 1`, which
comes from the real part, we also have `‖w + j + 1‖ ≥ |Im w|`, because the shift is real.  The
geometric mean of the two, `√((j+1) * |Im w|)`, is therefore also a lower bound, and it turns
the term-wise majorant into a convergent `3/2`-series divided by `√|Im w|`. -/

/-- The shifted `3/2`-series is summable; this is the exponent produced by combining the
real-part and imaginary-part lower bounds on the Gauss denominator. -/
private lemma summable_one_div_shift_rpow_three_halves :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).2 (by norm_num)
  refine h.congr fun j => ?_
  rw [abs_of_pos (by positivity)]

/-- `(j+1)^(3/2)` written as `(j+1) * √(j+1)`. -/
private lemma rpow_three_halves_shift (j : ℕ) :
    ((j : ℝ) + 1) ^ (3 / 2 : ℝ) = ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- **The second lower bound on the Gauss denominator.**  The shift `j+1` is real, so it does not
move the imaginary part; combining `‖w + j + 1‖ ≥ j + 1` with `‖w + j + 1‖ ≥ |Im w|` through the
geometric mean gives `√((j+1) * |Im w|) ≤ ‖w + j + 1‖`. -/
private lemma sqrt_mul_abs_im_le_norm_shift (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Real.sqrt (((j : ℝ) + 1) * |s.im|) ≤ ‖s + ((j : ℂ) + 1)‖ := by
  have hjre : (s + ((j : ℂ) + 1)).re = s.re + ((j : ℝ) + 1) := by simp [Complex.add_re]
  have hjim : (s + ((j : ℂ) + 1)).im = s.im := by simp [Complex.add_im]
  have h1 : ((j : ℝ) + 1) ≤ ‖s + ((j : ℂ) + 1)‖ := by
    calc ((j : ℝ) + 1) ≤ s.re + ((j : ℝ) + 1) := by linarith
      _ = (s + ((j : ℂ) + 1)).re := hjre.symm
      _ ≤ ‖s + ((j : ℂ) + 1)‖ := Complex.re_le_norm _
  have h2 : |s.im| ≤ ‖s + ((j : ℂ) + 1)‖ := by
    have := Complex.abs_im_le_norm (s + ((j : ℂ) + 1))
    rwa [hjim] at this
  have hjpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hprod : ((j : ℝ) + 1) * |s.im| ≤ ‖s + ((j : ℂ) + 1)‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  calc Real.sqrt (((j : ℝ) + 1) * |s.im|)
      ≤ Real.sqrt (‖s + ((j : ℂ) + 1)‖ ^ 2) := Real.sqrt_le_sqrt hprod
    _ = ‖s + ((j : ℂ) + 1)‖ := Real.sqrt_sq (norm_nonneg _)

/-- The term-wise sublinear majorant. -/
private lemma norm_gaussDerivTerm_le_sqrt_im (j : ℕ) {s : ℂ}
    (hs : 0 < s.re) (him : s.im ≠ 0) :
    ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1))‖ ≤
      (‖s‖ / Real.sqrt |s.im|) * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have himpos : 0 < |s.im| := abs_pos.mpr him
  have hsqim : 0 < Real.sqrt |s.im| := Real.sqrt_pos.mpr himpos
  have hsqj : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hjpos
  have hjnorm : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
    have hcast : ((j : ℂ) + 1) = (((j + 1 : ℕ) : ℂ)) := by push_cast; ring
    rw [hcast, Complex.norm_natCast]
    push_cast; ring
  -- the denominator, bounded below by `(j+1)^(3/2) * √|Im s|`
  have hden : ((j : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.sqrt |s.im| ≤
      ‖((j : ℂ) + 1)‖ * ‖s + ((j : ℂ) + 1)‖ := by
    rw [hjnorm, rpow_three_halves_shift j]
    have hstep : Real.sqrt ((j : ℝ) + 1) * Real.sqrt |s.im| ≤ ‖s + ((j : ℂ) + 1)‖ := by
      rw [← Real.sqrt_mul hjpos.le]
      exact sqrt_mul_abs_im_le_norm_shift j hs
    calc ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt |s.im|
        = ((j : ℝ) + 1) * (Real.sqrt ((j : ℝ) + 1) * Real.sqrt |s.im|) := by ring
      _ ≤ ((j : ℝ) + 1) * ‖s + ((j : ℂ) + 1)‖ :=
          mul_le_mul_of_nonneg_left hstep hjpos.le
  have hdenpos : (0 : ℝ) < ((j : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.sqrt |s.im| := by
    have : (0 : ℝ) < ((j : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hjpos _
    positivity
  rw [gaussDerivTerm_eq j hs, norm_div, norm_mul]
  rw [div_le_iff₀ (lt_of_lt_of_le hdenpos hden)]
  have hgoal : ‖s‖ / Real.sqrt |s.im| * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) =
      ‖s‖ / (((j : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.sqrt |s.im|) := by
    field_simp
  rw [hgoal, div_mul_eq_mul_div, le_div_iff₀ hdenpos]
  exact mul_le_mul_of_nonneg_left hden (norm_nonneg s)

/-- **The sublinear bound on `gaussDerivSum` away from the real axis.** -/
lemma norm_gaussDerivSum_le_sqrt_im {s : ℂ} (hs : 0 < s.re) (him : s.im ≠ 0) :
    ‖gaussDerivSum s‖ ≤
      (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) * (‖s‖ / Real.sqrt |s.im|) := by
  unfold gaussDerivSum
  have hsqim : 0 < Real.sqrt |s.im| := Real.sqrt_pos.mpr (abs_pos.mpr him)
  have hg : Summable
      (fun j : ℕ => (‖s‖ / Real.sqrt |s.im|) * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ))) :=
    summable_one_div_shift_rpow_three_halves.mul_left _
  have hnormsummable :
      Summable (fun j : ℕ => ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1))‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => norm_gaussDerivTerm_le_sqrt_im j hs him) hg
  calc ‖∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1)))‖
      ≤ ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / (s + ((j : ℂ) + 1))‖ :=
        norm_tsum_le_tsum_norm hnormsummable
    _ ≤ ∑' j : ℕ, (‖s‖ / Real.sqrt |s.im|) * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum (fun j => norm_gaussDerivTerm_le_sqrt_im j hs him)
          hnormsummable hg
    _ = (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) * (‖s‖ / Real.sqrt |s.im|) := by
        rw [tsum_mul_left]; ring

/-- **RHV2 target (V3 Lean master section 4.3 D, corrected quantitative interface).**  A
SUBLINEAR growth bound for `Complex.digamma` on `2 ≤ Re w`, away from the real axis.

Along a horizontal line `Im w = ±H` the majorant is `O(‖w‖ / √H)`, hence `o(‖w‖)` as `H → ∞`.
This is exactly the strength the far-left horizontal Perron estimate needs and that the merely
linear `thm_digamma_norm_le_linear` cannot supply: a linear majorant is cancelled exactly by the
Perron denominator `1/‖s‖`, leaving a horizontal integral bounded away from zero.

Still no Stirling expansion: the proof is the same elementary Gauss series, read with the
imaginary-part lower bound on the denominator in addition to the real-part one. -/
theorem thm_digamma_norm_le_sublinear :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ w.re → w.im ≠ 0 →
      ‖Complex.digamma w‖ ≤ C * (1 + ‖w‖ / Real.sqrt |w.im|) := by
  set S : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ) with hSdef
  have hSnonneg : 0 ≤ S := by
    rw [hSdef]
    exact tsum_nonneg fun j => by positivity
  refine ⟨S + 2, by linarith, fun w hw him => ?_⟩
  have hwpos : 0 < w.re := by linarith
  have hnormw : (2 : ℝ) ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  have hquot : 0 ≤ ‖w‖ / Real.sqrt |w.im| := by positivity
  rw [digamma_eq_gaussDerivSum hwpos]
  have h1 : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have h2 : ‖gaussDerivSum w‖ ≤ S * (‖w‖ / Real.sqrt |w.im|) :=
    norm_gaussDerivSum_le_sqrt_im hwpos him
  have h3 : ‖(1 : ℂ) / w‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) hnormw
  calc ‖-(Real.eulerMascheroniConstant : ℂ) + gaussDerivSum w - 1 / w‖
      ≤ ‖-(Real.eulerMascheroniConstant : ℂ) + gaussDerivSum w‖ + ‖(1 : ℂ) / w‖ :=
        norm_sub_le _ _
    _ ≤ (‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖gaussDerivSum w‖) + ‖(1 : ℂ) / w‖ := by
        gcongr
        simpa only [norm_neg] using
          (norm_add_le (-(Real.eulerMascheroniConstant : ℂ)) (gaussDerivSum w))
    _ ≤ (1 + S * (‖w‖ / Real.sqrt |w.im|)) + 1 / 2 := by gcongr
    _ ≤ (S + 2) * (1 + ‖w‖ / Real.sqrt |w.im|) := by nlinarith

end
end RHV2Fresh
