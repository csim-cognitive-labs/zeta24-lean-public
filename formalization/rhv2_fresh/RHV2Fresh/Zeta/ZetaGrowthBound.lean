/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.CriticalStrip
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform

/-!
# RHV2 Fresh — polynomial growth control for zeta in a vertical strip

CANDIDATE / AUDIT / NOT_ACTIVE_ROUTE.

This file is exploratory analytic scaffolding towards a future zero-counting bound via Jensen's
inequality. It is not part of the active RHV2 terminal route (`Master/SemanticProofChain.lean`)
and introduces no premise, object or closure condition for that route.

Three unconditional results are established here.

* `thm_zeta_norm_le_const_of_re_ge_three_halves` and its polynomial-shaped wrapper
  `thm_zeta_norm_le_polynomial_of_re_ge_three_halves` (RUNG 2): on `3/2 ≤ Re s`, `riemannZeta` is
  bounded by the explicit constant `(∑' n, n ^ (-3/2)) + 1`, via direct comparison of the
  Dirichlet series with the real `p`-series at `p = 3/2`. No analytic continuation is used.

* `thm_zeta_norm_le_linear` (RUNG 3, the sprint target): an unconditional bound
  `‖riemannZeta s‖ ≤ C * (1 + |Im s|)` uniform on the closed strip `1/10 ≤ Re s ≤ 4`, `2 ≤ |Im s|`,
  with no zero-free region, no RH and no hypothesis on zeros. Its polynomial-shaped wrapper
  `thm_zeta_norm_le_polynomial` states the same bound in the `C * (1+|Im s|) ^ A` shape with the
  explicit exponent `A = 1`.

  The route: `LSeries_eq_mul_integral` (Mathlib's Abel-summation integral representation for
  `L`-series) gives, for `1 < Re s`,
  `riemannZeta s = s * ∫_1^∞ ⌊t⌋₊ * t^(-(s+1)) dt`; substituting `⌊t⌋₊ = t - fract t` and
  evaluating `∫_1^∞ t^(-s) dt = 1/(s-1)` gives
  `riemannZeta s = s/(s-1) - s * fnZetaTailIntegral s`, where `fnZetaTailIntegral s :=
  ∫_1^∞ (fract t) * t^(-s-1) dt`. This identity, proved directly for `1 < Re s`, is then extended
  to the two convex half-strips `{0 < Re s, 1 < Im s}` and `{0 < Re s, Im s < -1}` via the
  identity theorem for analytic functions (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`),
  using that `fnZetaTailIntegral` is exactly (a reindexing of) the Mellin transform of the bounded
  kernel `fnZetaTailKernel t := if 1 < t then fract t else 0`, which Mathlib's
  `mellin_differentiableAt_of_isBigO_rpow` shows is holomorphic on `Re s > 0`. The final bound
  follows from `‖s/(s-1)‖ ≤ (4+|Im s|)/2` and `‖fnZetaTailIntegral s‖ ≤ 10` on the target strip.
-/

namespace RHV2Fresh

open Complex Filter Set Topology MeasureTheory Finset

/-! ## RUNG 2 : constant bound for `Re s ≥ 3/2` -/

/-- RUNG 2 (mandatory fallback), core comparison form. For `Re s ≥ 3/2`, `‖riemannZeta s‖` is
bounded by the explicit constant `(∑' n : ℕ, (n : ℝ) ^ (-(3/2))) + 1`, obtained by direct
comparison of the Dirichlet series `∑' n, 1 / n ^ s` with the real `p`-series at `p = 3/2`. This
needs no analytic continuation: both sides are the ordinary (absolutely convergent) Dirichlet
series representation of `zeta` valid whenever `1 < Re s`. -/
theorem thm_zeta_norm_le_const_of_re_ge_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (3 : ℝ) / 2 ≤ s.re → ‖riemannZeta s‖ ≤ C := by
  have hsummable : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
    have h : (-(3 : ℝ) / 2) < -1 := by norm_num
    exact (Real.summable_nat_rpow (p := -(3 : ℝ) / 2)).2 h
  have hnonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 : ℝ) / 2) :=
    tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨(∑' n : ℕ, (n : ℝ) ^ (-(3 : ℝ) / 2)) + 1, by linarith, fun s hs => ?_⟩
  have hs1 : (1 : ℝ) < s.re := by linarith
  have hpoint : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ s‖ ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hz : (0 : ℂ) ^ s = 0 :=
        Complex.zero_cpow (by intro hc; rw [hc] at hs1; norm_num at hs1)
      simp [hz]
    · have hbase : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hnpos, one_div,
        ← Real.rpow_neg (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hsummable_terms : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpoint hsummable
  calc ‖riemannZeta s‖ = ‖∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s‖ := by
        rw [zeta_eq_tsum_one_div_nat_cpow hs1]
    _ ≤ ∑' n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsummable_terms
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 : ℝ) / 2) := hsummable_terms.tsum_le_tsum hpoint hsummable
    _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-(3 : ℝ) / 2)) + 1 := by linarith

/-- RUNG 2, in the polynomial-bound shape of the sprint's target statement (with exponent `A = 0`,
i.e. a genuine constant bound), restricted to `3/2 ≤ Re s ≤ 4` and `2 ≤ |Im s|`. -/
theorem thm_zeta_norm_le_polynomial_of_re_ge_three_halves :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, (3 : ℝ) / 2 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C, hC, hbound⟩ := thm_zeta_norm_le_const_of_re_ge_three_halves
  refine ⟨C, 0, hC, le_refl 0, fun s hs _ _ => ?_⟩
  simpa using hbound s hs

/-! ## RUNG 3 : the polynomial growth bound on `1/10 ≤ Re s ≤ 4`, `2 ≤ |Im s|` -/

-- STEP 3 full: riemannZeta s = s/(s-1) - s * fnZetaTailIntegral(s) for 1 < Re s
noncomputable def fnZetaTailIntegral (s : ℂ) : ℂ := ∫ t in Set.Ioi (1:ℝ), ((Int.fract t : ℝ):ℂ) * (t:ℂ) ^ (-s-1)

-- Full STEP 3 statement
theorem thm_zeta_eq_sub_fnZetaTailIntegral (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * fnZetaTailIntegral s := by
  have hstep2 : riemannZeta s = s * ∫ t in Set.Ioi (1:ℝ), (⌊t⌋₊ : ℂ) * (t:ℂ) ^ (-(s+1)) := by
    have hO : (fun n ↦ ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n ↦ (n:ℝ) ^ (1:ℝ) := by
      have heq : ∀ n : ℕ, ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k = (n:ℂ) := by
        intro n; simp [Finset.sum_const, Nat.card_Icc]
      simp_rw [heq, Real.rpow_one]
      exact Asymptotics.isBigO_of_le _ (fun n => by simp)
    have hS : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hrep := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) (by norm_num) hs hS hO
    rw [LSeries_one_eq_riemannZeta hs] at hrep
    rw [hrep]; congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only
    have : ∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k = (⌊t⌋₊ : ℂ) := by
      simp [Finset.sum_const, Nat.card_Icc]
    rw [this]
  have hfloor : ∀ t ∈ Set.Ioi (1:ℝ), (⌊t⌋₊ : ℂ) * (t:ℂ) ^ (-(s+1))
      = (t:ℂ) ^ (-s) - ((Int.fract t : ℝ):ℂ) * (t:ℂ) ^ (-s-1) := by
    intro t ht
    have ht0 : (0:ℝ) ≤ t := (zero_lt_one.trans ht).le
    have htne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hfl : (⌊t⌋₊ : ℂ) = (t:ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      have h1 : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
        rw [natCast_floor_eq_intCast_floor ht0, Int.self_sub_fract]
      exact_mod_cast h1
    have hexp : -(s+1) = -s - 1 := by ring
    rw [hfl, hexp, sub_mul]
    congr 1
    have hone : (t:ℂ) ^ (1:ℂ) * (t:ℂ) ^ (-s-1) = (t:ℂ) ^ ((1:ℂ) + (-s-1)) :=
      (Complex.cpow_add _ _ htne).symm
    rw [Complex.cpow_one] at hone
    rw [hone]
    congr 1
    ring
  have hint1 : IntegrableOn (fun t : ℝ => (t:ℂ) ^ (-s)) (Set.Ioi (1:ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by rw [neg_re]; linarith) zero_lt_one
  have hint2 : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ):ℂ) * (t:ℂ) ^ (-s-1)) (Set.Ioi (1:ℝ)) := by
    have hbound : IntegrableOn (fun t : ℝ => t ^ (-(s.re) - 1)) (Set.Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine Integrable.mono' hbound ?_ ?_
    · exact (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable.mul
        ((continuousOn_of_forall_continuousAt fun t (ht : t ∈ Set.Ioi (1:ℝ)) =>
          continuousAt_ofReal_cpow_const _ _ (Or.inr (by
            have : (0:ℝ) < t := zero_lt_one.trans ht
            exact this.ne'))).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
      have hre : (-s - 1).re = -(s.re) - 1 := by rw [sub_re, neg_re, one_re]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, hre]
      have h1 : ‖((Int.fract t : ℝ):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
        exact (Int.fract_lt_one t).le
      calc ‖((Int.fract t : ℝ):ℂ)‖ * t ^ (-(s.re) - 1) ≤ 1 * t ^ (-(s.re) - 1) := by
            apply mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
        _ = t ^ (-(s.re) - 1) := one_mul _
  have hsplit : ∫ t in Set.Ioi (1:ℝ), (⌊t⌋₊ : ℂ) * (t:ℂ) ^ (-(s+1))
      = (∫ t in Set.Ioi (1:ℝ), (t:ℂ) ^ (-s)) - (∫ t in Set.Ioi (1:ℝ), ((Int.fract t:ℝ):ℂ) * (t:ℂ)^(-s-1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfloor, integral_sub hint1 hint2]
  have hval1 : ∫ t in Set.Ioi (1:ℝ), (t:ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by rw [neg_re]; linarith) zero_lt_one]
    have h1 : (-s + 1) = -(s-1) := by ring
    rw [h1, ofReal_one, one_cpow]
    have hne : (s - 1) ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hs; norm_num at hs)
    field_simp
  rw [hstep2, hsplit, hval1]
  have hDs : (∫ t in Set.Ioi (1:ℝ), ((Int.fract t:ℝ):ℂ) * (t:ℂ)^(-s-1)) = fnZetaTailIntegral s := rfl
  rw [hDs, mul_sub, one_div, div_eq_mul_inv]

-- STEP 4a: fnZetaTailIntegral is DifferentiableAt everywhere on Re s > 0
noncomputable def fnZetaTailKernel (t : ℝ) : ℂ := if 1 < t then ((Int.fract t : ℝ):ℂ) else 0

-- general integrability fact, valid for all Re s > 0 (not just Re s > 1)
theorem thm_fnZetaTailIntegral_integrand_integrableOn (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ):ℂ) * (t:ℂ) ^ (-s-1)) (Set.Ioi (1:ℝ)) := by
  have hbound : IntegrableOn (fun t : ℝ => t ^ (-(s.re) - 1)) (Set.Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine Integrable.mono' hbound ?_ ?_
  · exact (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable.mul
      ((continuousOn_of_forall_continuousAt fun t (ht : t ∈ Set.Ioi (1:ℝ)) =>
        continuousAt_ofReal_cpow_const _ _ (Or.inr (by
          have : (0:ℝ) < t := zero_lt_one.trans ht
          exact this.ne'))).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    have hre : (-s - 1).re = -(s.re) - 1 := by rw [sub_re, neg_re, one_re]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, hre]
    have h1 : ‖((Int.fract t : ℝ):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    calc ‖((Int.fract t : ℝ):ℂ)‖ * t ^ (-(s.re) - 1) ≤ 1 * t ^ (-(s.re) - 1) := by
          apply mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-(s.re) - 1) := one_mul _

theorem thm_mellin_fnZetaTailKernel_eq_fnZetaTailIntegral (s : ℂ) (hs : 0 < s.re) : mellin fnZetaTailKernel (-s) = fnZetaTailIntegral s := by
  have hzero : ∀ t ∈ Set.Ioc (0:ℝ) 1, (t:ℂ) ^ ((-s)-1) * fnZetaTailKernel t = 0 := by
    intro t ht
    simp only [fnZetaTailKernel, if_neg (not_lt.mpr ht.2)]
    ring
  have hIntOc : IntegrableOn (fun t : ℝ => (t:ℂ) ^ ((-s)-1) * fnZetaTailKernel t) (Set.Ioc (0:ℝ) 1) := by
    apply IntegrableOn.congr_fun_ae (f := fun _ => (0:ℂ)) integrableOn_zero
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
      (fun t ht => (hzero t ht).symm))
  have hIntOi : IntegrableOn (fun t : ℝ => (t:ℂ) ^ ((-s)-1) * fnZetaTailKernel t) (Set.Ioi (1:ℝ)) := by
    apply (thm_fnZetaTailIntegral_integrand_integrableOn s hs).congr_fun_ae
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
    simp only [fnZetaTailKernel]
    rw [if_pos (Set.mem_Ioi.mp ht)]
    ring
  have key : mellin fnZetaTailKernel (-s) = ∫ t in Set.Ioi (0:ℝ), (t:ℂ) ^ ((-s)-1) * fnZetaTailKernel t := by
    unfold mellin; simp [smul_eq_mul]
  rw [key, show Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) 1 ∪ Set.Ioi (1:ℝ) from
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIntOc hIntOi]
  have : ∫ t in Set.Ioc (0:ℝ) 1, (t:ℂ) ^ ((-s)-1) * fnZetaTailKernel t = 0 :=
    setIntegral_congr_fun measurableSet_Ioc hzero |>.trans (integral_zero _ _)
  rw [this, zero_add]
  unfold fnZetaTailIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [fnZetaTailKernel]
  rw [if_pos (Set.mem_Ioi.mp ht)]
  ring

theorem thm_fnZetaTailKernel_measurable : Measurable fnZetaTailKernel := by
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Complex.measurable_ofReal.comp measurable_fract) measurable_const

theorem thm_fnZetaTailKernel_norm_le_one (t : ℝ) : ‖fnZetaTailKernel t‖ ≤ 1 := by
  unfold fnZetaTailKernel
  split
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · simp

theorem thm_fnZetaTailKernel_locallyIntegrableOn : LocallyIntegrableOn fnZetaTailKernel (Set.Ioi (0:ℝ)) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k _ hk
  have hbound : IntegrableOn (fun _ : ℝ => (1:ℝ)) k :=
    integrableOn_const hk.measure_lt_top.ne
  refine Integrable.mono' hbound thm_fnZetaTailKernel_measurable.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun t => thm_fnZetaTailKernel_norm_le_one t)

theorem thm_fnZetaTailKernel_isBigO_atTop : fnZetaTailKernel =O[atTop] (fun t : ℝ => t ^ (-(0:ℝ))) := by
  have h1 : fnZetaTailKernel =O[atTop] (fun _ : ℝ => (1:ℝ)) :=
    Asymptotics.isBigO_of_le _ (fun t => by simpa using thm_fnZetaTailKernel_norm_le_one t)
  have h2 : (fun t : ℝ => t ^ (-(0:ℝ))) = (fun _ : ℝ => (1:ℝ)) := by
    funext t; rw [neg_zero, Real.rpow_zero]
  rwa [h2]

theorem thm_fnZetaTailKernel_isBigO_zero (b : ℝ) : fnZetaTailKernel =O[nhdsWithin (0:ℝ) (Set.Ioi 0)] (fun t : ℝ => t ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  have h1 : Set.Iio (1:ℝ) ∈ 𝓝 (0:ℝ) := isOpen_Iio.mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds h1] with t ht
  have hgt : fnZetaTailKernel t = 0 := by simp only [fnZetaTailKernel]; rw [if_neg (not_lt.mpr ht.le)]
  simp [hgt]

theorem thm_mellin_fnZetaTailKernel_differentiableAt (w : ℂ) (hw : w.re < 0) : DifferentiableAt ℂ (mellin fnZetaTailKernel) w :=
  mellin_differentiableAt_of_isBigO_rpow thm_fnZetaTailKernel_locallyIntegrableOn thm_fnZetaTailKernel_isBigO_atTop
    hw (thm_fnZetaTailKernel_isBigO_zero (w.re - 1)) (by linarith)

theorem thm_fnZetaTailIntegral_differentiableAt (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ fnZetaTailIntegral s := by
  have hw : (-s).re < 0 := by rw [neg_re]; linarith
  have hdiff : DifferentiableAt ℂ (mellin fnZetaTailKernel) (-s) := thm_mellin_fnZetaTailKernel_differentiableAt (-s) hw
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => mellin fnZetaTailKernel (-z)) s := by
    have hneg : DifferentiableAt ℂ (fun z : ℂ => -z) s := (differentiableAt_id (𝕜 := ℂ)).neg
    exact hdiff.comp s hneg
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs] with z hz
  exact (thm_mellin_fnZetaTailKernel_eq_fnZetaTailIntegral z hz).symm

-- Convexity/preconnectedness of the half-strips
theorem thm_isPreconnected_strip_pos : IsPreconnected {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
  have hconv : Convex ℝ {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
    have h1 : Convex ℝ {s : ℂ | 0 < s.re} := convex_halfSpace_gt Complex.reCLM.isLinear 0
    have h2 : Convex ℝ {s : ℂ | 1 < s.im} := convex_halfSpace_gt Complex.imCLM.isLinear 1
    exact h1.inter h2
  exact hconv.isPreconnected

theorem thm_isOpen_strip_pos : IsOpen {s : ℂ | 0 < s.re ∧ 1 < s.im} :=
  (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).inter
    (Complex.continuous_im.isOpen_preimage _ isOpen_Ioi)

theorem thm_analyticOnNhd_zeta_strip_pos :
    AnalyticOnNhd ℂ riemannZeta {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
  intro s hs
  apply analyticOn_riemannZeta s
  intro hc
  rw [hc] at hs
  simp only [Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at hs
  linarith [hs.2]

theorem thm_analyticOnNhd_rhs_strip_pos :
    AnalyticOnNhd ℂ (fun s => s / (s - 1) - s * fnZetaTailIntegral s) {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
  apply DifferentiableOn.analyticOnNhd _ thm_isOpen_strip_pos
  intro s hs
  have hne : s ≠ 1 := by
    intro hc
    rw [hc] at hs
    simp only [Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at hs
    linarith [hs.2]
  have hd1 : DifferentiableAt ℂ (fun s => s / (s - 1)) s := by
    apply DifferentiableAt.div differentiableAt_id (differentiableAt_id.sub (differentiableAt_const 1))
    exact sub_ne_zero.mpr hne
  have hd2 : DifferentiableAt ℂ (fun s => s * fnZetaTailIntegral s) s :=
    differentiableAt_id.mul (thm_fnZetaTailIntegral_differentiableAt s hs.1)
  exact (hd1.sub hd2).differentiableWithinAt

theorem thm_zeta_eq_sub_fnZetaTailIntegral_strip_pos : Set.EqOn riemannZeta (fun s => s / (s - 1) - s * fnZetaTailIntegral s)
    {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    thm_analyticOnNhd_zeta_strip_pos thm_analyticOnNhd_rhs_strip_pos thm_isPreconnected_strip_pos
    (z₀ := (2 : ℂ) + 2 * Complex.I) (by constructor <;> simp)
  have hopen : {s : ℂ | 1 < s.re} ∈ nhds ((2:ℂ) + 2 * Complex.I) := by
    apply IsOpen.mem_nhds (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)
    simp
  filter_upwards [hopen] with s hs
  exact thm_zeta_eq_sub_fnZetaTailIntegral s hs

theorem thm_isPreconnected_strip_neg : IsPreconnected {s : ℂ | 0 < s.re ∧ s.im < -1} := by
  have hconv : Convex ℝ {s : ℂ | 0 < s.re ∧ s.im < -1} := by
    have h1 : Convex ℝ {s : ℂ | 0 < s.re} := convex_halfSpace_gt Complex.reCLM.isLinear 0
    have h2 : Convex ℝ {s : ℂ | s.im < -1} := convex_halfSpace_lt Complex.imCLM.isLinear (-1)
    exact h1.inter h2
  exact hconv.isPreconnected

theorem thm_isOpen_strip_neg : IsOpen {s : ℂ | 0 < s.re ∧ s.im < -1} :=
  (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).inter
    (Complex.continuous_im.isOpen_preimage _ isOpen_Iio)

theorem thm_analyticOnNhd_zeta_strip_neg :
    AnalyticOnNhd ℂ riemannZeta {s : ℂ | 0 < s.re ∧ s.im < -1} := by
  intro s hs
  apply analyticOn_riemannZeta s
  intro hc
  rw [hc] at hs
  simp only [Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at hs
  linarith [hs.2]

theorem thm_analyticOnNhd_rhs_strip_neg :
    AnalyticOnNhd ℂ (fun s => s / (s - 1) - s * fnZetaTailIntegral s) {s : ℂ | 0 < s.re ∧ s.im < -1} := by
  apply DifferentiableOn.analyticOnNhd _ thm_isOpen_strip_neg
  intro s hs
  have hne : s ≠ 1 := by
    intro hc
    rw [hc] at hs
    simp only [Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at hs
    linarith [hs.2]
  have hd1 : DifferentiableAt ℂ (fun s => s / (s - 1)) s := by
    apply DifferentiableAt.div differentiableAt_id (differentiableAt_id.sub (differentiableAt_const 1))
    exact sub_ne_zero.mpr hne
  have hd2 : DifferentiableAt ℂ (fun s => s * fnZetaTailIntegral s) s :=
    differentiableAt_id.mul (thm_fnZetaTailIntegral_differentiableAt s hs.1)
  exact (hd1.sub hd2).differentiableWithinAt

theorem thm_zeta_eq_sub_fnZetaTailIntegral_strip_neg : Set.EqOn riemannZeta (fun s => s / (s - 1) - s * fnZetaTailIntegral s)
    {s : ℂ | 0 < s.re ∧ s.im < -1} := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    thm_analyticOnNhd_zeta_strip_neg thm_analyticOnNhd_rhs_strip_neg thm_isPreconnected_strip_neg
    (z₀ := (2 : ℂ) - 2 * Complex.I) (by constructor <;> simp)
  have hopen : {s : ℂ | 1 < s.re} ∈ nhds ((2:ℂ) - 2 * Complex.I) := by
    apply IsOpen.mem_nhds (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)
    simp
  filter_upwards [hopen] with s hs
  exact thm_zeta_eq_sub_fnZetaTailIntegral s hs

theorem thm_zeta_eq_sub_fnZetaTailIntegral_target (s : ℂ) (h1 : (1:ℝ)/10 ≤ s.re) (h2 : s.re ≤ 4) (h3 : 2 ≤ |s.im|) :
    riemannZeta s = s / (s - 1) - s * fnZetaTailIntegral s := by
  have hre : 0 < s.re := by linarith
  rcases le_abs.mp h3 with him | him
  · exact thm_zeta_eq_sub_fnZetaTailIntegral_strip_pos ⟨hre, by linarith⟩
  · exact thm_zeta_eq_sub_fnZetaTailIntegral_strip_neg ⟨hre, by linarith⟩

theorem thm_fnZetaTailIntegral_norm_bound (s : ℂ) (h1 : (1:ℝ)/10 ≤ s.re) : ‖fnZetaTailIntegral s‖ ≤ 10 := by
  unfold fnZetaTailIntegral
  have hbound : IntegrableOn (fun t : ℝ => t ^ (-(s.re) - 1)) (Set.Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hnorm_le : ‖∫ t in Set.Ioi (1:ℝ), ((Int.fract t:ℝ):ℂ) * (t:ℂ)^(-s-1)‖
      ≤ ∫ t in Set.Ioi (1:ℝ), t ^ (-(s.re) - 1) := by
    apply norm_integral_le_of_norm_le hbound
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    have hre : (-s - 1).re = -(s.re) - 1 := by rw [sub_re, neg_re, one_re]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, hre]
    have h1' : ‖((Int.fract t : ℝ):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    calc ‖((Int.fract t : ℝ):ℂ)‖ * t ^ (-(s.re) - 1) ≤ 1 * t ^ (-(s.re) - 1) := by
          apply mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-(s.re) - 1) := one_mul _
  have hval : ∫ t in Set.Ioi (1:ℝ), t ^ (-(s.re) - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    have : (-(s.re) - 1 + 1) = -(s.re) := by ring
    rw [this, Real.rpow_neg zero_le_one, Real.one_rpow]
    field_simp
  rw [hval] at hnorm_le
  have : (1:ℝ) / s.re ≤ 10 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

theorem thm_zeta_norm_le_linear :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, (1 : ℝ)/10 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C * (1 + |s.im|) := by
  refine ⟨50, by norm_num, fun s h1 h2 h3 => ?_⟩
  rw [thm_zeta_eq_sub_fnZetaTailIntegral_target s h1 h2 h3]
  have hre : 0 < s.re := by linarith
  have hsne : s - 1 ≠ 0 := by
    intro hc
    have : s = 1 := by linear_combination hc
    rw [this] at h3
    simp at h3
    linarith
  have him2 : (2:ℝ) ≤ |s.im| := h3
  have hsm1 : (2:ℝ) ≤ ‖s - 1‖ := by
    have : |s.im| ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simpa using this
    linarith
  have hsnorm : ‖s‖ ≤ 4 + |s.im| := by
    have h1' : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have : |s.re| ≤ 4 := by rw [abs_of_pos hre]; linarith
    linarith
  calc ‖s / (s - 1) - s * fnZetaTailIntegral s‖ ≤ ‖s / (s-1)‖ + ‖s * fnZetaTailIntegral s‖ := norm_sub_le _ _
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖fnZetaTailIntegral s‖ := by
        rw [norm_div, norm_mul]
    _ ≤ (4 + |s.im|) / 2 + (4 + |s.im|) * 10 := by
        gcongr
        exact thm_fnZetaTailIntegral_norm_bound s h1
    _ ≤ 50 * (1 + |s.im|) := by nlinarith [abs_nonneg s.im]

theorem thm_zeta_norm_le_polynomial :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, (1 : ℝ)/10 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C, hC, hbound⟩ := thm_zeta_norm_le_linear
  exact ⟨C, 1, hC, zero_le_one, fun s h1 h2 h3 => by
    rw [Real.rpow_one]; exact hbound s h1 h2 h3⟩

