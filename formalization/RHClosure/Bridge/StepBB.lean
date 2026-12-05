import Bridge.StepAM
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# E505 (BB) : sept lemmes d'appui de la série thêta gaussienne, par nos preuves

Les définitions `gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral`, `gaussianMellin` sont de Levent Alpöge avec
Claude (paquet externe GRH, Apache 2.0). Les énoncés ci-dessous sont ceux de leurs lemmes de même nom (sans le préfixe
`own_`) ; ces lemmes ne sont pas appelés. Les preuves sont les nôtres : analyse réelle élémentaire, Mathlib
(`mellin_comp_rpow`, `mellin_cpow_smul`, `mellin_comp_mul_left`, `hasSum_mellin_pi_mul_sq`,
`hasSum_integral_of_summable_integral_norm`, `LSeries`).
-/

open Complex Filter MeasureTheory Real Set

namespace RHClosure

variable {j : Fin 2} {c : ℕ → ℂ} {t : ℝ} {s : ℂ}

/-! ## Le monôme gaussien -/

lemma bb_aux (h : 0 ≤ t) (k : ℕ) (hk : k ≤ 1) : t ^ k * rexp (-π * t ^ 2 + 2 * t) ≤ 3 := by
  have hpi := Real.pi_gt_three
  have hA : rexp (-π * t ^ 2 + 2 * t) ≤ 3 := by
    have h1 : -π * t ^ 2 + 2 * t ≤ 1 := by
      nlinarith [sq_nonneg (t - 1), mul_nonneg (by linarith : (0:ℝ) ≤ π - 1) (sq_nonneg t)]
    calc rexp (-π * t ^ 2 + 2 * t) ≤ rexp 1 := Real.exp_le_exp.2 h1
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hpos : 0 < rexp (-π * t ^ 2 + 2 * t) := Real.exp_pos _
  interval_cases k
  · simpa using hA
  · rcases le_total t 1 with ht | ht
    · calc t ^ 1 * rexp (-π * t ^ 2 + 2 * t) = t * rexp (-π * t ^ 2 + 2 * t) := by rw [pow_one]
        _ ≤ 1 * rexp (-π * t ^ 2 + 2 * t) := mul_le_mul_of_nonneg_right ht hpos.le
        _ ≤ 3 := by linarith
    · have h1 : -π * t ^ 2 + 2 * t ≤ -t := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ π - 3) (sq_nonneg t), mul_nonneg h (by linarith : (0:ℝ) ≤ t - 1)]
      have h2 : rexp (-π * t ^ 2 + 2 * t) ≤ rexp (-t) := Real.exp_le_exp.2 h1
      have h3 : t * rexp (-t) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        linarith [Real.add_one_le_exp t]
      calc t ^ 1 * rexp (-π * t ^ 2 + 2 * t) = t * rexp (-π * t ^ 2 + 2 * t) := by rw [pow_one]
        _ ≤ t * rexp (-t) := mul_le_mul_of_nonneg_left h2 h
        _ ≤ 3 := by linarith

theorem own_norm_gaussianMonomial_le (h : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2 := by
  have key : rexp (-π * t ^ 2) = rexp (-π * t ^ 2 + 2 * t) * rexp (-t) ^ 2 := by
    rw [sq (rexp (-t)), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hB : 0 ≤ rexp (-t) ^ 2 := by positivity
  have hj := bb_aux h j.1 (by have := j.2; omega)
  have hnn : 0 ≤ gaussianMonomial j t := by unfold gaussianMonomial; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold gaussianMonomial
  rw [key, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj hB

lemma bb_gm_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ gaussianMonomial j x := by
  unfold gaussianMonomial; positivity

lemma bb_gm_bound {x : ℝ} (h : 0 ≤ x) : gaussianMonomial j x ≤ 3 * rexp (-x) := by
  have h1 := own_norm_gaussianMonomial_le (j := j) h
  rw [Real.norm_eq_abs, abs_of_nonneg (bb_gm_nonneg h)] at h1
  have e : rexp (-x) ≤ 1 := by
    have := Real.exp_le_exp.2 (show -x ≤ 0 by linarith)
    simpa using this
  nlinarith [Real.exp_pos (-x)]

lemma bb_cont : Continuous (gaussianMonomial j) := by
  unfold gaussianMonomial
  first
  | fun_prop
  | exact (continuous_pow _).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

/-! ## La série thêta : somme et borne -/

lemma bb_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ+ => r ^ (n : ℕ)) (r / (1 - r)) := by
  have hne : 1 - r ≠ 0 := by linarith
  have h := hasSum_geometric_of_lt_one h0 h1
  refine (hasSum_pnat_iff (f := fun n : ℕ => r ^ n) (a := r / (1 - r))).2 ?_
  convert h using 1
  simp only [pow_zero]
  first
  | (field_simp; done)
  | (field_simp; ring)

lemma bb_sinh (ht : 0 < t) : t ≤ (rexp (-t))⁻¹ - rexp (-t) := by
  have h1 := Real.self_le_sinh_iff.2 ht.le
  rw [Real.sinh_eq] at h1
  have e : rexp t = (rexp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [e] at h1
  linarith

lemma bb_alg {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (ht : 0 < t) (h : t ≤ u⁻¹ - u) :
    3 * (u ^ 2 / (1 - u ^ 2)) ≤ 3 * u / t := by
  have hd : 0 < 1 - u ^ 2 := by nlinarith
  have h2 : t * u ≤ 1 - u ^ 2 := by
    have := mul_le_mul_of_nonneg_right h hu0.le
    calc t * u ≤ (u⁻¹ - u) * u := this
      _ = 1 - u ^ 2 := by rw [sub_mul, inv_mul_cancel₀ hu0.ne']; ring
  rw [← mul_div_assoc, div_le_div_iff₀ hd ht]
  nlinarith [mul_le_mul_of_nonneg_left h2 hu0.le]

theorem own_summable_and_norm_gaussianTheta_le (hc : ∀ n, ‖c n‖ ≤ 1) (ht : 0 < t) :
    (Summable fun n : ℕ+ ↦ c n * gaussianMonomial j (n * t)) ∧ ‖gaussianTheta j c t‖ ≤ 3 * rexp (-t) / t := by
  have hu0 : 0 < rexp (-t) := Real.exp_pos _
  have hu1 : rexp (-t) < 1 := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith)
    simpa using this
  have hr0 : 0 ≤ rexp (-t) ^ 2 := by positivity
  have hr1 : rexp (-t) ^ 2 < 1 := by nlinarith
  have hs := bb_geom hr0 hr1
  have hterm : ∀ n : ℕ+, ‖c n * gaussianMonomial j (n * t)‖ ≤ 3 * (rexp (-t) ^ 2) ^ (n : ℕ) := by
    intro n
    have hx : 0 ≤ ((n : ℕ) : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.le
    have h1 := own_norm_gaussianMonomial_le (j := j) hx
    have h2 : rexp (-(((n : ℕ) : ℝ) * t)) ^ 2 = (rexp (-t) ^ 2) ^ (n : ℕ) := by
      rw [show -(((n : ℕ) : ℝ) * t) = ((n : ℕ) : ℝ) * (-t) by ring, Real.exp_nat_mul]
      ring
    rw [norm_mul, Complex.norm_real]
    calc ‖c n‖ * ‖gaussianMonomial j (n * t)‖
        ≤ 1 * (3 * rexp (-(((n : ℕ) : ℝ) * t)) ^ 2) := mul_le_mul (hc n) h1 (norm_nonneg _) zero_le_one
      _ = 3 * (rexp (-t) ^ 2) ^ (n : ℕ) := by rw [one_mul, h2]
  refine ⟨Summable.of_norm_bounded (hs.mul_left 3).summable hterm, ?_⟩
  have hn := tsum_of_norm_bounded (hs.mul_left 3) hterm
  unfold gaussianTheta
  exact hn.trans (bb_alg hu0 hu1 ht (bb_sinh ht))

/-! ## Transformée de Mellin d'une fonction à décroissance exponentielle -/

lemma bb_rpow_key {x σ : ℝ} (hx : 0 < x) (h1 : 2⁻¹ ≤ σ) (h2 : σ ≤ 2) :
    x ^ (σ - 1) ≤ x ^ ((2⁻¹ : ℝ) - 1) + x ^ ((2 : ℝ) - 1) := by
  rcases le_total x 1 with hle | hge
  · have h := Real.rpow_le_rpow_of_exponent_ge hx hle (show (2⁻¹ : ℝ) - 1 ≤ σ - 1 by linarith)
    have h0 : 0 ≤ x ^ ((2 : ℝ) - 1) := Real.rpow_nonneg hx.le _
    exact le_add_of_le_of_nonneg h h0
  · have h := Real.rpow_le_rpow_of_exponent_le hge (show σ - 1 ≤ (2 : ℝ) - 1 by linarith)
    have h0 : 0 ≤ x ^ ((2⁻¹ : ℝ) - 1) := Real.rpow_nonneg hx.le _
    exact le_add_of_nonneg_of_le h0 h

theorem own_mellin_differentiableOn_and_bounded {D : ℝ} {f : ℝ → ℂ}
    (b : ∀ {t}, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (m : AEStronglyMeasurable f) :
    DifferentiableOn ℂ (mellin f) {z | 0 < z.re} ∧ ∃ G, ∀ z, re z ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  have hD : 0 ≤ D := by
    have h1 := b (t := 1) one_pos
    have h2 := norm_nonneg (f 1)
    have h3 := Real.exp_pos (-1)
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg h3
    linarith
  have hexp : IntegrableOn (fun x : ℝ => rexp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have hint : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' (hexp.const_mul D) m.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact b hx
  have hloc : LocallyIntegrableOn f (Ioi 0) := hint.locallyIntegrableOn
  have hdiff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (mellin f) z := by
    intro z hz
    refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos hloc ?_ ?_ hz
    · refine Asymptotics.IsBigO.of_bound D ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Real.norm_eq_abs, Real.abs_exp, neg_mul, one_mul]
      exact b hx
    · refine Asymptotics.IsBigO.of_bound D ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      have h1 := b hx'
      have h2 : rexp (-x) ≤ 1 := by
        have := Real.exp_le_exp.2 (show -x ≤ 0 by linarith)
        simpa using this
      simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
      calc ‖f x‖ ≤ D * rexp (-x) := h1
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left h2 hD
        _ = D := mul_one D
  refine ⟨fun z hz => (hdiff z hz).differentiableWithinAt, ?_⟩
  have h1 : IntegrableOn (fun x : ℝ => rexp (-x) * x ^ ((2⁻¹ : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  have h2 : IntegrableOn (fun x : ℝ => rexp (-x) * x ^ ((2 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  have hint2 : IntegrableOn (fun x : ℝ => D * (rexp (-x) * x ^ ((2⁻¹ : ℝ) - 1) +
      rexp (-x) * x ^ ((2 : ℝ) - 1))) (Ioi 0) := (h1.add h2).const_mul D
  refine ⟨∫ x in Ioi (0 : ℝ), D * (rexp (-x) * x ^ ((2⁻¹ : ℝ) - 1) +
      rexp (-x) * x ^ ((2 : ℝ) - 1)), ?_⟩
  intro z hz
  unfold mellin
  refine norm_integral_le_of_norm_le hint2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  beta_reduce
  have hre : (z - 1).re = z.re - 1 := by simp
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx', hre]
  have key := bb_rpow_key hx' hz.1 hz.2
  have hp : 0 ≤ x ^ (z.re - 1) := Real.rpow_nonneg hx'.le _
  have hE : 0 ≤ D * rexp (-x) := mul_nonneg hD (Real.exp_pos _).le
  calc x ^ (z.re - 1) * ‖f x‖ ≤ x ^ (z.re - 1) * (D * rexp (-x)) :=
        mul_le_mul_of_nonneg_left (b hx') hp
    _ ≤ (x ^ ((2⁻¹ : ℝ) - 1) + x ^ ((2 : ℝ) - 1)) * (D * rexp (-x)) :=
        mul_le_mul_of_nonneg_right key hE
    _ = D * (rexp (-x) * x ^ ((2⁻¹ : ℝ) - 1) + rexp (-x) * x ^ ((2 : ℝ) - 1)) := by ring

/-! ## La transformée de Mellin du monôme gaussien -/

lemma bb_mellin_gauss0 {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ => ((rexp (-π * x ^ 2) : ℝ) : ℂ)) z = Gammaℝ z / 2 := by
  have hm : mellin (fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) (z / 2) = Gammaℝ z := by
    have h := hasSum_mellin_pi_mul_sq (ι := Unit) (a := fun _ => (1 : ℂ)) (r := fun _ => (1 : ℝ))
      (F := fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) (s := z) hz
      (fun t _ => by
        convert hasSum_fintype (β := Unit) _ using 1
        simp)
      ((hasSum_fintype _).summable)
    rw [h.unique (hasSum_fintype _)]
    simp
  have hm' : mellin (fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) (z / ((2 : ℝ) : ℂ)) = Gammaℝ z := by
    first
    | (rw [Complex.ofReal_ofNat]; exact hm)
    | (push_cast; exact hm)
    | simpa using hm
  have h1 : (fun x : ℝ => ((rexp (-π * x ^ 2) : ℝ) : ℂ)) =
      fun t : ℝ => (fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) (t ^ (2 : ℝ)) := by
    funext x; simp [Real.rpow_two]
  calc mellin (fun x : ℝ => ((rexp (-π * x ^ 2) : ℝ) : ℂ)) z
      = mellin (fun t : ℝ => (fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) (t ^ (2 : ℝ))) z := by rw [h1]
    _ = |(2 : ℝ)|⁻¹ • mellin (fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) (z / ((2 : ℝ) : ℂ)) :=
        mellin_comp_rpow (fun u : ℝ => ((rexp (-π * u) : ℝ) : ℂ)) z 2
    _ = Gammaℝ z / 2 := by
        rw [hm', abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul]
        push_cast
        ring

lemma bb_re_pos (hs : 0 < s.re) (j : Fin 2) : 0 < (s + ((j.1 : ℕ) : ℂ)).re := by
  rw [Complex.add_re, Complex.natCast_re]
  have := (Nat.cast_nonneg j.1 : (0 : ℝ) ≤ (j.1 : ℝ))
  linarith

theorem own_gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j) / 2 := by
  have h1 : (fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ)) =
      fun x : ℝ => (x : ℂ) ^ ((j.1 : ℕ) : ℂ) • ((rexp (-π * x ^ 2) : ℝ) : ℂ) := by
    funext x
    simp only [gaussianMonomial, Complex.ofReal_mul, Complex.ofReal_pow, Complex.cpow_natCast, smul_eq_mul]
  have h2 := bb_re_pos hs j
  unfold gaussianMellin
  rw [h1, mellin_cpow_smul, bb_mellin_gauss0 h2]

theorem own_gaussianMellin_differentiableOn_and_bdd :
    DifferentiableOn ℂ (gaussianMellin j) {z | 0 < z.re} ∧
      ∃ G, ∀ z, re z ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := by
  have hb : ∀ {t : ℝ}, 0 < t → ‖((gaussianMonomial j t : ℝ) : ℂ)‖ ≤ 3 * rexp (-t) := by
    intro t ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bb_gm_nonneg ht.le)]
    exact bb_gm_bound ht.le
  exact own_mellin_differentiableOn_and_bounded (D := 3) (f := fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ))
    hb (Complex.continuous_ofReal.comp (bb_cont (j := j))).aestronglyMeasurable

theorem own_exists_pos_le_norm_gaussianMellin {K : Set ℂ} (hK : IsCompact K) (h : ∀ s ∈ K, 0 < s.re) :
    ∃ c > 0, ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun s hs => by simp at hs⟩
  · have hd := (own_gaussianMellin_differentiableOn_and_bdd (j := j)).1
    have hsub : K ⊆ {z : ℂ | 0 < z.re} := fun z hz => h z hz
    have hc : ContinuousOn (fun s => ‖gaussianMellin j s‖) K := (hd.continuousOn.mono hsub).norm
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc
    have hpos : 0 < ‖gaussianMellin j x‖ := by
      rw [own_gaussianMellin_eq (h x hx)]
      refine norm_pos_iff.2 (div_ne_zero ?_ two_ne_zero)
      exact Gammaℝ_ne_zero_of_re_pos (bb_re_pos (h x hx) j)
    exact ⟨_, hpos, fun s hs => isMinOn_iff.mp hmin s hs⟩

/-! ## Formule de Riemann -/

lemma bb_scaled {a : ℝ} (ha : 0 < a) {cn : ℂ} (hcn : ‖cn‖ ≤ 1) (hσ : 0 < s.re) :
    Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • (cn * ((gaussianMonomial j (a * t) : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) ∧
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (cn * ((gaussianMonomial j (a * t) : ℝ) : ℂ))‖ ≤
      a ^ (-s.re) * ∫ u in Ioi (0 : ℝ), u ^ (s.re - 1) * gaussianMonomial j u := by
  have hφ : IntegrableOn (fun u : ℝ => u ^ (s.re - 1) * gaussianMonomial j u) (Ioi 0) := by
    refine Integrable.mono' ((Real.GammaIntegral_convergent hσ).const_mul 3)
      ((((measurable_id.pow_const _).mul (bb_cont (j := j)).measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hp : 0 ≤ u ^ (s.re - 1) := Real.rpow_nonneg hu'.le _
    have h3 := bb_gm_nonneg (j := j) hu'.le
    have h4 := bb_gm_bound (j := j) hu'.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp h3)]
    beta_reduce
    nlinarith [mul_le_mul_of_nonneg_left h4 hp]
  set k : ℝ := s.re - 1 with hk
  have hap : 0 < a ^ k := Real.rpow_pos_of_pos ha _
  have hφa : IntegrableOn (fun t : ℝ => (a * t) ^ k * gaussianMonomial j (a * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => u ^ k * gaussianMonomial j u) 0 ha).2
      (by rw [mul_zero]; exact hφ)
  have hh : ∀ t : ℝ, 0 ≤ t →
      (a ^ k)⁻¹ * ((a * t) ^ k * gaussianMonomial j (a * t)) = t ^ k * gaussianMonomial j (a * t) := by
    intro t ht
    have hapne : a ^ k ≠ 0 := hap.ne'
    first
    | (rw [Real.mul_rpow ha.le ht, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hapne, one_mul])
    | (rw [Real.mul_rpow ha.le ht]; field_simp; done)
    | (rw [Real.mul_rpow ha.le ht]; field_simp; ring)
  have hhint : IntegrableOn (fun t : ℝ => t ^ k * gaussianMonomial j (a * t)) (Ioi 0) :=
    IntegrableOn.congr_fun (f := fun t : ℝ => (a ^ k)⁻¹ * ((a * t) ^ k * gaussianMonomial j (a * t)))
      (hφa.const_mul (a ^ k)⁻¹) (fun t ht => hh t (le_of_lt (show (0 : ℝ) < t from ht)))
      measurableSet_Ioi
  have hbd : ∀ t : ℝ, 0 < t →
      ‖(t : ℂ) ^ (s - 1) • (cn * ((gaussianMonomial j (a * t) : ℝ) : ℂ))‖ ≤
        t ^ k * gaussianMonomial j (a * t) := by
    intro t ht
    have hre : (s - 1).re = k := by simp [hk]
    have h3 := bb_gm_nonneg (j := j) (mul_nonneg ha.le ht.le)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h3]
    have hp : 0 ≤ t ^ k := Real.rpow_nonneg ht.le _
    have : ‖cn‖ * gaussianMonomial j (a * t) ≤ gaussianMonomial j (a * t) :=
      mul_le_of_le_one_left h3 hcn
    exact mul_le_mul_of_nonneg_left this hp
  have hm1 : Measurable fun t : ℝ => (t : ℂ) ^ (s - 1) := Complex.measurable_ofReal.pow_const _
  have hm2 : Measurable fun t : ℝ => (cn * ((gaussianMonomial j (a * t) : ℝ) : ℂ)) :=
    measurable_const.mul (Complex.measurable_ofReal.comp
      ((bb_cont (j := j)).measurable.comp (measurable_const.mul measurable_id)))
  have hint : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • (cn * ((gaussianMonomial j (a * t) : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' hhint (hm1.smul hm2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbd t ht
  refine ⟨hint, ?_⟩
  have e : (a ^ k)⁻¹ * a⁻¹ = a ^ (-s.re) := by
    have hs' : s.re - 1 = k := hk.symm
    rw [Real.rpow_neg ha.le, ← hs', Real.rpow_sub_one ha.ne']
    have h5 : 0 < a ^ s.re := Real.rpow_pos_of_pos ha _
    have h6 : a ^ s.re ≠ 0 := h5.ne'
    have h7 : a ≠ 0 := ha.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hI := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ k * gaussianMonomial j u) 0 ha
  rw [mul_zero] at hI
  have hint_eq : ∫ t in Ioi (0 : ℝ), t ^ k * gaussianMonomial j (a * t) =
      a ^ (-s.re) * ∫ u in Ioi (0 : ℝ), u ^ k * gaussianMonomial j u := by
    calc ∫ t in Ioi (0 : ℝ), t ^ k * gaussianMonomial j (a * t)
        = ∫ t in Ioi (0 : ℝ), (a ^ k)⁻¹ * ((a * t) ^ k * gaussianMonomial j (a * t)) :=
          setIntegral_congr_fun measurableSet_Ioi
            (fun t ht => (hh t (le_of_lt (show (0 : ℝ) < t from ht))).symm)
      _ = (a ^ k)⁻¹ * ∫ t in Ioi (0 : ℝ), (a * t) ^ k * gaussianMonomial j (a * t) :=
          integral_const_mul _ _
      _ = (a ^ k)⁻¹ * (a⁻¹ • ∫ u in Ioi (0 : ℝ), u ^ k * gaussianMonomial j u) := by rw [hI]
      _ = a ^ (-s.re) * ∫ u in Ioi (0 : ℝ), u ^ k * gaussianMonomial j u := by
          rw [smul_eq_mul, ← mul_assoc, e]
  calc ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (cn * ((gaussianMonomial j (a * t) : ℝ) : ℂ))‖
      ≤ ∫ t in Ioi (0 : ℝ), t ^ k * gaussianMonomial j (a * t) := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun t => norm_nonneg _)) hhint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hbd t ht
    _ = _ := hint_eq

theorem own_mellin_gaussianTheta (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  have hσ : 0 < s.re := by linarith
  have hb := fun n : ℕ+ => bb_scaled (j := j) (s := s) (a := ((n : ℕ) : ℝ))
    (Nat.cast_pos.2 n.pos) (cn := c n) (hc n) hσ
  have hsum : Summable fun n : ℕ+ => ∫ t in Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ))‖ := by
    have hS : Summable fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-s.re) *
        ∫ u in Ioi (0 : ℝ), u ^ (s.re - 1) * gaussianMonomial j u := by
      refine Summable.mul_right _ ?_
      have := (Real.summable_nat_rpow (p := -s.re)).2 (by linarith)
      exact this.comp_injective PNat.coe_injective
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
      (fun n => (hb n).2) hS
  have hH := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ+) (t : ℝ) =>
      (t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ)))
    (fun n => (hb n).1) hsum
  have e1 : ∀ n : ℕ+, (∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ))) =
      c n * ((n : ℕ) : ℂ) ^ (-s) * gaussianMellin j s := by
    intro n
    have ha : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.2 n.pos
    have h1 := mellin_comp_mul_left (fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ)) s ha
    have h2 := mellin_const_smul
      (fun t : ℝ => (fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ)) (((n : ℕ) : ℝ) * t)) s (c n)
    calc (∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ)))
        = mellin (fun t : ℝ => c n •
            (fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ)) (((n : ℕ) : ℝ) * t)) s := by
          first
          | rfl
          | simp only [mellin, smul_eq_mul]
      _ = c n • mellin (fun t : ℝ =>
            (fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ)) (((n : ℕ) : ℝ) * t)) s := h2
      _ = c n • ((((n : ℕ) : ℝ) : ℂ) ^ (-s) • mellin (fun x : ℝ => ((gaussianMonomial j x : ℝ) : ℂ)) s) := by
          rw [h1]
      _ = c n * ((n : ℕ) : ℂ) ^ (-s) * gaussianMellin j s := by
          simp only [smul_eq_mul, gaussianMellin, Complex.ofReal_natCast]
          ring
  have e2 : (∫ t in Ioi (0 : ℝ), ∑' n : ℕ+,
      (t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ))) =
      mellin (gaussianTheta j c) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [smul_eq_mul]
    rw [tsum_mul_left]
    rfl
  have hH' : HasSum (fun n : ℕ+ => c n * ((n : ℕ) : ℂ) ^ (-s) * gaussianMellin j s)
      (mellin (gaussianTheta j c) s) := by
    have h1 : HasSum (fun n : ℕ+ => ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ)))
        (∫ t in Ioi (0 : ℝ), ∑' n : ℕ+,
          (t : ℂ) ^ (s - 1) • (c n * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ))) := hH
    rw [e2] at h1
    first
    | simpa only [e1] using h1
    | (convert h1 using 1; funext n; exact (e1 n).symm)
  have hL : LSeries c s = ∑' n : ℕ+, c n * ((n : ℕ) : ℂ) ^ (-s) := by
    unfold LSeries
    rw [← tsum_pnat_eq_tsum_of_eq_zero (f := LSeries.term c s) (LSeries.term_zero c s)]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_of_ne_zero n.ne_zero, Complex.cpow_neg, div_eq_mul_inv]
  rw [← hH'.tsum_eq, hL, ← tsum_mul_left]
  exact tsum_congr fun n => by ring

end RHClosure

assert_avoids RHClosure.own_norm_gaussianMonomial_le : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_summable_and_norm_gaussianTheta_le : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_mellin_differentiableOn_and_bounded : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_gaussianMellin_eq : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_gaussianMellin_differentiableOn_and_bdd : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_exists_pos_le_norm_gaussianMellin : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_mellin_gaussianTheta : norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow

#print axioms RHClosure.own_norm_gaussianMonomial_le
#print axioms RHClosure.own_summable_and_norm_gaussianTheta_le
#print axioms RHClosure.own_mellin_differentiableOn_and_bounded
#print axioms RHClosure.own_gaussianMellin_eq
#print axioms RHClosure.own_gaussianMellin_differentiableOn_and_bdd
#print axioms RHClosure.own_exists_pos_le_norm_gaussianMellin
#print axioms RHClosure.own_mellin_gaussianTheta
