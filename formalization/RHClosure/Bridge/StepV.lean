import Bridge.StepU

/-!
# E493 (V) : décroissance de la transformée de Mellin de la tente et inversion de Mellin

Pour `0 < a < p < b` :

* `mellin_tentFull_eq_div` : `K̂(s) = N(s) / (s·(s+1))`, où `N(s)` est l'écart de corde de `t ↦ t^{s+1}` (U2) ;
* V1 : pour `Re s ≥ −1`, `s ≠ 0`, `s ≠ −1`, `‖K̂(s)‖ ≤ 2·b^{Re s + 1} / (‖s‖·‖s+1‖)` ;
* convergence de Mellin pour tout `s`, intégrabilité sur une droite verticale `Re s = σ > 0` ;
* V2 : inversion de Mellin de la tente (`mellinInv_mellin_eq` de Mathlib).

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Numérateur explicite : écart de corde de `t ↦ t^{s+1}`. -/
noncomputable def tentNum (a p b : ℝ) (s : ℂ) : ℂ :=
  (((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1) + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)) /
      ((b - a : ℝ) : ℂ) - (p : ℂ) ^ (s + 1)

/-- `K̂(s) = N(s) / (s (s+1))` pour `s ≠ 0`, `s ≠ −1`. -/
theorem mellin_tentFull_eq_div (s : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b)
    (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s = tentNum a p b s / (s * (s + 1)) := by
  have hs1' : s + 1 ≠ 0 := fun h => hs1 (by linear_combination h)
  rw [eq_div_iff (mul_ne_zero hs0 hs1')]
  unfold tentNum
  linear_combination mellin_tentFull_mul s ha hap hpb

/-- Borne de norme sur le numérateur. -/
theorem norm_tentNum_le (s : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b)
    (hσ : 0 ≤ s.re + 1) : ‖tentNum a p b s‖ ≤ 2 * b ^ (s.re + 1) := by
  have hD : 0 < b - a := by linarith
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  have e : (s + 1).re = s.re + 1 := by simp
  have hX : ∀ x : ℝ, 0 < x → x ≤ b → ‖(x : ℂ) ^ (s + 1)‖ ≤ b ^ (s.re + 1) := by
    intro x hx hxb
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, e]
    exact Real.rpow_le_rpow hx.le hxb hσ
  have hnum : ‖((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1) + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)‖ ≤
      (b - a) * b ^ (s.re + 1) := by
    calc ‖((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1) + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)‖
        ≤ ‖((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1)‖ + ‖((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)‖ :=
          norm_add_le _ _
      _ = (b - p) * ‖(a : ℂ) ^ (s + 1)‖ + (p - a) * ‖(b : ℂ) ^ (s + 1)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg (show (0 : ℝ) ≤ b - p by linarith),
            Complex.norm_of_nonneg (show (0 : ℝ) ≤ p - a by linarith)]
      _ ≤ (b - p) * b ^ (s.re + 1) + (p - a) * b ^ (s.re + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hX a ha (by linarith)) (by linarith))
            (mul_le_mul_of_nonneg_left (hX b hb0 le_rfl) (by linarith))
      _ = (b - a) * b ^ (s.re + 1) := by ring
  have hT : ‖(((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1) + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)) /
      ((b - a : ℝ) : ℂ)‖ ≤ b ^ (s.re + 1) := by
    rw [norm_div, Complex.norm_of_nonneg (show (0 : ℝ) ≤ b - a by linarith), div_le_iff₀ hD]
    linarith [hnum]
  unfold tentNum
  calc _ ≤ ‖(((b - p : ℝ) : ℂ) * (a : ℂ) ^ (s + 1) + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ (s + 1)) /
      ((b - a : ℝ) : ℂ)‖ + ‖(p : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
    _ ≤ b ^ (s.re + 1) + b ^ (s.re + 1) := add_le_add hT (hX p hp0 hpb.le)
    _ = 2 * b ^ (s.re + 1) := by ring

/-- **V1.** Décroissance en `1/(|s|·|s+1|)` de la transformée de Mellin de la tente. -/
theorem norm_mellin_tentFull_le (s : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b)
    (hσ : -1 ≤ s.re) (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    ‖mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s‖ ≤
      2 * b ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
  rw [mellin_tentFull_eq_div s ha hap hpb hs0 hs1, norm_div, norm_mul]
  exact div_le_div_of_nonneg_right (norm_tentNum_le s ha hap hpb (by linarith)) (by positivity)

/-- La transformée de Mellin de la tente converge pour tout `s`. -/
theorem mellinConvergent_tentFull (s : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    MellinConvergent (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s := by
  have hcont := tentFull_continuous hap hpb
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((tentFull a p b t : ℝ) : ℂ))
      (Set.Icc a b) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    exact ((chordgap_hasDerivAt_cpow (s - 1) ht0).continuousAt.smul
      (Complex.continuous_ofReal.comp hcont).continuousAt).continuousWithinAt
  have hI : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((tentFull a p b t : ℝ) : ℂ)) (Set.Ioc a b) :=
    hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact hI.of_forall_sdiff_eq_zero measurableSet_Ioi (fun t ht => by
    have h0 : tentFull a p b t = 0 :=
      tentFull_eq_zero_of_not_mem (fun h => ht.2 ⟨h.1, h.2.le⟩)
    simp [h0])

/-- Décroissance quadratique de `K̂` sur la droite `Re s = σ > 0`. -/
theorem norm_mellin_tentFull_vertical_le (σ y : ℝ) (hσ : 0 < σ) {a p b : ℝ} (ha : 0 < a)
    (hap : a < p) (hpb : p < b) :
    ‖mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) ((σ : ℂ) + y * Complex.I)‖ ≤
      (4 * b ^ (σ + 1) / min (σ * σ) 1) * (1 + y ^ 2)⁻¹ := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + y * Complex.I := ⟨_, rfl⟩
  rw [← hs]
  have hre : s.re = σ := by rw [hs]; simp
  have him : s.im = y := by rw [hs]; simp
  have hne0 : s ≠ 0 := fun h => by
    rw [h] at hre
    simp at hre
    linarith
  have hne1 : s ≠ -1 := fun h => by
    rw [h] at hre
    simp at hre
    linarith
  have hV := norm_mellin_tentFull_le s ha hap hpb (by rw [hre]; linarith) hne0 hne1
  rw [hre] at hV
  have hre1 : (s + 1).re = σ + 1 := by simp [hre]
  have him1 : (s + 1).im = y := by simp [him]
  have hN1a : σ ≤ ‖s‖ := by
    have := (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
    rwa [hre] at this
  have hN1b : |y| ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rwa [him] at this
  have hN2a : σ ≤ ‖s + 1‖ := by
    have := (le_abs_self (s + 1).re).trans (Complex.abs_re_le_norm (s + 1))
    rw [hre1] at this
    linarith
  have hN2b : |y| ≤ ‖s + 1‖ := by
    have := Complex.abs_im_le_norm (s + 1)
    rwa [him1] at this
  have h1 : σ * σ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hN1a hN2a hσ.le (norm_nonneg _)
  have h2 : |y| * |y| ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hN1b hN2b (abs_nonneg _) (norm_nonneg _)
  rw [abs_mul_abs_self] at h2
  have hm1 : min (σ * σ) 1 ≤ σ * σ := min_le_left _ _
  have hm2 : min (σ * σ) 1 ≤ 1 := min_le_right _ _
  have hmpos : 0 < min (σ * σ) 1 := lt_min (mul_pos hσ hσ) one_pos
  have hm3 : min (σ * σ) 1 * (y * y) ≤ y * y := mul_le_of_le_one_left (mul_self_nonneg y) hm2
  have hQ : min (σ * σ) 1 * (1 + y ^ 2) / 2 ≤ ‖s‖ * ‖s + 1‖ := by nlinarith
  have hQpos : 0 < min (σ * σ) 1 * (1 + y ^ 2) / 2 := by positivity
  have hX : 0 ≤ 2 * b ^ (σ + 1) := by
    have : 0 < b := by linarith
    positivity
  calc ‖mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) s‖
      ≤ 2 * b ^ (σ + 1) / (‖s‖ * ‖s + 1‖) := hV
    _ ≤ 2 * b ^ (σ + 1) / (min (σ * σ) 1 * (1 + y ^ 2) / 2) :=
        div_le_div_of_nonneg_left hX hQpos hQ
    _ = (4 * b ^ (σ + 1) / min (σ * σ) 1) * (1 + y ^ 2)⁻¹ := by
        have h1y : (1 + y ^ 2) ≠ 0 := by positivity
        have hm0 : min (σ * σ) 1 ≠ 0 := hmpos.ne'
        field_simp
        try ring

/-- La transformée de Mellin de la tente est intégrable sur toute droite verticale `Re s = σ > 0`. -/
theorem verticalIntegrable_mellin_tentFull (σ : ℝ) (hσ : 0 < σ) {a p b : ℝ} (ha : 0 < a)
    (hap : a < p) (hpb : p < b) :
    Complex.VerticalIntegrable (mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ))) σ := by
  unfold Complex.VerticalIntegrable
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  have hne0 : ∀ y : ℝ, ((σ : ℂ) + y * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 : ∀ y : ℝ, ((σ : ℂ) + y * Complex.I) ≠ -1 := fun y h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1' : ∀ y : ℝ, ((σ : ℂ) + y * Complex.I) + 1 ≠ 0 := fun y h =>
    hne1 y (by linear_combination h)
  have hform : (fun y : ℝ => mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ))
      ((σ : ℂ) + y * Complex.I)) = fun y : ℝ => tentNum a p b ((σ : ℂ) + y * Complex.I) /
        (((σ : ℂ) + y * Complex.I) * (((σ : ℂ) + y * Complex.I) + 1)) :=
    funext fun y => mellin_tentFull_eq_div _ ha hap hpb (hne0 y) (hne1 y)
  have hpow : ∀ x : ℝ, 0 < x →
      Continuous (fun y : ℝ => (x : ℂ) ^ (((σ : ℂ) + y * Complex.I) + 1)) := fun x hx =>
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx.ne'))
  have hnum : Continuous fun y : ℝ => tentNum a p b ((σ : ℂ) + y * Complex.I) := by
    unfold tentNum
    exact Continuous.sub (Continuous.div_const (Continuous.add
      (continuous_const.mul (hpow a ha)) (continuous_const.mul (hpow b hb0))) _) (hpow p hp0)
  have hcont : Continuous fun y : ℝ => mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ))
      ((σ : ℂ) + y * Complex.I) := by
    rw [hform]
    exact hnum.div (by fun_prop) (fun y => mul_ne_zero (hne0 y) (hne1' y))
  exact MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul _)
    hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => norm_mellin_tentFull_vertical_le σ y hσ ha hap hpb)

/-- **V2.** Inversion de Mellin de la tente prolongée, sur `Re s = σ > 0`. -/
theorem tentFull_eq_mellinInv (σ : ℝ) (hσ : 0 < σ) (x : ℝ) (hx : 0 < x) {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    mellinInv σ (mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ))) x =
      ((tentFull a p b x : ℝ) : ℂ) :=
  mellinInv_mellin_eq σ (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) hx
    (mellinConvergent_tentFull (σ : ℂ) ha hap hpb) (verticalIntegrable_mellin_tentFull σ hσ ha hap hpb)
    (Complex.continuous_ofReal.comp (tentFull_continuous hap hpb)).continuousAt

end RHClosure

assert_avoids RHClosure.norm_mellin_tentFull_le : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tentFull_eq_mellinInv : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.norm_mellin_tentFull_le : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.tentFull_eq_mellinInv : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.norm_mellin_tentFull_le
#print axioms RHClosure.tentFull_eq_mellinInv
