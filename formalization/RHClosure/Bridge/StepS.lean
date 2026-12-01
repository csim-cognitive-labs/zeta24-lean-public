import Bridge.StepQ

/-!
# E492 (côté zéros) : noyau de Peano d'une puissance, de `t·log t`, et taille du terme d'un zéro dans la tente

Analyse pure (Mathlib seul). Pour `0 < a < p < b` :

* S1 : l'écart à la corde de `t ↦ t^ρ` (`ρ` complexe quelconque) vaut `ρ(ρ−1)` fois les deux intégrales de tente
  `(b−p)·∫_a^p (t−a)·t^{ρ−2} dt + (p−a)·∫_p^b (b−t)·t^{ρ−2} dt`, divisées par `b − a` ;
* S2 : même identité pour `t ↦ t·log t`, avec `(t−a)/t` et `(b−t)/t` ;
* S3 : si `Re ρ ≤ 1`, la norme du terme de `ρ` est au plus `a^{Re ρ − 1}` fois le terme de `t·log t`.

Dans les énoncés, chaque intégrale est entre parenthèses : sans elles, le corps de `∫ … , f + g` absorberait la somme.
Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Dérivée réelle de `t ↦ t^r` pour `t > 0`, sans condition sur `r`. -/
theorem chordgap_hasDerivAt_cpow (r : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (t : ℂ) ^ (r - 1)) t := by
  by_cases hr : r = 0
  · subst hr
    have h := hasDerivAt_const t (1 : ℂ)
    simpa using h
  · exact hasDerivAt_ofReal_cpow_const ht.ne' hr

/-- Primitive de `ρ(ρ−1)(e t + c) t^{ρ−2}`. -/
theorem chordgap_G_deriv (ρ e c : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (e * (y : ℂ) + c) * (ρ * (y : ℂ) ^ (ρ - 1)) - e * (y : ℂ) ^ ρ)
      (ρ * (ρ - 1) * ((e * (t : ℂ) + c) * (t : ℂ) ^ (ρ - 2))) t := by
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    first
      | simpa using (hasDerivAt_id' t).ofReal_comp
      | simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
  have hl : HasDerivAt (fun y : ℝ => e * (y : ℂ) + c) (e * 1) t := (hid.const_mul e).add_const c
  have h1 := chordgap_hasDerivAt_cpow ρ ht
  have h2 := chordgap_hasDerivAt_cpow (ρ - 1) ht
  have h := (hl.mul (h2.const_mul ρ)).sub (h1.const_mul e)
  refine h.congr_deriv ?_
  have e2 : ρ - 1 - 1 = ρ - 2 := by ring
  rw [e2]
  ring

/-- Intégrale de `ρ(ρ−1)(e t + c) t^{ρ−2}` entre deux points strictement positifs. -/
theorem chordgap_int_G (ρ e c : ℂ) (q : ℝ → ℂ) (hq : ∀ t, q t = e * (t : ℂ) + c) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) :
    ρ * (ρ - 1) * ∫ t in u..v, q t * (t : ℂ) ^ (ρ - 2) =
      ((e * (v : ℂ) + c) * (ρ * (v : ℂ) ^ (ρ - 1)) - e * (v : ℂ) ^ ρ) -
      ((e * (u : ℂ) + c) * (ρ * (u : ℂ) ^ (ρ - 1)) - e * (u : ℂ) ^ ρ) := by
  have hpos : ∀ t ∈ Set.uIcc u v, 0 < t := fun t ht => by
    rw [Set.uIcc_of_le huv] at ht
    exact lt_of_lt_of_le hu ht.1
  have hder : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun y : ℝ => (e * (y : ℂ) + c) * (ρ * (y : ℂ) ^ (ρ - 1)) - e * (y : ℂ) ^ ρ)
        (ρ * (ρ - 1) * ((e * (t : ℂ) + c) * (t : ℂ) ^ (ρ - 2))) t :=
    fun t ht => chordgap_G_deriv ρ e c (hpos t ht)
  have hcont : ∀ t ∈ Set.uIcc u v,
      ContinuousAt (fun y : ℝ => ρ * (ρ - 1) * ((e * (y : ℂ) + c) * (y : ℂ) ^ (ρ - 2))) t := by
    intro t ht
    have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (ρ - 2)) t :=
      (chordgap_hasDerivAt_cpow (ρ - 2) (hpos t ht)).continuousAt
    have hlin : ContinuousAt (fun y : ℝ => e * (y : ℂ) + c) t := by
      first
        | fun_prop
        | exact ((continuous_const.mul Complex.continuous_ofReal).add continuous_const).continuousAt
    exact continuousAt_const.mul (hlin.mul h1)
  have hint : IntervalIntegrable
      (fun y : ℝ => ρ * (ρ - 1) * ((e * (y : ℂ) + c) * (y : ℂ) ^ (ρ - 2))) MeasureTheory.volume u v :=
    ContinuousOn.intervalIntegrable (fun t ht => (hcont t ht).continuousWithinAt)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ key
  apply intervalIntegral.integral_congr
  intro t _
  simp only [hq t]

/-- **S1.** Noyau de Peano pour une puissance complexe : écart de corde de `t ↦ t^ρ`. -/
theorem chord_gap_cpow_eq (ρ : ℂ) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    (((b - p : ℝ) : ℂ) * (a : ℂ) ^ ρ + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ ρ) / ((b - a : ℝ) : ℂ) - (p : ℂ) ^ ρ =
      ρ * (ρ - 1) * (((b - p : ℝ) : ℂ) * (∫ t in a..p, ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2)) +
        ((p - a : ℝ) : ℂ) * (∫ t in p..b, ((b - t : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2))) / ((b - a : ℝ) : ℂ) := by
  have hp0 : 0 < p := ha.trans hap
  have hbane : ((b : ℂ) - (a : ℂ)) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (by linarith : a < b).ne')
  have h1 := chordgap_int_G ρ 1 (-(a : ℂ)) (fun t : ℝ => ((t - a : ℝ) : ℂ))
    (fun t => by push_cast; ring) ha hap.le
  have h2 := chordgap_int_G ρ (-1) (b : ℂ) (fun t : ℝ => ((b - t : ℝ) : ℂ))
    (fun t => by push_cast; ring) hp0 hpb.le
  simp only [Complex.ofReal_sub] at h1 h2 ⊢
  have key : ((b : ℂ) - p) * (a : ℂ) ^ ρ + ((p : ℂ) - a) * (b : ℂ) ^ ρ - ((b : ℂ) - a) * (p : ℂ) ^ ρ =
      ρ * (ρ - 1) * (((b : ℂ) - p) * (∫ t in a..p, ((t : ℂ) - (a : ℂ)) * (t : ℂ) ^ (ρ - 2)) +
        ((p : ℂ) - a) * (∫ t in p..b, ((b : ℂ) - (t : ℂ)) * (t : ℂ) ^ (ρ - 2))) := by
    linear_combination (-((b : ℂ) - p)) * h1 + (-((p : ℂ) - a)) * h2
  have e1 : (((b : ℂ) - p) * (a : ℂ) ^ ρ + ((p : ℂ) - a) * (b : ℂ) ^ ρ) / ((b : ℂ) - a) - (p : ℂ) ^ ρ =
      (((b : ℂ) - p) * (a : ℂ) ^ ρ + ((p : ℂ) - a) * (b : ℂ) ^ ρ - ((b : ℂ) - a) * (p : ℂ) ^ ρ) /
        ((b : ℂ) - a) := by
    first
      | (field_simp; ring)
      | field_simp
      | ring
  refine e1.trans ?_
  exact congrArg (fun w => w / ((b : ℂ) - (a : ℂ))) key

/-- Intégrabilité de `t ↦ n t / t` sur un segment contenu dans `]0, ∞[`. -/
theorem chordgap_intg_div (n : ℝ → ℝ) (hn : Continuous n) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    IntervalIntegrable (fun t : ℝ => n t / t) MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h0 : 0 < t := by
    rw [Set.uIcc_of_le huv] at ht
    exact lt_of_lt_of_le hu ht.1
  exact (hn.continuousAt.div continuousAt_id h0.ne').continuousWithinAt

/-- **S2.** Même identité pour `t·log t`. -/
theorem chord_gap_mul_log_eq {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    ((b - p) * (a * Real.log a) + (p - a) * (b * Real.log b)) / (b - a) - p * Real.log p =
      ((b - p) * (∫ t in a..p, (t - a) / t) + (p - a) * (∫ t in p..b, (b - t) / t)) / (b - a) := by
  have hp0 : 0 < p := ha.trans hap
  have hb0 : 0 < b := hp0.trans hpb
  have hba : b - a ≠ 0 := sub_ne_zero.2 (by linarith : a < b).ne'
  have hI1 : (∫ t in a..p, (t - a) / t) =
      ((p - a) * (Real.log p + 1) - p * Real.log p) - ((a - a) * (Real.log a + 1) - a * Real.log a) := by
    have hder : ∀ t ∈ Set.uIcc a p,
        HasDerivAt (fun y : ℝ => (y - a) * (Real.log y + 1) - y * Real.log y) ((t - a) / t) t := by
      intro t ht
      have h0 : 0 < t := by
        rw [Set.uIcc_of_le hap.le] at ht
        exact lt_of_lt_of_le ha ht.1
      have hs := (hasDerivAt_id' t).sub_const a
      have hl := (Real.hasDerivAt_log h0.ne').add_const 1
      have hm := Real.hasDerivAt_mul_log h0.ne'
      refine ((hs.mul hl).sub hm).congr_deriv ?_
      rw [div_eq_mul_inv]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (chordgap_intg_div (fun t => t - a) (by fun_prop) ha hap.le)
  have hI2 : (∫ t in p..b, (b - t) / t) =
      ((b - b) * (Real.log b + 1) + b * Real.log b) - ((b - p) * (Real.log p + 1) + p * Real.log p) := by
    have hder : ∀ t ∈ Set.uIcc p b,
        HasDerivAt (fun y : ℝ => (b - y) * (Real.log y + 1) + y * Real.log y) ((b - t) / t) t := by
      intro t ht
      have h0 : 0 < t := by
        rw [Set.uIcc_of_le hpb.le] at ht
        exact lt_of_lt_of_le hp0 ht.1
      have hs := (hasDerivAt_id' t).const_sub b
      have hl := (Real.hasDerivAt_log h0.ne').add_const 1
      have hm := Real.hasDerivAt_mul_log h0.ne'
      refine ((hs.mul hl).add hm).congr_deriv ?_
      rw [div_eq_mul_inv]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (chordgap_intg_div (fun t => b - t) (by fun_prop) hp0 hpb.le)
  rw [hI1, hI2]
  first
    | (field_simp; ring)
    | field_simp

/-- Borne ponctuelle : pour `t ≥ a > 0`, `‖s·t^{ρ−2}‖ ≤ a^{Re ρ − 1}·(s/t)`, `s ≥ 0`, `Re ρ ≤ 1`. -/
theorem chordgap_pt_bound (ρ : ℂ) (hρ : ρ.re ≤ 1) {a t s : ℝ} (ha : 0 < a) (hat : a ≤ t) (hs : 0 ≤ s) :
    ‖(s : ℂ) * (t : ℂ) ^ (ρ - 2)‖ ≤ a ^ (ρ.re - 1) * (s / t) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have h1 : (ρ - 2).re = ρ.re - 1 - 1 := by
    first
      | (simp; ring)
      | simp
      | (norm_num; ring)
  rw [h1, Real.rpow_sub_one ht.ne']
  have h2 : t ^ (ρ.re - 1) ≤ a ^ (ρ.re - 1) := Real.rpow_le_rpow_of_nonpos ha hat (by linarith)
  calc s * (t ^ (ρ.re - 1) / t) = (s / t) * t ^ (ρ.re - 1) := by ring
    _ ≤ (s / t) * a ^ (ρ.re - 1) := mul_le_mul_of_nonneg_left h2 (div_nonneg hs ht.le)
    _ = a ^ (ρ.re - 1) * (s / t) := by ring

/-- **S3.** Taille du terme d'un zéro dans la tente. -/
theorem tent_cpow_norm_le (ρ : ℂ) (hρ : ρ.re ≤ 1) {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    ‖((b - p : ℝ) : ℂ) * (∫ t in a..p, ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2)) +
        ((p - a : ℝ) : ℂ) * (∫ t in p..b, ((b - t : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2))‖ ≤
      a ^ (ρ.re - 1) * ((b - p) * (∫ t in a..p, (t - a) / t) + (p - a) * (∫ t in p..b, (b - t) / t)) := by
  have hp0 : 0 < p := ha.trans hap
  have hnorm : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hJ1 : ‖∫ t in a..p, ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2)‖ ≤
      ∫ t in a..p, a ^ (ρ.re - 1) * ((t - a) / t) :=
    intervalIntegral.norm_integral_le_of_norm_le hap.le
      (MeasureTheory.ae_of_all _ fun t ht =>
        chordgap_pt_bound ρ hρ ha ht.1.le (sub_nonneg.2 ht.1.le))
      ((chordgap_intg_div (fun t => t - a) (by fun_prop) ha hap.le).const_mul (a ^ (ρ.re - 1)))
  have hJ2 : ‖∫ t in p..b, ((b - t : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2)‖ ≤
      ∫ t in p..b, a ^ (ρ.re - 1) * ((b - t) / t) :=
    intervalIntegral.norm_integral_le_of_norm_le hpb.le
      (MeasureTheory.ae_of_all _ fun t ht =>
        chordgap_pt_bound ρ hρ ha (hap.le.trans ht.1.le) (sub_nonneg.2 ht.2))
      ((chordgap_intg_div (fun t => b - t) (by fun_prop) hp0 hpb.le).const_mul (a ^ (ρ.re - 1)))
  rw [intervalIntegral.integral_const_mul] at hJ1 hJ2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hnorm (b - p) (by linarith), hnorm (p - a) (by linarith)]
  have m1 := mul_le_mul_of_nonneg_left hJ1 (sub_nonneg.2 hpb.le)
  have m2 := mul_le_mul_of_nonneg_left hJ2 (sub_nonneg.2 hap.le)
  first
    | linarith
    | nlinarith [m1, m2]

end RHClosure

assert_avoids RHClosure.chord_gap_cpow_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_mul_log_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tent_cpow_norm_le : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_cpow_eq : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.chord_gap_mul_log_eq : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.tent_cpow_norm_le : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.chord_gap_cpow_eq
#print axioms RHClosure.chord_gap_mul_log_eq
#print axioms RHClosure.tent_cpow_norm_le
