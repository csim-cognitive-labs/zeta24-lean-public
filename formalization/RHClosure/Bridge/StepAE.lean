import Bridge.StepAB

/-!
E496 : sur un intervalle sans poids, la valeur médiane dépasse la corde d'une quantité fixée par l'intervalle ;
ce qu'un plancher aux extrémités donnerait sur les écarts (pré-enregistrement
`RHV6Fresh/PREENREGISTREMENT_E496_Q475_CHAINE_A_REBOURS_DU_THEOREME_TERMINAL_20261202.md`, addendum).
`lambdaClass`, `primeError` : paquet externe GRH (Levent Alpöge avec Claude, Apache 2.0).
AE4 est conditionnel à deux planchers non démontrés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AE1.** Sur un intervalle sans poids, l'écart de corde est l'opposé du terme logarithmique. -/
theorem chord_gap_of_weight_free (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) {a x b : ℝ}
    (ha : 0 < a) (hax : a < x) (hxb : x < b) (hbA : b ≤ A)
    (hfree : ∀ ν : ℕ, a < ν → (ν : ℝ) < b → lambdaClass d M ν = 0) :
    ((b - x) * (a * primeError d M a) + (x - a) * (b * primeError d M b)) / (b - a) -
        x * primeError d M x =
      -((((b - x) * (∫ t in a..x, (t - a) / t) + (x - a) * (∫ t in x..b, (b - t) / t)) / (b - a)) /
        (Nat.totient M : ℝ)) := by
  have key := chord_gap_mul_primeError_eq d M A ha hax hxb hbA
  have hz : ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
      lambdaClass d M ν * (tentKernel a x b ν / ν) = 0 :=
    Finset.sum_eq_zero (fun ν hν => by
      have h := (Finset.mem_filter.1 hν).2
      rw [hfree ν h.1 h.2, zero_mul])
  rw [key, hz]
  ring

theorem tent_aux_int1 (a x b : ℝ) (hb : 0 < b) :
    ∫ t in a..x, (t - a) / b = (x - a) ^ 2 / (2 * b) := by
  have hder : ∀ t ∈ Set.uIcc a x,
      HasDerivAt (fun y : ℝ => (y - a) ^ 2 / (2 * b)) ((t - a) / b) t := by
    intro t _
    have h := (((hasDerivAt_id' t).sub_const a).pow 2).div_const (2 * b)
    refine h.congr_deriv ?_
    first
      | (norm_num; done)
      | (norm_num; field_simp; ring)
      | (norm_num; field_simp)
      | (norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem tent_aux_int2 (x b : ℝ) (hb : 0 < b) :
    ∫ t in x..b, (b - t) / b = (b - x) ^ 2 / (2 * b) := by
  have hder : ∀ t ∈ Set.uIcc x b,
      HasDerivAt (fun y : ℝ => -((b - y) ^ 2 / (2 * b))) ((b - t) / b) t := by
    intro t _
    have h := ((((hasDerivAt_id' t).const_sub b).pow 2).div_const (2 * b)).neg
    refine h.congr_deriv ?_
    first
      | (norm_num; done)
      | (norm_num; field_simp; ring)
      | (norm_num; field_simp)
      | (norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- **AE2.** Minoration de l'intégrale logarithmique de la tente par la corde fixée par l'intervalle. -/
theorem tent_log_integral_ge {a x b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    (b - x) * (x - a) / (2 * b) ≤
      ((b - x) * (∫ t in a..x, (t - a) / t) + (x - a) * (∫ t in x..b, (b - t) / t)) / (b - a) := by
  have hb : 0 < b := by linarith
  have hx : 0 < x := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : (x - a) ^ 2 / (2 * b) ≤ ∫ t in a..x, (t - a) / t := by
    rw [← tent_aux_int1 a x b hb]
    refine intervalIntegral.integral_mono_on hax.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (chordgap_intg_div (fun t => t - a) (by fun_prop) ha hax.le) ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have htb : t ≤ b := ht.2.trans (hxb.le)
    show (t - a) / b ≤ (t - a) / t
    rw [div_le_div_iff₀ hb ht0]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 htb)]
  have h2 : (b - x) ^ 2 / (2 * b) ≤ ∫ t in x..b, (b - t) / t := by
    rw [← tent_aux_int2 x b hb]
    refine intervalIntegral.integral_mono_on hxb.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (chordgap_intg_div (fun t => b - t) (by fun_prop) hx hxb.le) ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    show (b - t) / b ≤ (b - t) / t
    rw [div_le_div_iff₀ hb ht0]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ht.2), mul_nonneg (sub_nonneg.2 ht.2) ht0.le]
  rw [le_div_iff₀ hba]
  have e : (b - x) * (x - a) / (2 * b) * (b - a) =
      (b - x) * ((x - a) ^ 2 / (2 * b)) + (x - a) * ((b - x) ^ 2 / (2 * b)) := by
    field_simp
    ring
  rw [e]
  have m1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hxb.le)
  have m2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hax.le)
  linarith

/-- **AE3.** Sur un intervalle sans poids, la valeur médiane dépasse la corde d'une quantité fixée
par l'intervalle. -/
theorem middle_value_above_chord_of_weight_free (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ)
    {a x b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) (hbA : b ≤ A)
    (hfree : ∀ ν : ℕ, a < ν → (ν : ℝ) < b → lambdaClass d M ν = 0) :
    (b - x) * (x - a) / (2 * b * (Nat.totient M : ℝ)) ≤
      x * primeError d M x -
        ((b - x) * (a * primeError d M a) + (x - a) * (b * primeError d M b)) / (b - a) := by
  have h1 := chord_gap_of_weight_free d M A ha hax hxb hbA hfree
  have h2 := tent_log_integral_ge ha hax hxb
  have hφ : (0 : ℝ) < (Nat.totient M : ℝ) :=
    Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M)))
  have h3 := div_le_div_of_nonneg_right h2 hφ.le
  have h4 : (b - x) * (x - a) / (2 * b * (Nat.totient M : ℝ)) =
      (b - x) * (x - a) / (2 * b) / (Nat.totient M : ℝ) := by rw [div_div]
  rw [h4]
  linarith

/-- **AE4.** Conditionnel : les deux planchers `hFa`, `hFb` ne sont pas démontrés. Avec un plafond `Ux`
en `x`, le produit des deux demi-écarts est borné par les planchers et le plafond. -/
theorem gap_product_le_of_floors_and_ceiling (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ)
    {a x b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) (hbA : b ≤ A)
    (hfree : ∀ ν : ℕ, a < ν → (ν : ℝ) < b → lambdaClass d M ν = 0)
    {Fa Fb Ux : ℝ} (hFa : -Fa ≤ primeError d M a) (hFb : -Fb ≤ primeError d M b)
    (hUx : primeError d M x ≤ Ux) :
    (b - x) * (x - a) / (2 * b * (Nat.totient M : ℝ)) ≤
      x * Ux + ((b - x) * (a * Fa) + (x - a) * (b * Fb)) / (b - a) := by
  have h3 := middle_value_above_chord_of_weight_free d M A ha hax hxb hbA hfree
  have hb : 0 < b := by linarith
  have hx : 0 < x := by linarith
  have hba : 0 < b - a := by linarith
  have hxU : x * primeError d M x ≤ x * Ux := mul_le_mul_of_nonneg_left hUx hx.le
  have m1 : (b - x) * (a * (-Fa)) ≤ (b - x) * (a * primeError d M a) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFa ha.le) (sub_nonneg.2 hxb.le)
  have m2 : (x - a) * (b * (-Fb)) ≤ (x - a) * (b * primeError d M b) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFb hb.le) (sub_nonneg.2 hax.le)
  have h5 := div_le_div_of_nonneg_right (add_le_add m1 m2) hba.le
  have e : ((b - x) * (a * (-Fa)) + (x - a) * (b * (-Fb))) / (b - a) =
      -(((b - x) * (a * Fa) + (x - a) * (b * Fb)) / (b - a)) := by ring
  rw [e] at h5
  linarith

end RHClosure

assert_avoids RHClosure.chord_gap_of_weight_free : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tent_log_integral_ge : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.middle_value_above_chord_of_weight_free : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.gap_product_le_of_floors_and_ceiling : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.chord_gap_of_weight_free
#print axioms RHClosure.tent_log_integral_ge
#print axioms RHClosure.middle_value_above_chord_of_weight_free
#print axioms RHClosure.gap_product_le_of_floors_and_ceiling
