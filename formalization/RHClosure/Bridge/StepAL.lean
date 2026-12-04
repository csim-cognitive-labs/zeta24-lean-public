import Bridge.StepAK

/-!
# E500 (AL) : nos propres preuves du transfert de Laplace du reste `primeError`, de sa réalité en `s = 1` et de son résidu

Les définitions `primeError`, `lambdaSum`, `lambdaClass`, `logDerivMean`, `entireL`, `quadTwist` sont de
Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0). L'énoncé redémontré ici est le contenu de leur
lemme `isPolar_primeError` ; les preuves sont les nôtres, sur Mathlib et sur notre `StepAK` ; la méthode est
la leur (transformée de Mellin/Laplace des sommes partielles, orthogonalité des caractères, dérivée
logarithmique).

Seuls les petits lemmes élémentaires externes déclarés admissibles sont utilisés : `lambdaClass_nonneg_and_abs_le`,
`abs_lambdaSum_exp_le`, `quadTwist_apply`, `quadTwist_ne_one`, `chiK_eq_legendreSym`. Ni `isPolar_primeError`, ni
`IsPolar.landau`, ni `LSeriesHasSum_mul_vonMangoldt`, ni les autres théorèmes externes ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Copie propre de `LSeries_lambdaClass_eq` (E493) : la même preuve, avec notre `own_LSeriesHasSum_twist_vonMangoldt`
à la place de l'appel externe. -/
theorem own_LSeries_lambdaClass_eq (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s =
      logDerivMean d M s + s / ((s - 1) * (Nat.totient M : ℂ)) := by
  have hd2 : d ≠ 2 := by omega
  have hq1 : ∀ ξ : DirichletCharacter ℂ M, quadTwist ξ d ≠ 1 :=
    fun ξ => quadTwist_ne_one ξ d hd2 h
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  -- valeurs de la torsion quadratique aux entiers
  have hq : ∀ (ξ : DirichletCharacter ℂ M) (n : ℕ),
      quadTwist ξ d (n : ZMod (M * d)) = ξ (n : ZMod M) * ((chiK d n : ℤ) : ℂ) := by
    intro ξ n
    have h' := quadTwist_apply ξ d (n : ℤ)
    push_cast at h'
    rw [h', chiK_eq_legendreSym]
  -- identité par terme
  have key : ∀ n : ℕ, (Nat.totient M : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ M,
      (ξ (n : ZMod M) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
        quadTwist ξ d (n : ZMod (M * d)) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) =
      ((lambdaClass d M n : ℝ) : ℂ) := by
    intro n
    have hres := ArithmeticFunction.vonMangoldt.residueClass_apply (q := M) (a := 1) isUnit_one n
    have hl : ((lambdaClass d M n : ℝ) : ℂ) = (Nat.totient M : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ M,
          χ (1 : ZMod M)⁻¹ * χ (n : ZMod M) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
        (1 - ((chiK d n : ℤ) : ℂ)) := by
      unfold lambdaClass
      rw [Complex.ofReal_mul, hres, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_intCast]
    have hsumeq : ∑ ξ : DirichletCharacter ℂ M,
        (ξ (n : ZMod M) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
          quadTwist ξ d (n : ZMod (M * d)) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) =
        (∑ χ : DirichletCharacter ℂ M,
          χ (1 : ZMod M)⁻¹ * χ (n : ZMod M) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
          (1 - ((chiK d n : ℤ) : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [hq ξ n, ZMod.inv_one, MulChar.map_one]
      ring
    rw [hsumeq, hl]
    ring
  -- série de Dirichlet terme à terme
  have hξ := fun ξ : DirichletCharacter ℂ M =>
    (own_LSeriesHasSum_twist_vonMangoldt ξ hs).sub
      (own_LSeriesHasSum_twist_vonMangoldt (quadTwist ξ d) hs)
  have hsum := (LSeriesHasSum.sum (S := Finset.univ) (fun ξ _ => hξ ξ)).smul
    ((Nat.totient M : ℂ)⁻¹)
  have h2 := (LSeriesHasSum_congr (g := fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) s _
    (fun {n} _ => by
      simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
      exact key n)).1 hsum
  refine h2.LSeries_eq.trans ?_
  -- algèbre sur les valeurs
  have hsum1 : ∑ ξ : DirichletCharacter ℂ M, (if ξ = 1 then (1 : ℂ) else 0) = 1 := by simp
  have hfun : ∀ ξ : DirichletCharacter ℂ M,
      ((if ξ = 1 then (1 : ℂ) else 0) / (s - 1) - logDeriv (entireL ξ) s) -
        ((if quadTwist ξ d = 1 then (1 : ℂ) else 0) / (s - 1) -
          logDeriv (entireL (quadTwist ξ d)) s) =
      (if ξ = 1 then (1 : ℂ) else 0) / (s - 1) +
        (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (entireL ξ) s) := by
    intro ξ
    rw [if_neg (hq1 ξ)]
    ring
  have hsplit : s / ((s - 1) * (Nat.totient M : ℂ)) = s * (s - 1)⁻¹ * (Nat.totient M : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  unfold logDerivMean
  rw [hsplit]
  rw [Finset.sum_congr rfl (fun ξ _ => hfun ξ), Finset.sum_add_distrib, ← Finset.sum_div, hsum1]
  linear_combination (-(Nat.totient M : ℂ)⁻¹) * mul_inv_cancel₀ hs1

open Topology MeasureTheory

/-! ## AL1 : borne exponentielle et mesurabilité de `v ↦ primeError (e^v)` -/

/-- **AL1 (mesurabilité).** `v ↦ primeError d M (e^v)` est mesurable. -/
theorem own_measurable_primeError_exp (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] :
    Measurable (fun v : ℝ ↦ primeError d M (Real.exp v)) := by
  first
    | fun_prop [primeError, lambdaSum]
    | (unfold primeError lambdaSum; fun_prop)
    | measurability

/-- **AL1.** `|primeError d M (e^v)| ≤ C e^v` pour `v ≥ 0`, avec `C = |κ| + 5`. -/
theorem own_abs_primeError_exp_le (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] :
    ∃ C : ℝ, ∀ v : ℝ, 0 ≤ v → |primeError d M (Real.exp v)| ≤ C * Real.exp v := by
  refine ⟨|(logDerivMean d M 1).re| + 5, fun v hv => ?_⟩
  have h0 := abs_lambdaSum_exp_le d M 0 v
  have h1 := abs_lambdaSum_exp_le d M 1 v
  have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hv1 : v + 1 ≤ Real.exp v := Real.add_one_le_exp v
  have hlog : |Real.log (Real.exp v) / (Nat.totient M : ℝ)| ≤ Real.exp v := by
    rw [Real.log_exp, abs_of_nonneg (div_nonneg hv (by linarith : (0 : ℝ) ≤ (Nat.totient M : ℝ)))]
    have : v / (Nat.totient M : ℝ) ≤ v := div_le_self hv hφ
    linarith
  have hκ : |(logDerivMean d M 1).re| ≤ |(logDerivMean d M 1).re| * Real.exp v := by
    have h1e : 1 ≤ Real.exp v := by linarith
    nlinarith [abs_nonneg (logDerivMean d M 1).re]
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 hlog
  have a3 := neg_abs_le (logDerivMean d M 1).re
  have a4 := le_abs_self (logDerivMean d M 1).re
  unfold primeError
  rw [abs_le]
  constructor
  · first
      | linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3, a4, hκ, hv1]
      | nlinarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3, a4, hκ, hv1]
  · first
      | linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3, a4, hκ, hv1]
      | nlinarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3, a4, hκ, hv1]

/-! ## Lemmes d'intégration -/

/-- Intégrabilité de `v ↦ h(v) e^{(1-s)v}` sur `]0, ∞[` si `|h(v)| ≤ C e^v` et `re s > 2`. -/
theorem own_integrableOn_laplace {s : ℂ} (hs : 2 < s.re) (h : ℝ → ℝ) (hm : Measurable h) (C : ℝ)
    (hb : ∀ v : ℝ, 0 ≤ v → |h v| ≤ C * Real.exp v) :
    IntegrableOn (fun v : ℝ ↦ ((h v : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) (Set.Ioi 0) := by
  have hint : IntegrableOn (fun v : ℝ ↦ Real.exp ((2 - s.re) * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hint.const_mul C).mono' ?_ ?_
  · first
      | exact ((Complex.continuous_ofReal.measurable.comp hm).mul
          (Continuous.measurable
            (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp ((1 - s) * (v : ℂ))))).aestronglyMeasurable
      | fun_prop
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hv0 : 0 < v := hv
    show ‖((h v : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))‖ ≤ C * Real.exp ((2 - s.re) * v)
    have hre : ((1 - s) * (v : ℂ)).re = (1 - s.re) * v := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
    have h1 := hb v hv0.le
    have h2 : Real.exp ((2 - s.re) * v) = Real.exp v * Real.exp ((1 - s.re) * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    calc |h v| * Real.exp ((1 - s.re) * v) ≤ (C * Real.exp v) * Real.exp ((1 - s.re) * v) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C * (Real.exp v * Real.exp ((1 - s.re) * v)) := by ring

/-- Intégrale d'une combinaison de quatre fonctions intégrables sur `]0, ∞[`. -/
theorem own_integral_four (A B C D : ℝ → ℂ) (a b : ℂ)
    (hA : IntegrableOn A (Set.Ioi 0)) (hB : IntegrableOn B (Set.Ioi 0))
    (hC : IntegrableOn C (Set.Ioi 0)) (hD : IntegrableOn D (Set.Ioi 0)) :
    ∫ v in Set.Ioi (0 : ℝ), (A v - B v - a * C v - b * D v) =
      (∫ v in Set.Ioi (0 : ℝ), A v) - (∫ v in Set.Ioi (0 : ℝ), B v) -
        a * (∫ v in Set.Ioi (0 : ℝ), C v) - b * ∫ v in Set.Ioi (0 : ℝ), D v := by
  have h1 : IntegrableOn (fun v ↦ A v - B v) (Set.Ioi 0) := hA.sub hB
  have h2 : IntegrableOn (fun v ↦ a * C v) (Set.Ioi 0) := hC.const_mul a
  have h3 : IntegrableOn (fun v ↦ A v - B v - a * C v) (Set.Ioi 0) := h1.sub h2
  have h4 : IntegrableOn (fun v ↦ b * D v) (Set.Ioi 0) := hD.const_mul b
  rw [integral_sub h3 h4, integral_sub h1 h2, integral_sub hA hB, integral_const_mul,
    integral_const_mul]

/-- `∫₀^∞ e^{(1-s)v} dv = 1/(s-1)` pour `re s > 2`. -/
theorem own_integral_exp_neg (s : ℂ) (hs : 2 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp ((1 - s) * (v : ℂ)) = 1 / (s - 1) := by
  have hre : (1 - s).re < 0 := by
    simp
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hs1' : 1 - s ≠ 0 := by
    intro h0
    apply hs1
    linear_combination (-1 : ℂ) * h0
  rw [integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have e : (1 : ℂ) - s = -(s - 1) := by ring
  first
    | (rw [e, div_neg, neg_div, neg_neg])
    | (field_simp; done)
    | (field_simp; ring)

/-- `∫₀^∞ v e^{a v} dv = 1/a²` pour `re a < 0` (intégrabilité donnée). -/
theorem own_integral_id_mul_exp_aux (a : ℂ) (ha : a.re < 0)
    (hint : IntegrableOn (fun v : ℝ ↦ (v : ℂ) * Complex.exp (a * (v : ℂ))) (Set.Ioi 0)) :
    ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) * Complex.exp (a * (v : ℂ)) = 1 / a ^ 2 := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha
    simp at ha
  have hci : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun v : ℝ ↦ ((v : ℂ) / a - 1 / a ^ 2) * Complex.exp (a * (v : ℂ)))
        ((x : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have hv : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ)))
        (Complex.exp (a * (x : ℂ)) * (a * 1)) x := (hv.const_mul a).cexp
    have hl : HasDerivAt (fun y : ℝ ↦ (y : ℂ) / a - 1 / a ^ 2) (1 / a) x :=
      (hv.div_const a).sub_const (1 / a ^ 2)
    refine (hl.mul he).congr_deriv ?_
    linear_combination ((x : ℂ) * Complex.exp (a * (x : ℂ)) -
      a⁻¹ * Complex.exp (a * (x : ℂ))) * hci
  have hT0 : Tendsto (fun v : ℝ ↦ Complex.exp (a * (v : ℂ))) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    have h1 : Tendsto (fun v : ℝ ↦ a.re * v) atTop atBot := tendsto_id.const_mul_atTop_of_neg ha
    refine h1.congr (fun v => ?_)
    first
      | (simp; done)
      | (simp; ring)
  have hT1 : Tendsto (fun v : ℝ ↦ (v : ℂ) * Complex.exp (a * (v : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-a.re) (neg_pos.2 ha)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    show v ^ (1 : ℝ) * Real.exp (-(-a.re) * v) = ‖(v : ℂ) * Complex.exp (a * (v : ℂ))‖
    have hre : (a * (v : ℂ)).re = a.re * v := by simp
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hv, hre, Real.rpow_one,
      neg_neg]
  have hTF : Tendsto (fun v : ℝ ↦ ((v : ℂ) / a - 1 / a ^ 2) * Complex.exp (a * (v : ℂ)))
      atTop (𝓝 (1 / a * 0 - 1 / a ^ 2 * 0)) := by
    have h := (hT1.const_mul (1 / a)).sub (hT0.const_mul (1 / a ^ 2))
    refine Tendsto.congr (fun v => ?_) h
    ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hTF
  refine key.trans ?_
  first
    | (simp; done)
    | (simp; ring)
    | (norm_num; done)

/-- `∫₀^∞ v e^{(1-s)v} dv = 1/(s-1)²` pour `re s > 2`. -/
theorem own_integral_id_mul_exp (s : ℂ) (hs : 2 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) = 1 / (s - 1) ^ 2 := by
  have hint := own_integrableOn_laplace hs (fun v : ℝ ↦ v) measurable_id 1 (fun v hv => by
    show |v| ≤ 1 * Real.exp v
    rw [abs_of_nonneg hv, one_mul]
    linarith [Real.add_one_le_exp v])
  have hre : (1 - s).re < 0 := by
    simp
    linarith
  have h := own_integral_id_mul_exp_aux (1 - s) hre hint
  rw [h]
  have e : (1 - s) ^ 2 = (s - 1) ^ 2 := by ring
  rw [e]

/-! ## AL2 : transformée de Laplace de `primeError` -/

/-- Transformée de Laplace de la somme pondérée : `(s + r - 1) ∫₀^∞ λSum_r(e^v) e^{(1-s)v} dv = L(λ, s)`
pour `re s > 2` (substitution `t = e^v`, `LSeries_eq_mul_integral'`). -/
theorem own_laplace_lambdaSum (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (r : ℕ) {s : ℂ}
    (hs : 2 < s.re) :
    (s + (r : ℂ) - 1) * ∫ v in Set.Ioi (0 : ℝ),
        ((lambdaSum d M r (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s := by
  obtain ⟨f, hfk⟩ : ∃ f : ℕ → ℂ, ∀ k : ℕ,
      f k = (((lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r : ℝ)) : ℂ) :=
    ⟨fun k => (((lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r : ℝ)) : ℂ), fun k => rfl⟩
  -- borne O(n^{1+r}) des sommes partielles
  have hO : Asymptotics.IsBigO atTop (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖f k‖)
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + (r : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    show ‖∑ k ∈ Finset.Icc 1 n, ‖f k‖‖ ≤ 2 * ‖(n : ℝ) ^ (1 + (r : ℝ))‖
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hterm : ∀ k ∈ Finset.Icc 1 n, ‖f k‖ ≤ 2 * (n : ℝ) ^ r := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      have hkn : (k : ℝ) ≤ n := Nat.cast_le.2 hk.2
      obtain ⟨hl0, hl1⟩ := lambdaClass_nonneg_and_abs_le d M k
      have hl2 : lambdaClass d M k ≤ 2 * (k : ℝ) := (le_abs_self _).trans hl1
      have hq : lambdaClass d M k / (k : ℝ) ≤ 2 := (div_le_iff₀ hkpos).2 hl2
      have hq0 : 0 ≤ lambdaClass d M k / (k : ℝ) := div_nonneg hl0 hkpos.le
      have hpw : (k : ℝ) ^ r ≤ (n : ℝ) ^ r := pow_le_pow_left₀ hkpos.le hkn r
      have hpk : 0 ≤ (k : ℝ) ^ r := pow_nonneg hkpos.le r
      rw [hfk k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq0 hpk)]
      calc lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r ≤ 2 * (k : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hq hpk
        _ ≤ 2 * (n : ℝ) ^ r := by linarith
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, ‖f k‖ ≤ (n : ℝ) * (2 * (n : ℝ) ^ r) := by
      calc ∑ k ∈ Finset.Icc 1 n, ‖f k‖ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * (n : ℝ) ^ r :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) * (2 * (n : ℝ) ^ r) := by
            first
              | (simp; done)
              | (rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
              | (rw [Finset.sum_const, Nat.card_Icc]; simp)
    have hn1 : ‖∑ k ∈ Finset.Icc 1 n, ‖f k‖‖ = ∑ k ∈ Finset.Icc 1 n, ‖f k‖ :=
      Real.norm_of_nonneg (Finset.sum_nonneg (fun k _ => norm_nonneg (f k)))
    have hn2 : ‖(n : ℝ) ^ (1 + (r : ℝ))‖ = (n : ℝ) * (n : ℝ) ^ r := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _), Real.rpow_add hnpos, Real.rpow_one,
        Real.rpow_natCast]
    rw [hn1, hn2]
    linarith
  have hr0 : (0 : ℝ) ≤ 1 + (r : ℝ) := by positivity
  have hre : (s + (r : ℂ) - 1).re = s.re + r - 1 := by simp
  have hSre : 1 + (r : ℝ) < (s + (r : ℂ) - 1).re := by
    rw [hre]
    linarith
  have hLS := LSeries_eq_mul_integral' f (r := 1 + (r : ℝ)) hr0 hSre hO
  -- égalité terme à terme des séries
  have hterm : ∀ n : ℕ, LSeries.term f (s + (r : ℂ) - 1) n =
      LSeries.term (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s n := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hfk n]
      have a1 : (n : ℂ) ^ (s + (r : ℂ) - 1 + 1) =
          (n : ℂ) ^ (s + (r : ℂ) - 1) * (n : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hn0
      have a3 : (n : ℂ) ^ (s + (r : ℂ)) = (n : ℂ) ^ s * (n : ℂ) ^ (r : ℂ) :=
        Complex.cpow_add _ _ hn0
      have a2 : s + (r : ℂ) - 1 + 1 = s + (r : ℂ) := by ring
      rw [Complex.cpow_one, a2] at a1
      rw [Complex.cpow_natCast] at a3
      have e1 : (n : ℂ) ^ (s + (r : ℂ) - 1) * (n : ℂ) = (n : ℂ) ^ s * (n : ℂ) ^ r := by
        rw [← a1, a3]
      have hQ : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hn0)
      have hP' : (n : ℂ) ^ (s + (r : ℂ) - 1) = (n : ℂ) ^ s * (n : ℂ) ^ r / (n : ℂ) := by
        rw [eq_div_iff hn0]
        exact e1
      have hnr : (n : ℂ) ^ r ≠ 0 := pow_ne_zero r hn0
      rw [hP']
      push_cast
      first
        | (field_simp; done)
        | (field_simp; ring)
  have hLSeq : LSeries f (s + (r : ℂ) - 1) =
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s := by
    first
      | exact tsum_congr hterm
      | (unfold LSeries; exact tsum_congr hterm)
  -- la fonction à intégrer et la substitution `t = e^v`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t : ℝ ↦
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + (r : ℂ) - 1 + 1)) := ⟨_, rfl⟩
  have hLS' : LSeries f (s + (r : ℂ) - 1) =
      (s + (r : ℂ) - 1) * ∫ t in Set.Ioi (1 : ℝ), g t := by
    subst hg
    exact hLS
  have hpt : ∀ v : ℝ, ((lambdaSum d M r (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      Real.exp v • g (Real.exp v) := by
    intro v
    have hy0 : (0 : ℝ) < Real.exp v := Real.exp_pos v
    have hyne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
    have hyr0 : (Real.exp v) ^ r ≠ 0 := pow_ne_zero r hy0.ne'
    have hsumR : ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r =
        lambdaSum d M r (Real.exp v) * (Real.exp v) ^ r := by
      unfold lambdaSum
      first
        | (rw [div_mul_eq_mul_div, mul_div_assoc, div_self hyr0, mul_one])
        | (field_simp; done)
        | exact (div_mul_cancel₀ _ hyr0).symm
    have hsumC : ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, f k =
        ((lambdaSum d M r (Real.exp v) : ℝ) : ℂ) * ((Real.exp v : ℝ) : ℂ) ^ r := by
      simp only [hfk]
      rw [← Complex.ofReal_sum, hsumR]
      first
        | (rw [Complex.ofReal_mul, Complex.ofReal_pow])
        | (push_cast; ring)
        | push_cast
    have hl : Complex.log ((Real.exp v : ℝ) : ℂ) = (v : ℂ) := by
      rw [← Complex.ofReal_log hy0.le, Real.log_exp]
    have hy1 : ((Real.exp v : ℝ) : ℂ) = Complex.exp (v : ℂ) := Complex.ofReal_exp v
    have hyr : ((Real.exp v : ℝ) : ℂ) ^ r = Complex.exp ((r : ℂ) * (v : ℂ)) := by
      rw [hy1, ← Complex.exp_nat_mul]
    have hyc : ((Real.exp v : ℝ) : ℂ) ^ (-(s + (r : ℂ) - 1 + 1)) =
        Complex.exp ((v : ℂ) * (-(s + (r : ℂ) - 1 + 1))) := by
      rw [Complex.cpow_def_of_ne_zero hyne, hl]
    have hexp : Complex.exp (v : ℂ) * Complex.exp ((r : ℂ) * (v : ℂ)) *
        Complex.exp ((v : ℂ) * (-(s + (r : ℂ) - 1 + 1))) = Complex.exp ((1 - s) * (v : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [hg]
    show _ = Real.exp v • ((∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, f k) *
      ((Real.exp v : ℝ) : ℂ) ^ (-(s + (r : ℂ) - 1 + 1)))
    rw [Complex.real_smul, hsumC, hyc, hyr, hy1]
    linear_combination (-(((lambdaSum d M r (Real.exp v) : ℝ) : ℂ))) * hexp
  have hI : ∫ v in Set.Ioi (0 : ℝ),
        ((lambdaSum d M r (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      ∫ t in Set.Ioi (1 : ℝ), g t := by
    calc ∫ v in Set.Ioi (0 : ℝ),
          ((lambdaSum d M r (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))
        = ∫ v in Set.Ioi (0 : ℝ), Real.exp v • g (Real.exp v) :=
          setIntegral_congr_fun measurableSet_Ioi (fun v _ => hpt v)
      _ = ∫ t in Set.Ioi (Real.exp 0), g t := integral_comp_exp_Ioi g 0
      _ = ∫ t in Set.Ioi (1 : ℝ), g t := by rw [Real.exp_zero]
  rw [hI, ← hLS', hLSeq]

/-- **AL2.** Transformée de Laplace du reste : pour `re s > 2`,
`∫₀^∞ primeError(e^v) e^{(1-s)v} dv = (logDerivMean(s)/s - Re logDerivMean(1)) / (s - 1)`. -/
theorem own_laplace_primeError (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ), ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      (logDerivMean d M s / s - ((logDerivMean d M 1).re : ℂ)) / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  have hφ : (Nat.totient M : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
  have hD := own_LSeries_lambdaClass_eq d M hd h s (by linarith)
  have hI0 : (s - 1) * ∫ v in Set.Ioi (0 : ℝ),
      ((lambdaSum d M 0 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s := by
    have := own_laplace_lambdaSum d M 0 hs
    rw [Nat.cast_zero, show s + 0 - 1 = s - 1 by ring] at this
    exact this
  have hI1 : s * ∫ v in Set.Ioi (0 : ℝ),
      ((lambdaSum d M 1 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s := by
    have := own_laplace_lambdaSum d M 1 hs
    rw [Nat.cast_one, show s + 1 - 1 = s by ring] at this
    exact this
  -- intégrabilité des quatre pièces
  have hmA0 : Measurable (fun v : ℝ ↦ lambdaSum d M 0 (Real.exp v)) := by
    first
      | fun_prop [lambdaSum]
      | (unfold lambdaSum; fun_prop)
      | measurability
  have hmA1 : Measurable (fun v : ℝ ↦ lambdaSum d M 1 (Real.exp v)) := by
    first
      | fun_prop [lambdaSum]
      | (unfold lambdaSum; fun_prop)
      | measurability
  have hAi := own_integrableOn_laplace hs _ hmA0 2 (fun v _ => abs_lambdaSum_exp_le d M 0 v)
  have hBi := own_integrableOn_laplace hs _ hmA1 2 (fun v _ => abs_lambdaSum_exp_le d M 1 v)
  have hCi := own_integrableOn_laplace hs (fun v : ℝ ↦ v) measurable_id 1 (fun v hv => by
    show |v| ≤ 1 * Real.exp v
    rw [abs_of_nonneg hv, one_mul]
    linarith [Real.add_one_le_exp v])
  have hre1 : (1 - s).re < 0 := by
    simp
    linarith
  have hDi : IntegrableOn (fun v : ℝ ↦ Complex.exp ((1 - s) * (v : ℂ))) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hre1 0
  -- décomposition ponctuelle de l'intégrande
  have hpt : ∀ v : ℝ, ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) =
      ((lambdaSum d M 0 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) -
        ((lambdaSum d M 1 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) -
        (Nat.totient M : ℂ)⁻¹ * ((v : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) -
        (((logDerivMean d M 1).re : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) := by
    intro v
    unfold primeError
    rw [Real.log_exp]
    push_cast
    ring
  have hIA : (∫ v in Set.Ioi (0 : ℝ),
      ((lambdaSum d M 0 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) =
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s / (s - 1) :=
    (eq_div_iff hs1).2 (by linear_combination hI0)
  have hIB : (∫ v in Set.Ioi (0 : ℝ),
      ((lambdaSum d M 1 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) =
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s / s :=
    (eq_div_iff hs0).2 (by linear_combination hI1)
  have hJC := own_integral_id_mul_exp s hs
  have hJD := own_integral_exp_neg s hs
  calc ∫ v in Set.Ioi (0 : ℝ), ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))
      = ∫ v in Set.Ioi (0 : ℝ),
        (((lambdaSum d M 0 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) -
        ((lambdaSum d M 1 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ)) -
        (Nat.totient M : ℂ)⁻¹ * ((v : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) -
        (((logDerivMean d M 1).re : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) :=
        setIntegral_congr_fun measurableSet_Ioi (fun v _ => hpt v)
    _ = (∫ v in Set.Ioi (0 : ℝ),
          ((lambdaSum d M 0 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) -
        (∫ v in Set.Ioi (0 : ℝ),
          ((lambdaSum d M 1 (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) -
        (Nat.totient M : ℂ)⁻¹ * (∫ v in Set.Ioi (0 : ℝ),
          (v : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) -
        (((logDerivMean d M 1).re : ℝ) : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp ((1 - s) * (v : ℂ)) :=
        own_integral_four _ _ _ _ _ _ hAi hBi hCi hDi
    _ = LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s / (s - 1) -
        LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) s / s -
        (Nat.totient M : ℂ)⁻¹ * (1 / (s - 1) ^ 2) -
        (((logDerivMean d M 1).re : ℝ) : ℂ) * (1 / (s - 1)) := by
        rw [hIA, hIB, hJC, hJD]
    _ = (logDerivMean d M s / s - ((logDerivMean d M 1).re : ℂ)) / (s - 1) := by
        rw [hD]
        first
          | (field_simp; done)
          | (field_simp; ring)

/-! ## AL3 : `Im logDerivMean(1) = 0` -/

/-- La dérivée logarithmique de `entireL χ` est analytique là où `entireL χ` ne s'annule pas. -/
theorem own_analyticAt_logDeriv_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : entireL χ s ≠ 0) : AnalyticAt ℂ (fun z ↦ logDeriv (entireL χ) z) s := by
  have e : (fun z ↦ logDeriv (entireL χ) z) = fun z ↦ deriv (entireL χ) z / entireL χ z := by
    funext z
    exact logDeriv_apply (entireL χ) z
  rw [e]
  exact (own_analyticAt_entireL χ s).deriv.div (own_analyticAt_entireL χ s) hs

/-- `logDerivMean d M` est analytique en un point où aucune des fonctions `entireL` impliquées ne s'annule. -/
theorem own_analyticAt_logDerivMean (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {s : ℂ}
    (hξ : ∀ ξ : DirichletCharacter ℂ M, entireL ξ s ≠ 0)
    (hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) s ≠ 0) :
    AnalyticAt ℂ (fun z ↦ logDerivMean d M z) s := by
  have hsum : AnalyticAt ℂ (fun z ↦ ∑ ξ : DirichletCharacter ℂ M,
      (logDeriv (entireL (quadTwist ξ d)) z - logDeriv (entireL ξ) z)) s :=
    Finset.analyticAt_fun_sum Finset.univ (fun ξ _ =>
      (own_analyticAt_logDeriv_entireL (quadTwist ξ d) (hq ξ)).sub
        (own_analyticAt_logDeriv_entireL ξ (hξ ξ)))
  have e : (fun z ↦ logDerivMean d M z) = fun z ↦
      (∑ ξ : DirichletCharacter ℂ M,
        (logDeriv (entireL (quadTwist ξ d)) z - logDeriv (entireL ξ) z) - 1) *
        (Nat.totient M : ℂ)⁻¹ := by
    funext z
    unfold logDerivMean
    rw [div_eq_mul_inv]
  rw [e]
  exact (hsum.sub analyticAt_const).mul analyticAt_const

/-- `N(z) = logDerivMean(z)/z - Re logDerivMean(1)` est analytique en tout point `s ≠ 0` sans zéro des `entireL`. -/
theorem own_analyticAt_N (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {s : ℂ} (hs0 : s ≠ 0)
    (hξ : ∀ ξ : DirichletCharacter ℂ M, entireL ξ s ≠ 0)
    (hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) s ≠ 0) :
    AnalyticAt ℂ (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) s :=
  ((own_analyticAt_logDerivMean d M hξ hq).div analyticAt_id hs0).sub analyticAt_const

/-- `N` est analytique sur `re s ≥ 1`. -/
theorem own_analyticAt_N_of_one_le_re (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {s : ℂ}
    (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) s := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  exact own_analyticAt_N d M hs0 (fun ξ => own_entireL_ne_zero_of_one_le_re ξ hs)
    (fun ξ => own_entireL_ne_zero_of_one_le_re (quadTwist ξ d) hs)

/-- **AL3.** `Im logDerivMean d M 1 = 0` (prolongement analytique depuis `re s > 2`, où `N(x)` est réel). -/
theorem own_im_logDerivMean_one (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) : (logDerivMean d M 1).im = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℂ → ℂ, N = fun z ↦
      logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ) := ⟨_, rfl⟩
  have hNdef : ∀ z : ℂ, N z = logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ) := by
    intro z
    rw [hN]
  have hNan : ∀ x : ℝ, 1 ≤ x → AnalyticAt ℂ N (x : ℂ) := by
    intro x hx
    rw [hN]
    exact own_analyticAt_N_of_one_le_re d M (by simpa using hx)
  have hu : AnalyticOnNhd ℝ (fun x : ℝ ↦ (N (x : ℂ)).im) (Set.Ici 1) := by
    intro x hx
    have h1 : AnalyticAt ℝ N (x : ℂ) := (hNan x hx).restrictScalars
    have h2 : AnalyticAt ℝ (fun y : ℝ ↦ (y : ℂ)) x := by
      first
        | exact Complex.ofRealCLM.analyticAt x
        | simpa using Complex.ofRealCLM.analyticAt x
    have h3 : AnalyticAt ℝ (fun w : ℂ ↦ w.im) ((N ∘ fun y : ℝ ↦ (y : ℂ)) x) := by
      first
        | exact Complex.imCLM.analyticAt _
        | simpa using Complex.imCLM.analyticAt (N (x : ℂ))
    have h12 : AnalyticAt ℝ (N ∘ fun y : ℝ ↦ (y : ℂ)) x := h1.comp h2
    have h123 : AnalyticAt ℝ ((fun w : ℂ ↦ w.im) ∘ (N ∘ fun y : ℝ ↦ (y : ℂ))) x := h3.comp h12
    exact h123
  have hz : ∀ x : ℝ, 2 < x → (N (x : ℂ)).im = 0 := by
    intro x hx
    have hs2 : 2 < ((x : ℂ)).re := by simpa using hx
    have hL := own_laplace_primeError d M hd h hs2
    have hne : (x : ℂ) - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hreal : ∫ v in Set.Ioi (0 : ℝ),
        ((primeError d M (Real.exp v) : ℝ) : ℂ) * Complex.exp ((1 - (x : ℂ)) * (v : ℂ)) =
        (((∫ v in Set.Ioi (0 : ℝ), primeError d M (Real.exp v) * Real.exp ((1 - x) * v)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
      first
        | (push_cast; done)
        | (push_cast; ring)
    have hQ := (div_eq_iff hne).1 (hL.symm.trans hreal)
    rw [hNdef, hQ]
    simp
  have hev : (fun x : ℝ ↦ (N (x : ℂ)).im) =ᶠ[𝓝 (3 : ℝ)] 0 := by
    filter_upwards [lt_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with x hx
    exact hz x hx
  have hEq := hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
    (show (3 : ℝ) ∈ Set.Ici (1 : ℝ) by norm_num) hev
  have h1 := hEq (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) from Set.mem_Ici.2 le_rfl)
  simpa [hNdef] using h1

/-! ## AL4 : résidu de `primeError` -/

/-- **AL4.** Le résidu de `Φ(z) = (logDerivMean(z)/z - κ)/(z - 1)` en `ρ ≠ 0, 1` est
`∑_ξ (ord_ρ L̃(ξ) - ord_ρ L̃(ξ·(·/d))) / (φ(M) ρ (1 - ρ))`. (Les hypothèses `d % 8 = 7` et `M.Coprime d`
sont inutiles ici.) -/
theorem own_residue_primeError (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {ρ : ℂ} (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ 1) :
    Filter.Tendsto (fun z ↦ (z - ρ) *
        ((logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1)))
      (nhdsWithin ρ {ρ}ᶜ)
      (nhds ((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL ξ) ρ : ℂ) -
        (analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ))) / (Nat.totient M : ℂ) /
          (ρ * (1 - ρ)))) := by
  have hρ1' : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ1
  have h1ρ : 1 - ρ ≠ 0 := by
    intro h0
    apply hρ1'
    linear_combination (-1 : ℂ) * h0
  have hφ : (Nat.totient M : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
  have hterm : ∀ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ M)),
      Tendsto (fun z : ℂ ↦ (z - ρ) * logDeriv (entireL (quadTwist ξ d)) z -
          (z - ρ) * logDeriv (entireL ξ) z) (𝓝[≠] ρ)
        (𝓝 ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
          (analyticOrderNatAt (entireL ξ) ρ : ℂ))) :=
    fun ξ _ => (own_tendsto_sub_mul_logDeriv_entireL (quadTwist ξ d) ρ).2.sub
      (own_tendsto_sub_mul_logDeriv_entireL ξ ρ).2
  have hsum := tendsto_finsetSum Finset.univ hterm
  have hz0 : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop : Continuous fun z : ℂ ↦ z - ρ) ρ 0 (sub_self ρ)).mono_left
      nhdsWithin_le_nhds
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) :=
    (Continuous.tendsto' (by fun_prop : Continuous fun z : ℂ ↦ z) ρ ρ rfl).mono_left
      nhdsWithin_le_nhds
  have hid1 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] ρ) (𝓝 (ρ - 1)) :=
    (Continuous.tendsto' (by fun_prop : Continuous fun z : ℂ ↦ z - 1) ρ (ρ - 1) rfl).mono_left
      nhdsWithin_le_nhds
  have hT := (hsum.sub hz0).div_const (Nat.totient M : ℂ)
  have hTeq : ∀ z : ℂ, (∑ ξ : DirichletCharacter ℂ M, ((z - ρ) * logDeriv (entireL (quadTwist ξ d)) z -
        (z - ρ) * logDeriv (entireL ξ) z) - (z - ρ)) / (Nat.totient M : ℂ) =
      (z - ρ) * logDerivMean d M z := by
    intro z
    have hS : ∑ ξ : DirichletCharacter ℂ M, ((z - ρ) * logDeriv (entireL (quadTwist ξ d)) z -
        (z - ρ) * logDeriv (entireL ξ) z) = (z - ρ) * ∑ ξ : DirichletCharacter ℂ M,
          (logDeriv (entireL (quadTwist ξ d)) z - logDeriv (entireL ξ) z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun ξ _ => (mul_sub _ _ _).symm)
    unfold logDerivMean
    rw [hS]
    ring
  have hm : Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d M z) (𝓝[≠] ρ)
      (𝓝 (((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ))) - 0) / (Nat.totient M : ℂ))) :=
    Tendsto.congr hTeq hT
  have h1 : Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d M z / z) (𝓝[≠] ρ)
      (𝓝 ((((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ))) - 0) / (Nat.totient M : ℂ)) / ρ)) :=
    hm.div hid hρ0
  have h2 : Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMean d M 1).re : ℂ)) (𝓝[≠] ρ)
      (𝓝 (0 * ((logDerivMean d M 1).re : ℂ))) := hz0.mul_const _
  have h3 : Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d M z / z -
      (z - ρ) * ((logDerivMean d M 1).re : ℂ)) (𝓝[≠] ρ)
      (𝓝 ((((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ))) - 0) / (Nat.totient M : ℂ)) / ρ -
          0 * ((logDerivMean d M 1).re : ℂ))) := h1.sub h2
  have h4 : Tendsto (fun z : ℂ ↦ ((z - ρ) * logDerivMean d M z / z -
      (z - ρ) * ((logDerivMean d M 1).re : ℂ)) / (z - 1)) (𝓝[≠] ρ)
      (𝓝 (((((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ))) - 0) / (Nat.totient M : ℂ)) / ρ -
          0 * ((logDerivMean d M 1).re : ℂ)) / (ρ - 1))) := h3.div hid1 hρ1'
  have h5 : Tendsto (fun z : ℂ ↦ (z - ρ) *
      ((logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 (((((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ))) - 0) / (Nat.totient M : ℂ)) / ρ -
          0 * ((logDerivMean d M 1).re : ℂ)) / (ρ - 1))) :=
    Tendsto.congr (fun z => by ring) h4
  have hX : ∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL ξ) ρ : ℂ) -
        (analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ)) =
      -∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun ξ _ => (neg_sub _ _).symm)
  have key : ∀ X K : ℂ, ((X - 0) / (Nat.totient M : ℂ) / ρ - 0 * K) / (ρ - 1) =
      -X / (Nat.totient M : ℂ) / (ρ * (1 - ρ)) := by
    intro X K
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hlim : ((((∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ) -
        (analyticOrderNatAt (entireL ξ) ρ : ℂ))) - 0) / (Nat.totient M : ℂ)) / ρ -
          0 * ((logDerivMean d M 1).re : ℂ)) / (ρ - 1) =
      (∑ ξ : DirichletCharacter ℂ M, ((analyticOrderNatAt (entireL ξ) ρ : ℂ) -
        (analyticOrderNatAt (entireL (quadTwist ξ d)) ρ : ℂ))) / (Nat.totient M : ℂ) /
          (ρ * (1 - ρ)) := by
    rw [hX]
    exact key _ _
  rw [hlim] at h5
  exact h5

/-! ## Compagnons (pour alimenter le lemme de Landau abstrait) -/

/-- `Φ(z) = (logDerivMean(z)/z - κ)/(z - 1)` est analytique en `ρ ≠ 0, 1` où aucune `entireL` impliquée ne s'annule. -/
theorem own_phi_analyticAt (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {ρ : ℂ} (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ 1) (hξ : ∀ ξ : DirichletCharacter ℂ M, entireL ξ ρ ≠ 0)
    (hq : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) ρ ≠ 0) :
    AnalyticAt ℂ (fun z ↦ (logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1)) ρ :=
  (own_analyticAt_N d M hρ0 hξ hq).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hρ1)

/-- La pente `dslope N 1` est analytique en `1` (`N` analytique en `1`). -/
theorem own_phi_analyticAt_one (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] :
    AnalyticAt ℂ (dslope (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) 1) 1 := by
  have hNan : AnalyticAt ℂ
      (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) (1 : ℂ) :=
    own_analyticAt_N_of_one_le_re d M (by simp)
  obtain ⟨t, ht, hto, h1t⟩ := eventually_nhds_iff.1
    (Complex.analyticAt_iff_eventually_differentiableAt.1 hNan)
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) t :=
    fun z hz => (ht z hz).differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (hto.mem_nhds h1t)).2 hdiff).analyticAt
    (hto.mem_nhds h1t)

/-- Pour `z ≠ 1`, `dslope N 1 z = N(z)/(z - 1)` (car `N(1) = 0`, par AL3). -/
theorem own_phi_eq_dslope (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
    (h : M.Coprime d) {z : ℂ} (hz : z ≠ 1) :
    dslope (fun z ↦ logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) 1 z =
      (logDerivMean d M z / z - ((logDerivMean d M 1).re : ℂ)) / (z - 1) := by
  have hN1 : logDerivMean d M 1 / 1 - ((logDerivMean d M 1).re : ℂ) = 0 := by
    apply Complex.ext <;> simp [own_im_logDerivMean_one d M hd h]
  rw [dslope_of_ne _ hz, slope_def_field]
  simp only [hN1, sub_zero]

end RHClosure

assert_avoids RHClosure.own_LSeries_lambdaClass_eq : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_abs_primeError_exp_le : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_measurable_primeError_exp : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_laplace_primeError : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_im_logDerivMean_one : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_residue_primeError : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_phi_analyticAt : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_phi_analyticAt_one : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero
assert_avoids RHClosure.own_phi_eq_dslope : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL entireL_ne_zero

#print axioms RHClosure.own_LSeries_lambdaClass_eq
#print axioms RHClosure.own_abs_primeError_exp_le
#print axioms RHClosure.own_measurable_primeError_exp
#print axioms RHClosure.own_laplace_primeError
#print axioms RHClosure.own_im_logDerivMean_one
#print axioms RHClosure.own_residue_primeError
#print axioms RHClosure.own_phi_analyticAt
#print axioms RHClosure.own_phi_analyticAt_one
#print axioms RHClosure.own_phi_eq_dslope

audit_external RHClosure.own_LSeries_lambdaClass_eq
audit_external RHClosure.own_abs_primeError_exp_le
audit_external RHClosure.own_measurable_primeError_exp
audit_external RHClosure.own_laplace_primeError
audit_external RHClosure.own_im_logDerivMean_one
audit_external RHClosure.own_residue_primeError
audit_external RHClosure.own_phi_analyticAt
audit_external RHClosure.own_phi_analyticAt_one
audit_external RHClosure.own_phi_eq_dslope
