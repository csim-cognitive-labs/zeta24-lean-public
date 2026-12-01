import Bridge.StepV

/-!
# E493 (W) : la somme en tente comme intégrale sur une droite verticale

Pour `0 < a < p < b ≤ A` et `σ > 0`, la somme exacte `Σ_{a<ν<b} λ(ν)·K(ν)/ν` d'E492 s'écrit

`(1/2π)·∫ L(λ, 1+σ+iy)·K̂(σ+iy) dy`,

où `L(λ, s) = Σ_ν λ(ν)·ν^{−s}` (`LSeries` de Mathlib) et `K̂` est la transformée de Mellin de la tente (U, V).

Plan de la preuve :
1. `λ(ν) ≤ 2·Λ(ν)` (borne sur le caractère quadratique), d'où la sommabilité de `‖λ(ν)·ν^{−(1+σ)}‖` à partir de
   `LSeriesSummable_vonMangoldt` ;
2. pour chaque `ν ≥ 1`, `λ(ν)·K(ν)/ν = (1/2π)·∫ term(λ, 1+σ+iy, ν)·K̂(σ+iy) dy` (inversion de Mellin V2, et
   `ν^{−(1+s)} = ν^{−1}·ν^{−s}`) ; pour `ν = 0` les deux membres sont nuls ;
3. échange somme-intégrale par `integral_tsum_of_summable_integral_norm` (la norme du terme `ν` est
   `‖term(λ, 1+σ, ν)‖·‖K̂(σ+iy)‖`, indépendante de `y` pour le premier facteur) ;
4. la somme sur `ν ∈ [1, A]` filtrée par `a < ν < b` est la série entière `Σ'` (les autres termes sont nuls).

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- `λ(0) = 0`. -/
theorem lambdaClass_zero (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] : lambdaClass d M 0 = 0 := by
  unfold lambdaClass
  rw [ArithmeticFunction.vonMangoldt.residueClass_apply_zero (1 : ZMod M), zero_mul]

/-- `0 ≤ λ(ν) ≤ 2·Λ(ν)`. -/
theorem lambdaClass_nonneg_le_two_vonMangoldt (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (ν : ℕ) :
    0 ≤ lambdaClass d M ν ∧ lambdaClass d M ν ≤ 2 * ArithmeticFunction.vonMangoldt ν := by
  refine ⟨(lambdaClass_nonneg_and_abs_le d M ν).1, ?_⟩
  have hr0 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν :=
    ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod M) ν
  have hr1 := ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod M) ν
  have hc : (1 : ℝ) - ((chiK d ν : ℤ) : ℝ) ≤ 2 := by
    rw [chiK_eq_legendreSym]
    by_cases h0 : ((ν : ℤ) : ZMod d) = 0
    · have h1 : legendreSym d (ν : ℤ) = 0 := (legendreSym.eq_zero_iff d (ν : ℤ)).2 h0
      rw [h1]
      norm_num
    · rcases legendreSym.eq_one_or_neg_one d h0 with h | h <;> rw [h] <;> norm_num
  unfold lambdaClass
  calc _ ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν * 2 :=
        mul_le_mul_of_nonneg_left hc hr0
    _ ≤ ArithmeticFunction.vonMangoldt ν * 2 := by linarith
    _ = 2 * ArithmeticFunction.vonMangoldt ν := by ring

/-- Sommabilité des normes des termes de la série de `λ` sur la droite `Re s = 1 + σ`. -/
theorem summable_norm_term_lambdaClass (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (σ : ℝ)
    (hσ : 0 < σ) :
    Summable (fun ν : ℕ =>
      ‖LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (((1 + σ : ℝ)) : ℂ) ν‖) := by
  have hre : (1 : ℝ) < (((1 + σ : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hS := summable_norm_iff.2 (ArithmeticFunction.LSeriesSummable_vonMangoldt hre)
  refine Summable.of_nonneg_of_le (fun ν => norm_nonneg _) (fun ν => ?_) (hS.mul_left 2)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hν
  · simp
  · have hb := lambdaClass_nonneg_le_two_vonMangoldt d M ν
    have e1 : ‖((lambdaClass d M ν : ℝ) : ℂ)‖ = lambdaClass d M ν := Complex.norm_of_nonneg hb.1
    have e2 : ‖((ArithmeticFunction.vonMangoldt ν : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt ν :=
      Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
    rw [e1, e2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb.2 (by positivity)

/-- Identité terme à terme : `λ(ν)·K(ν)/ν = (1/2π)·∫ term(λ, 1+σ+iy, ν)·K̂(σ+iy) dy`. -/
theorem tent_term_eq_integral (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {a p b : ℝ} (ha : 0 < a)
    (hap : a < p) (hpb : p < b) (σ : ℝ) (hσ : 0 < σ) (ν : ℕ) :
    ((lambdaClass d M ν * (tentFull a p b ν / ν) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ,
        LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν *
          mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  have hL0 : (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) 0 = 0 := by
    show ((lambdaClass d M 0 : ℝ) : ℂ) = 0
    rw [lambdaClass_zero]
    simp
  have hmi := tentFull_eq_mellinInv σ hσ (ν : ℝ) hνr ha hap hpb
  unfold mellinInv at hmi
  have hT : ((tentFull a p b ν : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ y : ℝ, ((ν : ℝ) : ℂ) ^ (-((σ : ℂ) + y * Complex.I)) •
        mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) ((σ : ℂ) + y * Complex.I) := by
    rw [← hmi, Complex.real_smul]
  have hint : (∫ y : ℝ,
        LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν *
          mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I)) =
      (((lambdaClass d M ν : ℝ) : ℂ) / (ν : ℂ)) * ∫ y : ℝ, ((ν : ℝ) : ℂ) ^ (-((σ : ℂ) + y * Complex.I)) •
        mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) ((σ : ℂ) + y * Complex.I) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    rw [LSeries.term_def₀ (f := fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) hL0, smul_eq_mul,
      Complex.ofReal_natCast]
    have e : (ν : ℂ) ^ (-((1 : ℂ) + σ + y * Complex.I)) =
        (ν : ℂ)⁻¹ * (ν : ℂ) ^ (-((σ : ℂ) + y * Complex.I)) := by
      rw [show -((1 : ℂ) + σ + y * Complex.I) = -1 + -((σ : ℂ) + y * Complex.I) by ring,
        Complex.cpow_add _ _ hν0, Complex.cpow_neg_one]
    rw [e]
    ring
  have hc : (((1 / (2 * Real.pi) : ℝ)) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by simp
  have hf : ((lambdaClass d M ν * (tentFull a p b ν / ν) : ℝ) : ℂ) =
      ((lambdaClass d M ν : ℝ) : ℂ) * (((tentFull a p b ν : ℝ) : ℂ) / (ν : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [hint, hf, hT, hc]
  ring

/-- **W1.** La somme en tente d'E492 comme intégrale des fonctions `L` sur la droite `Re s = 1 + σ`. -/
theorem tent_sum_eq_vertical_integral (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ)
    {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) (hbA : b ≤ A) (σ : ℝ) (hσ : 0 < σ) :
    ((∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a p b ν / ν) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ,
        LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) *
          mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) := by
  have hL0 : (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) 0 = 0 := by
    show ((lambdaClass d M 0 : ℝ) : ℂ) = 0
    rw [lambdaClass_zero]
    simp
  -- étape 1 : la somme finie est la série
  have hreal : ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a p b ν / ν) =
      ∑ ν ∈ Finset.Icc 1 A, lambdaClass d M ν * (tentFull a p b ν / ν) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    by_cases hc : a < (ν : ℝ) ∧ (ν : ℝ) < b
    · rw [if_pos hc]
      unfold tentFull
      rw [if_pos hc]
    · rw [if_neg hc]
      unfold tentFull
      rw [if_neg hc]
      simp
  have hzero : ∀ ν ∉ Finset.Icc 1 A,
      ((lambdaClass d M ν * (tentFull a p b ν / ν) : ℝ) : ℂ) = 0 := by
    intro ν hν
    rw [Finset.mem_Icc] at hν
    by_cases h0 : ν = 0
    · subst h0
      simp
    · have h1 : tentFull a p b ν = 0 := by
        apply tentFull_eq_zero_of_not_mem
        intro h
        apply hν
        refine ⟨Nat.one_le_iff_ne_zero.2 h0, ?_⟩
        have : (ν : ℝ) < A := lt_of_lt_of_le h.2 hbA
        exact_mod_cast this.le
      rw [h1]
      simp
  have hS1 : ((∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a p b ν / ν) : ℝ) : ℂ) =
      ∑' ν : ℕ, ((lambdaClass d M ν * (tentFull a p b ν / ν) : ℝ) : ℂ) := by
    rw [hreal, Complex.ofReal_sum, tsum_eq_sum hzero]
  -- étape 2 : objets abstraits
  have hKint : MeasureTheory.Integrable (fun y : ℝ =>
      mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) ((σ : ℂ) + y * Complex.I)) :=
    verticalIntegrable_mellin_tentFull σ hσ ha hap hpb
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℕ → ℝ → ℂ, ∀ ν y, Gf ν y =
      LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν *
        mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) :=
    ⟨fun ν y => LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν *
        mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I), fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ ν, w ν =
      ‖LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (((1 + σ : ℝ)) : ℂ) ν‖ :=
    ⟨fun ν => ‖LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (((1 + σ : ℝ)) : ℂ) ν‖,
      fun _ => rfl⟩
  have hnorm : ∀ ν (y : ℝ),
      ‖LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν‖ = w ν := by
    intro ν y
    rw [hw, LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  have hGnorm : ∀ ν (y : ℝ), ‖Gf ν y‖ = w ν *
      ‖mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I)‖ := by
    intro ν y
    rw [hGf, norm_mul, hnorm]
  have hterm_cont : ∀ ν : ℕ, Continuous (fun y : ℝ =>
      LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν) := by
    intro ν
    have hfun : (fun y : ℝ =>
        LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν) =
        fun y : ℝ => ((lambdaClass d M ν : ℝ) : ℂ) * (ν : ℂ) ^ (-((1 : ℂ) + σ + y * Complex.I)) :=
      funext fun y => LSeries.term_def₀ (f := fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) hL0 _ _
    rw [hfun]
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inr fun y h => by
      have := congrArg Complex.re h
      simp at this
      linarith))
  have hGint : ∀ ν, MeasureTheory.Integrable (Gf ν) := by
    intro ν
    refine MeasureTheory.Integrable.mono' (hKint.norm.const_mul (w ν)) ?_
      (Filter.Eventually.of_forall fun y => (hGnorm ν y).le)
    have hGeq : Gf ν = fun y : ℝ =>
        LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν *
          mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) := funext (hGf ν)
    rw [hGeq]
    exact (hterm_cont ν).aestronglyMeasurable.mul hKint.aestronglyMeasurable
  have hsumw : Summable w := by
    have hweq : w = fun ν => ‖LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ))
        (((1 + σ : ℝ)) : ℂ) ν‖ := funext hw
    rw [hweq]
    exact summable_norm_term_lambdaClass d M σ hσ
  have hS : Summable (fun ν : ℕ => ∫ y : ℝ, ‖Gf ν y‖) := by
    have hfun : (fun ν : ℕ => ∫ y : ℝ, ‖Gf ν y‖) = fun ν : ℕ =>
        w ν * ∫ y : ℝ, ‖mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I)‖ := by
      funext ν
      simp_rw [hGnorm]
      rw [MeasureTheory.integral_const_mul]
    rw [hfun]
    exact hsumw.mul_right _
  have hmain := MeasureTheory.integral_tsum_of_summable_integral_norm hGint hS
  have hpt : ∀ y : ℝ,
      LSeries (fun n ↦ ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) *
        mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) =
      ∑' ν : ℕ, Gf ν y := by
    intro y
    have h1 : (∑' ν : ℕ, Gf ν y) = ∑' ν : ℕ,
        LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ)) (1 + σ + y * Complex.I) ν *
          mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) :=
      tsum_congr (fun ν => hGf ν y)
    show (∑' ν : ℕ, LSeries.term (fun n : ℕ => ((lambdaClass d M n : ℝ) : ℂ))
        (1 + σ + y * Complex.I) ν) * _ = _
    rw [h1, tsum_mul_right]
  have h2 : ∀ ν : ℕ, ((lambdaClass d M ν * (tentFull a p b ν / ν) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, Gf ν y := by
    intro ν
    rw [tent_term_eq_integral d M ha hap hpb σ hσ ν]
    congr 2
    funext y
    exact (hGf ν y).symm
  rw [hS1, tsum_congr h2, tsum_mul_left, hmain]
  congr 2
  funext y
  exact (hpt y).symm

end RHClosure

assert_avoids RHClosure.tent_sum_eq_vertical_integral : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tent_sum_eq_vertical_integral : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.tent_sum_eq_vertical_integral
