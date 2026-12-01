import Bridge.StepT

/-!
# E493 (X1) : série de Dirichlet des poids `λ` à droite de la bande critique

Pour `Re s > 1`, `d ≡ 7 mod 8` premier et `M` premier à `d` :

`L(λ, s) = logDerivMean(s) + s / ((s − 1)·φ(M))`.

Ce calcul (orthogonalité des caractères mod `M` contre `Λ`, combinée avec la torsion quadratique `quadTwist`)
est tiré de la preuve de `isPolar_primeError` (Levent Alpöge avec Claude, paquet externe `GRH`, Apache 2.0) ;
le crédit leur revient. Nous l'écrivons ici sous forme d'identité sur la série de Dirichlet.

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **X1.** Série de Dirichlet de `λ(ν) = Λ(ν)(1 − (ν/d))·1_{ν ≡ 1 mod M}` pour `Re s > 1`. -/
theorem LSeries_lambdaClass_eq (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd : d % 8 = 7)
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
    (LSeriesHasSum_mul_vonMangoldt ξ hs).sub (LSeriesHasSum_mul_vonMangoldt (quadTwist ξ d) hs)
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

end RHClosure

assert_avoids RHClosure.LSeries_lambdaClass_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.LSeries_lambdaClass_eq : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.LSeries_lambdaClass_eq
