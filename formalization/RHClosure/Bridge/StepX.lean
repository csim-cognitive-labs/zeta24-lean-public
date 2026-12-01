import Bridge.StepW
import Bridge.StepX1

/-!
# E493 (X2) : la somme en tente avec les dérivées logarithmiques des fonctions `L`

Assemblage de W1 (somme en tente = intégrale de `L(λ, 1+σ+iy)·K̂(σ+iy)`) et de X1
(`L(λ, s) = logDerivMean(s) + s/((s−1)·φ(M))` pour `Re s > 1`). Les fonctions `L` sont évaluées sur
`Re s = 1 + σ > 1`, à droite de la bande critique : aucun zéro n'intervient.

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **X2.** Somme en tente comme intégrale des dérivées logarithmiques sur `Re s = 1 + σ`. -/
theorem tent_sum_eq_vertical_integral_logDeriv (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ)
    {a p b : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) (hbA : b ≤ A) (σ : ℝ) (hσ : 0 < σ)
    (hd : d % 8 = 7) (h : M.Coprime d) :
    ((∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a p b ν / ν) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ,
        (logDerivMean d M (1 + σ + y * Complex.I) +
            (1 + σ + y * Complex.I) / ((σ + y * Complex.I) * (Nat.totient M : ℂ))) *
          mellin (fun t : ℝ ↦ ((tentFull a p b t : ℝ) : ℂ)) (σ + y * Complex.I) := by
  rw [tent_sum_eq_vertical_integral d M A ha hap hpb hbA σ hσ]
  congr 2
  funext y
  have hre : 1 < ((1 : ℂ) + σ + y * Complex.I).re := by
    simp
    linarith
  rw [LSeries_lambdaClass_eq d M hd h _ hre]
  have e : (1 : ℂ) + σ + y * Complex.I - 1 = σ + y * Complex.I := by ring
  rw [e]

end RHClosure

assert_avoids RHClosure.tent_sum_eq_vertical_integral_logDeriv : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tent_sum_eq_vertical_integral_logDeriv : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.tent_sum_eq_vertical_integral_logDeriv
