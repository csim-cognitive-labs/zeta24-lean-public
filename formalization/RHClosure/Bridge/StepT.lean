import Bridge.StepR
import Bridge.StepS

/-!
# E492 (assemblage) : identité exacte sur la quantité `x·R(x)` de l'écart de corde

T1 : l'écart de corde de `x ↦ x·primeError d M x` est la somme exacte des termes `λ(ν)·K(ν)/ν` sur `a < ν < b`
(R1), moins `1/φ(M)` fois l'écart de corde de `t·log t` écrit en intégrales de tente (S2). Le terme affine
`x·c` disparaît de l'écart de corde, et les deux termes en `log` se regroupent.

Dans l'énoncé, chaque intégrale est entre parenthèses. Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **T1.** Identité exacte sur `x·R(x)` : écart de corde = somme de tente moins la tente de `t·log t` sur `φ(M)`. -/
theorem chord_gap_mul_primeError_eq (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) {a x b : ℝ}
    (ha : 0 < a) (hax : a < x) (hxb : x < b) (hbA : b ≤ A) :
    ((b - x) * (a * primeError d M a) + (x - a) * (b * primeError d M b)) / (b - a) -
        x * primeError d M x =
      ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
          lambdaClass d M ν * (tentKernel a x b ν / ν) -
        (((b - x) * (∫ t in a..x, (t - a) / t) + (x - a) * (∫ t in x..b, (b - t) / t)) / (b - a)) /
          (Nat.totient M : ℝ) := by
  have hR1 := chord_gap_eq_tent_sum d M A ha hax hxb hbA
  have hS2 := chord_gap_mul_log_eq ha hax hxb
  have hba : b - a ≠ 0 := sub_ne_zero.2 (by linarith : a < b).ne'
  have hid : ((b - x) * a + (x - a) * b) / (b - a) = x := by
    rw [div_eq_iff hba]; ring
  linear_combination hR1 - (1 / (Nat.totient M : ℝ)) * hS2 - (logDerivMean d M 1).re * hid

end RHClosure

assert_avoids RHClosure.chord_gap_mul_primeError_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_mul_primeError_eq : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.chord_gap_mul_primeError_eq
