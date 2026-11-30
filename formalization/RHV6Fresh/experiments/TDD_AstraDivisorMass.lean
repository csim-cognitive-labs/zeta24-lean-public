/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.PrimeBlockDecomposition
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Exact divisor and quotient identities. The fractional remainder is retained; no
cancellation or critical exponent estimate is inferred from positivity alone. -/
namespace RHV6Fresh.AstraDivisorMass

open ArithmeticFunction

/-- The von Mangoldt weights over the divisors of every positive integer sum to log n. -/
theorem mangoldt_divisor_mass (n : ℕ) :
    ∑ d ∈ n.divisors, Λ d = Real.log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_sum

/-- Exact quotient decomposition, including the fractional term. -/
theorem quotient_mass_exact (N d : ℕ) :
    (Λ d : ℝ) * ((N : ℝ) / (d : ℝ)) =
      (Λ d : ℝ) * (Int.floor ((N : ℝ) / (d : ℝ)) : ℝ) +
      (Λ d : ℝ) * Int.fract ((N : ℝ) / (d : ℝ)) := by
  rw [← mul_add, Int.floor_add_fract]

/-- Each normalized quotient remainder has an exact positive unit interval bound. -/
theorem quotient_fraction_bounds (N d : ℕ) :
    0 ≤ Int.fract ((N : ℝ) / (d : ℝ)) ∧
      Int.fract ((N : ℝ) / (d : ℝ)) < 1 := by
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Positivity of Λ bounds an individual fractional mass by its unweighted Λ mass. -/
theorem quotient_fraction_weight_bounds (N d : ℕ) :
    0 ≤ (Λ d : ℝ) * Int.fract ((N : ℝ) / (d : ℝ)) ∧
      (Λ d : ℝ) * Int.fract ((N : ℝ) / (d : ℝ)) ≤ Λ d := by
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  have hf := quotient_fraction_bounds N d
  refine ⟨mul_nonneg hΛ hf.1, ?_⟩
  calc (Λ d : ℝ) * Int.fract ((N : ℝ) / (d : ℝ)) ≤ (Λ d : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hf.2.le hΛ
    _ = Λ d := by ring


/-- Finite quotient mass, exact floor contribution, and exact fractional residual. -/
noncomputable def quotientMass (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), (Λ d : ℝ) * ((N : ℝ) / (d : ℝ))

noncomputable def quotientFloorMass (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), (Λ d : ℝ) * (Int.floor ((N : ℝ) / (d : ℝ)) : ℝ)

noncomputable def quotientFractionMass (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), (Λ d : ℝ) * Int.fract ((N : ℝ) / (d : ℝ))

theorem quotient_mass_floor_plus_exact_fraction (N : ℕ) :
    quotientMass N = quotientFloorMass N + quotientFractionMass N := by
  unfold quotientMass quotientFloorMass quotientFractionMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  exact quotient_mass_exact N d

theorem quotient_fraction_mass_bounds (N : ℕ) :
    0 ≤ quotientFractionMass N ∧ quotientFractionMass N ≤
      ∑ d ∈ Finset.range (N + 1), Λ d := by
  constructor
  · unfold quotientFractionMass
    apply Finset.sum_nonneg
    intro d hd
    exact mul_nonneg vonMangoldt_nonneg (Int.fract_nonneg _)
  · unfold quotientFractionMass
    apply Finset.sum_le_sum
    intro d hd
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    have hf := quotient_fraction_bounds N d
    calc (Λ d : ℝ) * Int.fract ((N : ℝ) / (d : ℝ)) ≤ (Λ d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hf.2.le hΛ
      _ = Λ d := by ring

#print axioms mangoldt_divisor_mass
#print axioms quotient_mass_exact
#print axioms quotient_fraction_bounds
#print axioms quotient_fraction_weight_bounds
#print axioms quotient_mass_floor_plus_exact_fraction
#print axioms quotient_fraction_mass_bounds

end RHV6Fresh.AstraDivisorMass
