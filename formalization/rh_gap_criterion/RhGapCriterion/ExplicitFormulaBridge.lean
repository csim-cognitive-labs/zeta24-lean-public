/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZeroPrimeReconstruction

/-!
# Tour 23-B — itération 1 : pont arithmétique exact `Π ↔ ψ`

Cette itération formalise uniquement le transfert arithmétique exact entre la
fonction pondérée de Riemann du Tour 23 et la fonction de Chebyshev `ψ`.

Elle ne formalise pas encore la formule explicite zéros→`ψ`, le comptage
`N(T)`, les multiplicités des zéros ni la borne quantitative du reste. Les
portes RH restent donc fausses.

Dossier mathématique préalable :
`validation/p4_autoresearch_prime/rh_resolution_progression/`
`stage32_round23b_iteration1_math_dossier.md`.
-/

open Finset BigOperators ArithmeticFunction MeasureTheory
open scoped Nat.Prime

namespace RhGap

/-- Le comptage utilisé par le Tour 23 est définitionnellement le comptage
premier de Mathlib. -/
theorem piCount_eq_primeCounting (n : ℕ) :
    piCount n = Nat.primeCounting n := rfl

/-- Version réelle du même accord. -/
theorem piReal_eq_primeCounting (x : ℝ) :
    piReal x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := rfl

/-- Poids atomique de la fonction pondérée de Riemann : `Λ(n) / log n`.
Les termes `n = 0,1` sont nuls car la fonction de von Mangoldt y est nulle. -/
noncomputable def primePowerWeight (n : ℕ) : ℝ :=
  (Real.log (n : ℝ))⁻¹ * ArithmeticFunction.vonMangoldt n

@[simp] theorem primePowerWeight_zero : primePowerWeight 0 = 0 := by
  simp [primePowerWeight]

@[simp] theorem primePowerWeight_one : primePowerWeight 1 = 0 := by
  simp [primePowerWeight]

/-- Fonction pondérée de Riemann écrite comme somme de `Λ(n) / log n`. -/
noncomputable def PiMangoldt (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primePowerWeight n

/-- Sur chaque entier, multiplier le poids atomique par `log n` restitue
exactement la fonction de von Mangoldt. -/
theorem log_mul_primePowerWeight (n : ℕ) :
    Real.log (n : ℝ) * primePowerWeight n
      = ArithmeticFunction.vonMangoldt n := by
  by_cases hzero : ArithmeticFunction.vonMangoldt n = 0
  · simp [primePowerWeight, hzero]
  · have hpp : IsPrimePow n :=
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hzero
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hpp.pos
    have hnne : (n : ℝ) ≠ 1 := by exact_mod_cast hpp.ne_one
    have hlog : Real.log (n : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one hnpos hnne
    simp [primePowerWeight, hlog]

/-- La fonction pondérée par von Mangoldt est exactement la fonction
`PiWeighted` du Tour 23, avec la troncature canonique. -/
theorem PiMangoldt_eq_PiWeighted {x : ℝ} (hx : 2 ≤ x) :
    PiMangoldt x = PiWeighted x ⌊Real.log x / Real.log 2⌋₊ := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  unfold PiMangoldt
  rw [← add_sum_Ioc_eq_sum_Icc]
  · simp only [primePowerWeight_zero, zero_add]
    calc
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, primePowerWeight n
          = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter IsPrimePow,
              primePowerWeight n := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro n hn hnot
            have hpp : ¬ IsPrimePow n := by
              intro hp
              exact hnot (Finset.mem_filter.mpr ⟨hn, hp⟩)
            rw [primePowerWeight,
              ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
      _ = ∑ k ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊,
            ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
              primePowerWeight (p ^ k) := by
            exact Chebyshev.sum_PrimePow_eq_sum_sum
              (x := x) primePowerWeight hx0
      _ = PiWeighted x ⌊Real.log x / Real.log 2⌋₊ := by
        unfold PiWeighted
        apply Finset.sum_congr rfl
        intro k hk
        have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
        have hk0 : k ≠ 0 := ne_of_gt hkpos
        calc
          ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
                primePowerWeight (p ^ k)
              = ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
                  (1 / (k : ℝ)) := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
                    unfold primePowerWeight
                    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
                      ArithmeticFunction.vonMangoldt_apply_prime hpprime]
                    push_cast
                    rw [Real.log_pow]
                    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
                    have hpRpos : (0 : ℝ) < p := by
                      exact_mod_cast hpprime.pos
                    have hpRne : (p : ℝ) ≠ 1 := by
                      exact_mod_cast hpprime.ne_one
                    have hlog : Real.log (p : ℝ) ≠ 0 :=
                      Real.log_ne_zero_of_pos_of_ne_one hpRpos hpRne
                    field_simp
          _ = (1 / (k : ℝ)) * piReal (x ^ (1 / (k : ℝ) : ℝ)) := by
                have hset :
                    (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime
                      = Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊ := by
                  ext q
                  simp only [Finset.mem_filter, Finset.mem_Ioc,
                    Nat.mem_primesLE]
                  constructor
                  · rintro ⟨⟨_, hqle⟩, hqprime⟩
                    exact ⟨hqle, hqprime⟩
                  · rintro ⟨hqle, hqprime⟩
                    exact ⟨⟨hqprime.pos, hqle⟩, hqprime⟩
                rw [hset, Finset.sum_const, nsmul_eq_mul,
                  Nat.primesLE_card_eq_primeCounting,
                  piReal_eq_primeCounting]
                ring
  · exact Nat.zero_le _

/-- Forme brute exacte de la sommation d'Abel de `ψ` vers `Π`.
Le noyau est conservé dans la forme fournie par `Real.deriv_inv_log`. -/
theorem PiMangoldt_eq_psi_abel_raw {x : ℝ} (hx : 2 ≤ x) :
    PiMangoldt x
      = (Real.log x)⁻¹ * Chebyshev.psi x
        - ∫ t in 2..x,
            (-t⁻¹ / Real.log t ^ 2) * Chebyshev.psi t := by
  unfold PiMangoldt primePowerWeight
  rw [sum_mul_eq_sub_integral_mul₁
      (fun n : ℕ => ArithmeticFunction.vonMangoldt n)
      (f := fun t : ℝ => (Real.log t)⁻¹)
      (by simp) (by simp),
    ← intervalIntegral.integral_of_le hx]
  · simp_rw [Real.deriv_inv_log]
    simp_rw [← Chebyshev.psi_eq_sum_Icc]
  · intro z ⟨hz, _⟩
    have hz0 : z ≠ 0 := by linarith
    have hzlog : Real.log z ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z hz =>
      ContinuousWithinAt.congr ?_
        (fun _ _ => Real.deriv_inv_log) Real.deriv_inv_log
    have hz0 : z ≠ 0 := by linarith [hz.1]
    have hzlog : Real.log z ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 <|
        Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith [hz.1]
    exact ContinuousAt.continuousWithinAt <| by fun_prop

/-- Sommation d'Abel exacte dans le sens inverse, de `Π` vers `ψ`. -/
theorem psi_eq_PiMangoldt_abel_raw {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x
      = Real.log x * PiMangoldt x
        - ∫ t in 2..x, t⁻¹ * PiMangoldt t := by
  calc
    Chebyshev.psi x
        = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt n := Chebyshev.psi_eq_sum_Icc x
    _ = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊,
          Real.log (n : ℝ) * primePowerWeight n := by
        apply Finset.sum_congr rfl
        intro n _
        exact (log_mul_primePowerWeight n).symm
    _ = Real.log x * PiMangoldt x
          - ∫ t in 2..x, t⁻¹ * PiMangoldt t := by
      rw [sum_mul_eq_sub_integral_mul₁ primePowerWeight
          (f := fun t : ℝ => Real.log t)
          primePowerWeight_zero primePowerWeight_one,
        ← intervalIntegral.integral_of_le hx]
      · simp_rw [Real.deriv_log]
        simp [PiMangoldt]
      · intro z ⟨hz, _⟩
        fun_prop (disch := linarith)
      · rw [Real.deriv_log']
        refine ContinuousOn.integrableOn_Icc ?_
        fun_prop (disch := grind)

/-- Composition exacte de la forme d'Abel avec la fonction `PiWeighted` du
Tour 23. -/
theorem PiWeighted_eq_psi_abel_raw {x : ℝ} (hx : 2 ≤ x) :
    PiWeighted x ⌊Real.log x / Real.log 2⌋₊
      = (Real.log x)⁻¹ * Chebyshev.psi x
        - ∫ t in 2..x,
            (-t⁻¹ / Real.log t ^ 2) * Chebyshev.psi t := by
  rw [← PiMangoldt_eq_PiWeighted hx]
  exact PiMangoldt_eq_psi_abel_raw hx

end RhGap

/-! ## Audit d'axiomes — Tour 23-B, itération 1 -/

#print axioms RhGap.piCount_eq_primeCounting
#print axioms RhGap.piReal_eq_primeCounting
#print axioms RhGap.log_mul_primePowerWeight
#print axioms RhGap.PiMangoldt_eq_PiWeighted
#print axioms RhGap.PiMangoldt_eq_psi_abel_raw
#print axioms RhGap.psi_eq_PiMangoldt_abel_raw
#print axioms RhGap.PiWeighted_eq_psi_abel_raw
