import Bridge.StepAM
import Bridge.StepAN

/-!
# E500 (AP) : le dépassement imposé par un porteur OFF, lu au dernier point de poids avant le témoin.
Définitions `primeError`, `lambdaSum`, `lambdaClass` : Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0).
Aucun plafond n'est utilisé. Le point `p` est un point de poids de la somme filtrée ; aucun énoncé ne le relie ici
au premier partagé du porteur.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

theorem offCarrier_excess_carried_by_last_weight_point (K : RHV6Fresh.OffCarrier) :
    ∃ θ : ℝ, θ < 0 ∧ ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      ∀ C : ℝ, 0 < C → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) ≤ x ∧ IsPrimePow p ∧
        (p : ZMod (18480 * 1)) = 1 ∧ lambdaClass d (18480 * 1) p ≠ 0 ∧
        (∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d (18480 * 1) ν = 0) ∧
        C * x ^ θ < primeError d (18480 * 1) x ∧
        C * x ^ θ < primeError d (18480 * 1) (p : ℝ) +
          (1 - (p : ℝ) / x) * (lambdaSum d (18480 * 1) 1 (p : ℝ) - 1 / (Nat.totient (18480 * 1) : ℝ)) := by
  obtain ⟨θ, hθ, d, hd, hexc⟩ := offCarrier_forces_excess_own K
  refine ⟨θ, hθ, d, hd, ?_⟩
  intro C hC X
  haveI : Fact (d : ℕ).Prime := ⟨d.2⟩
  obtain ⟨x, hxX, hx⟩ := hexc C hC
    (max X (max 1 (Real.exp (|(logDerivMean d (18480 * 1) 1).re| * (Nat.totient (18480 * 1) : ℝ)))))
  have hX : X ≤ x := le_trans (le_max_left _ _) hxX
  have h1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxX
  have hxk : Real.exp (|(logDerivMean d (18480 * 1) 1).re| * (Nat.totient (18480 * 1) : ℝ)) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxX
  have hx0 : (0 : ℝ) < x := by linarith
  have hB : 0 ≤ C * x ^ θ := mul_nonneg hC.le (Real.rpow_nonneg hx0.le _)
  obtain ⟨p, hp1, hpx, hne, hvan⟩ :=
    excess_witness_has_last_weight_point (d : ℕ) (18480 * 1) h1 hxk hB hx
  obtain ⟨hpp, hpm⟩ := weight_point_shape (d : ℕ) (18480 * 1) hne
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hp1)
  exact ⟨x, hX, p, hp1, hpx, hpp, hpm, hne, hvan, hx,
    excess_carried_by_junction (d : ℕ) (18480 * 1) hp0 hpx hvan hx⟩

end RHClosure

assert_avoids RHClosure.offCarrier_excess_carried_by_last_weight_point : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL analyticAt_entireL

#print axioms RHClosure.offCarrier_excess_carried_by_last_weight_point

audit_external RHClosure.offCarrier_excess_carried_by_last_weight_point
