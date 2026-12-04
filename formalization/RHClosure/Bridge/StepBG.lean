import Bridge.StepBF
import Bridge.StepAY

/-!
# E505 (BG) : ré-assemblage du critère d'exclusion avec le choix de `d` par notre densité (StepBF)

`own_twist_class_by_own_density` a l'énoncé de `own_twist_class` (StepAM) ; il est prouvé par
`own_exists_entireL_quadTwist_ne_zero` (StepBF, nos preuves) au lieu du théorème externe.
Les deux théorèmes suivants sont des copies de `offCarrier_excess_own_at_exponent` (StepAQ, AQ3) et de
`no_off_carrier_by_own_criterion_window_and_remainder` (StepAY, AY3) où `own_twist_class` est remplacé par
`own_twist_class_by_own_density`. Les définitions et la méthode sont celles de Levent Alpöge avec Claude
(paquet externe GRH, Apache 2.0) ; aucun corps de preuve externe n'a été lu.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Même énoncé que `own_twist_class` (StepAM), prouvé par `own_exists_entireL_quadTwist_ne_zero`. -/
theorem own_twist_class_by_own_density (q : ℕ) [NeZero q] {β : ℝ} (y : ℝ) (hβ : 1 / 2 < β) :
    ∃ d : Nat.Primes, d = (9240 * q - 1 : ZMod (18480 * q)) ∧
      ∀ (ξ : DirichletCharacter ℂ (18480 * q)) (s : ℂ), β ≤ s.re → |s.im| ≤ y →
        entireL (quadTwist ξ d) s ≠ 0 := by
  have ha : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [ZMod.natCast_self (18480 * q)])
  exact own_exists_entireL_quadTwist_ne_zero (N := 18480 * q) y hβ ha
    (fun d hd => class_prime_shape q d hd)

/-- Copie d'AQ3 (StepAQ) : dépassement à exposant choisi, par le critère d'E500, avec le choix de `d` par notre densité. -/
theorem offCarrier_excess_own_at_exponent_own_twist (K : RHV6Fresh.OffCarrier) {β β' : ℝ}
    (h1 : 1 / 2 < β') (h2 : β' < β)
    (h3 : β < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re) :
    ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      ∀ C : ℝ, 0 < C → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ C * x ^ (β' - 1) < primeError d (18480 * 1) x := by
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero K
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero) with hρdef
  have hρβ : β < ρ.re := h3
  have hβ : (1 / 2 : ℝ) < β := lt_trans h1 h2
  have hβ1 : β < 1 := by linarith
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  obtain ⟨d, hd, hz⟩ := own_twist_class_by_own_density 1 (|ρ.im|) hβ
  have hsh := class_prime_shape 1 d hd
  have hex : ¬ ∀ᶠ x in Filter.atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1) := by
    intro hev
    exact own_no_zero_of_primeError_le (d : ℕ) (18480 * 1) hsh.1 hsh.2 hβ hβ1 hρβ hz hev _
      (entireL_zero_of_zeta_zero hζ hρ1)
  have hfreq : ∃ᶠ x in Filter.atTop, x ^ (β - 1) < primeError d (18480 * 1) x := by
    have := Filter.not_eventually.1 hex
    exact this.mono (fun x hx ↦ not_le.1 hx)
  refine ⟨d, ?_, ?_⟩
  · first
      | exact hd
      | simpa using hd
  intro C hC X
  have hev : ∀ᶠ x : ℝ in Filter.atTop, X ≤ x ∧ 1 ≤ x ∧ C ≤ x ^ (β - β') := by
    filter_upwards [Filter.eventually_ge_atTop X, Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (sub_pos.2 h2)).eventually_ge_atTop C] with x ha hb hc
    exact ⟨ha, hb, hc⟩
  obtain ⟨x, hxf, ha, hb, hc⟩ := (hfreq.and_eventually hev).exists
  refine ⟨x, ha, ?_⟩
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ (β - 1) = x ^ (β - β') * x ^ (β' - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc C * x ^ (β' - 1) ≤ x ^ (β - β') * x ^ (β' - 1) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le _)
    _ = x ^ (β - 1) := hsplit.symm
    _ < _ := hxf

/-- Copie d'AY3 (StepAY) : aucun porteur OFF ; plafond avec notre fenêtre et notre reste exact, dépassement par le critère d'E500, premier `d` par notre densité (StepBF). -/
theorem no_off_carrier_by_own_criterion_window_remainder_and_twist : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro K
  obtain ⟨ε, hε, h1, h2, h3⟩ := aq_epsilon_data K
  obtain ⟨d, hd, hexc⟩ := offCarrier_excess_own_at_exponent_own_twist K h1 h2 h3
  have hceil := (classCeiling_by_own_window_and_remainder 1 hε d hd).2
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hceil
  obtain ⟨x, hx, hlt'⟩ := hexc 1 one_pos x₀
  have h4 := hx₀ x hx
  rw [one_mul] at hlt'
  exact absurd h4 (not_le.2 hlt')


end RHClosure

#print axioms RHClosure.own_twist_class_by_own_density
#print axioms RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist

assert_avoids RHClosure.own_twist_class_by_own_density : exists_entireL_quadTwist_ne_zero zero_density_quadTwist RHClosure.own_twist_class IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow Data.remainder_eq
assert_avoids RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist : exists_entireL_quadTwist_ne_zero zero_density_quadTwist RHClosure.own_twist_class IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow Data.remainder_eq

audit_external RHClosure.own_twist_class_by_own_density
audit_external RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist
