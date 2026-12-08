import Bridge.StepBG
import Bridge.StepBT5

/-!
# E520 (BU1) : rectifications 1-2 compilées et chaînon `CeilingAtExponent`

Définitions externes utilisées seulement par les modules importés ; aucun théorème externe appelé ici.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Rectification 1 : le rang d'un porteur OFF est unique (le premier zéro hors ligne est unique). -/
theorem offCarrier_rank_unique (K K' : RHV6Fresh.OffCarrier) : K.n = K'.n := by
  rcases lt_trichotomy K.n K'.n with h | h | h
  · exact absurd (K'.hist K.n h) (ne_of_lt K.low)
  · exact h
  · exact absurd (K.hist K'.n h) (ne_of_lt K'.low)

/-- Rectification 2 : au même `d`, dépassement à tout exposant `β' > 1/2` et limite nulle coexistent. -/
theorem excess_and_zero_limit_coexist (K : RHV6Fresh.OffCarrier) {β β' : ℝ}
    (h1 : 1 / 2 < β') (h2 : β' < β)
    (h3 : β < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re) :
    ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      (∀ C : ℝ, 0 < C → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ C * x ^ (β' - 1) < primeError d (18480 * 1) x) ∧
      Filter.Tendsto (fun x : ℝ => primeError d (18480 * 1) x) Filter.atTop (nhds 0) := by
  obtain ⟨d, hd, hex⟩ := offCarrier_excess_own_at_exponent_own_twist K h1 h2 h3
  have hsh := class_prime_shape 1 d hd
  have : Fact (d : ℕ).Prime := ⟨d.2⟩
  refine ⟨d, hd, hex, bt5_primeError_tendsto_zero (d : ℕ) (18480 * 1) ?_ hsh.2⟩
  intro h
  have := hsh.1
  omega

/-- Le chaînon global : plafond `x^(β-1)` à un exposant `β` strictement entre 1/2 et la partie réelle du zéro miroir. -/
def CeilingAtExponent (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ β : ℝ, 1 / 2 < β ∧ β < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re ∧
    ∀ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) →
      (∀ (ξ : DirichletCharacter ℂ (18480 * 1)) (s : ℂ), β ≤ s.re →
          |s.im| ≤ |(RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).im| →
          entireL (quadTwist ξ d) s ≠ 0) →
      ∀ᶠ x in Filter.atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1)

theorem no_offCarrier_of_ceilingAtExponent (K : RHV6Fresh.OffCarrier) (h : CeilingAtExponent K) :
    False := by
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero K
  obtain ⟨β, hβ, hβρ, H⟩ := h
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero) with hρdef
  have hβ1 : β < 1 := by linarith
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  obtain ⟨d, hd, hz⟩ := own_twist_class_by_own_density 1 (|ρ.im|) hβ
  have hsh := class_prime_shape 1 d hd
  have : Fact (d : ℕ).Prime := ⟨d.2⟩
  exact own_no_zero_of_primeError_le (d : ℕ) (18480 * 1) hsh.1 hsh.2 hβ hβ1 hβρ hz
    (H d hd hz) _ (entireL_zero_of_zeta_zero hζ hρ1)

/-- Rectification 1 au raccord : le premier du raccord `p_{n+1}` ne dépend pas du porteur. -/
theorem junction_prime_unique (K K' : RHV6Fresh.OffCarrier) :
    RHV3Lean.fnPrimeAtRank (K.n + 1) = RHV3Lean.fnPrimeAtRank (K'.n + 1) := by
  rw [offCarrier_rank_unique K K']

end RHClosure

assert_avoids RHClosure.offCarrier_rank_unique : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.offCarrier_rank_unique
#print axioms RHClosure.offCarrier_rank_unique
audit_external RHClosure.excess_and_zero_limit_coexist
#print axioms RHClosure.excess_and_zero_limit_coexist
audit_external RHClosure.no_offCarrier_of_ceilingAtExponent
#print axioms RHClosure.no_offCarrier_of_ceilingAtExponent
audit_external RHClosure.junction_prime_unique
#print axioms RHClosure.junction_prime_unique
