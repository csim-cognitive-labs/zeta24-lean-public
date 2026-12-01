/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.PrimeTransitionDecomposition
import RHV6Fresh.Terminal.RemainderExponent

/-!
# Boucle de raffinement arithmétique

Cette chaîne descend explicitement les TDD de l'exposant critique vers les
objets premiers. Elle ne déclare aucune de ses conditions comme démontrée :
chaque maillon expose l'obligation suivante.

`transitions critiques → blocs premiers critiques → reste en 1/2+ε → RH`.

Le code existant ferme déjà les flèches, mais ne ferme pas la première. La
borne démontrée `primeMass_block_linear` reste à l'exposant `2`.
-/

namespace RHV6Fresh

def CriticalPrimeBlockBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |primePart N - (N : ℝ) ^ 2 / 2| ≤ C * (N : ℝ) ^ (1 + (1 / 2 : ℝ))

def CriticalTransitionBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ((∑ τ : Bool × Bool, transitionSum N τ) - (N : ℝ) ^ 2 / 2 ≤
        C * (N : ℝ) ^ (1 + (1 / 2 : ℝ))) ∧
    ((N : ℝ) ^ 2 / 2 - ∑ τ : Bool × Bool, transitionSum N τ ≤
        C * (N : ℝ) ^ (1 + (1 / 2 : ℝ)))

/-! ## Raffinement 1 : transitions → blocs premiers -/

theorem criticalTransitionBound_implies_criticalPrimeBlockBound
    (h : CriticalTransitionBound) : CriticalPrimeBlockBound := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 2 * Real.log 3, ?_⟩
  exact prime_blocks_of_transition_bounds (by norm_num) hC

/-! ## Raffinement 2 : blocs premiers `N^(3/2)` → famille du reste -/

theorem criticalPrimeBlockBound_implies_epsilon_remainder
    (h : CriticalPrimeBlockBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 < x →
      ‖smoothedRemainder x‖ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨C, hC⟩ := h
  intro ε hε
  let η : ℝ := 1 / 2 + ε
  have hη : 1 / 2 < η := by simp only [η]; linarith
  have hmass := primeMass_blocks_of_prime_blocks hη hC
  have hrest := remainder_growth_of_blocks hmass
  have hmax₁ : max (1 / 2 : ℝ) η = η := max_eq_right hη.le
  have hmax₂ : max η 0 = η := max_eq_left (by linarith)
  refine ⟨max (max C 0 + 2 / (η - 1 / 2)) 0 * 2 ^ η + backgroundConst + coverConst, ?_⟩
  intro x hx
  change ‖smoothedRemainder x‖ ≤
    (max (max C 0 + 2 / (η - 1 / 2)) 0 * 2 ^ η + backgroundConst + coverConst) * x ^ η
  rw [hmax₁, hmax₂] at hrest
  simpa using hrest x hx

/-! ## Raffinement 3 : extraction de la fermeture RH -/

theorem criticalPrimeBlockBound_implies_RH
    (h : CriticalPrimeBlockBound) : RiemannHypothesis := by
  apply riemannHypothesis_iff_remainder_growth_all_eps.mpr
  exact criticalPrimeBlockBound_implies_epsilon_remainder h

theorem criticalTransitionBound_implies_RH
    (h : CriticalTransitionBound) : RiemannHypothesis :=
  criticalPrimeBlockBound_implies_RH
    (criticalTransitionBound_implies_criticalPrimeBlockBound h)

/-! ## Niveau effectivement démontré par les premiers actuels -/

theorem acquired_primeMass_bound_is_only_linear_exponent :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |primeMass N - (N : ℝ) ^ 2 / 2| ≤ C * (N : ℝ) ^ (1 + (1 : ℝ)) := by
  exact ⟨Real.log 4 + 5, fun N _ => primeMass_block_linear N⟩

#print axioms criticalTransitionBound_implies_criticalPrimeBlockBound
#print axioms criticalPrimeBlockBound_implies_epsilon_remainder
#print axioms criticalPrimeBlockBound_implies_RH
#print axioms criticalTransitionBound_implies_RH
#print axioms acquired_primeMass_bound_is_only_linear_exponent

end RHV6Fresh
