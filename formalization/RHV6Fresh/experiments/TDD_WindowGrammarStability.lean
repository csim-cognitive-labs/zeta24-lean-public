/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.PrimeGrammarQuantitative
import RHV6Fresh.Terminal.PrimeTransitionDecomposition

/-!
# TDD — stabilité de la grammaire entre fenêtres

Ce module transforme la piste « cohérence autour de 5000 écarts » en trois niveaux
distincts :

1. une identité de raccord, démontrée sans hypothèse ;
2. une stabilité locale, qui ne suffit pas à contrôler l'accumulation ;
3. une stabilité uniforme des préfixes, qui suffit à fermer RH via le raccord
   arithmétique déjà vérifié.

La longueur de fenêtre n'est pas encodée comme une constante magique. Une longueur
candidate doit donc encore être validée par une expérience indépendante et ne peut
pas être utilisée comme prémisse universelle sans preuve.
-/

namespace RHV6Fresh

open Real RHV3Lean ArithmeticFunction

/-! ## Niveau 1 : raccord exact des fenêtres -/

theorem windowResidual_additive {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    windowResidual a c = windowResidual a b + windowResidual b c := by
  unfold windowResidual
  exact (Finset.sum_Ico_consecutive gapResidual hab hbc).symm

/-! ## Niveau 2 : candidats locaux et leur portée exacte -/

/-- Contrôle local de chaque fenêtre, sans contrôle des sommes de fenêtres successives. -/
def LocalWindowStability (η C : ℝ) : Prop :=
  0 < η ∧ 0 ≤ C ∧
    ∀ a b : ℕ, a ≤ b →
      |windowResidual a b| ≤ C * (fnPrimeAtRank b : ℝ) ^ η

/-- Contrôle uniforme des préfixes, avec la correction arithmétique exacte. -/
def PrefixRemainderStability (C : ℝ) : Prop :=
  0 ≤ C ∧
    ∀ m : ℕ,
      |windowResidual 0 m + 2 - Real.log (fnPrimeAtRank m)| ≤
        C * Real.sqrt (fnPrimeAtRank m) * Real.log (fnPrimeAtRank m) ^ 2

/-- La stabilité locale ne contient pas la règle de compensation inter-fenêtres :
elle borne chaque bloc, mais pas la somme de blocs successifs. -/
theorem local_stability_has_no_prefix_consequence
    (η C : ℝ) (_h : LocalWindowStability η C) :
    ∀ a b c : ℕ, a ≤ b → b ≤ c →
      |windowResidual a c| ≤
        |windowResidual a b| + |windowResidual b c| := by
  intro a b c hab hbc
  rw [windowResidual_additive hab hbc]
  exact abs_add_le _ _

/-! ## Niveau 3 : la condition qui ferme effectivement la chaîne -/

theorem prefix_stability_implies_RH (h : PrefixRemainderStability C) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_cumulative_residual_bound ⟨C, h.2⟩

/-- Une formulation inter-fenêtres est suffisante dès qu'elle fournit explicitement
le contrôle de tous les préfixes. La condition critique reste visible ; elle n'est
pas cachée dans une instance ni dans une définition spectrale. -/
def UniformInterWindowStability (C : ℝ) : Prop :=
  PrefixRemainderStability C ∧
    ∀ a b c : ℕ, a ≤ b → b ≤ c →
      windowResidual a c = windowResidual a b + windowResidual b c

theorem uniform_interWindow_stability_implies_RH
    (h : UniformInterWindowStability C) : RiemannHypothesis := by
  exact prefix_stability_implies_RH h.1

/-! ## Raccord vers la branche blocs/transitions -/

/-- Variante plus proche de la grammaire des transitions : une borne signée critique
des quatre transitions fournit la borne de blocs puis RH. -/
def CriticalTransitionStability (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    (∑ τ : Bool × Bool, transitionSum N τ) - (N : ℝ) ^ 2 / 2 ≤
        C * (N : ℝ) ^ (1 + (1 / 2 : ℝ)) ∧
    (N : ℝ) ^ 2 / 2 - ∑ τ : Bool × Bool, transitionSum N τ ≤
        C * (N : ℝ) ^ (1 + (1 / 2 : ℝ))

theorem critical_transition_stability_implies_prime_blocks
    (h : CriticalTransitionStability C) :
    ∀ N : ℕ, 2 ≤ N →
      |primePart N - (N : ℝ) ^ 2 / 2| ≤
        (C + 2 * Real.log 3) * (N : ℝ) ^ (1 + (1 / 2 : ℝ)) := by
  intro N hN
  exact prime_blocks_of_transition_bounds (θ := 1 / 2) (C := C) (by norm_num) (fun N' hN' => h.2 N' hN') N hN

theorem critical_transition_stability_implies_RH
    (h : CriticalTransitionStability C) : RiemannHypothesis := by
  have hblocks := critical_transition_stability_implies_prime_blocks h
  apply riemannHypothesis_iff_remainder_growth_all_eps.mpr
  intro ε hε
  let η : ℝ := 1 / 2 + ε
  have hη : 1 / 2 < η := by dsimp [η]; linarith
  have hmass : ∀ N : ℕ, 2 ≤ N →
      |primeMass N - (N : ℝ) ^ 2 / 2| ≤
        (max (C + 2 * Real.log 3) 0 + 2 / (η - 1 / 2)) *
          (N : ℝ) ^ (1 + max (1 / 2 : ℝ) η) := by
    intro N hN
    exact primeMass_blocks_of_prime_blocks (θ := 1 / 2) (C := C + 2 * Real.log 3)
      (η := η) hη hblocks N hN
  have hrem := remainder_growth_of_blocks hmass
  refine ⟨max (max (C + 2 * Real.log 3) 0 + 2 / ε) 0 * 2 ^ η +
      backgroundConst + coverConst, ?_⟩
  intro x hx
  have hmax : max (1 / 2 : ℝ) η = η := max_eq_right hη.le
  have hη0 : 0 ≤ η := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hη.le
  have hmax0 : max η 0 = η := max_eq_left hη0
  have heq : η - 1 / 2 = ε := by dsimp [η]; ring
  rw [hmax] at hrem
  rw [hmax0, heq] at hrem
  simpa [η] using hrem x hx

#print axioms windowResidual_additive
#print axioms prefix_stability_implies_RH
#print axioms critical_transition_stability_implies_prime_blocks
#print axioms critical_transition_stability_implies_RH

end RHV6Fresh
