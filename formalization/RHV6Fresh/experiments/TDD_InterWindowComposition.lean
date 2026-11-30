/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.PrimeGrammarQuantitative

/-! E361: raccord exact des fenêtres. Les lois supplémentaires observées ne sont
pas supposées; seule l'additivité arithmétique est formalisée. -/
namespace RHV6Fresh
open RHV3Lean ArithmeticFunction

theorem interwindow_residual_composition {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    windowResidual a c = windowResidual a b + windowResidual b c := by
  unfold windowResidual
  exact (Finset.sum_Ico_consecutive gapResidual hab hbc).symm

theorem interwindow_class_partition (m : ℕ) :
    windowResidual 0 m = ∑ d ∈ Finset.range 6, classResidualSum d m :=
  windowResidual_class_partition m

#print axioms interwindow_residual_composition
#print axioms interwindow_class_partition
end RHV6Fresh
