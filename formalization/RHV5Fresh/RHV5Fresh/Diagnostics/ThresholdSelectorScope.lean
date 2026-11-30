/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.ZeroOnlyContacts
import RHV3Lean.Objects.CanonicalTrueTowerState
import RHV5Fresh.Global.M9Port

/-!
# Raccord exact au sélecteur historique, et limite du raccord événementiel

La règle zéro-only est définitionnellement celle portée en RHV3. Le résultat
historique de cellule vide à grande hauteur se transporte donc sans changer
le sélecteur. L'arithmétique est uniquement un consommateur de l'état produit.

Ce contrôle ne réfute pas le contrat du vrai événement : il interdit de
déclarer que CE sélecteur le réalise sur la seule base de son round-trip.
-/

namespace RHV5Fresh.Diagnostics
open RHV3Lean

theorem thresholdState_eq_historical (z : TUpperNonTrivialZetaZero) :
    thresholdStateFromZero z = canonicalTrueTowerState z := rfl

theorem thresholdCell_empty_of_height
    (z : TUpperNonTrivialZetaZero)
    (hT : 2 * Real.pi ≤ Real.log (3 / 2) * rZeroHeight z.1) :
    sAlgebraicIntervalFoundPrimes (thresholdStateFromZero z).terminalCell = ∅ := by
  apply Finset.card_eq_zero.mp
  change nCellFoundCount (thresholdStateFromZero z).terminalCell = 0
  rw [thresholdState_eq_historical]
  exact thm_canonicalCell_foundCount_eq_zero_of_height_large z hT

theorem threshold_does_not_capture_M9_of_height
    (z : TUpperNonTrivialZetaZero)
    (hT : 2 * Real.pi ≤ Real.log (3 / 2) * rZeroHeight z.1) :
    ¬ ((thresholdStateFromZero z).contactMinus < (memberMZOccurrence z : ℝ) ∧
      (memberMZOccurrence z : ℝ) ≤ (thresholdStateFromZero z).contactPlus) := by
  intro h
  have hPrime : Nat.Prime (memberMZOccurrence z) := by
    rw [thm_M9_memberOccurrence_eq_canonicalAnchor]
    exact thm_M9_canonicalAnchor_isPrime z
  have hMem := (thm_mem_foundPrimes_iff
    (thresholdStateFromZero z).terminalCell (memberMZOccurrence z)).mpr ⟨hPrime, h⟩
  rw [thresholdCell_empty_of_height z hT] at hMem
  exact Finset.notMem_empty _ hMem

#check thresholdState_eq_historical
#check threshold_does_not_capture_M9_of_height
#print axioms thresholdState_eq_historical
#print axioms thresholdCell_empty_of_height
#print axioms threshold_does_not_capture_M9_of_height

-- Énoncé de raccord examiné, pas un théorème déclaré ni une prémisse ajoutée.
#check (∀ z : TUpperNonTrivialZetaZero,
  (thresholdStateFromZero z).contactMinus < (memberMZOccurrence z : ℝ) ∧
    (memberMZOccurrence z : ℝ) ≤ (thresholdStateFromZero z).contactPlus)

end RHV5Fresh.Diagnostics
