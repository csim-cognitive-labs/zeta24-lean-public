/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.CellPrimeReadout
import RHV5Fresh.Off.M9AuthenticMirror

/-!
# Lecture orientee de la cellule authentique propre

Ce fichier calcule la lecture au `selectedAddress` propre du membre.  La
localisation M9 place l'occurrence dans `[C-, C+)`; en sens inverse, la lecture
est le premier evenement apres `C-`.  Les deux coincident exactement dans les
deux cas de bord enonces ci-dessous.  Aucun etage d'un autre membre n'intervient.
-/

namespace RHV5Fresh

open RHV3Lean

/-- L'occurrence propre est encadree, en rang, par les deux contacts de la
cellule authentique propre. -/
theorem authentic_occurrence_edgeRank_bracket (z : TUpperNonTrivialZetaZero) :
    nEdgePrimeRank (authenticStateFromZero z).contactMinus ≤
        nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
      nEdgePrimeRank (memberMZOccurrence z : ℝ) ≤
        nEdgePrimeRank (authenticStateFromZero z).contactPlus := by
  exact ⟨thm_edgeRank_mono (authentic_occurrence_localized z).1,
    thm_edgeRank_mono (authentic_occurrence_localized z).2.le⟩

/-- Au sens inverse, la cellule authentique est lue a sa propre adresse et
vaut le minimum entre le premier rang apres `C-` et le rang au bord `C+`. -/
theorem authentic_orientedReading_reversed
    (z : TUpperNonTrivialZetaZero)
    (hβ : (1 : ℝ) / 2 < rZeroRadialPosition z.1) :
    orientedReading z (selectedAddress z) =
      min (nEdgePrimeRank (authenticStateFromZero z).contactMinus + 1)
        (nEdgePrimeRank (authenticStateFromZero z).contactPlus) := by
  unfold orientedReading
  rw [if_pos (thm_reversed_of_lt z hβ)]
  rfl

private theorem min_succ_eq_middle_iff {l r u : ℕ}
    (hl : l ≤ r) (hu : r ≤ u) :
    min (l + 1) u = r ↔ l + 1 = r ∨ (l = r ∧ u = r) := by
  omega

/-- Calcul exact de la soudure a l'occurrence propre en sens inverse.

La lecture vaut le rang de `p` exactement si `p` est le premier evenement
apres `C-`, ou si `C-` porte deja ce rang et aucun nouvel evenement n'apparait
avant `C+`.  La seule localisation `[C-, C+)` ne choisit aucun de ces cas. -/
theorem authentic_reversed_reading_eq_occurrence_iff
    (z : TUpperNonTrivialZetaZero)
    (hβ : (1 : ℝ) / 2 < rZeroRadialPosition z.1) :
    orientedReading z (selectedAddress z) =
        nEdgePrimeRank (memberMZOccurrence z : ℝ) ↔
      nEdgePrimeRank (authenticStateFromZero z).contactMinus + 1 =
          nEdgePrimeRank (memberMZOccurrence z : ℝ) ∨
        (nEdgePrimeRank (authenticStateFromZero z).contactMinus =
            nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
          nEdgePrimeRank (authenticStateFromZero z).contactPlus =
            nEdgePrimeRank (memberMZOccurrence z : ℝ)) := by
  rw [authentic_orientedReading_reversed z hβ]
  exact min_succ_eq_middle_iff
    (authentic_occurrence_edgeRank_bracket z).1
    (authentic_occurrence_edgeRank_bracket z).2

/-- Meme calcul pour le lecteur premier local.  Cette equivalence est la forme
exacte du raccord `cellule authentique propre -> occurrence M9`; elle ne
l'affirme pas universellement. -/
theorem authentic_primeRead_eq_occurrence_iff
    (z : TUpperNonTrivialZetaZero)
    (hβ : (1 : ℝ) / 2 < rZeroRadialPosition z.1) :
    primeReadFromTowerCell z (selectedAddress z) = memberMZOccurrence z ↔
      nEdgePrimeRank (authenticStateFromZero z).contactMinus + 1 =
          nEdgePrimeRank (memberMZOccurrence z : ℝ) ∨
        (nEdgePrimeRank (authenticStateFromZero z).contactMinus =
            nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
          nEdgePrimeRank (authenticStateFromZero z).contactPlus =
            nEdgePrimeRank (memberMZOccurrence z : ℝ)) := by
  rw [primeReadFromTowerCell_eq_memberOccurrence_iff]
  exact authentic_reversed_reading_eq_occurrence_iff z hβ

/-- La non-lecture demandee a la frontiere M est exactement la negation des
deux cas arithmetiques precedents. -/
theorem authentic_reversed_reading_ne_occurrence_iff
    (z : TUpperNonTrivialZetaZero)
    (hβ : (1 : ℝ) / 2 < rZeroRadialPosition z.1) :
    orientedReading z (selectedAddress z) ≠
        nEdgePrimeRank (memberMZOccurrence z : ℝ) ↔
      ¬ (nEdgePrimeRank (authenticStateFromZero z).contactMinus + 1 =
            nEdgePrimeRank (memberMZOccurrence z : ℝ) ∨
          (nEdgePrimeRank (authenticStateFromZero z).contactMinus =
              nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
            nEdgePrimeRank (authenticStateFromZero z).contactPlus =
              nEdgePrimeRank (memberMZOccurrence z : ℝ))) :=
  not_congr (authentic_reversed_reading_eq_occurrence_iff z hβ)

/-- Specialisation a la deuxieme Tour vraiment miroir.  Son etat et son adresse
sont recalcules par le meme producteur, avec les donnees propres du miroir. -/
theorem authentic_off_mirror_primeRead_eq_occurrence_iff
    (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < (1 : ℝ) / 2) :
    primeReadFromTowerCell (zUpperMirrorZero z)
        (selectedAddress (zUpperMirrorZero z)) =
          memberMZOccurrence (zUpperMirrorZero z) ↔
      nEdgePrimeRank
            (authenticStateFromZero (zUpperMirrorZero z)).contactMinus + 1 =
          nEdgePrimeRank
            (memberMZOccurrence (zUpperMirrorZero z) : ℝ) ∨
        (nEdgePrimeRank
              (authenticStateFromZero (zUpperMirrorZero z)).contactMinus =
            nEdgePrimeRank
              (memberMZOccurrence (zUpperMirrorZero z) : ℝ) ∧
          nEdgePrimeRank
              (authenticStateFromZero (zUpperMirrorZero z)).contactPlus =
            nEdgePrimeRank
              (memberMZOccurrence (zUpperMirrorZero z) : ℝ)) :=
  authentic_primeRead_eq_occurrence_iff (zUpperMirrorZero z)
    (thm_mirror_radial_gt z hβ)

end RHV5Fresh

#print axioms RHV5Fresh.authentic_occurrence_edgeRank_bracket
#print axioms RHV5Fresh.authentic_reversed_reading_eq_occurrence_iff
#print axioms RHV5Fresh.authentic_primeRead_eq_occurrence_iff
#print axioms RHV5Fresh.authentic_reversed_reading_ne_occurrence_iff
#print axioms RHV5Fresh.authentic_off_mirror_primeRead_eq_occurrence_iff
