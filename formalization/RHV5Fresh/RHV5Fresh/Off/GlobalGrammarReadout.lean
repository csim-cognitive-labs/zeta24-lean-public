/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.AuthenticOrientedReadout
import RHV5Fresh.Off.PassageArithmetic

/-!
# Compteur grammatical global et lecture de la cellule authentique

Ce module compose le compteur global `M^Z = M` avec le calcul exact de la
lecture orientee de la cellule authentique propre.  Sur deux membres
consecutifs, les rangs de leurs occurrences different exactement de un.

Pour le second membre lu en sens inverse, cette information ne refute aucun
des deux cas de `authentic_reversed_reading_eq_occurrence_iff` : elle les
reecrit respectivement en

* `rank(C-) = rank(Occ(a))`, ou
* `rank(C-) = rank(C+) = rank(Occ(a)) + 1`.

Le resultat isole ainsi la frontiere arithmetique exacte sans ajouter de loi de
cellule, de selecteur ou de soudure.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Le compteur global de la grammaire avance exactement de un entre les
occurrences `M^Z` de deux vrais membres consecutifs. -/
theorem globalGrammar_occurrenceRank_succ
    {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    nEdgePrimeRank (memberMZOccurrence b : ℝ) =
      nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1 := by
  rw [thm_edgeRank_occurrence, thm_edgeRank_occurrence,
    thm_zeroSourceIndex_succ_of_consecutive a.2 hab]

/-- Forme globale exacte des deux cas compatibles avec la lecture inverse de
la cellule authentique propre du second membre. -/
theorem authentic_reversed_reading_eq_globalCount_iff
    {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (hβb : (1 : ℝ) / 2 < rZeroRadialPosition b.1) :
    orientedReading b (selectedAddress b) =
        nEdgePrimeRank (memberMZOccurrence b : ℝ) ↔
      nEdgePrimeRank (authenticStateFromZero b).contactMinus =
          nEdgePrimeRank (memberMZOccurrence a : ℝ) ∨
        (nEdgePrimeRank (authenticStateFromZero b).contactMinus =
            nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1 ∧
          nEdgePrimeRank (authenticStateFromZero b).contactPlus =
            nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1) := by
  rw [authentic_reversed_reading_eq_occurrence_iff b hβb,
    globalGrammar_occurrenceRank_succ hab]
  omega

/-- Meme reduction pour l'identite du premier lu. Elle montre exactement ce
qu'il reste a exclure pour obtenir une non-lecture de l'occurrence de `b`. -/
theorem authentic_primeRead_eq_globalOccurrence_iff
    {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (hβb : (1 : ℝ) / 2 < rZeroRadialPosition b.1) :
    primeReadFromTowerCell b (selectedAddress b) = memberMZOccurrence b ↔
      nEdgePrimeRank (authenticStateFromZero b).contactMinus =
          nEdgePrimeRank (memberMZOccurrence a : ℝ) ∨
        (nEdgePrimeRank (authenticStateFromZero b).contactMinus =
            nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1 ∧
          nEdgePrimeRank (authenticStateFromZero b).contactPlus =
            nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1) := by
  rw [authentic_primeRead_eq_occurrence_iff b hβb,
    globalGrammar_occurrenceRank_succ hab]
  omega

/-- La non-lecture terminale est exactement la negation des deux configurations
globales restantes. Le compteur `M^Z = M` ne fournit pas cette negation. -/
theorem authentic_primeRead_ne_globalOccurrence_iff
    {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (hβb : (1 : ℝ) / 2 < rZeroRadialPosition b.1) :
    primeReadFromTowerCell b (selectedAddress b) ≠ memberMZOccurrence b ↔
      ¬ (nEdgePrimeRank (authenticStateFromZero b).contactMinus =
            nEdgePrimeRank (memberMZOccurrence a : ℝ) ∨
          (nEdgePrimeRank (authenticStateFromZero b).contactMinus =
              nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1 ∧
            nEdgePrimeRank (authenticStateFromZero b).contactPlus =
              nEdgePrimeRank (memberMZOccurrence a : ℝ) + 1)) :=
  not_congr (authentic_primeRead_eq_globalOccurrence_iff hab hβb)

end RHV5Fresh

#print axioms RHV5Fresh.globalGrammar_occurrenceRank_succ
#print axioms RHV5Fresh.authentic_reversed_reading_eq_globalCount_iff
#print axioms RHV5Fresh.authentic_primeRead_eq_globalOccurrence_iff
#print axioms RHV5Fresh.authentic_primeRead_ne_globalOccurrence_iff
