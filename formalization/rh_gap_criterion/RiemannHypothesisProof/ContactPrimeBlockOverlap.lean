/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# CONTACTS -> EVENEMENT PREMIER -> BLOC DE TROIS PREMIERS -> CHEVAUCHEMENT

Ce module ne confond pas les deux points reels de contact avec des nombres premiers.
Les contacts identifient le membre transporte ; une fois son evenement canonique identifie,
l'histoire premiere impose le bloc a deux transitions compose de trois premiers successifs.
Le premier central est le pivot, et von Mangoldt reconstruit exactement ce pivot, les deux gaps
et le bloc suivant. Le passage au bloc suivant est un decalage de rang +1 et les deux blocs se
recouvrent donc exactement sur deux premiers.

Aucun rang de zero, aucun nearest-prime, aucun midpoint, aucune branche publique et aucune
hypothese RH n'interviennent ici.
-/

import RiemannHypothesisProof.HarmonicTower
import RiemannHypothesisProof.PrimeBlockFirstReturn
import RiemannHypothesisProof.ChebyshevVonMangoldt

noncomputable section

namespace RiemannHypothesisProof

/-- Les deux ecarts grammaticaux portes par le bloc canonique a trois premiers. -/
def TwoGapsForPrimeBlock (n : ℕ) : ℕ × ℕ :=
  (GapForPrime n, GapForPrime (n + 1))

/-- Un evenement a deux transitions porte exactement trois premiers canoniques successifs
et exactement deux gaps premiers strictement positifs. -/
theorem CanonicalTwoTransitionEventCarriesThreePrimesAndTwoGaps (n : ℕ) :
    Nat.Prime (PrimeBlock n).1
      ∧ Nat.Prime (PrimeBlock n).2.1
      ∧ Nat.Prime (PrimeBlock n).2.2
      ∧ (PrimeBlock n).1 < (PrimeBlock n).2.1
      ∧ (PrimeBlock n).2.1 < (PrimeBlock n).2.2
      ∧ 0 < (TwoGapsForPrimeBlock n).1
      ∧ 0 < (TwoGapsForPrimeBlock n).2 := by
  have hblock := PrimeBlockContainsSuccessivePrimes n
  exact ⟨hblock.1, hblock.2.1, hblock.2.2.1,
    hblock.2.2.2.1, hblock.2.2.2.2,
    GapForPrime_pos n, GapForPrime_pos (n + 1)⟩

/-- Le pivot est exactement le premier du milieu du bloc a deux transitions. -/
theorem CanonicalEventPivotIsMiddlePrime (n : ℕ) :
    CentralPrimeForZero (CanonicalPrimeEvent.ofTwoTransitionStart n) =
      (PrimeBlock n).2.1 := by
  exact CentralPrimeForZeroBelongsToSamePrimeBlock n

/-- Le premier du milieu est l'unique premier strictement entre les deux bords du bloc. -/
theorem CanonicalEventPivotIsUniquePrimeBetweenBlockEdges
    (n : ℕ) {q : ℕ} (hq : Nat.Prime q)
    (hleft : (PrimeBlock n).1 < q)
    (hright : q < (PrimeBlock n).2.2) :
    q = CentralPrimeForZero (CanonicalPrimeEvent.ofTwoTransitionStart n) := by
  have hqmid := TwoTransitionPrimeBlockHasUniqueCentralPrime n hq hleft hright
  simpa [CentralPrimeForZeroBelongsToSamePrimeBlock n] using hqmid

/-- Von Mangoldt reconstruit exactement les trois positions et les deux gaps du meme bloc. -/
theorem VonMangoldtCertifiesThreePrimeTwoGapBlock (n : ℕ) :
    PrimeHistoryFromZeros n = (PrimeBlock n).1
      ∧ PrimeHistoryFromZeros (n + 1) = (PrimeBlock n).2.1
      ∧ PrimeHistoryFromZeros (n + 2) = (PrimeBlock n).2.2
      ∧ GapForPrimeFromZeros n = (TwoGapsForPrimeBlock n).1
      ∧ GapForPrimeFromZeros (n + 1) = (TwoGapsForPrimeBlock n).2 := by
  exact ⟨ZerosReconstructPrimePositions n,
    ZerosReconstructPrimePositions (n + 1),
    ZerosReconstructPrimePositions (n + 2),
    ZerosReconstructGapForPrime n,
    ZerosReconstructGapForPrime (n + 1)⟩

/-- Le bloc suivant commence exactement sur l'ancien pivot. -/
@[simp] theorem NextPrimeBlockStartsAtPreviousPivot (n : ℕ) :
    (PrimeBlock (n + 1)).1 = (PrimeBlock n).2.1 := by
  rfl

/-- Le pivot du bloc suivant est exactement le premier qui suit l'ancien pivot. -/
@[simp] theorem NextPrimeBlockPivotIsPrimeAfterPreviousPivot (n : ℕ) :
    (PrimeBlock (n + 1)).2.1 = (PrimeBlock n).2.2 := by
  rfl

/-- Deux blocs successifs se recouvrent donc exactement sur les deux derniers/premiers
membres communs de leur fenetre a trois premiers. -/
theorem ConsecutivePrimeBlocksOverlapOnTwoPrimes (n : ℕ) :
    ((PrimeBlock (n + 1)).1, (PrimeBlock (n + 1)).2.1) =
      ((PrimeBlock n).2.1, (PrimeBlock n).2.2) := by
  rfl

/-- Von Mangoldt certifie simultanement le pivot courant et le pivot suivant : le second est
le premier canonique immediatement apres le premier dans l'histoire reconstruite. -/
theorem VonMangoldtCertifiesSuccessorPivot (n : ℕ) :
    PrimeHistoryFromZeros (n + 1) =
        CentralPrimeForZero (CanonicalPrimeEvent.ofTwoTransitionStart n)
      ∧ PrimeHistoryFromZeros (n + 2) =
        CentralPrimeForZero (CanonicalPrimeEvent.ofTwoTransitionStart (n + 1)) := by
  constructor
  · exact (CanonicalPrimeEvent.vonMangoldt_position_lock
      (CanonicalPrimeEvent.ofTwoTransitionStart n))
  · exact (CanonicalPrimeEvent.vonMangoldt_position_lock
      (CanonicalPrimeEvent.ofTwoTransitionStart (n + 1)))

/-- Sur trois blocs consecutifs, les deux chevauchements +1 sont simultanes et rigides. -/
theorem ThreeConsecutivePrimeBlocksGiveTwoSuccessiveOverlaps (n : ℕ) :
    ((PrimeBlock (n + 1)).1, (PrimeBlock (n + 1)).2.1) =
        ((PrimeBlock n).2.1, (PrimeBlock n).2.2)
      ∧ ((PrimeBlock (n + 2)).1, (PrimeBlock (n + 2)).2.1) =
        ((PrimeBlock (n + 1)).2.1, (PrimeBlock (n + 1)).2.2) := by
  exact ⟨ConsecutivePrimeBlocksOverlapOnTwoPrimes n,
    ConsecutivePrimeBlocksOverlapOnTwoPrimes (n + 1)⟩

end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.CanonicalTwoTransitionEventCarriesThreePrimesAndTwoGaps
#print axioms RiemannHypothesisProof.CanonicalEventPivotIsMiddlePrime
#print axioms RiemannHypothesisProof.CanonicalEventPivotIsUniquePrimeBetweenBlockEdges
#print axioms RiemannHypothesisProof.VonMangoldtCertifiesThreePrimeTwoGapBlock
#print axioms RiemannHypothesisProof.ConsecutivePrimeBlocksOverlapOnTwoPrimes
#print axioms RiemannHypothesisProof.VonMangoldtCertifiesSuccessorPivot
#print axioms RiemannHypothesisProof.ThreeConsecutivePrimeBlocksGiveTwoSuccessiveOverlaps
