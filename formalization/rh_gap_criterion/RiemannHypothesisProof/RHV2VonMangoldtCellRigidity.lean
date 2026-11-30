/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2CanonicalPrimeCell
import RiemannHypothesisProof.PrimeHistoryFromZeros
import RhGapCriterion.Round27NTripleTransitionRigidity

/-!
# RHV2 von-Mangoldt rigidity at the contact-derived address

These objects are computed before the exact-three capture theorem.  They become the three cell
members once S29 proves that the contact interval contains exactly those three positions.
-/

noncomputable section

namespace RiemannHypothesisProof

namespace CanonicalContactCell

def firstPrime (rho : TrueNontrivialZero) : ℕ := RhGap.p (startRank rho)
def pivotPrime (rho : TrueNontrivialZero) : ℕ := RhGap.p (startRank rho + 1)
def thirdPrime (rho : TrueNontrivialZero) : ℕ := RhGap.p (startRank rho + 2)

def incomingGap (rho : TrueNontrivialZero) : ℕ := RhGap.gnat (startRank rho)
def outgoingGap (rho : TrueNontrivialZero) : ℕ := RhGap.gnat (startRank rho + 1)

theorem three_candidate_primes (rho : TrueNontrivialZero) :
    Nat.Prime (firstPrime rho) ∧ Nat.Prime (pivotPrime rho) ∧
      Nat.Prime (thirdPrime rho) := by
  exact ⟨RhGap.p_prime _, RhGap.p_prime _, RhGap.p_prime _⟩

theorem three_candidate_primes_strictly_ordered (rho : TrueNontrivialZero) :
    firstPrime rho < pivotPrime rho ∧ pivotPrime rho < thirdPrime rho := by
  exact ⟨RhGap.p_strictMono (Nat.lt_succ_self _),
    RhGap.p_strictMono (Nat.lt_succ_self _)⟩

theorem two_candidate_gaps_positive (rho : TrueNontrivialZero) :
    0 < incomingGap rho ∧ 0 < outgoingGap rho :=
  ⟨RhGap.gnat_pos _, RhGap.gnat_pos _⟩

theorem vonMangoldt_leftPrime_lock (rho : TrueNontrivialZero) :
    PrimeHistoryFromZeros (startRank rho) = firstPrime rho := by
  simpa [firstPrime, PrimeAtIndex] using ZerosReconstructPrimePositions (startRank rho)

theorem vonMangoldt_pivot_lock (rho : TrueNontrivialZero) :
    PrimeHistoryFromZeros (startRank rho + 1) = pivotPrime rho := by
  simpa [pivotPrime, PrimeAtIndex] using
    ZerosReconstructPrimePositions (startRank rho + 1)

theorem vonMangoldt_rightPrime_lock (rho : TrueNontrivialZero) :
    PrimeHistoryFromZeros (startRank rho + 2) = thirdPrime rho := by
  simpa [thirdPrime, PrimeAtIndex] using
    ZerosReconstructPrimePositions (startRank rho + 2)

theorem vonMangoldt_incomingGap_lock (rho : TrueNontrivialZero) :
    GapForPrimeFromZeros (startRank rho) = incomingGap rho := by
  simpa [incomingGap, GapForPrime] using ZerosReconstructGapForPrime (startRank rho)

theorem vonMangoldt_outgoingGap_lock (rho : TrueNontrivialZero) :
    GapForPrimeFromZeros (startRank rho + 1) = outgoingGap rho := by
  simpa [outgoingGap, GapForPrime] using
    ZerosReconstructGapForPrime (startRank rho + 1)

noncomputable def incomingOccurrence (rho : TrueNontrivialZero) :
    RhGap.ScientificRebuild20260901.TransitionOccurrence :=
  RhGap.ScientificRebuild20260901.canonicalTransitionOccurrence (startRank rho)

noncomputable def outgoingOccurrence (rho : TrueNontrivialZero) :
    RhGap.ScientificRebuild20260901.TransitionOccurrence :=
  RhGap.ScientificRebuild20260901.canonicalTransitionOccurrence (startRank rho + 1)

theorem occurrence_pair_distinct (rho : TrueNontrivialZero) :
    incomingOccurrence rho ≠ outgoingOccurrence rho :=
  RhGap.ScientificRebuild20260901.adjacentCanonicalTransitionOccurrences_ne (startRank rho)

theorem vonMangoldt_occurrence_pair_lock (rho : TrueNontrivialZero) :
    RhGap.ScientificRebuild20260901.reconstructedTripleTransitionPair (startRank rho) =
      (incomingOccurrence rho, outgoingOccurrence rho) := by
  simpa [incomingOccurrence, outgoingOccurrence,
    RhGap.ScientificRebuild20260901.canonicalTripleTransitionPair] using
    RhGap.ScientificRebuild20260901.reconstructedTripleTransitionPair_eq_canonical
      (startRank rho)

end CanonicalContactCell

end RiemannHypothesisProof
