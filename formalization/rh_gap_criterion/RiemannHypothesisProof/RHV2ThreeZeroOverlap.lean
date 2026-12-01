/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2TwoZeroPrimeBridge

/-!
# RHV2 three-zero / two-overlap route

Three consecutive zeros are the minimal local unit.  Each adjacent pair is localized by the E47
successor-pivot bridge.  The two pairwise localizations of the middle zero need not be definitionally
the same object, so their pivot indices are identified by the separate pivot-free uniqueness law.
Only after that identification do the two forward prime-window overlaps compose.
-/

noncomputable section

namespace RiemannHypothesisProof
namespace RHV2ThreeZeroOverlap

open RHV2PivotFreeThreePrimeLocalization
open RHV2ForwardPrimeWindow
open RHV2TwoZeroPrimeBridge

structure ThreeConsecutiveTrueZeros where
  z0 : TrueNontrivialZero
  z1 : TrueNontrivialZero
  z2 : TrueNontrivialZero
  consecutive01 : ConsecutiveByHeight z0 z1
  consecutive12 : ConsecutiveByHeight z1 z2

namespace ThreeConsecutiveTrueZeros

def pair01 (W : ThreeConsecutiveTrueZeros) : TwoConsecutiveTrueZeros where
  leftZero := W.z0
  rightZero := W.z1
  consecutive := W.consecutive01

def pair12 (W : ThreeConsecutiveTrueZeros) : TwoConsecutiveTrueZeros where
  leftZero := W.z1
  rightZero := W.z2
  consecutive := W.consecutive12

/-- One coherent localization triple whose pivot indices are successive. -/
def PrimeSuccessorChain (W : ThreeConsecutiveTrueZeros) : Prop :=
  ∃ (A0 : LocalizationData W.z0) (A1 : LocalizationData W.z1)
      (A2 : LocalizationData W.z2),
    A1.pivotIndex = A0.pivotIndex + 1 ∧
    A2.pivotIndex = A1.pivotIndex + 1

/-- Two pair bridges compose once pivot uniqueness is available for the middle member. -/
theorem primeSuccessorChain_of_pairBridges
    (huniq : PivotFreePivotUnique)
    (W : ThreeConsecutiveTrueZeros)
    (h01 : W.pair01.SuccessorPivotBridge)
    (h12 : W.pair12.SuccessorPivotBridge) :
    W.PrimeSuccessorChain := by
  obtain ⟨A0, A1a, h01idx⟩ := h01
  obtain ⟨A1b, A2, h12idx⟩ := h12
  have hmid : A1b.pivotIndex = A1a.pivotIndex :=
    huniq W.z1 A1b A1a
  refine ⟨A0, A1a, A2, h01idx, ?_⟩
  rw [← hmid]
  exact h12idx

/-- A coherent triple gives both pairwise bridges immediately. -/
theorem pairBridges_of_primeSuccessorChain
    (W : ThreeConsecutiveTrueZeros)
    (h : W.PrimeSuccessorChain) :
    W.pair01.SuccessorPivotBridge ∧ W.pair12.SuccessorPivotBridge := by
  obtain ⟨A0, A1, A2, h01, h12⟩ := h
  exact ⟨⟨A0, A1, h01⟩, ⟨A1, A2, h12⟩⟩

/-- The three forward windows overlap successively on two canonical primes. -/
theorem two_successive_prime_window_overlaps
    (W : ThreeConsecutiveTrueZeros) (h : W.PrimeSuccessorChain) :
    ∃ (A0 : LocalizationData W.z0) (A1 : LocalizationData W.z1)
        (A2 : LocalizationData W.z2),
      A1.pivotIndex = A0.pivotIndex + 1 ∧
      A2.pivotIndex = A1.pivotIndex + 1 ∧
      (pivot A1.pivotIndex, successor A1.pivotIndex) =
        (successor A0.pivotIndex, secondSuccessor A0.pivotIndex) ∧
      (pivot A2.pivotIndex, successor A2.pivotIndex) =
        (successor A1.pivotIndex, secondSuccessor A1.pivotIndex) := by
  obtain ⟨A0, A1, A2, h01, h12⟩ := h
  refine ⟨A0, A1, A2, h01, h12, ?_, ?_⟩
  · subst A1.pivotIndex
    exact successor_window_overlap A0.pivotIndex
  · subst A2.pivotIndex
    exact successor_window_overlap A1.pivotIndex

/-- The shared gaps are the same indexed canonical occurrences. -/
theorem two_successive_gap_overlaps
    (W : ThreeConsecutiveTrueZeros) (h : W.PrimeSuccessorChain) :
    ∃ (A0 : LocalizationData W.z0) (A1 : LocalizationData W.z1)
        (A2 : LocalizationData W.z2),
      A1.pivotIndex = A0.pivotIndex + 1 ∧
      A2.pivotIndex = A1.pivotIndex + 1 ∧
      firstGap A1.pivotIndex = secondGap A0.pivotIndex ∧
      firstGap A2.pivotIndex = secondGap A1.pivotIndex := by
  obtain ⟨A0, A1, A2, h01, h12⟩ := h
  refine ⟨A0, A1, A2, h01, h12, ?_, ?_⟩
  · subst A1.pivotIndex
    exact successor_gap_overlap A0.pivotIndex
  · subst A2.pivotIndex
    exact successor_gap_overlap A1.pivotIndex

/-- E47's two adjacent numerical prime-gap identities. -/
theorem two_E47_prime_gap_equalities
    (W : ThreeConsecutiveTrueZeros) (h : W.PrimeSuccessorChain) :
    ∃ (A0 : LocalizationData W.z0) (A1 : LocalizationData W.z1)
        (A2 : LocalizationData W.z2),
      A1.pivotIndex = A0.pivotIndex + 1 ∧
      A2.pivotIndex = A1.pivotIndex + 1 ∧
      firstGap A0.pivotIndex = A1.pivotPrime - A0.pivotPrime ∧
      firstGap A1.pivotIndex = A2.pivotPrime - A1.pivotPrime := by
  obtain ⟨A0, A1, A2, h01, h12⟩ := h
  refine ⟨A0, A1, A2, h01, h12, ?_, ?_⟩
  · simp [firstGap, RhGap.gnat, LocalizationData.pivotPrime,
      RHV2ForwardPrimeWindow.pivot, h01]
  · simp [firstGap, RhGap.gnat, LocalizationData.pivotPrime,
      RHV2ForwardPrimeWindow.pivot, h12]

/-- Von Mangoldt independently certifies all three localized pivot positions. -/
theorem three_pivots_vonMangoldt_locked
    (W : ThreeConsecutiveTrueZeros) (h : W.PrimeSuccessorChain) :
    ∃ (A0 : LocalizationData W.z0) (A1 : LocalizationData W.z1)
        (A2 : LocalizationData W.z2),
      A1.pivotIndex = A0.pivotIndex + 1 ∧
      A2.pivotIndex = A1.pivotIndex + 1 ∧
      RhGap.zerosPrimePosition A0.pivotIndex = A0.pivotPrime ∧
      RhGap.zerosPrimePosition A1.pivotIndex = A1.pivotPrime ∧
      RhGap.zerosPrimePosition A2.pivotIndex = A2.pivotPrime := by
  obtain ⟨A0, A1, A2, h01, h12⟩ := h
  exact ⟨A0, A1, A2, h01, h12,
    A0.vonMangoldt_three_position_lock.1,
    A1.vonMangoldt_three_position_lock.1,
    A2.vonMangoldt_three_position_lock.1⟩

end ThreeConsecutiveTrueZeros

/-- Global three-zero consequence of the pair law plus pivot localization uniqueness. -/
theorem threeZeroPrimeChain_of_twoZeroLaw
    (Hsucc : TwoZeroSuccessorPrimeLaw)
    (Huniq : PivotFreePivotUnique)
    (W : ThreeConsecutiveTrueZeros) : W.PrimeSuccessorChain := by
  exact W.primeSuccessorChain_of_pairBridges Huniq (Hsucc W.pair01) (Hsucc W.pair12)

end RHV2ThreeZeroOverlap
end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.RHV2ThreeZeroOverlap.ThreeConsecutiveTrueZeros.primeSuccessorChain_of_pairBridges
#print axioms RiemannHypothesisProof.RHV2ThreeZeroOverlap.ThreeConsecutiveTrueZeros.two_successive_prime_window_overlaps
#print axioms RiemannHypothesisProof.RHV2ThreeZeroOverlap.threeZeroPrimeChain_of_twoZeroLaw
