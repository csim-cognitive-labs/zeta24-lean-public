/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2FirstThreePrimeStage
import RiemannHypothesisProof.RHV2ForwardPrimeWindow

/-!
# RHV2 pivot-free E45 localization target

This is the exact universal object suggested by E45 after removing its experimental circularity.
E45 computed the internal branch from an already supplied E41 pivot.  Here a localization datum is
something that must eventually be PRODUCED from the genuine zero itself; the pivot index is an
output of the datum, never an input to a public constructor theorem.

At the canonical first exact-three stage and with endpoint convention `(L,R]`, the datum certifies
that the three captured primes are exactly

  p n, p(n+1), p(n+2)

and `p n` is the zero's E45 pivot (the first prime in the forward block).

This file defines the target and proves consequences from a produced datum.  It deliberately does
NOT prove that every genuine zero has such a datum, nor that two data for one zero have the same
pivot.  Those are named scientific obligations below.
-/

noncomputable section

namespace RiemannHypothesisProof
namespace RHV2PivotFreeThreePrimeLocalization

open RHV2FirstThreePrimeStage
open RHV2ForwardPrimeWindow

/-- A fully verified E45-style localization of one genuine zero. -/
structure LocalizationData (rho : TrueNontrivialZero) where
  /-- Internal tangent address; output of localization, never public input to the final theorem. -/
  k : ℤ
  /-- Universal proof that this address reaches an exact-three stage. -/
  hasThreeStage : HasExactThreePrimeStage rho k
  /-- First prime index of the exact-three interval: the E45 pivot index. -/
  pivotIndex : ℕ
  pivotIndex_ge_two : 2 ≤ pivotIndex
  /-- The predecessor is not inside `(L,R]`: it is at or left of L. -/
  predecessor_le_left : (RhGap.p (pivotIndex - 1) : ℝ) ≤ leftAt rho k
  /-- The pivot itself lies strictly after L. -/
  left_lt_pivot : leftAt rho k < (RhGap.p pivotIndex : ℝ)
  /-- The second successor is captured at the first exact-three stage. -/
  secondSuccessor_le_right :
    (RhGap.p (pivotIndex + 2) : ℝ) ≤
      rightAt rho k (firstThreePrimeStage rho k)
  /-- The next prime is excluded on the right. -/
  right_lt_next :
    rightAt rho k (firstThreePrimeStage rho k) <
      (RhGap.p (pivotIndex + 3) : ℝ)

namespace LocalizationData

variable {rho : TrueNontrivialZero} (A : LocalizationData rho)

/-- The canonical stage really has count exactly three. -/
theorem exact_three_count :
    primeCountAtStage rho A.k (firstThreePrimeStage rho A.k) = 3 :=
  firstThreePrimeStage_count_eq_three A.hasThreeStage

/-- Its stage is positive and minimal by the generic first-stage construction. -/
theorem stage_pos : 1 ≤ firstThreePrimeStage rho A.k :=
  firstThreePrimeStage_pos A.hasThreeStage

/-- The same contact pair recovers the actual zero height. -/
theorem recovers_gamma :
    RhGap.e44RecoveredGamma
      (leftAt rho A.k)
      (rightAt rho A.k (firstThreePrimeStage rho A.k))
      (firstThreePrimeStage rho A.k) = Gamma rho :=
  firstThreePrimeStage_recovers_gamma A.hasThreeStage

/-- The same contact pair recovers the actual real part. -/
theorem recovers_beta :
    RhGap.e44TangentRecoveredBeta
      (leftAt rho A.k)
      (rightAt rho A.k (firstThreePrimeStage rho A.k))
      (firstThreePrimeStage rho A.k) = Beta rho :=
  firstThreePrimeStage_recovers_beta A.hasThreeStage

/-- E45 pivot prime. -/
def pivotPrime : ℕ := pivot A.pivotIndex
/-- E45 first successor. -/
def successorPrime : ℕ := successor A.pivotIndex
/-- E45 second successor. -/
def secondSuccessorPrime : ℕ := secondSuccessor A.pivotIndex

/-- All three members of the forward readout are genuine primes. -/
theorem forward_three_primes :
    Nat.Prime A.pivotPrime ∧ Nat.Prime A.successorPrime ∧
      Nat.Prime A.secondSuccessorPrime := by
  simpa [pivotPrime, successorPrime, secondSuccessorPrime] using
    RHV2ForwardPrimeWindow.three_primes A.pivotIndex

/-- Their canonical order is strict. -/
theorem forward_order :
    A.pivotPrime < A.successorPrime ∧ A.successorPrime < A.secondSuccessorPrime := by
  simpa [pivotPrime, successorPrime, secondSuccessorPrime] using
    RHV2ForwardPrimeWindow.strictly_ordered A.pivotIndex

/-- Von Mangoldt certifies all three positions at the localized indices. -/
theorem vonMangoldt_three_position_lock :
    RhGap.zerosPrimePosition A.pivotIndex = A.pivotPrime ∧
    RhGap.zerosPrimePosition (A.pivotIndex + 1) = A.successorPrime ∧
    RhGap.zerosPrimePosition (A.pivotIndex + 2) = A.secondSuccessorPrime := by
  exact ⟨by simpa [pivotPrime] using
      RHV2ForwardPrimeWindow.vonMangoldt_pivot_lock A.pivotIndex,
    by simpa [successorPrime] using
      RHV2ForwardPrimeWindow.vonMangoldt_successor_lock A.pivotIndex,
    by simpa [secondSuccessorPrime] using
      RHV2ForwardPrimeWindow.vonMangoldt_secondSuccessor_lock A.pivotIndex⟩

/-- Von Mangoldt certifies the two E45 contact-read gaps. -/
theorem vonMangoldt_two_gap_lock :
    RhGap.zerosPrimeGap A.pivotIndex = firstGap A.pivotIndex ∧
      RhGap.zerosPrimeGap (A.pivotIndex + 1) = secondGap A.pivotIndex :=
  RHV2ForwardPrimeWindow.vonMangoldt_gap_pair_lock A.pivotIndex

end LocalizationData

/-- Existence target: every genuine positive-height zero admits an E45 localization WITHOUT a
supplied pivot.  Defined, not yet proved. -/
def PivotFreeLocalizationExists : Prop :=
  ∀ rho : TrueNontrivialZero, Nonempty (LocalizationData rho)

/-- Uniqueness target: any two valid pivot-free localizations of the same member identify the same
pivot index.  This is needed to glue two pairwise E47 bridges through the middle zero. -/
def PivotFreePivotUnique : Prop :=
  ∀ (rho : TrueNontrivialZero) (A B : LocalizationData rho),
    A.pivotIndex = B.pivotIndex

end RHV2PivotFreeThreePrimeLocalization
end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.RHV2PivotFreeThreePrimeLocalization.LocalizationData.exact_three_count
#print axioms RiemannHypothesisProof.RHV2PivotFreeThreePrimeLocalization.LocalizationData.recovers_beta
#print axioms RiemannHypothesisProof.RHV2PivotFreeThreePrimeLocalization.LocalizationData.vonMangoldt_three_position_lock
