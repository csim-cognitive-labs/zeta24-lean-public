/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2ThreeZeroOverlap

/-!
# RHV2 oriented grammar fragment on pivot-free E45 localizations

A localization datum already certifies the zero's first exact-three contact stage and its forward
pivot index.  The canonical and zero-reconstructed grammars are therefore compared at that derived
index, never at a center metric or externally supplied rank.
-/

noncomputable section

namespace RiemannHypothesisProof

open RHV2PivotFreeThreePrimeLocalization
open RHV2ForwardPrimeWindow
open RHV2ThreeZeroOverlap

inductive MemberTransitionSense where
  | forward
  | reverse
  deriving DecidableEq

def MemberTransitionSense.reversed : MemberTransitionSense → MemberTransitionSense
  | .forward => .reverse
  | .reverse => .forward

@[simp] theorem MemberTransitionSense.reversed_involutive (s : MemberTransitionSense) :
    s.reversed.reversed = s := by cases s <;> rfl

def memberTransitionSense (rho : TrueNontrivialZero) : MemberTransitionSense :=
  if Beta rho < 1 / 2 then .forward else .reverse

theorem off_mirror_reverses_transition_sense
    (rho : TrueNontrivialZero) (hoff : Beta rho ≠ 1 / 2) :
    memberTransitionSense (functionalMirror_trueNontrivialZero rho) =
      (memberTransitionSense rho).reversed := by
  by_cases hleft : Beta rho < 1 / 2
  · have hmirror : ¬ 1 - Beta rho < 1 / 2 := by linarith
    simp only [memberTransitionSense, functionalMirror_trueNontrivialZero_beta]
    rw [if_neg hmirror, if_pos hleft]
    rfl
  · have hright : 1 / 2 < Beta rho := by
      have hle : 1 / 2 ≤ Beta rho := le_of_not_gt hleft
      exact lt_of_le_of_ne hle (Ne.symm hoff)
    have hmirror : 1 - Beta rho < 1 / 2 := by linarith
    simp only [memberTransitionSense, functionalMirror_trueNontrivialZero_beta]
    rw [if_pos hmirror, if_neg hleft]
    rfl

namespace RHV2GrammarFragment

noncomputable def canonicalForwardTwoGapGrammar (n : ℕ) : PrimeGrammar n 2 :=
  PrimeGrammarAt n 2

noncomputable def reconstructedForwardTwoGapGrammar (n : ℕ) :
    RhGap.CompleteGrammarBlock n 2 :=
  PrimeGrammarFromZeros n 2

theorem vonMangoldt_forwardTwoGapGrammar_lock (n : ℕ) :
    reconstructedForwardTwoGapGrammar n = canonicalForwardTwoGapGrammar n := by
  exact ZerosReconstructWholePrimeGrammar n 2

noncomputable def firstOccurrenceAt (n : ℕ) :
    RhGap.ScientificRebuild20260901.TransitionOccurrence :=
  RhGap.ScientificRebuild20260901.canonicalTransitionOccurrence n

noncomputable def secondOccurrenceAt (n : ℕ) :
    RhGap.ScientificRebuild20260901.TransitionOccurrence :=
  RhGap.ScientificRebuild20260901.canonicalTransitionOccurrence (n + 1)

theorem forward_occurrences_distinct (n : ℕ) :
    firstOccurrenceAt n ≠ secondOccurrenceAt n := by
  simpa [firstOccurrenceAt, secondOccurrenceAt] using
    (RhGap.ScientificRebuild20260901.adjacentCanonicalTransitionOccurrences_ne n)

/-- One pivot-free localization anchors exactly one forward canonical/reconstructed grammar block. -/
theorem localization_anchors_forward_grammar
    {rho : TrueNontrivialZero} (A : LocalizationData rho) :
    reconstructedForwardTwoGapGrammar A.pivotIndex =
      canonicalForwardTwoGapGrammar A.pivotIndex :=
  vonMangoldt_forwardTwoGapGrammar_lock A.pivotIndex

abbrev OrientedTransitionOccurrence :=
  RhGap.ScientificRebuild20260901.TransitionOccurrence × MemberTransitionSense

noncomputable def orientedFirstOccurrence
    {rho : TrueNontrivialZero} (A : LocalizationData rho) :
    OrientedTransitionOccurrence :=
  (firstOccurrenceAt A.pivotIndex, memberTransitionSense rho)

noncomputable def orientedSecondOccurrence
    {rho : TrueNontrivialZero} (A : LocalizationData rho) :
    OrientedTransitionOccurrence :=
  (secondOccurrenceAt A.pivotIndex, memberTransitionSense rho)

noncomputable def orientedOccurrencePair
    {rho : TrueNontrivialZero} (A : LocalizationData rho) :
    OrientedTransitionOccurrence × OrientedTransitionOccurrence :=
  (orientedFirstOccurrence A, orientedSecondOccurrence A)

theorem oriented_occurrences_keep_distinct_prime_positions
    {rho : TrueNontrivialZero} (A : LocalizationData rho) :
    orientedFirstOccurrence A ≠ orientedSecondOccurrence A := by
  intro h
  exact forward_occurrences_distinct A.pivotIndex (congrArg (fun x => x.1) h)

/-- At any common arithmetic index, functional reflection reverses the member-sensitive orientation.
This theorem intentionally does not assert that the mirror receives the same localization. -/
theorem off_mirror_orientation_reversed_at_index
    (rho : TrueNontrivialZero) (n : ℕ) (hoff : Beta rho ≠ 1 / 2) :
    memberTransitionSense (functionalMirror_trueNontrivialZero rho) =
      (memberTransitionSense rho).reversed :=
  off_mirror_reverses_transition_sense rho hoff

/-- A successful three-zero chain carries two consecutive forward grammar locks at the first two
localized pivot indices. -/
theorem threeZeroChain_twoForwardGrammarLocks
    (W : ThreeConsecutiveTrueZeros) (h : W.PrimeSuccessorChain) :
    ∃ (A0 : LocalizationData W.z0) (A1 : LocalizationData W.z1)
        (A2 : LocalizationData W.z2),
      A1.pivotIndex = A0.pivotIndex + 1 ∧
      A2.pivotIndex = A1.pivotIndex + 1 ∧
      reconstructedForwardTwoGapGrammar A0.pivotIndex =
        canonicalForwardTwoGapGrammar A0.pivotIndex ∧
      reconstructedForwardTwoGapGrammar A1.pivotIndex =
        canonicalForwardTwoGapGrammar A1.pivotIndex := by
  obtain ⟨A0, A1, A2, h01, h12⟩ := h
  exact ⟨A0, A1, A2, h01, h12,
    localization_anchors_forward_grammar A0,
    localization_anchors_forward_grammar A1⟩

end RHV2GrammarFragment
end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.RHV2GrammarFragment.vonMangoldt_forwardTwoGapGrammar_lock
#print axioms RiemannHypothesisProof.RHV2GrammarFragment.localization_anchors_forward_grammar
#print axioms RiemannHypothesisProof.RHV2GrammarFragment.threeZeroChain_twoForwardGrammarLocks
