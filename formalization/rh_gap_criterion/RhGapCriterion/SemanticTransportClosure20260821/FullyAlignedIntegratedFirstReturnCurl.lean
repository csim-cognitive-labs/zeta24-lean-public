/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedFirstReturnGrammarSupport

/-!
# Fully aligned integrated first-return curl

This module continues the active S15 composition.  It adds no scientific premise.

The first-return support theorem already proves that the canonical grammar weights on the
aligned block are exactly

    (w, 0, ..., 0, -w)

with `w != 0`.  H11 says that each adjacent mixed curl is the discrete derivative of the
source-sensitive row difference.  Combining these two facts gives a whole-return identity:

the difference of the two individual `grammarVoiceRow`s is the first endpoint weight times
the SUM of H11 curls across the complete first return.

No zero-curl law, endpoint equality, naturality, normality, boundary vanishing, or criticality
is assumed or concluded here.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- Number of prime edges in the exact first-return block. -/
def firstReturnLength : ℕ := X.finish - X.start

/-- Relative offset of the final edge inside the first-return block. -/
def firstReturnLastOffset : ℕ := X.firstReturnLength - 1

theorem firstReturnLength_ge_two : 2 ≤ X.firstReturnLength := by
  unfold firstReturnLength
  have htwo := X.two_edges
  omega

theorem firstReturnLength_pos : 0 < X.firstReturnLength :=
  lt_of_lt_of_le (by norm_num : 0 < 2) X.firstReturnLength_ge_two

theorem firstReturnLastOffset_pos : 0 < X.firstReturnLastOffset := by
  have hlength := X.firstReturnLength_ge_two
  unfold firstReturnLastOffset
  omega

theorem firstReturnLastOffset_lt_length :
    X.firstReturnLastOffset < X.firstReturnLength := by
  have hlength := X.firstReturnLength_ge_two
  unfold firstReturnLastOffset
  omega

/-- Absolute index corresponding to the relative final-edge offset. -/
theorem start_add_firstReturnLastOffset_eq_last :
    X.start + X.firstReturnLastOffset = X.last := by
  unfold firstReturnLastOffset firstReturnLength FullyAlignedSameEventContext.last
  have htwo := X.two_edges
  omega

/-- Relative form of the support theorem: every offset strictly between the first and last
edges has zero grammar weight. -/
theorem relativeInteriorGrammarWeight_zero
    {k : ℕ} (hk0 : 0 < k) (hklast : k < X.firstReturnLastOffset) :
    RhGap.grammarWeight X.start k = 0 := by
  rw [X.grammarWeight_start_offset k]
  apply X.interiorGrammarWeight_zero
  · omega
  · rw [← X.start_add_firstReturnLastOffset_eq_last]
    omega

/-- The relative final-edge weight is the opposite of the relative first-edge weight. -/
theorem relativeEndpointGrammarWeights_opposite :
    RhGap.grammarWeight X.start X.firstReturnLastOffset
      = - RhGap.grammarWeight X.start 0 := by
  rw [X.grammarWeight_start_offset X.firstReturnLastOffset,
    X.start_add_firstReturnLastOffset_eq_last]
  exact X.endpointGrammarWeights_opposite

/-- Generic algebraic bridge: subtracting the two grammar-voice rows is exactly the weighted
sum of the source-sensitive row differences. -/
theorem grammarVoiceRow_difference_eq_weighted_rowDifference_sum
    (K : ℕ) :
    RhGap.grammarVoiceRow X.zero X.start K
        - RhGap.grammarVoiceRow X.mirror X.start K
      = ∑ k ∈ Finset.range K,
          (RhGap.grammarWeight X.start k : ℂ)
            * RhGap.sourceRowDifference X.zero X.mirror X.start k := by
  unfold RhGap.grammarVoiceRow RhGap.grammarVoiceStep RhGap.sourceRowDifference
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- On the exact first return, all interior terms vanish and only the two opposite endpoint
weights survive. -/
theorem weighted_rowDifference_sum_firstReturn_eq_endpoints :
    (∑ k ∈ Finset.range X.firstReturnLength,
      (RhGap.grammarWeight X.start k : ℂ)
        * RhGap.sourceRowDifference X.zero X.mirror X.start k)
      = (RhGap.grammarWeight X.start 0 : ℂ)
          * (RhGap.sourceRowDifference X.zero X.mirror X.start 0
            - RhGap.sourceRowDifference X.zero X.mirror X.start
                X.firstReturnLastOffset) := by
  let f : ℕ → ℂ := fun k =>
    (RhGap.grammarWeight X.start k : ℂ)
      * RhGap.sourceRowDifference X.zero X.mirror X.start k
  have hpair_subset :
      ({0, X.firstReturnLastOffset} : Finset ℕ)
        ⊆ Finset.range X.firstReturnLength := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_range.mpr X.firstReturnLength_pos
    · exact Finset.mem_range.mpr X.firstReturnLastOffset_lt_length
  have hsupp :
      (∑ k ∈ Finset.range X.firstReturnLength, f k)
        = ∑ k ∈ ({0, X.firstReturnLastOffset} : Finset ℕ), f k := by
    symm
    apply Finset.sum_subset hpair_subset
    intro k hkRange hkNotPair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkNotPair
    push Not at hkNotPair
    have hklt : k < X.firstReturnLength := Finset.mem_range.mp hkRange
    have hkpos : 0 < k := Nat.pos_of_ne_zero hkNotPair.1
    have hklast : k < X.firstReturnLastOffset := by
      have hkne : k ≠ X.firstReturnLastOffset := hkNotPair.2
      have hlength := X.firstReturnLength_ge_two
      unfold firstReturnLastOffset at hkne ⊢
      omega
    unfold f
    rw [X.relativeInteriorGrammarWeight_zero hkpos hklast]
    norm_num
  change (∑ k ∈ Finset.range X.firstReturnLength, f k) = _
  rw [hsupp]
  have hne : (0 : ℕ) ≠ X.firstReturnLastOffset :=
    Nat.ne_of_lt X.firstReturnLastOffset_pos
  rw [Finset.sum_pair hne]
  unfold f
  rw [X.relativeEndpointGrammarWeights_opposite, Int.cast_neg]
  ring

/-- **C7-B.** Exact collapse of the two individual grammar-voice rows to the two endpoint
source-sensitive row differences of the SAME first return. -/
theorem grammarVoiceRow_difference_firstReturn_eq_endpointDifference :
    RhGap.grammarVoiceRow X.zero X.start X.firstReturnLength
        - RhGap.grammarVoiceRow X.mirror X.start X.firstReturnLength
      = (RhGap.grammarWeight X.start 0 : ℂ)
          * (RhGap.sourceRowDifference X.zero X.mirror X.start 0
            - RhGap.sourceRowDifference X.zero X.mirror X.start
                X.firstReturnLastOffset) := by
  rw [X.grammarVoiceRow_difference_eq_weighted_rowDifference_sum X.firstReturnLength]
  exact X.weighted_rowDifference_sum_firstReturn_eq_endpoints

/-- Sum of all H11 curls needed to travel from the first edge to the final edge of the first
return. -/
noncomputable def firstReturnTotalCurl : ℂ :=
  ∑ k ∈ Finset.range X.firstReturnLastOffset,
    RhGap.mixedRowColumnCurl X.zero X.mirror X.start k

/-- **C7-C.** H11 telescoped across the complete first return. -/
theorem firstReturnTotalCurl_eq_endpointDifference :
    X.firstReturnTotalCurl
      = RhGap.sourceRowDifference X.zero X.mirror X.start 0
        - RhGap.sourceRowDifference X.zero X.mirror X.start
            X.firstReturnLastOffset := by
  unfold firstReturnTotalCurl
  exact X.mixedCurl_sum_telescope X.firstReturnLastOffset

/-- **Second-order C7 composition.** The complete row-sensitive grammar discrepancy equals the
first endpoint grammar weight times the integrated H11 curl over the SAME first-return block. -/
theorem grammarVoiceRow_difference_eq_weight_mul_firstReturnTotalCurl :
    RhGap.grammarVoiceRow X.zero X.start X.firstReturnLength
        - RhGap.grammarVoiceRow X.mirror X.start X.firstReturnLength
      = (RhGap.grammarWeight X.start 0 : ℂ) * X.firstReturnTotalCurl := by
  rw [X.grammarVoiceRow_difference_firstReturn_eq_endpointDifference,
    X.firstReturnTotalCurl_eq_endpointDifference]

/-- Since the first endpoint weight is nonzero, the whole grammar-voice discrepancy vanishes
exactly when the integrated H11 curl vanishes.  This is an equivalence/readout, not a zero law. -/
theorem grammarVoiceRow_difference_eq_zero_iff_firstReturnTotalCurl_eq_zero :
    RhGap.grammarVoiceRow X.zero X.start X.firstReturnLength
        - RhGap.grammarVoiceRow X.mirror X.start X.firstReturnLength = 0
      ↔ X.firstReturnTotalCurl = 0 := by
  rw [X.grammarVoiceRow_difference_eq_weight_mul_firstReturnTotalCurl]
  have hw : (RhGap.grammarWeight X.start 0 : ℂ) ≠ 0 := by
    exact_mod_cast X.startGrammarWeight_ne_zero
  exact mul_eq_zero.trans (or_iff_right hw)

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstReturnLength_ge_two
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.relativeInteriorGrammarWeight_zero
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.relativeEndpointGrammarWeights_opposite
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.grammarVoiceRow_difference_firstReturn_eq_endpointDifference
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstReturnTotalCurl_eq_endpointDifference
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.grammarVoiceRow_difference_eq_weight_mul_firstReturnTotalCurl
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.grammarVoiceRow_difference_eq_zero_iff_firstReturnTotalCurl_eq_zero

end FullyAlignedSameEventContext
end RhGap.SemanticTransportClosure20260821
