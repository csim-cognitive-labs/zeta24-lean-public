/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedRigidityClosure
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedLiftRectangleBridge

/-!
# Fully aligned first-return grammar support

This module strengthens the active S15 composition without adding a new scientific premise.
It extracts a consequence that was implicit in the FIRST-return construction but had not yet
been exposed as a reusable theorem.

For the fully aligned event, `finish` is the first later primitive prime state equal to
`start`.  Since every prime state is `1` or `5` modulo six and the first edge is a genuine
change, every strict interior state is the unique opposite state.  Hence:

* all strict interior edges are maintenance edges;
* their canonical grammar weight is zero;
* the only nonzero grammar weights on the first-return block are the first and last edges;
* those two endpoint weights are exact opposites.

This is a lossless structural consequence of S6.  It does NOT identify the two row-sensitive
endpoint values, does NOT force a scalar row sum to vanish, and does NOT assert naturality,
criticality, boundary vanishing, or RH.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- The predecessor of `finish` really ends at `finish`. -/
theorem last_succ_eq_finish : X.last + 1 = X.finish := by
  have hlt := X.start_lt_finish
  unfold FullyAlignedSameEventContext.last
  omega

/-- Any two strict interior prime states of the first return have the same residue modulo six:
they are both the unique state opposite to the start state. -/
theorem interiorPrimeResidues_eq
    {i j : ℕ}
    (hi0 : X.start < i) (hi1 : i < X.finish)
    (hj0 : X.start < j) (hj1 : j < X.finish) :
    RhGap.p i % 6 = RhGap.p j % 6 := by
  have hi2 : 2 ≤ i := le_trans X.start_ge_two hi0.le
  have hj2 : 2 ≤ j := le_trans X.start_ge_two hj0.le
  have hs := RhGap.prime_mod6_state X.start_ge_two
  have hi := RhGap.prime_mod6_state hi2
  have hj := RhGap.prime_mod6_state hj2
  have hni := X.firstReturnMinimal i hi0 hi1
  have hnj := X.firstReturnMinimal j hj0 hj1
  rcases hs with hs1 | hs5 <;>
    rcases hi with hi1' | hi5' <;>
    rcases hj with hj1' | hj5' <;>
    simp_all

/-- Every edge strictly between the two endpoint change edges is a maintenance edge. -/
theorem interiorPrimeEdge_same_residue
    {j : ℕ} (hj0 : X.start < j) (hj1 : j < X.last) :
    RhGap.p (j + 1) % 6 = RhGap.p j % 6 := by
  have hj_finish : j < X.finish := lt_trans hj1 X.last_lt_finish
  have hsucc_finish : j + 1 < X.finish := by
    rw [← X.last_succ_eq_finish]
    omega
  exact X.interiorPrimeResidues_eq
    (i := j + 1) (j := j)
    (Nat.lt_succ_of_lt hj0) hsucc_finish hj0 hj_finish

/-- Consequently every strict interior edge has zero canonical grammar weight. -/
theorem interiorGrammarWeight_zero
    {j : ℕ} (hj0 : X.start < j) (hj1 : j < X.last) :
    RhGap.grammarWeight j 0 = 0 := by
  have hres := X.interiorPrimeEdge_same_residue hj0 hj1
  unfold RhGap.grammarWeight
  simp only [Nat.add_zero]
  rw [show j + 0 + 1 = j + 1 by omega, hres]
  ring

/-- The state immediately after the first change equals the state immediately before the final
return edge. -/
theorem firstInteriorResidue_eq_last :
    RhGap.p (X.start + 1) % 6 = RhGap.p X.last % 6 := by
  exact X.interiorPrimeResidues_eq
    (i := X.start + 1) (j := X.last)
    (Nat.lt_succ_self X.start) X.two_edges
    X.start_lt_last X.last_lt_finish

/-- The first and last grammar weights of the first-return block are exact opposites. -/
theorem endpointGrammarWeights_opposite :
    RhGap.grammarWeight X.last 0 = - RhGap.grammarWeight X.start 0 := by
  have hmid := congrArg RhGap.stateWeight X.firstInteriorResidue_eq_last
  have hend := congrArg RhGap.stateWeight X.endpointPrimeResidue
  unfold RhGap.grammarWeight
  simp only [Nat.add_zero]
  rw [show X.start + 0 + 1 = X.start + 1 by omega,
      show X.last + 0 + 1 = X.last + 1 by omega,
      X.last_succ_eq_finish]
  rw [hend, hmid]
  ring

/-- Complete support statement for the first-return grammar: the endpoint weights are nonzero
and opposite, and every strict interior weight vanishes. -/
theorem firstReturnGrammarSupport :
    RhGap.grammarWeight X.start 0 ≠ 0
      ∧ RhGap.grammarWeight X.last 0 ≠ 0
      ∧ RhGap.grammarWeight X.last 0 = - RhGap.grammarWeight X.start 0
      ∧ ∀ j : ℕ, X.start < j → j < X.last → RhGap.grammarWeight j 0 = 0 := by
  exact ⟨X.startGrammarWeight_ne_zero, X.lastGrammarWeight_ne_zero,
    X.endpointGrammarWeights_opposite, fun j hj0 hj1 => X.interiorGrammarWeight_zero hj0 hj1⟩

/-- Relative and absolute forms of the canonical grammar weight agree on the aligned block. -/
theorem grammarWeight_start_offset (k : ℕ) :
    RhGap.grammarWeight X.start k = RhGap.grammarWeight (X.start + k) 0 := by
  unfold RhGap.grammarWeight
  simp

/-- H11 telescopes algebraically across any finite run of columns.  This theorem is generic and
does not assume that the resulting endpoint difference is zero or nonzero. -/
theorem mixedCurl_sum_telescope (K : ℕ) :
    (∑ k ∈ Finset.range K,
      RhGap.mixedRowColumnCurl X.zero X.mirror X.start k)
      = RhGap.sourceRowDifference X.zero X.mirror X.start 0
        - RhGap.sourceRowDifference X.zero X.mirror X.start K := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih,
        RhGap.mixedRowColumnCurl_eq_rowDifference_sub]
      ring

#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.interiorPrimeResidues_eq
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.interiorGrammarWeight_zero
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.endpointGrammarWeights_opposite
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstReturnGrammarSupport
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.mixedCurl_sum_telescope

end FullyAlignedSameEventContext
end RhGap.SemanticTransportClosure20260821
