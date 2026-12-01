/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round26BASemanticPassageRaccord
import RhGapCriterion.Round27NTripleTransitionRigidity

/-!
# Round 27-O — transition occurrences on an already identified passage raccord

This module performs the next transcription step after Round 27-N.  A
`SemanticStructuralRaccord` already contains an explicit, order-preserving passage-to-prime-place
map.  We do not manufacture another localization and we do not identify zero and prime ranks.

For each passage of that fixed raccord, the indexed reconstructed transition occurrence is proved
equal to the canonical occurrence.  The proof consumes the von-Mangoldt position, gap,
transition, and transition-order locks.  For a two-passage raccord, the order-preserving map on
`Fin 2` is forced to be the identity, so the three-member window carries exactly the adjacent
pair `Theta_n, Theta_(n+1)`.

Scope is deliberately explicit: this is fidelity *after* the passage/arithmetic place has been
identified.  It does not claim that true contacts or member transports construct that place; that
separate primitive is not a field of the theorem below.
-/

noncomputable section

namespace RhGap.ScientificRebuild20260901

/-- Canonical indexed occurrence at the prime-history place assigned to passage `i`. -/
noncomputable def passageCanonicalTransitionOccurrence
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    TransitionOccurrence :=
  canonicalTransitionOccurrence (R.primeRankOfPassage i)

/-- The same indexed occurrence reconstructed through the zero/von-Mangoldt channel. -/
noncomputable def passageReconstructedTransitionOccurrence
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    TransitionOccurrence :=
  reconstructedTransitionOccurrence (R.primeRankOfPassage i)

/-- The reconstructed occurrence of an already identified passage is its canonical occurrence. -/
theorem passageReconstructedTransitionOccurrence_eq_canonical
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    passageReconstructedTransitionOccurrence R i =
      passageCanonicalTransitionOccurrence R i := by
  exact reconstructedTransitionOccurrence_eq_canonical (R.primeRankOfPassage i)

/-- All arithmetic locks used by the occurrence reconstruction, including transition order. -/
theorem passageOccurrence_vonMangoldt_locks
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    RhGap.zerosPrimePosition (R.primeRankOfPassage i) = RhGap.p (R.primeRankOfPassage i)
      ∧ RhGap.zerosPrimeGap (R.primeRankOfPassage i) = RhGap.gnat (R.primeRankOfPassage i)
      ∧ reconstructedTransitionLabel (R.primeRankOfPassage i) =
          canonicalTransitionLabel (R.primeRankOfPassage i)
      ∧ (RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar
            (R.primeRankOfPassage i) 1).transitionOrder =
          (RhGap.ScientificRebuild20260828.canonicalPrimeGrammar
            (R.primeRankOfPassage i) 1).transitionOrder := by
  exact ⟨RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock _,
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock _,
    reconstructedTransitionLabel_eq_canonical _,
    (RhGap.ScientificRebuild20260828.vonMangoldt_grammar_order_lock _ 1).1⟩

/-- Within one fixed passage-to-place raccord, exactly one reconstructed/canonical indexed
occurrence realizes passage `i`.  The conclusion is derived from the reconstruction theorem; it
is not stored in a structure. -/
theorem sameRaccordPassageTransitionOccurrenceFidelity
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    ∃! theta : TransitionOccurrence,
      theta = passageReconstructedTransitionOccurrence R i
        ∧ theta = passageCanonicalTransitionOccurrence R i := by
  refine ⟨passageCanonicalTransitionOccurrence R i, ?_, ?_⟩
  · exact ⟨(passageReconstructedTransitionOccurrence_eq_canonical R i).symm, rfl⟩
  · intro theta htheta
    exact htheta.2

/-- In an ordered two-passage raccord, the first passage is assigned internal place `0`. -/
theorem twoPassageRaccord_first_place
    {T : ℝ} {z n : ℕ} (R : RhGap.SemanticStructuralRaccord T z n 2) :
    (R.placeOfPassage ⟨0, by omega⟩).1 = 0 := by
  have horder :
      (R.placeOfPassage (0 : Fin 2)).1 < (R.placeOfPassage (1 : Fin 2)).1 :=
    R.r5_passage_place_order (0 : Fin 2) (1 : Fin 2) (by decide)
  have hright_le_one : (R.placeOfPassage (1 : Fin 2)).1 ≤ 1 :=
    Nat.le_of_lt_succ (R.placeOfPassage (1 : Fin 2)).isLt
  have hleft_lt_one : (R.placeOfPassage (0 : Fin 2)).1 < 1 :=
    lt_of_lt_of_le horder hright_le_one
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hleft_lt_one)

/-- In an ordered two-passage raccord, the second passage is assigned internal place `1`. -/
theorem twoPassageRaccord_second_place
    {T : ℝ} {z n : ℕ} (R : RhGap.SemanticStructuralRaccord T z n 2) :
    (R.placeOfPassage ⟨1, by omega⟩).1 = 1 := by
  have horder :
      (R.placeOfPassage (0 : Fin 2)).1 < (R.placeOfPassage (1 : Fin 2)).1 :=
    R.r5_passage_place_order (0 : Fin 2) (1 : Fin 2) (by decide)
  have hright_le_one : (R.placeOfPassage (1 : Fin 2)).1 ≤ 1 :=
    Nat.le_of_lt_succ (R.placeOfPassage (1 : Fin 2)).isLt
  have hright_pos : 0 < (R.placeOfPassage (1 : Fin 2)).1 :=
    lt_of_le_of_lt (Nat.zero_le _) horder
  exact Nat.le_antisymm hright_le_one ((Nat.succ_le_iff).2 hright_pos)

/-- The two real passages of a full three-member raccord carry the two adjacent canonical
transition occurrences. -/
theorem threeZeroTwoPassageTransitionOccurrences
    {T : ℝ} {z n : ℕ} (R : RhGap.SemanticStructuralRaccord T z n 2) :
    R.zeroWindow = RhGap.zeroPassageWindow T z 2
      ∧ R.zeroWindow.length = 3
      ∧ R.zeroPassages = RhGap.zeroPassageGaps T z 2
      ∧ R.zeroPassages.length = 2
      ∧ (passageCanonicalTransitionOccurrence R ⟨0, by omega⟩,
          passageCanonicalTransitionOccurrence R ⟨1, by omega⟩) =
        canonicalTripleTransitionPair n := by
  refine ⟨R.r1_members_preserved, by simpa using R.r1_member_count,
    R.r4_successive_passages_exact, R.r4_passage_count, ?_⟩
  unfold passageCanonicalTransitionOccurrence RhGap.SemanticStructuralRaccord.primeRankOfPassage
    RhGap.rankedPrimePlace canonicalTripleTransitionPair
  rw [twoPassageRaccord_first_place R, twoPassageRaccord_second_place R]
  simp

/-- Consequently, the two passage occurrences of a three-member raccord are distinct even when
their transition labels coincide. -/
theorem threeZeroTwoPassageTransitionOccurrences_ne
    {T : ℝ} {z n : ℕ} (R : RhGap.SemanticStructuralRaccord T z n 2) :
    passageCanonicalTransitionOccurrence R ⟨0, by omega⟩ ≠
      passageCanonicalTransitionOccurrence R ⟨1, by omega⟩ := by
  unfold passageCanonicalTransitionOccurrence RhGap.SemanticStructuralRaccord.primeRankOfPassage
    RhGap.rankedPrimePlace
  rw [twoPassageRaccord_first_place R, twoPassageRaccord_second_place R]
  exact adjacentCanonicalTransitionOccurrences_ne n

end RhGap.ScientificRebuild20260901

#print axioms RhGap.ScientificRebuild20260901.passageOccurrence_vonMangoldt_locks
#print axioms RhGap.ScientificRebuild20260901.sameRaccordPassageTransitionOccurrenceFidelity
#print axioms RhGap.ScientificRebuild20260901.threeZeroTwoPassageTransitionOccurrences
#print axioms RhGap.ScientificRebuild20260901.threeZeroTwoPassageTransitionOccurrences_ne
