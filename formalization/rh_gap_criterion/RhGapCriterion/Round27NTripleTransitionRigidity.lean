/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.ScientificRebuild20260829.PreOffTowerPrimeGapCoupling

/-!
# Round 27-N — three-zero transition-occurrence rigidity

Formal transcription of the proved arithmetic/Tower part of E57.

The mathematical priority is the transition OCCURRENCE `(index, Transform6)`, not a raw
numerical equality between a zero-height gap and a prime gap.

This file deliberately does NOT assert the still-to-be-generalized theorem that a genuine GZ
passage has a unique transformed transition occurrence.  It proves all independent ingredients
that the TDD must consume.
-/

noncomputable section

namespace RhGap.ScientificRebuild20260901

private def finZeroOne : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩

/-- A transition label together with its exact place in the canonical prime history. -/
abbrev TransitionOccurrence := ℕ × RhGap.Transform6

/-- Canonical Transform6 label on the prime edge at index `n`. -/
noncomputable def canonicalTransitionLabel (n : ℕ) : RhGap.Transform6 :=
  (RhGap.ScientificRebuild20260828.canonicalPrimeGrammar n 1).transitions finZeroOne

/-- The same label reconstructed through the zero/von-Mangoldt channel. -/
noncomputable def reconstructedTransitionLabel (n : ℕ) : RhGap.Transform6 :=
  (RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n 1).transitions finZeroOne

/-- Canonical transition occurrence.  The index is part of the datum. -/
noncomputable def canonicalTransitionOccurrence (n : ℕ) : TransitionOccurrence :=
  (n, canonicalTransitionLabel n)

/-- Zero/von-Mangoldt reconstructed transition occurrence. -/
noncomputable def reconstructedTransitionOccurrence (n : ℕ) : TransitionOccurrence :=
  (n, reconstructedTransitionLabel n)

/-- Von Mangoldt fixes the transition label at every exact prime-history position. -/
theorem reconstructedTransitionLabel_eq_canonical (n : ℕ) :
    reconstructedTransitionLabel n = canonicalTransitionLabel n := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_grammar_transitions_lock n 1 finZeroOne

/-- Hence the full indexed transition occurrence is fixed. -/
theorem reconstructedTransitionOccurrence_eq_canonical (n : ℕ) :
    reconstructedTransitionOccurrence n = canonicalTransitionOccurrence n := by
  unfold reconstructedTransitionOccurrence canonicalTransitionOccurrence
  rw [reconstructedTransitionLabel_eq_canonical]

/-- Two adjacent transition occurrences are different even when their Transform6 labels happen
to be equal, because their canonical indices are different. -/
theorem adjacentCanonicalTransitionOccurrences_ne (n : ℕ) :
    canonicalTransitionOccurrence n ≠ canonicalTransitionOccurrence (n + 1) := by
  intro h
  have hindex := congrArg Prod.fst h
  change n = n + 1 at hindex
  exact (Nat.ne_of_lt (Nat.lt_succ_self n)) hindex

/-- Ordered pair of the two successive transition occurrences carried by a three-member prime
window / two-passage triple. -/
noncomputable def canonicalTripleTransitionPair (n : ℕ) :
    TransitionOccurrence × TransitionOccurrence :=
  (canonicalTransitionOccurrence n, canonicalTransitionOccurrence (n + 1))

/-- Same ordered pair through the zero/von-Mangoldt reconstruction. -/
noncomputable def reconstructedTripleTransitionPair (n : ℕ) :
    TransitionOccurrence × TransitionOccurrence :=
  (reconstructedTransitionOccurrence n, reconstructedTransitionOccurrence (n + 1))

/-- Von Mangoldt locks both transitions of the triple simultaneously. -/
theorem reconstructedTripleTransitionPair_eq_canonical (n : ℕ) :
    reconstructedTripleTransitionPair n = canonicalTripleTransitionPair n := by
  unfold reconstructedTripleTransitionPair canonicalTripleTransitionPair
  rw [reconstructedTransitionOccurrence_eq_canonical,
    reconstructedTransitionOccurrence_eq_canonical]

/-- A single transition occurrence cannot simultaneously be the two adjacent canonical
occurrences of a triple. -/
theorem no_single_transition_occurrence_double_localization (n : ℕ) :
    ¬ ∃ θ : TransitionOccurrence,
      θ = canonicalTransitionOccurrence n ∧
      θ = canonicalTransitionOccurrence (n + 1) := by
  rintro ⟨θ, h0, h1⟩
  exact adjacentCanonicalTransitionOccurrences_ne n (h0.symm.trans h1)

/-- The complete already-proved two-passage rigidity for three heights on two consecutive
canonical prime edges.  No OFF or RH assumption appears. -/
structure TripleTransitionRigidity (T0 T1 T2 : ℝ) (n : ℕ) : Prop where
  transition_pair_lock :
    reconstructedTripleTransitionPair n = canonicalTripleTransitionPair n
  transition_occurrences_distinct :
    canonicalTransitionOccurrence n ≠ canonicalTransitionOccurrence (n + 1)
  left_prime_gap_positive : 0 < RhGap.gnat n
  right_prime_gap_positive : 0 < RhGap.gnat (n + 1)
  left_log_width_positive :
    0 < RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth n
  right_log_width_positive :
    0 < RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth (n + 1)
  left_span_law :
    RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T1 n
        - RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T0 n
      = (T1 - T0) / Real.pi
          * RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth n
  right_span_law :
    RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T2 (n + 1)
        - RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T1 (n + 1)
      = (T2 - T1) / Real.pi
          * RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth (n + 1)
  left_span_zero_iff :
    RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T1 n
        - RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T0 n = 0
      ↔ T1 = T0
  right_span_zero_iff :
    RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T2 (n + 1)
        - RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge T1 (n + 1) = 0
      ↔ T2 = T1

/-- Universal constructor for the independent E57 rigidity packet. -/
theorem tripleTransitionRigidity (T0 T1 T2 : ℝ) (n : ℕ) :
    TripleTransitionRigidity T0 T1 T2 n := by
  exact {
    transition_pair_lock := reconstructedTripleTransitionPair_eq_canonical n
    transition_occurrences_distinct := adjacentCanonicalTransitionOccurrences_ne n
    left_prime_gap_positive := RhGap.gnat_pos n
    right_prime_gap_positive := RhGap.gnat_pos (n + 1)
    left_log_width_positive :=
      RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth_pos n
    right_log_width_positive :=
      RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth_pos (n + 1)
    left_span_law :=
      RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge_sub T0 T1 n
    right_span_law :=
      RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge_sub T1 T2 (n + 1)
    left_span_zero_iff :=
      RhGap.ScientificRebuild20260829.towerHeightSpanDifference_eq_zero_iff T0 T1 n
    right_span_zero_iff :=
      RhGap.ScientificRebuild20260829.towerHeightSpanDifference_eq_zero_iff T1 T2 (n + 1)
  }

end RhGap.ScientificRebuild20260901

#print axioms RhGap.ScientificRebuild20260901.reconstructedTransitionLabel_eq_canonical
#print axioms RhGap.ScientificRebuild20260901.adjacentCanonicalTransitionOccurrences_ne
#print axioms RhGap.ScientificRebuild20260901.no_single_transition_occurrence_double_localization
#print axioms RhGap.ScientificRebuild20260901.tripleTransitionRigidity
