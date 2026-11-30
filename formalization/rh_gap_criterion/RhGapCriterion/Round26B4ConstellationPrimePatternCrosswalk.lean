/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 NeuroSymbolicModel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, OpenAI
-/

import RhGapCriterion.Round26B4ConstellationGapPattern
import RhGapCriterion.Round26B4GrammarVoiceRow
import RhGapCriterion.ZeroReconstructedMetaPattern

/-!
Tour 10J crosswalk from ordered constellation rows to canonical prime-pattern labels.

This file only bundles existing objects. The row axis is supplied by
`orderedPositiveRepresentatives` and the prime-column labels are the canonical
`p`, `gnat`, `transformOf`, `patternBlockOf`, and `grammarWeight` labels.

Scope correction after the initial Tour 10J audit: the pattern carried by a cell
is the canonical `K`-column pattern window beginning at `n`. The field
`column_lt : column < K` therefore proves that the cell's column is genuinely
inside that pattern window. The initial definition used an unrelated free
length `L`; its row-independence theorem was valid but the documentation phrase
"pattern containing the column" was not justified by the type. This file now
makes that containment exact without introducing a new pattern object.
-/

noncomputable section

namespace RhGap

/-- One cell of the existing labelled refinement table, with the row taken from
the ordered positive-representative view and the column from a finite prime
window. -/
structure ConstellationPrimePatternCrosswalkCell (T : ℝ) (K : ℕ) where
  rowIndex : ℕ
  rowIndex_lt : rowIndex < (orderedPositiveRepresentatives T).length
  column : ℕ
  column_lt : column < K

/-- The constellation member carried by a crosswalk row. -/
def crosswalkMember {T : ℝ} {K : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  (orderedPositiveRepresentatives T).get ⟨c.rowIndex, c.rowIndex_lt⟩

/-- The row position in the ordered constellation view. -/
def crosswalkRowPosition {T : ℝ} {K : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) : ℕ :=
  c.rowIndex

/-- Existing internal constellation gap at an ordered position, when the next
member exists. -/
def orderedInternalGapWithNext (T : ℝ) (i : ℕ) : Option ℝ :=
  if hi : i < (orderedPositiveRepresentatives T).length then
    if hnext : i + 1 < (orderedPositiveRepresentatives T).length then
      some
        (zeroHeight ((orderedPositiveRepresentatives T).get ⟨i + 1, hnext⟩) -
          zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩))
    else
      none
  else
    none

/-- The existing internal gap attached to this row, if the next ordered member
exists. -/
def crosswalkInternalGapWithNext {T : ℝ} {K : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) : Option ℝ :=
  orderedInternalGapWithNext T c.rowIndex

/-- The original labelled-table contribution at this cell. -/
def crosswalkRefinementEntry {T : ℝ} {K : ℕ} (n : ℕ)
    (c : ConstellationPrimePatternCrosswalkCell T K) : ℂ :=
  constellationRefinementEntry n (crosswalkMember c, c.column)

/-- Prime on the left side of the canonical transition for this column. -/
def crosswalkLeftPrime {T : ℝ} {K : ℕ} (n : ℕ)
    (c : ConstellationPrimePatternCrosswalkCell T K) : ℕ :=
  p (n + c.column)

/-- Prime on the right side of the canonical transition for this column. -/
def crosswalkRightPrime {T : ℝ} {K : ℕ} (n : ℕ)
    (c : ConstellationPrimePatternCrosswalkCell T K) : ℕ :=
  p (n + c.column + 1)

/-- Canonical prime gap label for this column. -/
def crosswalkPrimeGap {T : ℝ} {K : ℕ} (n : ℕ)
    (c : ConstellationPrimePatternCrosswalkCell T K) : ℕ :=
  gnat (n + c.column)

/-- Canonical transition label for this column. -/
def crosswalkTransition {T : ℝ} {K : ℕ} (n : ℕ)
    (c : ConstellationPrimePatternCrosswalkCell T K) : Transform6 :=
  transformOf (p (n + c.column) % 6) (p (n + c.column + 1) % 6)

/-- The canonical `K`-column pattern window. Every crosswalk column lies inside
this block by `c.column_lt`. No competing pattern definition is introduced. -/
def crosswalkPatternBlock {T : ℝ} {K : ℕ} (n : ℕ)
    (_c : ConstellationPrimePatternCrosswalkCell T K) : PatternBlock n K :=
  patternBlockOf p gnat n K

/-- Canonical grammar weight label for this column. -/
def crosswalkGrammarWeight {T : ℝ} {K : ℕ} (n : ℕ)
    (c : ConstellationPrimePatternCrosswalkCell T K) : ℤ :=
  grammarWeight n c.column

theorem crosswalk_refinementEntry_eq {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    crosswalkRefinementEntry n c =
      zeroPrimeStepContribution (crosswalkMember c) n c.column := by
  rfl

theorem crosswalk_left_prime_is_prime {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    Nat.Prime (crosswalkLeftPrime n c) := by
  simpa [crosswalkLeftPrime] using refinementColumn_left_prime n c.column

theorem crosswalk_right_prime_is_prime {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    Nat.Prime (crosswalkRightPrime n c) := by
  simpa [crosswalkRightPrime] using refinementColumn_right_prime n c.column

theorem crosswalk_prime_gap_eq_right_sub_left {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    crosswalkPrimeGap n c = crosswalkRightPrime n c - crosswalkLeftPrime n c := by
  rfl

/-- The cell's prime gap is exactly the gap stored by the canonical pattern at
the cell's own column. This is the missing semantic link in the initial file. -/
theorem crosswalk_pattern_column_gap_eq {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    (crosswalkPatternBlock n c).gap ⟨c.column, c.column_lt⟩ =
      crosswalkPrimeGap n c := by
  rfl

/-- The cell's transition is exactly the relation stored by the canonical
pattern at the cell's own column. -/
theorem crosswalk_pattern_column_transition_eq {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K) :
    (crosswalkPatternBlock n c).relation ⟨c.column, c.column_lt⟩ =
      crosswalkTransition n c := by
  rfl

theorem crosswalk_family_is_canonical {T : ℝ} {K n : ℕ}
    (c : ConstellationPrimePatternCrosswalkCell T K)
    (h : 1 ≤ n + c.column) :
    ∃! a, a ∈ ({0, 2, 4} : Finset ℕ) ∧ crosswalkPrimeGap n c % 6 = a := by
  simpa [crosswalkPrimeGap] using pattern_family_closure h

/-- Equal prime columns have the same canonical gap, transition, `K`-column
pattern block, and grammar weight, independently of the constellation row. -/
theorem crosswalk_labels_row_independent {T : ℝ} {K n : ℕ}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column) :
    crosswalkPrimeGap n a = crosswalkPrimeGap n b ∧
      crosswalkTransition n a = crosswalkTransition n b ∧
      crosswalkPatternBlock n a = crosswalkPatternBlock n b ∧
      crosswalkGrammarWeight n a = crosswalkGrammarWeight n b := by
  simp [crosswalkPrimeGap, crosswalkTransition, crosswalkPatternBlock,
    crosswalkGrammarWeight, hcol]

theorem crosswalk_family_row_independent {T : ℝ} {K n : ℕ}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column) :
    (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ crosswalkPrimeGap n a % 6 = c) ↔
      (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ crosswalkPrimeGap n b % 6 = c) := by
  simp [crosswalkPrimeGap, hcol]

/-- Distinct ordered constellation positions remain distinct rows of the
crosswalk. -/
theorem crosswalk_distinct_positions_give_distinct_cells {T : ℝ} {K : ℕ}
    {a b : ConstellationPrimePatternCrosswalkCell T K}
    (hrow : a.rowIndex ≠ b.rowIndex) :
    a ≠ b := by
  intro h
  exact hrow (congrArg ConstellationPrimePatternCrosswalkCell.rowIndex h)

/-- A height collision between two distinct ordered rows does not alter the
canonical labels attached to a fixed prime column. The collision hypotheses are
kept as row data; the conclusion follows because these labels are column-only.
This theorem does not state that every possible constellation-sensitive derived
quantity is row-independent. -/
theorem crosswalk_height_collision_labels_row_independent {T : ℝ} {K n : ℕ}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hrow : a.rowIndex ≠ b.rowIndex)
    (_hheight : zeroHeight (crosswalkMember a) = zeroHeight (crosswalkMember b))
    (hcol : a.column = b.column) :
    a ≠ b ∧
      crosswalkPrimeGap n a = crosswalkPrimeGap n b ∧
      crosswalkTransition n a = crosswalkTransition n b ∧
      crosswalkPatternBlock n a = crosswalkPatternBlock n b ∧
      crosswalkGrammarWeight n a = crosswalkGrammarWeight n b := by
  refine ⟨crosswalk_distinct_positions_give_distinct_cells hrow, ?_⟩
  exact crosswalk_labels_row_independent a b hcol

end RhGap
