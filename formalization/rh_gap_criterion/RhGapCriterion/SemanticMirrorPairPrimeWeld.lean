/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round27GSemanticAlignmentRepair
import RhGapCriterion.Round26ASTerminalJunctionExhaustion

/-!
# Semantic mirror-pair / prime-block weld

This module strengthens the active semantic spine without introducing any terminal premise.

For the SAME chosen true zero assumed off the critical line it combines:

* the exact two ordered rows carrying the zero and its functional mirror;
* a genuine prime column where their source-sensitive row contributions differ;
* the canonical zero→prime reconstruction on that prime column;
* a localized zero-prime partnership whose selected prime block is EXACTLY that column;
* the ordered collective zero-side trouble forced in the same constellation;
* the nonzero intrinsic radial defect carried by the same zero.

It deliberately does NOT identify the zero-gap position with the prime-column index. Those are
separate indices belonging to separate histories. The still-missing scientific relation must
connect them through the real zero-prime partnership, not by rank matching.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-- Active semantic name for the historical pair-specific, source-sensitive prime junction. -/
abbrev MirrorPairPrimeJunction
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :=
  AlignedOfflinePrimeJunction T ρ

namespace MirrorPairPrimeJunction

variable {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}

/-- The one-column prime block selected by the pair-specific source-sensitive defect. -/
def selectedBlock (J : MirrorPairPrimeJunction T ρ) : SelectedPrimeBlock where
  pStart := J.primeIndex
  pLen := 1
  start_ge_two := J.primeIndex_ge_two
  len_pos := by norm_num

@[simp] theorem selectedBlock_start (J : MirrorPairPrimeJunction T ρ) :
    J.selectedBlock.pStart = J.primeIndex := rfl

@[simp] theorem selectedBlock_length (J : MirrorPairPrimeJunction T ρ) :
    J.selectedBlock.pLen = 1 := rfl

@[simp] theorem selectedBlock_end (J : MirrorPairPrimeJunction T ρ) :
    J.selectedBlock.pEnd = J.primeIndex + 1 := rfl

/-- The two crosswalk rows are literally the chosen member and its functional mirror. -/
theorem rows_are_exact_mirror_pair (J : MirrorPairPrimeJunction T ρ) :
    crosswalkMember J.leftCell = ρ
      ∧ crosswalkMember J.rightCell = reflectConjZero ρ
      ∧ J.leftCell.rowIndex ≠ J.rightCell.rowIndex :=
  ⟨J.leftCell_member, J.rightCell_member, J.cell_rows_distinct⟩

/-- On the selected genuine prime column the two source-sensitive table entries differ. -/
theorem sourceSensitiveEntries_differ (J : MirrorPairPrimeJunction T ρ) :
    J.activeGrammar.full.core.tableEntry J.rowIndex J.activeColumn
      ≠ J.activeGrammar.full.core.tableEntry J.reflectedRowIndex J.activeColumn :=
  J.active_table_entries_differ

/-- The two rows carry identical canonical prime labels on that same column while retaining
separate source-sensitive entries. -/
theorem samePrimeLabels_differentSourceEntries (J : MirrorPairPrimeJunction T ρ) :
    J.leftCell ≠ J.rightCell ∧
      crosswalkPrimeGap J.primeIndex J.leftCell = crosswalkPrimeGap J.primeIndex J.rightCell ∧
      crosswalkTransition J.primeIndex J.leftCell = crosswalkTransition J.primeIndex J.rightCell ∧
      crosswalkPatternBlock J.primeIndex J.leftCell = crosswalkPatternBlock J.primeIndex J.rightCell ∧
      crosswalkGrammarWeight J.primeIndex J.leftCell = crosswalkGrammarWeight J.primeIndex J.rightCell ∧
      ((∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          crosswalkPrimeGap J.primeIndex J.leftCell % 6 = c) ↔
        (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          crosswalkPrimeGap J.primeIndex J.rightCell % 6 = c)) ∧
      crosswalkRefinementEntry J.primeIndex J.leftCell
        ≠ crosswalkRefinementEntry J.primeIndex J.rightCell :=
  J.same_column_same_prime_labels_different_entries

/-- The complete reconstructed prime grammar on the selected column is exactly the canonical
prime grammar already carried by the historical junction. -/
theorem reconstructedGrammar_eq_activePrimeBlock (J : MirrorPairPrimeJunction T ρ) :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap J.primeIndex 1
      = J.activeGrammar.full.core.prime.block :=
  J.active_MZ_eq_M

/-- The canonical zero source encodes that same prime block. -/
theorem canonicalZeroSource_encodes_activePrimeBlock (J : MirrorPairPrimeJunction T ρ) :
    encodeZeroGrammar canonicalZetaZeroSource J.primeIndex 1
      = J.activeGrammar.full.core.prime.block :=
  J.active_zero_source_encoding_eq_M

/-- The collective explicit-formula column bridge is available on the SAME prime column as the
individual mirror-pair defect. -/
theorem collectivePrimeBridge (J : MirrorPairPrimeJunction T ρ) :
    (∑' τ : {z : ℂ // IsNontrivialZetaZero z},
        zeroPrimeStepContribution τ J.primeIndex 0)
      =
    (smoothedVonMangoldtSum ((p (J.primeIndex + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (J.primeIndex + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p J.primeIndex : ℕ) : ℝ)
        - smoothedZeroBackground ((p J.primeIndex : ℕ) : ℝ)) :=
  J.active_total_column_bridge

end MirrorPairPrimeJunction

/-- Every chosen positive true zero assumed off the critical line has a pair-specific prime
junction. This is only a semantic alias of an already compiled theorem. -/
theorem mirrorPairPrimeJunction_exists
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (MirrorPairPrimeJunction T ρ) :=
  alignedOfflinePrimeJunction_exists hρ hoff

/-- Strongest current nonterminal case object.

The localized partnership is built on the exact one-column prime block selected by the
source-sensitive mirror-pair defect. The ordered zero-side trouble is carried in the same
constellation, but its gap index remains a separate zero-history index. -/
structure LocalizedMirrorPairPrimeWeldCase (T : ℝ) where
  zero : {z : ℂ // IsNontrivialZetaZero z}
  zero_mem : zero ∈ positiveRepresentatives T
  offLine : (zero : ℂ).re ≠ 1 / 2
  junction : MirrorPairPrimeJunction T zero
  trouble : OrderedConstellationTrouble T
  partnership : CanonicalLocalizedZeroPrimePartnership T
  partnership_zero : partnership.zero = zero
  partnership_block : partnership.block = junction.selectedBlock
  radial_nonzero : partnership.defect.radial ≠ 0

/-- The strong welded case exists for every chosen positive off-line true zero, with no new
mathematical assumption. -/
theorem localizedMirrorPairPrimeWeldCase_exists
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hρmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (LocalizedMirrorPairPrimeWeldCase T) := by
  obtain ⟨J⟩ := mirrorPairPrimeJunction_exists hρmem hoff
  obtain ⟨P, C, hPzero, hPblock, hrad⟩ :=
    offLine_positive_member_yields_partnership_and_ordered_trouble
      T ρ hρmem hoff J.selectedBlock 0 0
  exact ⟨{
    zero := ρ
    zero_mem := hρmem
    offLine := hoff
    junction := J
    trouble := C
    partnership := P
    partnership_zero := hPzero
    partnership_block := hPblock
    radial_nonzero := hrad
  }⟩

/-- Same constructor with the member identity retained in the result type.  The older
`Nonempty` theorem is convenient for existence-only uses but erases the fact that the case was
built from the supplied `ρ`; same-object terminal compositions must use this strengthened API. -/
theorem localizedMirrorPairPrimeWeldCase_exists_same_zero
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hρmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ W : LocalizedMirrorPairPrimeWeldCase T, W.zero = ρ := by
  obtain ⟨J⟩ := mirrorPairPrimeJunction_exists hρmem hoff
  obtain ⟨P, C, hPzero, hPblock, hrad⟩ :=
    offLine_positive_member_yields_partnership_and_ordered_trouble
      T ρ hρmem hoff J.selectedBlock 0 0
  exact ⟨{
    zero := ρ
    zero_mem := hρmem
    offLine := hoff
    junction := J
    trouble := C
    partnership := P
    partnership_zero := hPzero
    partnership_block := hPblock
    radial_nonzero := hrad
  }, rfl⟩

namespace LocalizedMirrorPairPrimeWeldCase

variable {T : ℝ} (W : LocalizedMirrorPairPrimeWeldCase T)

/-- The prime block transported by the localized partnership starts exactly at the
pair-specific source-sensitive prime column. -/
theorem partnershipBlock_starts_at_pairPrimeColumn :
    W.partnership.block.pStart = W.junction.primeIndex := by
  rw [W.partnership_block]
  rfl

/-- The transported block is exactly one prime transition, the same local cell on which the
pair-sensitive row defect is certified. -/
theorem partnershipBlock_is_one_transition :
    W.partnership.block.pLen = 1 := by
  rw [W.partnership_block]
  rfl

/-- The prime window of the capture starts at exactly the pair-sensitive prime column. -/
theorem capturePrimeWindow_starts_at_pairPrimeColumn :
    W.partnership.capture.primeStart = W.junction.primeIndex := by
  rw [← W.partnership.block_start, W.partnershipBlock_starts_at_pairPrimeColumn]

/-- The prime window of the capture is exactly the one-transition block selected above. -/
theorem capturePrimeWindow_has_one_transition :
    W.partnership.capture.primeLength = 1 := by
  rw [← W.partnership.block_len, W.partnershipBlock_is_one_transition]

/-- The `primeSide` used by the localized partnership is exactly the active prime grammar block
of the pair-specific source-sensitive junction. This is the global→local grammar weld on the
chosen pair, not merely equality with two unrelated canonical objects. -/
theorem capturePrimeSide_eq_pairPrimeGrammar :
    W.partnership.capture.primeSide =
      cast
        (by rw [W.capturePrimeWindow_starts_at_pairPrimeColumn,
              W.capturePrimeWindow_has_one_transition])
        W.junction.activeGrammar.full.core.prime.block := by
  apply eq_of_heq
  have e1 : HEq W.partnership.capture.primeSide
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
        W.partnership.capture.primeStart W.partnership.capture.primeLength) :=
    heq_of_eq (W.partnership.capture.primeSide_eq_MZ W.partnership.source_canonical)
  have e2 : HEq
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
        W.partnership.capture.primeStart W.partnership.capture.primeLength)
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
        W.junction.primeIndex 1) := by
    rw [W.capturePrimeWindow_starts_at_pairPrimeColumn,
      W.capturePrimeWindow_has_one_transition]
  have e3 : HEq
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
        W.junction.primeIndex 1)
      W.junction.activeGrammar.full.core.prime.block :=
    heq_of_eq W.junction.reconstructedGrammar_eq_activePrimeBlock
  exact (e1.trans (e2.trans e3)).trans (cast_heq _ _).symm

/-- The source-sensitive row defect of the exact mirror pair occurs on the first transition of
THE SAME prime block transported by the localized partnership. -/
theorem pairSourceDefect_on_partnershipBlock :
    RowContributionDefect W.zero (reflectConjZero W.zero)
      W.partnership.block.pStart 0 := by
  rw [W.partnershipBlock_starts_at_pairPrimeColumn]
  exact W.junction.defect

/-- The exact crosswalk rows of the pair and the pair-sensitive prime defect are all carried by
the same welded case. -/
theorem pairRows_and_sourceDefect :
    crosswalkMember W.junction.leftCell = W.zero
      ∧ crosswalkMember W.junction.rightCell = reflectConjZero W.zero
      ∧ W.junction.leftCell.rowIndex ≠ W.junction.rightCell.rowIndex
      ∧ RowContributionDefect W.zero (reflectConjZero W.zero)
          W.partnership.block.pStart 0 := by
  refine ⟨W.junction.leftCell_member, W.junction.rightCell_member,
    W.junction.cell_rows_distinct, W.pairSourceDefect_on_partnershipBlock⟩

/-- The pair-sensitive source entries differ while all canonical prime labels of the selected
column remain identical. The theorem is deliberately nonterminal: it records the real defect;
it does not declare it inadmissible. -/
theorem samePrimeLabels_pairSourceEntriesDiffer :
    W.junction.leftCell ≠ W.junction.rightCell ∧
      crosswalkPrimeGap W.junction.primeIndex W.junction.leftCell
        = crosswalkPrimeGap W.junction.primeIndex W.junction.rightCell ∧
      crosswalkTransition W.junction.primeIndex W.junction.leftCell
        = crosswalkTransition W.junction.primeIndex W.junction.rightCell ∧
      crosswalkPatternBlock W.junction.primeIndex W.junction.leftCell
        = crosswalkPatternBlock W.junction.primeIndex W.junction.rightCell ∧
      crosswalkGrammarWeight W.junction.primeIndex W.junction.leftCell
        = crosswalkGrammarWeight W.junction.primeIndex W.junction.rightCell ∧
      ((∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          crosswalkPrimeGap W.junction.primeIndex W.junction.leftCell % 6 = c) ↔
        (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          crosswalkPrimeGap W.junction.primeIndex W.junction.rightCell % 6 = c)) ∧
      crosswalkRefinementEntry W.junction.primeIndex W.junction.leftCell
        ≠ crosswalkRefinementEntry W.junction.primeIndex W.junction.rightCell :=
  W.junction.samePrimeLabels_differentSourceEntries

/-- The collective prime-column identity lives on the same prime block as the pair-specific
individual defect. -/
theorem collectivePrimeBridge_on_partnershipBlock :
    (∑' τ : {z : ℂ // IsNontrivialZetaZero z},
        zeroPrimeStepContribution τ W.partnership.block.pStart 0)
      =
    (smoothedVonMangoldtSum ((p (W.partnership.block.pStart + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (W.partnership.block.pStart + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p W.partnership.block.pStart : ℕ) : ℝ)
        - smoothedZeroBackground ((p W.partnership.block.pStart : ℕ) : ℝ)) := by
  rw [W.partnershipBlock_starts_at_pairPrimeColumn]
  exact W.junction.collectivePrimeBridge

/-- Current exact boundary of the proof: the same welded case contains an ordered zero-side
zero-gap event and a pair-specific source defect on its selected prime block. No equality of
those two indices is asserted. -/
theorem orderedTrouble_and_pairPrimeDefect_coexist :
    orderedInternalGapWithNext T W.trouble.gapIndex = some 0
      ∧ RowContributionDefect W.zero (reflectConjZero W.zero)
          W.partnership.block.pStart 0 :=
  ⟨W.trouble.orderedGap_eq_zero, W.pairSourceDefect_on_partnershipBlock⟩

end LocalizedMirrorPairPrimeWeldCase

end RhGap

#check RhGap.MirrorPairPrimeJunction
#check RhGap.MirrorPairPrimeJunction.selectedBlock
#check RhGap.mirrorPairPrimeJunction_exists
#check RhGap.LocalizedMirrorPairPrimeWeldCase
#check RhGap.localizedMirrorPairPrimeWeldCase_exists
#print axioms RhGap.localizedMirrorPairPrimeWeldCase_exists_same_zero
#check RhGap.LocalizedMirrorPairPrimeWeldCase.capturePrimeSide_eq_pairPrimeGrammar
#check RhGap.LocalizedMirrorPairPrimeWeldCase.pairSourceDefect_on_partnershipBlock
#check RhGap.LocalizedMirrorPairPrimeWeldCase.collectivePrimeBridge_on_partnershipBlock
#check RhGap.LocalizedMirrorPairPrimeWeldCase.orderedTrouble_and_pairPrimeDefect_coexist
