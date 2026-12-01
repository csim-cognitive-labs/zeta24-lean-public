/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round27ITrueMirrorOrderedFiberBridge
import RhGapCriterion.Round26BASemanticIntruderChain
import RhGapCriterion.SemanticMirrorPairPrimeWeld
import RhGapCriterion.Round26B4ConstellationPrimePatternCrosswalk
import RhGapCriterion.Round26B4ConstellationPrimeHistoryBridge

/-!
# Scientific rebuild 2026-08-29 — same-event singleton passage seam

This module composes two previously separate nonterminal constructions:

* the exact ordered positions of a genuine zero and its genuine functional mirror;
* the pair-specific one-column prime block selected by the same zero's localized weld.

The selected zero passage is an adjacent edge inside the exact ordered height fiber delimited by
the two mirror positions. Its endpoints need not literally be the mirror pair: other genuine
zeros at the same height may lie between them.

The singleton raccord uses `K = 1`, hence two genuine zero members, one local zero passage and one
local prime place. The two global indices remain distinct and no equality of heterogeneous gap
values is introduced. This file contains no nullity-transport field and no terminal conclusion.
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- One actual adjacent passage in the exact ordered height fiber delimited by `rho` and its
functional mirror. -/
structure MirrorFiberPassageWitness
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) where
  ordered : RhGap.OrderedPositiveMirrorPairWitness T rho
  positions_distinct : ordered.zeroIndex ≠ ordered.mirrorIndex
  gapIndex : ℕ
  gap_between_exact_positions :
    (ordered.zeroIndex ≤ gapIndex ∧ gapIndex + 1 ≤ ordered.mirrorIndex) ∨
      (ordered.mirrorIndex ≤ gapIndex ∧ gapIndex + 1 ≤ ordered.zeroIndex)
  gapIndex_succ_lt : gapIndex + 1 < (RhGap.orderedPositiveRepresentatives T).length
  gapIndex_lt_GZ : gapIndex < (RhGap.constellationGaps T).length
  actual_GZ_gap_eq_zero :
    (RhGap.constellationGaps T)[gapIndex]'gapIndex_lt_GZ = 0
  local_two_member_window_full :
    gapIndex + (1 + 1) ≤ (RhGap.positiveRepresentatives T).card
  left_endpoint_common_height :
    RhGap.zeroHeight
        ((RhGap.orderedPositiveRepresentatives T).get
          ⟨gapIndex, by omega⟩) =
      RhGap.zeroHeight rho
  right_endpoint_common_height :
    RhGap.zeroHeight
        ((RhGap.orderedPositiveRepresentatives T).get
          ⟨gapIndex + 1, gapIndex_succ_lt⟩) =
      RhGap.zeroHeight rho

namespace MirrorFiberPassageWitness

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}

/-- The selected passage is the actual positional readout used by the canonical zero grammar. -/
theorem orderedGap_eq_zero (W : MirrorFiberPassageWitness T rho) :
    RhGap.orderedInternalGapWithNext T W.gapIndex = some 0 := by
  have hread := RhGap.constellationGaps_getElem_eq_orderedInternalGapWithNext
    T W.gapIndex W.gapIndex_lt_GZ
  rw [W.actual_GZ_gap_eq_zero] at hread
  exact hread

/-- The local window is literally the two-member slice of the genuine ordered constellation. -/
theorem localWindow_eq_orderedSlice (W : MirrorFiberPassageWitness T rho) :
    RhGap.zeroPassageWindow T W.gapIndex 1 =
      ((RhGap.orderedPositiveRepresentatives T).drop W.gapIndex).take 2 := by
  rfl

/-- The local window has exactly two genuine zero members. -/
theorem localWindow_length (W : MirrorFiberPassageWitness T rho) :
    (RhGap.zeroPassageWindow T W.gapIndex 1).length = 2 := by
  simpa using RhGap.zeroPassageWindow_length T W.gapIndex 1
    W.local_two_member_window_full

end MirrorFiberPassageWitness

/-- Construct the selected adjacent edge without using any prime object. -/
theorem mirrorFiberPassageWitness_exists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (MirrorFiberPassageWitness T rho) := by
  have hpos : 0 < (rho : ℂ).im := by
    unfold RhGap.positiveRepresentatives at hmem
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  have hT : |(rho : ℂ).im| < T := RhGap.positiveRepresentative_height_lt hmem
  obtain ⟨O⟩ := RhGap.orderedPositiveMirrorPairWitness_exists rho hpos hT
  have hne : O.zeroIndex ≠ O.mirrorIndex := by
    intro hidx
    have hfin :
        (⟨O.zeroIndex, O.zeroIndex_lt⟩ : Fin
          (RhGap.orderedPositiveRepresentatives T).length) =
        ⟨O.mirrorIndex, O.mirrorIndex_lt⟩ := by
      apply Fin.ext
      exact hidx
    have hget := congrArg
      (fun i : Fin (RhGap.orderedPositiveRepresentatives T).length =>
        (RhGap.orderedPositiveRepresentatives T).get i) hfin
    have hz :
        (RhGap.orderedPositiveRepresentatives T).get
            ⟨O.zeroIndex, O.zeroIndex_lt⟩ = rho := by
      simpa [List.get_eq_getElem] using O.zeroAt
    have hm :
        (RhGap.orderedPositiveRepresentatives T).get
            ⟨O.mirrorIndex, O.mirrorIndex_lt⟩ = RhGap.reflectConjZero rho := by
      simpa [List.get_eq_getElem] using O.mirrorAt
    have hrho : rho = RhGap.reflectConjZero rho := hz.symm.trans (hget.trans hm)
    exact (RhGap.reflectConjZero_ne_self_iff.mpr hoff) hrho.symm
  rcases lt_or_gt_of_ne hne with hforward | hbackward
  · have hstep : O.zeroIndex + 1 ≤ O.mirrorIndex := Nat.succ_le_of_lt hforward
    have hsucc : O.zeroIndex + 1 <
        (RhGap.orderedPositiveRepresentatives T).length :=
      lt_of_le_of_lt hstep O.mirrorIndex_lt
    have hiGZ : O.zeroIndex < (RhGap.constellationGaps T).length := by
      rw [RhGap.constellationGaps_length_eq]
      omega
    have hzero := RhGap.orderedHeightFiber_internal_gap_zero_constellationGaps
      T O.zeroIndex_lt hsucc O.mirrorIndex_lt (le_refl _) hstep O.same_height hiGZ
    have hfull := RhGap.zero_gap_index_has_two_member_window T hiGZ
    exact ⟨{
      ordered := O
      positions_distinct := hne
      gapIndex := O.zeroIndex
      gap_between_exact_positions := Or.inl ⟨le_rfl, hforward⟩
      gapIndex_succ_lt := hsucc
      gapIndex_lt_GZ := hiGZ
      actual_GZ_gap_eq_zero := hzero
      local_two_member_window_full := hfull
      left_endpoint_common_height := O.height_eq_zero_between O.zeroIndex_lt
        (Or.inl ⟨le_rfl, hforward.le⟩)
      right_endpoint_common_height := O.height_eq_zero_between hsucc
        (Or.inl ⟨by omega, hstep⟩)
    }⟩
  · have hstep : O.mirrorIndex + 1 ≤ O.zeroIndex := Nat.succ_le_of_lt hbackward
    have hsucc : O.mirrorIndex + 1 <
        (RhGap.orderedPositiveRepresentatives T).length :=
      lt_of_le_of_lt hstep O.zeroIndex_lt
    have hiGZ : O.mirrorIndex < (RhGap.constellationGaps T).length := by
      rw [RhGap.constellationGaps_length_eq]
      omega
    have hzero := RhGap.orderedHeightFiber_internal_gap_zero_constellationGaps
      T O.mirrorIndex_lt hsucc O.zeroIndex_lt (le_refl _) hstep
        O.same_height.symm hiGZ
    have hfull := RhGap.zero_gap_index_has_two_member_window T hiGZ
    exact ⟨{
      ordered := O
      positions_distinct := hne
      gapIndex := O.mirrorIndex
      gap_between_exact_positions := Or.inr ⟨le_rfl, hbackward⟩
      gapIndex_succ_lt := hsucc
      gapIndex_lt_GZ := hiGZ
      actual_GZ_gap_eq_zero := hzero
      local_two_member_window_full := hfull
      left_endpoint_common_height := O.height_eq_zero_between O.mirrorIndex_lt
        (Or.inr ⟨le_rfl, hbackward.le⟩)
      right_endpoint_common_height := O.height_eq_zero_between hsucc
        (Or.inr ⟨by omega, hstep⟩)
    }⟩

/-- The exact mirror-fiber edge and the pair-selected one-column prime block assembled through
the historical `K+1` members / `K` passages / `K` places raccord. -/
structure SameEventSingletonPassageRaccord
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) where
  passage : MirrorFiberPassageWitness T rho
  weld : RhGap.LocalizedMirrorPairPrimeWeldCase T
  weld_zero : weld.zero = rho
  raccord : RhGap.SemanticStructuralRaccord T passage.gapIndex weld.junction.primeIndex 1
  raccord_is_canonical : raccord =
    RhGap.canonicalSemanticStructuralRaccord T passage.gapIndex weld.junction.primeIndex 1
      passage.local_two_member_window_full weld.junction.primeIndex_ge_two

namespace SameEventSingletonPassageRaccord

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}

/-- The pair-specific selected block is exactly one prime place. -/
theorem selectedPrimeBlock_length (S : SameEventSingletonPassageRaccord T rho) :
    S.weld.partnership.block.pLen = 1 :=
  S.weld.partnershipBlock_is_one_transition

/-- The unique local passage is assigned to the unique local prime place. -/
theorem uniquePlace_maps_to_selectedPrimeStart
    (S : SameEventSingletonPassageRaccord T rho) :
    S.raccord.primeRankOfPassage ⟨0, by omega⟩ = S.weld.partnership.block.pStart := by
  rw [S.raccord_is_canonical]
  change S.weld.junction.primeIndex = S.weld.partnership.block.pStart
  exact S.weld.partnershipBlock_starts_at_pairPrimeColumn.symm

/-- `Fin 1` has no permutation ambiguity on the zero-passage side. -/
theorem uniqueLocalPassage (S : SameEventSingletonPassageRaccord T rho)
    (i : Fin 1) : i = ⟨0, by omega⟩ := by
  exact Fin.ext (by omega)

/-- `Fin 1` has no permutation ambiguity on the prime-place side. -/
theorem uniqueLocalPrimePlace (S : SameEventSingletonPassageRaccord T rho)
    (i : Fin 1) : S.raccord.placeOfPassage i = ⟨0, by omega⟩ := by
  apply Fin.ext
  omega

/-- The localized partnership still carries the exact supplied member. -/
theorem partnership_zero (S : SameEventSingletonPassageRaccord T rho) :
    S.weld.partnership.zero = rho := by
  rw [S.weld.partnership_zero, S.weld_zero]

/-- The localized partnership still carries the exact functional mirror. -/
theorem partnership_mirror (S : SameEventSingletonPassageRaccord T rho) :
    S.weld.partnership.mirror = RhGap.reflectConjZero rho := by
  rw [RhGap.CanonicalLocalizedZeroPrimePartnership.mirror,
    S.weld.partnership.defect.mirror_eq, S.weld.partnership.defect_zero]
  change RhGap.reflectConjZero S.weld.partnership.zero = RhGap.reflectConjZero rho
  rw [S.weld.partnership_zero, S.weld_zero]

/-- Its prime side is the canonical zero-source encoding on the same selected cell. -/
theorem selectedCell_EncZ_eq_M (S : SameEventSingletonPassageRaccord T rho) :
    RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource
        S.weld.partnership.block.pStart 1 =
      RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        S.weld.partnership.block.pStart 1 :=
  RhGap.encodeZeroGrammar_canonical_eq_prime_grammar _ _

end SameEventSingletonPassageRaccord

/-- Construct the exact singleton raccord for every positive genuine OFF member. -/
theorem sameEventSingletonPassageRaccord_exists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (SameEventSingletonPassageRaccord T rho) := by
  obtain ⟨P⟩ := mirrorFiberPassageWitness_exists T rho hmem hoff
  obtain ⟨W, hW⟩ := RhGap.localizedMirrorPairPrimeWeldCase_exists_same_zero T rho hmem hoff
  let R := RhGap.canonicalSemanticStructuralRaccord T P.gapIndex W.junction.primeIndex 1
    P.local_two_member_window_full W.junction.primeIndex_ge_two
  exact ⟨{
    passage := P
    weld := W
    weld_zero := hW
    raccord := R
    raccord_is_canonical := rfl
  }⟩

/-! ## Crosswalk audit: strongest existing lossless pre-aggregation carrier -/

/-- The existing crosswalk restricted to the selected adjacent zero passage and the selected
one-column event block. It retains both genuine endpoint rows and the unique prime column. -/
structure SingletonPassageCrosswalk
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) where
  seam : SameEventSingletonPassageRaccord T rho
  leftCell : RhGap.ConstellationPrimePatternCrosswalkCell T 1
  rightCell : RhGap.ConstellationPrimePatternCrosswalkCell T 1
  left_row : leftCell.rowIndex = seam.passage.gapIndex
  right_row : rightCell.rowIndex = seam.passage.gapIndex + 1
  left_column : leftCell.column = 0
  right_column : rightCell.column = 0

/-- Canonical restriction of the existing crosswalk to the singleton seam. -/
def singletonPassageCrosswalk
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho) :
    SingletonPassageCrosswalk T rho where
  seam := S
  leftCell := {
    rowIndex := S.passage.gapIndex
    rowIndex_lt := lt_trans (Nat.lt_succ_self _) S.passage.gapIndex_succ_lt
    column := 0
    column_lt := by omega
  }
  rightCell := {
    rowIndex := S.passage.gapIndex + 1
    rowIndex_lt := S.passage.gapIndex_succ_lt
    column := 0
    column_lt := by omega
  }
  left_row := rfl
  right_row := rfl
  left_column := rfl
  right_column := rfl

namespace SingletonPassageCrosswalk

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}

/-- The left cell reads the exact selected actual GZ passage. -/
theorem leftInternalGap_eq_zero (C : SingletonPassageCrosswalk T rho) :
    RhGap.crosswalkInternalGapWithNext C.leftCell = some 0 := by
  unfold RhGap.crosswalkInternalGapWithNext
  rw [C.left_row]
  exact C.seam.passage.orderedGap_eq_zero

/-- The two crosswalk rows are exactly the two endpoints of the selected local passage. -/
theorem endpointMembers_exact (C : SingletonPassageCrosswalk T rho) :
    RhGap.crosswalkMember C.leftCell =
        (RhGap.orderedPositiveRepresentatives T).get
          ⟨C.seam.passage.gapIndex,
            lt_trans (Nat.lt_succ_self _) C.seam.passage.gapIndex_succ_lt⟩
      ∧ RhGap.crosswalkMember C.rightCell =
        (RhGap.orderedPositiveRepresentatives T).get
          ⟨C.seam.passage.gapIndex + 1, C.seam.passage.gapIndex_succ_lt⟩ := by
  constructor <;> unfold RhGap.crosswalkMember <;> congr
  · exact C.left_row
  · exact C.right_row

/-- Both endpoint cells carry the exact selected event column. -/
theorem sameSelectedPrimeColumn (C : SingletonPassageCrosswalk T rho) :
    RhGap.crosswalkPrimeGap C.seam.weld.partnership.block.pStart C.leftCell =
        RhGap.gnat C.seam.weld.partnership.block.pStart
      ∧
      RhGap.crosswalkPrimeGap C.seam.weld.partnership.block.pStart C.rightCell =
        RhGap.gnat C.seam.weld.partnership.block.pStart := by
  constructor <;> simp [RhGap.crosswalkPrimeGap, C.left_column, C.right_column]

/-- The member-sensitive entries are the existing pre-aggregation zero contributions of the
two genuine local endpoints, not a value copied from `gnat`. -/
theorem refinementEntries_read_endpoint_members (C : SingletonPassageCrosswalk T rho) :
    RhGap.crosswalkRefinementEntry C.seam.weld.partnership.block.pStart C.leftCell =
        RhGap.zeroPrimeStepContribution (RhGap.crosswalkMember C.leftCell)
          C.seam.weld.partnership.block.pStart 0
      ∧
      RhGap.crosswalkRefinementEntry C.seam.weld.partnership.block.pStart C.rightCell =
        RhGap.zeroPrimeStepContribution (RhGap.crosswalkMember C.rightCell)
          C.seam.weld.partnership.block.pStart 0 := by
  constructor <;> rw [RhGap.crosswalk_refinementEntry_eq] <;>
    congr
  · exact C.left_column
  · exact C.right_column

end SingletonPassageCrosswalk

/-- A common pre-terminal observable assembled from the existing crosswalk coordinates. The
four fields remain separate observations; no cross-domain equality or nullity transport is a
field of this object. -/
structure FiberedLocalEntryObservable where
  zeroPassageReadout : Option ℝ
  leftSourceContribution : ℂ
  rightSourceContribution : ℂ
  primeCellReadout : ℕ

/-- Local encoder on the existing member-sensitive crosswalk, before the zero channel sums over
all nontrivial zeros. -/
noncomputable def encodeSingletonPassage
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) : FiberedLocalEntryObservable where
  zeroPassageReadout := RhGap.crosswalkInternalGapWithNext C.leftCell
  leftSourceContribution :=
    RhGap.crosswalkRefinementEntry C.seam.weld.partnership.block.pStart C.leftCell
  rightSourceContribution :=
    RhGap.crosswalkRefinementEntry C.seam.weld.partnership.block.pStart C.rightCell
  primeCellReadout :=
    RhGap.crosswalkPrimeGap C.seam.weld.partnership.block.pStart C.leftCell

/-- Zero realization: the observable reads the exact selected GZ passage. -/
theorem encodeSingletonPassage_zeroRealization
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) :
    (encodeSingletonPassage C).zeroPassageReadout = some 0 :=
  C.leftInternalGap_eq_zero

/-- Prime-label realization: the observable reads the exact selected canonical prime cell. -/
theorem encodeSingletonPassage_primeLabelRealization
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) :
    (encodeSingletonPassage C).primeCellReadout =
      RhGap.gnat C.seam.weld.partnership.block.pStart :=
  C.sameSelectedPrimeColumn.1

/-- Existing factorization boundary: the selected member-sensitive contribution family reaches
the canonical zero channel only after summation over all nontrivial zero members. -/
theorem selectedColumn_aggregate_factors_through_zeroChannel
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) :
    (∑' tau : {z : ℂ // RhGap.IsNontrivialZetaZero z},
        RhGap.zeroPrimeStepContribution tau C.seam.weld.partnership.block.pStart 0) =
      RhGap.sourceZeroChannel RhGap.canonicalZetaZeroSource
          (RhGap.p (C.seam.weld.partnership.block.pStart + 1) : ℝ) -
        RhGap.sourceZeroChannel RhGap.canonicalZetaZeroSource
          (RhGap.p C.seam.weld.partnership.block.pStart : ℝ) := by
  rw [RhGap.tsum_zeroPrimeStepContribution_eq_zero_channel_increment,
    RhGap.sourceZeroChannel_canonical, RhGap.sourceZeroChannel_canonical]
  simp

/-- Exact information-loss audit: the current encoded prime side is definitionally independent
of the selected local zero window. Thus the existing global encoder does not yet provide a
theorem identifying one local passage contribution with the selected EncZ cell. -/
theorem selectedPrimeSide_independent_of_localPassage
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) (otherZeroStart otherZeroLength : ℕ) :
    (RhGap.canonicalDecoupledCapture T C.seam.passage.gapIndex 2
        C.seam.weld.partnership.block.pStart 1).primeSide =
      (RhGap.canonicalDecoupledCapture T otherZeroStart otherZeroLength
        C.seam.weld.partnership.block.pStart 1).primeSide :=
  RhGap.decoupled_primeSide_independent_of_zero_window _ _ _ _ _ _ _

#print axioms RhGap.ScientificRebuild20260829.mirrorFiberPassageWitness_exists
#print axioms RhGap.ScientificRebuild20260829.MirrorFiberPassageWitness.localWindow_length
#print axioms RhGap.ScientificRebuild20260829.sameEventSingletonPassageRaccord_exists
#print axioms RhGap.ScientificRebuild20260829.SameEventSingletonPassageRaccord.uniquePlace_maps_to_selectedPrimeStart
#print axioms RhGap.ScientificRebuild20260829.SameEventSingletonPassageRaccord.selectedCell_EncZ_eq_M
#print axioms RhGap.ScientificRebuild20260829.encodeSingletonPassage_zeroRealization
#print axioms RhGap.ScientificRebuild20260829.encodeSingletonPassage_primeLabelRealization
#print axioms RhGap.ScientificRebuild20260829.selectedColumn_aggregate_factors_through_zeroChannel
#print axioms RhGap.ScientificRebuild20260829.selectedPrimeSide_independent_of_localPassage

end RhGap.ScientificRebuild20260829
