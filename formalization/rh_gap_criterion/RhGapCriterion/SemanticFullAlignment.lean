/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticScientificBoundary
import RhGapCriterion.SemanticGrammarHierarchy
import RhGapCriterion.SemanticPairAssemblyWindow

/-!
# Full active semantic alignment

This is the active NONTERMINAL alignment API. It groups every semantic layer that is now
implemented without hiding the remaining scientific gaps behind an ordinal field or a terminal
criticality readout.

For one welded off-line case it certifies the coexistence of:

* exact mirror rows and their pair-specific height collision;
* ordered collective zero-side trouble;
* pair-sensitive zero-prime coupling defect on a genuine prime column;
* reconstructed prime grammar welded to that exact column;
* the collective prime-column identity on that same column;
* complete localized partnership coverage;
* the higher grammar hierarchy: pattern families, meta-patterns and exact occupation profiles;
* prime determination of zero multiplicities;
* a two-transition assembly window beginning at the defect column and its unique central prime;
* nonzero intrinsic/radial separation of the same mirror pair.

Two facts are intentionally NOT fields of this structure because they are not proved:

1. the existential zero-gap witness is literally the adjacent edge between the two chosen
   mirror rows;
2. a real prime-history/assembly law makes the above nonterminal configuration impossible.

`MirrorBranchCoincidence` is also absent: it remains a terminal readout only.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-- Complete active nonterminal semantic coverage of one pair-specific welded contradiction
case. Every field below must remain compatible with the off-line assumption. -/
structure FullNonterminalSemanticAlignment {T : ℝ}
    (W : LocalizedMirrorPairPrimeWeldCase T) : Prop where
  exactMirrorRowsAndHeightCollision :
    crosswalkMember W.junction.leftCell = W.zero
      ∧ crosswalkMember W.junction.rightCell = reflectConjZero W.zero
      ∧ W.junction.leftCell.rowIndex ≠ W.junction.rightCell.rowIndex
      ∧ zeroHeight (crosswalkMember W.junction.leftCell)
          = zeroHeight (crosswalkMember W.junction.rightCell)
  orderedCollectiveTrouble :
    orderedInternalGapWithNext T W.trouble.gapIndex = some 0
  pairSensitiveZeroPrimeCouplingDefect :
    RowContributionDefect W.zero (reflectConjZero W.zero)
      W.partnership.block.pStart 0
  pairPrimeGrammarWeld :
    W.partnership.capture.primeSide =
      cast
        (by rw [W.capturePrimeWindow_starts_at_pairPrimeColumn,
              W.capturePrimeWindow_has_one_transition])
        W.junction.activeGrammar.full.core.prime.block
  collectivePrimeBridgeOnSameColumn :
    (∑' τ : {z : ℂ // IsNontrivialZetaZero z},
        zeroPrimeStepContribution τ W.partnership.block.pStart 0)
      =
    (smoothedVonMangoldtSum ((p (W.partnership.block.pStart + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (W.partnership.block.pStart + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p W.partnership.block.pStart : ℕ) : ℝ)
        - smoothedZeroBackground ((p W.partnership.block.pStart : ℕ) : ℝ))
  localizedPartnership : LocalizedPartnershipCoverage W.partnership
  grammarHierarchy : PrimeZeroSemanticHierarchyCoverage
  assemblyWindow : W.PairAssemblyWindowCoverage
  radialSeparationNonzero : W.partnership.defect.radial ≠ 0

/-- The full currently implemented nonterminal semantic alignment is derivable for every
pair-specific welded case. -/
theorem fullNonterminalSemanticAlignment_holds
    {T : ℝ} (W : LocalizedMirrorPairPrimeWeldCase T) :
    FullNonterminalSemanticAlignment W := by
  have hrows := W.junction.rows_are_exact_mirror_pair
  have hheight :
      zeroHeight (crosswalkMember W.junction.leftCell)
        = zeroHeight (crosswalkMember W.junction.rightCell) := by
    rw [hrows.1, hrows.2.1]
    exact (reflectConjZero_zeroHeight W.zero).symm
  exact {
    exactMirrorRowsAndHeightCollision := ⟨hrows.1, hrows.2.1, hrows.2.2, hheight⟩
    orderedCollectiveTrouble := W.trouble.orderedGap_eq_zero
    pairSensitiveZeroPrimeCouplingDefect := W.pairSourceDefect_on_partnershipBlock
    pairPrimeGrammarWeld := W.capturePrimeSide_eq_pairPrimeGrammar
    collectivePrimeBridgeOnSameColumn := W.collectivePrimeBridge_on_partnershipBlock
    localizedPartnership := localizedPartnershipCoverage_holds W.partnership
    grammarHierarchy := primeZeroSemanticHierarchyCoverage_holds
    assemblyWindow := W.pairAssemblyWindowCoverage_holds
    radialSeparationNonzero := W.radial_nonzero
  }

/-- The two indices belong to different histories and remain deliberately distinct pieces of
information in the fully aligned API. -/
def FullNonterminalSemanticAlignment.orderedZeroTroubleIndex
    {T : ℝ} {W : LocalizedMirrorPairPrimeWeldCase T}
    (_A : FullNonterminalSemanticAlignment W) : ℕ :=
  W.trouble.gapIndex

/-- Prime-history column on which the pair-sensitive zero-prime coupling defect is localized. -/
def FullNonterminalSemanticAlignment.pairCouplingPrimeColumn
    {T : ℝ} {W : LocalizedMirrorPairPrimeWeldCase T}
    (_A : FullNonterminalSemanticAlignment W) : ℕ :=
  W.partnership.block.pStart

/-- Existence form of the fully aligned off-line case for every chosen positive true zero
assumed off the critical line. -/
theorem fullNonterminalSemanticAlignment_exists
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hρmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ W : LocalizedMirrorPairPrimeWeldCase T,
      W.zero = ρ ∧ FullNonterminalSemanticAlignment W := by
  obtain ⟨J⟩ := mirrorPairPrimeJunction_exists hρmem hoff
  obtain ⟨P, C, hPzero, hPblock, hrad⟩ :=
    offLine_positive_member_yields_partnership_and_ordered_trouble
      T ρ hρmem hoff J.selectedBlock 0 0
  refine ⟨{
    zero := ρ
    zero_mem := hρmem
    offLine := hoff
    junction := J
    trouble := C
    partnership := P
    partnership_zero := hPzero
    partnership_block := hPblock
    radial_nonzero := hrad
  }, rfl, fullNonterminalSemanticAlignment_holds _⟩

end RhGap

#check RhGap.FullNonterminalSemanticAlignment
#check RhGap.fullNonterminalSemanticAlignment_holds
#check RhGap.fullNonterminalSemanticAlignment_exists
#check RhGap.FullNonterminalSemanticAlignment.orderedZeroTroubleIndex
#check RhGap.FullNonterminalSemanticAlignment.pairCouplingPrimeColumn
