/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticProofSpine
import RhGapCriterion.SemanticMirrorPairPrimeWeld

/-!
# Semantic scientific boundary

This module exposes the strongest currently implemented NONTERMINAL boundary of the RH
programme using semantic names only.

For one chosen true zero assumed off the critical line, the active case now contains in one
object:

* the exact mirror pair as two ordered zero rows;
* the exact height collision of those two rows;
* an ordered zero-side successive passage of vertical gap zero in the same constellation;
* a source-sensitive zero-prime coupling defect of that exact mirror pair on a genuine prime column;
* a localized zero-prime partnership whose selected prime block is exactly that column;
* the reconstructed prime grammar on that same block;
* the full nonterminal grammar/fiber/tower/transport coverage of the same partnership;
* a nonzero intrinsic mirror separation transported radially by the same partnership.

The source-sensitive defect is NOT a quantity determined by prime history alone: it depends on
the chosen zero row while being evaluated on a genuine prime column. The still-missing theorem
must therefore explain how a real constraint from prime history or global assembly acts on this
localized zero-prime coupling quantity.

What is NOT proved here is that the existential zero-gap position is literally one of the gaps
between the two chosen mirror rows. More importantly, the missing scientific law saying that
the real prime history (or its assembly law) forbids the simultaneous configuration below is
not proved. No terminal mirror-branch equality is assumed or manufactured.

The terminal readout is kept in a separate diagnostic theorem. It is deliberately excluded
from `scientificBoundary`, so that the theorem named "scientific boundary" contains only facts
available strictly before terminal criticality.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-- Active semantic name for the strongest currently implemented off-line contradiction case. -/
abbrev MirrorPairOrderedTroublePrimeCase := LocalizedMirrorPairPrimeWeldCase

/-- Every chosen positive true zero assumed off the critical line produces the strongest
currently implemented semantic contradiction case. -/
theorem mirrorPairOrderedTroublePrimeCase_exists
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hρmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (MirrorPairOrderedTroublePrimeCase T) :=
  localizedMirrorPairPrimeWeldCase_exists T ρ hρmem hoff

namespace MirrorPairOrderedTroublePrimeCase

variable {T : ℝ} (C : MirrorPairOrderedTroublePrimeCase T)

/-- The two exact crosswalk rows are the chosen zero and its functional mirror, are distinct,
and carry exactly the same zero height. This is pair-specific and does not rely on the
existential ordered-gap witness. -/
theorem exactMirrorRows_form_heightCollision :
    crosswalkMember C.junction.leftCell = C.zero
      ∧ crosswalkMember C.junction.rightCell = reflectConjZero C.zero
      ∧ C.junction.leftCell.rowIndex ≠ C.junction.rightCell.rowIndex
      ∧ zeroHeight (crosswalkMember C.junction.leftCell)
          = zeroHeight (crosswalkMember C.junction.rightCell) := by
  have hrows := C.junction.rows_are_exact_mirror_pair
  refine ⟨hrows.1, hrows.2.1, hrows.2.2, ?_⟩
  rw [hrows.1, hrows.2.1]
  exact (reflectConjZero_zeroHeight C.zero).symm

/-- The pair-specific source-sensitive ZERO-PRIME COUPLING DEFECT has already been localized on
the same block used by the zero-prime partnership. It is not a prime-history-only quantity. -/
theorem pairSensitiveZeroPrimeCouplingDefect_is_localized :
    RowContributionDefect C.zero (reflectConjZero C.zero)
        C.partnership.block.pStart 0
      ∧ C.partnership.capture.primeSide
          = cast
              (by rw [C.capturePrimeWindow_starts_at_pairPrimeColumn,
                    C.capturePrimeWindow_has_one_transition])
              C.junction.activeGrammar.full.core.prime.block :=
  ⟨C.pairSourceDefect_on_partnershipBlock, C.capturePrimeSide_eq_pairPrimeGrammar⟩

/-- The same partnership satisfies the entire active nonterminal coverage. -/
theorem nonterminalCoverage : LocalizedPartnershipCoverage C.partnership :=
  localizedPartnershipCoverage_holds C.partnership

/-- The terminal mirror-branch readout is false in the assumed off-line case. This theorem is
only a diagnostic separating the scientific boundary from the terminal closure socket. It is
not part of `scientificBoundary`. -/
theorem terminalMirrorBranchCoincidence_fails :
    ¬ MirrorBranchCoincidence C.partnership := by
  intro h
  have hcritical := (mirrorBranchCoincidence_iff_critical C.partnership).mp h
  rw [C.partnership_zero] at hcritical
  exact C.offLine hcritical

/-- Exact current NONTERMINAL scientific boundary.

All facts below coexist for the SAME chosen off-line true zero and are available strictly
before any terminal mirror-branch readout. The missing theorem must add a genuine prime-history
or assembly incompatibility acting on the localized zero-prime coupling defect. -/
theorem scientificBoundary :
    orderedInternalGapWithNext T C.trouble.gapIndex = some 0
      ∧ RowContributionDefect C.zero (reflectConjZero C.zero)
          C.partnership.block.pStart 0
      ∧ C.partnership.capture.primeSide
          = cast
              (by rw [C.capturePrimeWindow_starts_at_pairPrimeColumn,
                    C.capturePrimeWindow_has_one_transition])
              C.junction.activeGrammar.full.core.prime.block
      ∧ LocalizedPartnershipCoverage C.partnership
      ∧ C.partnership.defect.radial ≠ 0 := by
  exact ⟨C.trouble.orderedGap_eq_zero,
    C.pairSourceDefect_on_partnershipBlock,
    C.capturePrimeSide_eq_pairPrimeGrammar,
    C.nonterminalCoverage,
    C.radial_nonzero⟩

/-- The ordered-zero gap index and the pair-sensitive prime column are deliberately exposed as
two different pieces of data. No rank identity is asserted. -/
def orderedTroubleIndex : ℕ := C.trouble.gapIndex

def pairSensitivePrimeColumn : ℕ := C.partnership.block.pStart

/-- The collective prime-column bridge is available at the exact pair-sensitive column used by
the partnership. -/
theorem collectivePrimeBridge_at_pairSensitiveColumn :
    (∑' τ : {z : ℂ // IsNontrivialZetaZero z},
        zeroPrimeStepContribution τ C.pairSensitivePrimeColumn 0)
      =
    (smoothedVonMangoldtSum ((p (C.pairSensitivePrimeColumn + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (C.pairSensitivePrimeColumn + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p C.pairSensitivePrimeColumn : ℕ) : ℝ)
        - smoothedZeroBackground ((p C.pairSensitivePrimeColumn : ℕ) : ℝ)) := by
  change
    (∑' τ : {z : ℂ // IsNontrivialZetaZero z},
        zeroPrimeStepContribution τ C.partnership.block.pStart 0)
      =
    (smoothedVonMangoldtSum ((p (C.partnership.block.pStart + 1) : ℕ) : ℝ)
        - smoothedZeroBackground ((p (C.partnership.block.pStart + 1) : ℕ) : ℝ))
      -
    (smoothedVonMangoldtSum ((p C.partnership.block.pStart : ℕ) : ℝ)
        - smoothedZeroBackground ((p C.partnership.block.pStart : ℕ) : ℝ))
  exact C.collectivePrimeBridge_on_partnershipBlock

end MirrorPairOrderedTroublePrimeCase

end RhGap

#check RhGap.MirrorPairOrderedTroublePrimeCase
#check RhGap.mirrorPairOrderedTroublePrimeCase_exists
#check RhGap.MirrorPairOrderedTroublePrimeCase.exactMirrorRows_form_heightCollision
#check RhGap.MirrorPairOrderedTroublePrimeCase.pairSensitiveZeroPrimeCouplingDefect_is_localized
#check RhGap.MirrorPairOrderedTroublePrimeCase.nonterminalCoverage
#check RhGap.MirrorPairOrderedTroublePrimeCase.terminalMirrorBranchCoincidence_fails
#check RhGap.MirrorPairOrderedTroublePrimeCase.scientificBoundary
#check RhGap.MirrorPairOrderedTroublePrimeCase.collectivePrimeBridge_at_pairSensitiveColumn
