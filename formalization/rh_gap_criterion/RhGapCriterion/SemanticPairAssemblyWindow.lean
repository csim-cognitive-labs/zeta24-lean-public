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
import RhGapCriterion.Round26FHCentralPrimePivotCarrier

/-!
# Pair-specific assembly window

The pair-sensitive defect is certified on one genuine prime transition.  The semantic tower
also needs a larger assembly context with two successive transitions and a central prime.
Those are different levels and must not be conflated.

This module therefore keeps:

* the minimal one-transition partnership block, where the pair-sensitive zero-prime coupling
  defect is actually certified;
* a two-transition assembly window beginning at the same prime column;
* the unique central prime `p (n+1)` between the two assembly boundaries;
* a conditional grammatical-pivot theorem: if the two assembly edges are `tau51` then `tau15`,
  the historical odd-floor pivot theorem applies exactly.

No theorem below claims that every pair-sensitive defect column automatically begins an
alternating return block.
-/

open Real Complex Finset

noncomputable section

namespace RhGap

namespace LocalizedMirrorPairPrimeWeldCase

variable {T : ℝ} (W : LocalizedMirrorPairPrimeWeldCase T)

/-- Two-transition assembly block extending the pair-sensitive defect cell from the same
prime-history position. -/
def assemblyBlock : SelectedPrimeBlock where
  pStart := W.junction.primeIndex
  pLen := 2
  start_ge_two := W.junction.primeIndex_ge_two
  len_pos := by norm_num

@[simp] theorem assemblyBlock_start : W.assemblyBlock.pStart = W.junction.primeIndex := rfl

@[simp] theorem assemblyBlock_length : W.assemblyBlock.pLen = 2 := rfl

@[simp] theorem assemblyBlock_end : W.assemblyBlock.pEnd = W.junction.primeIndex + 2 := rfl

/-- The historical coupled grammar can be extended to exactly the two transitions of the
assembly block without changing the starting pair-sensitive column. -/
def assemblyGrammar : CoupledRigidGrammar T W.junction.primeIndex 2 := by
  simpa using W.junction.windowGrammar 1

/-- The minimal partnership cell and the assembly window begin at the same genuine prime
column. -/
theorem partnershipCell_and_assemblyWindow_same_start :
    W.partnership.block.pStart = W.assemblyBlock.pStart := by
  rw [W.partnershipBlock_starts_at_pairPrimeColumn, W.assemblyBlock_start]

/-- The pair-sensitive coupling defect lies on the first edge of the extended assembly window. -/
theorem pairCouplingDefect_on_first_assembly_edge :
    RowContributionDefect W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 0 := by
  rw [W.assemblyBlock_start]
  exact W.junction.defect

/-- Central prime rank of the two-transition assembly window. -/
def assemblyPivotIndex : ℕ := W.junction.primeIndex + 1

/-- Central prime value of the two-transition assembly window. -/
def assemblyPivot : ℕ := p W.assemblyPivotIndex

/-- The assembly pivot is a genuine prime. -/
theorem assemblyPivot_prime : Nat.Prime W.assemblyPivot := by
  exact p_prime W.assemblyPivotIndex

/-- The pivot lies strictly between the two boundary primes of the assembly window. -/
theorem assemblyPivot_between :
    p W.assemblyBlock.pStart < W.assemblyPivot
      ∧ W.assemblyPivot < p W.assemblyBlock.pEnd := by
  change p W.junction.primeIndex < p (W.junction.primeIndex + 1)
      ∧ p (W.junction.primeIndex + 1) < p (W.junction.primeIndex + 2)
  constructor
  · exact p_strictMono (by omega)
  · exact p_strictMono (by omega)

/-- The central prime is the unique prime strictly between the assembly boundaries. -/
theorem assemblyPivot_unique {q : ℕ} (hq : Nat.Prime q)
    (hleft : p W.assemblyBlock.pStart < q)
    (hright : q < p W.assemblyBlock.pEnd) :
    q = W.assemblyPivot := by
  change p W.junction.primeIndex < q at hleft
  change q < p (W.junction.primeIndex + 2) at hright
  change q = p (W.junction.primeIndex + 1)
  exact central_prime_unique hq hleft hright

/-- If the two successive assembly edges are the incoming/outgoing grammatical pair
`tau51,tau15`, their sign word is exactly the historical central-pivot word. -/
theorem alternatingAssembly_edges_iff_pivotSignWord :
    (grammarTransformIndicator Transform6.tau51 W.assemblyBlock.pStart = 1
        ∧ grammarTransformIndicator Transform6.tau15 (W.assemblyBlock.pStart + 1) = 1)
      ↔ (sigma W.assemblyBlock.pStart = -1
        ∧ sigma (W.assemblyBlock.pStart + 1) = 1
        ∧ sigma (W.assemblyBlock.pStart + 2) = -1) := by
  change
    (grammarTransformIndicator Transform6.tau51 W.junction.primeIndex = 1
        ∧ grammarTransformIndicator Transform6.tau15 (W.junction.primeIndex + 1) = 1)
      ↔ (sigma W.junction.primeIndex = -1
        ∧ sigma (W.junction.primeIndex + 1) = 1
        ∧ sigma (W.junction.primeIndex + 2) = -1)
  exact (sigmaPattern_iff_transitionPair W.junction.primeIndex_ge_two).symm

/-- Conditional harmonic-pivot realization.  This theorem does not assert the alternating
hypothesis; it shows exactly what follows when the real prime grammar supplies it. -/
theorem alternatingAssembly_has_oddFloorPivot
    {m : ℕ} (hm : Odd m)
    (halt : grammarTransformIndicator Transform6.tau51 W.assemblyBlock.pStart = 1
      ∧ grammarTransformIndicator Transform6.tau15 (W.assemblyBlock.pStart + 1) = 1) :
    (1 + (sigma W.assemblyBlock.pStart : ℂ) ^ m) = 0
      ∧ (1 + (sigma (W.assemblyBlock.pStart + 1) : ℂ) ^ m) ≠ 0
      ∧ (1 + (sigma (W.assemblyBlock.pStart + 2) : ℂ) ^ m) = 0 := by
  have hsign := W.alternatingAssembly_edges_iff_pivotSignWord.mp halt
  change
    (1 + (sigma W.junction.primeIndex : ℂ) ^ m) = 0
      ∧ (1 + (sigma (W.junction.primeIndex + 1) : ℂ) ^ m) ≠ 0
      ∧ (1 + (sigma (W.junction.primeIndex + 2) : ℂ) ^ m) = 0
  exact (oddFloorPivot_iff_sigmaPattern (n := W.junction.primeIndex) hm).2 hsign

/-- Nonterminal assembly coverage available for every welded off-line case.  It deliberately
contains pivot geometry but does not assert an alternating grammatical return. -/
structure PairAssemblyWindowCoverage : Prop where
  sameStart : W.partnership.block.pStart = W.assemblyBlock.pStart
  firstEdgeCarriesPairDefect :
    RowContributionDefect W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 0
  pivotIsPrime : Nat.Prime W.assemblyPivot
  pivotBetweenBoundaries :
    p W.assemblyBlock.pStart < W.assemblyPivot
      ∧ W.assemblyPivot < p W.assemblyBlock.pEnd
  pivotUnique : ∀ {q : ℕ}, Nat.Prime q →
    p W.assemblyBlock.pStart < q → q < p W.assemblyBlock.pEnd → q = W.assemblyPivot

/-- The geometric assembly/pivot coverage is unconditional once the welded case exists. -/
theorem pairAssemblyWindowCoverage_holds : W.PairAssemblyWindowCoverage := {
  sameStart := W.partnershipCell_and_assemblyWindow_same_start
  firstEdgeCarriesPairDefect := W.pairCouplingDefect_on_first_assembly_edge
  pivotIsPrime := W.assemblyPivot_prime
  pivotBetweenBoundaries := W.assemblyPivot_between
  pivotUnique := fun hq hleft hright => W.assemblyPivot_unique hq hleft hright
}

end LocalizedMirrorPairPrimeWeldCase

end RhGap

#check RhGap.LocalizedMirrorPairPrimeWeldCase.assemblyBlock
#check RhGap.LocalizedMirrorPairPrimeWeldCase.assemblyGrammar
#check RhGap.LocalizedMirrorPairPrimeWeldCase.assemblyPivot
#check RhGap.LocalizedMirrorPairPrimeWeldCase.assemblyPivot_unique
#check RhGap.LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_edges_iff_pivotSignWord
#check RhGap.LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_has_oddFloorPivot
#check RhGap.LocalizedMirrorPairPrimeWeldCase.PairAssemblyWindowCoverage
#check RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssemblyWindowCoverage_holds
