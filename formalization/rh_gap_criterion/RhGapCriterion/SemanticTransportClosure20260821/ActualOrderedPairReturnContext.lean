/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ActualPartneredTransport
import RhGapCriterion.Round27KMixedRowColumnCurl

/-!
# Exact ordered mirror pair + real return context — semantic integration 2026-08-22

This module strengthens the active semantic implementation without adding a terminal premise.
It repairs two representation gaps exposed by the R1--R12 audit.

1. R4 is attached to the EXACT chosen mirror pair, not merely to an existential zero-gap
   somewhere in the same constellation.  The real ordered positions of `W.zero` and
   `reflectConjZero W.zero` are recovered from Round27I, and every constellation gap between
   those two positions is proved zero.  Round27J/K then recover the two individual analytic
   row contributions on the actual pair-sensitive assembly block.

2. R10 is represented as a REAL grammatical return in the unique prime history, transported
   by the SAME true zero, without falsely requiring the pair-sensitive defect column itself to
   begin an alternating return.  The historical block `[p 2,p 4] = [5,11]` is a genuine
   selected prime block and its two edges are exactly `tau51,tau15`.  A localized partnership
   for the same `W.zero` is therefore built on this real return block.

`ActualAssemblyReturn W` remains untouched: it is the strictly stronger statement that the
PAIR-SENSITIVE assembly window itself is an alternating return.  Nothing in this file assumes
or proves that stronger localization statement.

No naturality, branch equality, criticality or RH premise is added.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-! ## 1. Exact ordered realization of the SAME chosen mirror pair -/

/-- The exact ordered-list witness for the same chosen off-line partnered case. -/
structure ActualOrderedMirrorPairContext {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) where
  ordered : RhGap.OrderedPositiveMirrorPairWitness T W.zero

/-- No new assumption is needed: membership of `W.zero` in `positiveRepresentatives T`
already contains positivity and the cutoff bound required by Round27I. -/
theorem actualOrderedMirrorPairContext_exists {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    Nonempty (ActualOrderedMirrorPairContext W) := by
  have hmem := W.zero_mem
  have hpos : 0 < (W.zero : ℂ).im := by
    unfold RhGap.positiveRepresentatives at hmem
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  have hT : |(W.zero : ℂ).im| < T :=
    RhGap.positiveRepresentative_height_lt W.zero_mem
  obtain ⟨O⟩ := RhGap.orderedPositiveMirrorPairWitness_exists W.zero hpos hT
  exact ⟨⟨O⟩⟩

namespace ActualOrderedMirrorPairContext

variable {T : ℝ} {W : RhGap.LocalizedMirrorPairPrimeWeldCase T}
    (C : ActualOrderedMirrorPairContext W)

/-- R4 strengthened to the exact pair: in whichever order the two real positions occur,
EVERY internal constellation gap between the chosen zero and its chosen mirror is zero. -/
theorem exactPair_internalConstellationGaps_zero :
    (∀ j ∈ Finset.Ico C.ordered.zeroIndex C.ordered.mirrorIndex,
        ∃ hjC : j < (RhGap.constellationGaps T).length,
          (RhGap.constellationGaps T)[j]'hjC = 0)
      ∨
    (∀ j ∈ Finset.Ico C.ordered.mirrorIndex C.ordered.zeroIndex,
        ∃ hjC : j < (RhGap.constellationGaps T).length,
          (RhGap.constellationGaps T)[j]'hjC = 0) :=
  C.ordered.internal_constellation_gaps_zero_between

/-- The first real pair-sensitive assembly edge recovers the two individual analytic rows
exactly from successive prefixes of the REAL ordered zero list. -/
theorem firstAssemblyEdge_prefixSteps_exact :
    RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 0 C.ordered.zeroIndex
        = RhGap.zeroPrimeStepContribution W.zero W.assemblyBlock.pStart 0
      ∧
    RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 0 C.ordered.mirrorIndex
        = RhGap.zeroPrimeStepContribution (RhGap.reflectConjZero W.zero)
            W.assemblyBlock.pStart 0 :=
  C.ordered.prefixSteps_exact W.assemblyBlock.pStart 0

/-- The second real assembly edge is likewise lossless at the two exact ordered rows. -/
theorem secondAssemblyEdge_prefixSteps_exact :
    RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 1 C.ordered.zeroIndex
        = RhGap.zeroPrimeStepContribution W.zero W.assemblyBlock.pStart 1
      ∧
    RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 1 C.ordered.mirrorIndex
        = RhGap.zeroPrimeStepContribution (RhGap.reflectConjZero W.zero)
            W.assemblyBlock.pStart 1 :=
  C.ordered.prefixSteps_exact W.assemblyBlock.pStart 1

/-- The real pair-assembly mixed curl is literally the circulation of the four lossless
ordered-prefix readings of the exact chosen pair.  This welds Round27I/J/K into the same `W`
used by the transformed carrier. -/
theorem pairAssemblyMixedCurl_eq_exactOrderedPrefixCirculation :
    W.pairAssemblyMixedCurl
      = RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 0 C.ordered.zeroIndex
        + RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 1 C.ordered.mirrorIndex
        - RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 1 C.ordered.zeroIndex
        - RhGap.constellationOrderedRowPrefixStep T W.assemblyBlock.pStart 0 C.ordered.mirrorIndex := by
  unfold RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssemblyMixedCurl
  exact C.ordered.mixedCurl_eq_prefixStep_curl W.assemblyBlock.pStart 0

/-- The pair-sensitive first edge remains genuinely row-sensitive in this exact ordered
realization. -/
theorem firstAssemblyEdge_rowDifference_ne_zero :
    RhGap.sourceRowDifference W.zero (RhGap.reflectConjZero W.zero)
        W.assemblyBlock.pStart 0 ≠ 0 :=
  W.pairAssembly_first_rowDifference_ne_zero

end ActualOrderedMirrorPairContext

/-! ## 2. A real grammatical return for the SAME true zero -/

/-- Localized partnership for the same chosen true zero, but on the historical genuine
prime-history return block `[2,4)`.  This is not a synthetic `splitReturnBlock`: the anchors
are actual primes in the canonical prime history. -/
def actualSameZeroReturnPartnership {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    RhGap.CanonicalLocalizedZeroPrimePartnership T :=
  RhGap.canonicalLocalizedPartnershipAtCutoff
    T W.zero (RhGap.positiveRepresentative_height_lt W.zero_mem)
    RhGap.terminalPrimeBlock 0 0

@[simp] theorem actualSameZeroReturnPartnership_zero {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    (actualSameZeroReturnPartnership W).zero = W.zero := rfl

@[simp] theorem actualSameZeroReturnPartnership_block {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    (actualSameZeroReturnPartnership W).block = RhGap.terminalPrimeBlock := rfl

/-- Exact two-edge orientation word of the real historical return block. -/
theorem terminalPrimeBlock_actualReturnEdges :
    RhGap.grammarTransformIndicator RhGap.Transform6.tau51 RhGap.terminalPrimeBlock.pStart = 1
      ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15
          (RhGap.terminalPrimeBlock.pStart + 1) = 1 := by
  change RhGap.grammarTransformIndicator RhGap.Transform6.tau51 2 = 1
    ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15 3 = 1
  exact (RhGap.sigmaPattern_iff_transitionPair (n := 2) (by norm_num)).1
    ⟨RhGap.sigma_two, RhGap.sigma_three, RhGap.sigma_four⟩

/-- The real prime grammar holonomy of `[2,4)` closes exactly. -/
theorem terminalPrimeBlock_actualGrammaticalReturn :
    (∏ n ∈ Finset.Ico RhGap.terminalPrimeBlock.pStart RhGap.terminalPrimeBlock.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 := by
  rw [RhGap.prod_one_sub_two_cross RhGap.terminalPrimeBlock.start_ge_two
    RhGap.terminalPrimeBlock.start_lt_end.le]
  change RhGap.sigma 2 * RhGap.sigma 4 = 1
  rw [RhGap.sigma_two, RhGap.sigma_four]
  norm_num

/-- R10 on the same true-zero case: the localized partnership built from `W.zero` uses an
actual prime-history return block whose grammatical holonomy is exactly one. -/
theorem actualSameZeroReturnPartnership_grammaticalReturn {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    (∏ n ∈ Finset.Ico (actualSameZeroReturnPartnership W).block.pStart
        (actualSameZeroReturnPartnership W).block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 := by
  change
    (∏ n ∈ Finset.Ico RhGap.terminalPrimeBlock.pStart RhGap.terminalPrimeBlock.pEnd,
        (1 - 2 * RhGap.cross n)) = 1
  exact terminalPrimeBlock_actualGrammaticalReturn

/-- The same-zero return partnership carries exactly the same radial defect of the chosen
member; changing to the real return block does not change the member or manufacture
criticality. -/
theorem actualSameZeroReturnPartnership_radialDefect {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    (actualSameZeroReturnPartnership W).defect.radial
      = (W.zero : ℂ).re - 1 / 2 := by
  rw [(actualSameZeroReturnPartnership W).radial_eq,
    actualSameZeroReturnPartnership_zero]

/-- The real return block has a genuine scale ratio greater than one. -/
theorem actualSameZeroReturnPartnership_ratio_one_lt {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    1 < (actualSameZeroReturnPartnership W).block.ratio :=
  (actualSameZeroReturnPartnership W).block.one_lt_ratio

/-- Explicit R10 context.  The stronger pair-sensitive `ActualAssemblyReturn W` is NOT a
field here. -/
structure ActualSameZeroReturnContext {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) : Prop where
  sameMember : (actualSameZeroReturnPartnership W).zero = W.zero
  realReturnEdges :
    RhGap.grammarTransformIndicator RhGap.Transform6.tau51
        (actualSameZeroReturnPartnership W).block.pStart = 1
      ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15
          ((actualSameZeroReturnPartnership W).block.pStart + 1) = 1
  grammaticalReturn :
    (∏ n ∈ Finset.Ico (actualSameZeroReturnPartnership W).block.pStart
        (actualSameZeroReturnPartnership W).block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1
  sameRadialDefect :
    (actualSameZeroReturnPartnership W).defect.radial
      = (W.zero : ℂ).re - 1 / 2
  genuineRatio : 1 < (actualSameZeroReturnPartnership W).block.ratio

/-- The semantic R10 context is inhabited for every actual welded off-line case without any
new hypothesis. -/
theorem actualSameZeroReturnContext_holds {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ActualSameZeroReturnContext W := by
  exact {
    sameMember := actualSameZeroReturnPartnership_zero W
    realReturnEdges := by
      change RhGap.grammarTransformIndicator RhGap.Transform6.tau51
          RhGap.terminalPrimeBlock.pStart = 1
        ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15
          (RhGap.terminalPrimeBlock.pStart + 1) = 1
      exact terminalPrimeBlock_actualReturnEdges
    grammaticalReturn := actualSameZeroReturnPartnership_grammaticalReturn W
    sameRadialDefect := actualSameZeroReturnPartnership_radialDefect W
    genuineRatio := actualSameZeroReturnPartnership_ratio_one_lt W
  }

#print axioms RhGap.SemanticTransportClosure20260821.actualOrderedMirrorPairContext_exists
#print axioms RhGap.SemanticTransportClosure20260821.ActualOrderedMirrorPairContext.exactPair_internalConstellationGaps_zero
#print axioms RhGap.SemanticTransportClosure20260821.ActualOrderedMirrorPairContext.pairAssemblyMixedCurl_eq_exactOrderedPrefixCirculation
#print axioms RhGap.SemanticTransportClosure20260821.terminalPrimeBlock_actualReturnEdges
#print axioms RhGap.SemanticTransportClosure20260821.terminalPrimeBlock_actualGrammaticalReturn
#print axioms RhGap.SemanticTransportClosure20260821.actualSameZeroReturnContext_holds

end RhGap.SemanticTransportClosure20260821
