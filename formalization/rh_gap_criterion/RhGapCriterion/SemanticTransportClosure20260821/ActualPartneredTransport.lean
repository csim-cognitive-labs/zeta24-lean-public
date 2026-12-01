/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticFullAlignment
import RhGapCriterion.SemanticTransportClosure20260821.TransformedReturnAlgebra
import RhGapCriterion.SemanticTransportClosure20260821.MirrorGeometry

/-!
# Actual partnered transformed transport — semantic repair 2026-08-22

This module repairs the remaining provenance discontinuity between the active semantic spine
(`LocalizedMirrorPairPrimeWeldCase`) and the independent transformed-return algebra introduced
on 2026-08-21.

The crucial rule is that the transformed radial object below is NOT built from an arbitrary
`TransformedReturnCase`.  Its scale, defect, zero, mirror, prime block and ordered trouble all
come from the SAME real localized zero-prime partnership `W`.

It also makes the logical boundary explicit:

* the real prime history gives a genuine assembly window and a genuine central prime;
* the alternating grammatical return on that assembly window is a separate proposition
  `ActualAssemblyReturn W` and is not silently assumed;
* reversal naturality is a separate proposition `ActualPartneredNaturality W`; it is not a
  field of the nonterminal rigidity package and is not manufactured from criticality.

Thus this file strengthens provenance without inventing either the missing return-location law
or the terminal naturality producer.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- The actual transformed radial transport of the SAME localized partnered case. -/
def actualPartneredRadialTransport {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) : TwoBranchTransport :=
  radialTransport W.partnership.block.ratio W.partnership.defect.radial

/-- Harmonic-stage transport of that same actual partnered defect. -/
def actualPartneredStageRadialTransport {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) (m : ℕ) : TwoBranchTransport :=
  stageRadialTransport W.partnership.block.ratio m W.partnership.defect.radial

/-- The ratio used by the actual partnered transport is a genuine prime-history ratio. -/
theorem actualPartneredRatio_one_lt {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    1 < W.partnership.block.ratio :=
  W.partnership.block.one_lt_ratio

/-- The defect used by the transformed algebra is literally the radial coordinate of the
chosen true zero carried by the same partnership. -/
theorem actualPartneredDefect_eq_zeroRadial {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    W.partnership.defect.radial = radialDefect (W.zero : ℂ) := by
  unfold radialDefect
  rw [← W.partnership_zero]
  exact W.partnership.radial_eq

/-- The direct real radial entry is exactly the `(0,1)` entry of the actual normalized carrier
operator, after the canonical real-to-complex coercion. -/
theorem actualPartnered_direct_eq_operator {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ((actualPartneredRadialTransport W).direct : ℂ) = W.partnership.operator 0 1 := by
  have h :=
    (RhGap.localizedPartnershipCoverage_holds W.partnership).defectTransport.signedRadialReadout
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simpa [actualPartneredRadialTransport, radialTransport] using h01.symm

/-- The reflected real radial entry is exactly the `(1,0)` entry of the SAME actual operator. -/
theorem actualPartnered_reflected_eq_operator {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ((actualPartneredRadialTransport W).reflected : ℂ) = W.partnership.operator 1 0 := by
  have h :=
    (RhGap.localizedPartnershipCoverage_holds W.partnership).defectTransport.signedRadialReadout
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simpa [actualPartneredRadialTransport, radialTransport] using h10.symm

/-- Grammatical reversal of the actual radial readout is exactly defect reflection `d ↦ -d`. -/
theorem actualPartnered_mirrorReversal {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    reverse (actualPartneredRadialTransport W)
      = radialTransport W.partnership.block.ratio (-W.partnership.defect.radial) := by
  exact reverse_radialTransport _ _

/-- Reciprocal radial return is an actual theorem on the SAME partnered case. -/
theorem actualPartnered_radialReturn {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    returnProduct (actualPartneredRadialTransport W) = 1 := by
  exact radial_returnProduct_eq_one W.partnership.block.ratio_pos

/-- The same reciprocal-return fact persists at every harmonic stage of the actual case. -/
theorem actualPartnered_everyStageReturns {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ∀ m : ℕ, returnProduct (actualPartneredStageRadialTransport W m) = 1 := by
  intro m
  exact stage_returnProduct_eq_one W.partnership.block.ratio_pos m W.partnership.defect.radial

/-- Reversal is involutive on the actual partnered radial transport. -/
theorem actualPartnered_reversalInvolutive {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    reverse (reverse (actualPartneredRadialTransport W)) = actualPartneredRadialTransport W := by
  exact reverse_reverse _

/-- The real two-transition assembly window has the standard exact prime-grammar composition
law.  This is composition on the ACTUAL block, not on the synthetic `splitReturnBlock`. -/
theorem actualAssembly_grammarComposition {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    (∏ n ∈ Finset.Ico W.assemblyBlock.pStart W.assemblyBlock.pEnd,
        (1 - 2 * RhGap.cross n))
      = RhGap.sigma W.assemblyBlock.pStart * RhGap.sigma W.assemblyBlock.pEnd := by
  exact
    RhGap.prod_one_sub_two_cross W.assemblyBlock.start_ge_two W.assemblyBlock.start_lt_end.le

/-- Exact grammatical-return witness for the actual assembly window.

This proposition is intentionally separate from the unconditional nonterminal package.  It is
what must be proved from the real prime history if one wants to instantiate the semantic return
at the pair-sensitive assembly location. -/
def ActualAssemblyReturn {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) : Prop :=
  RhGap.grammarTransformIndicator RhGap.Transform6.tau51 W.assemblyBlock.pStart = 1
    ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15
        (W.assemblyBlock.pStart + 1) = 1

/-- The return witness is exactly the real prime-history pivot sign word. -/
theorem actualAssemblyReturn_iff_pivotSignWord {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ActualAssemblyReturn W ↔
      (RhGap.sigma W.assemblyBlock.pStart = -1
        ∧ RhGap.sigma (W.assemblyBlock.pStart + 1) = 1
        ∧ RhGap.sigma W.assemblyBlock.pEnd = -1) := by
  simpa [ActualAssemblyReturn] using W.alternatingAssembly_edges_iff_pivotSignWord

/-- Once the ACTUAL prime history supplies the alternating return witness, the grammatical
holonomy of the real assembly block closes exactly. -/
theorem actualAssemblyReturn_product_eq_one {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T)
    (hret : ActualAssemblyReturn W) :
    (∏ n ∈ Finset.Ico W.assemblyBlock.pStart W.assemblyBlock.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 := by
  rw [actualAssembly_grammarComposition W]
  have hsign := (actualAssemblyReturn_iff_pivotSignWord W).mp hret
  rw [hsign.1, hsign.2.2]
  norm_num

/-- Naturality of the transformed transport of the ACTUAL partnered case. -/
def ActualPartneredNaturality {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) : Prop :=
  NaturalUnderReversal (actualPartneredRadialTransport W)

/-- On the actual partnered carrier, reversal naturality is exactly criticality of the same
true zero.  This is force accounting, not a producer theorem. -/
theorem actualPartneredNaturality_iff_critical {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ActualPartneredNaturality W ↔ (W.zero : ℂ).re = 1 / 2 := by
  rw [ActualPartneredNaturality, actualPartneredRadialTransport,
    radial_naturality_iff_defect_zero W.partnership.block.one_lt_ratio]
  constructor
  · intro hd
    have hrad := W.partnership.radial_eq
    rw [W.partnership_zero] at hrad
    linarith
  · intro hcrit
    have hrad := W.partnership.radial_eq
    rw [W.partnership_zero, hcrit] at hrad
    linarith

/-- Consequently an explicitly off-line welded case cannot already satisfy naturality.  This
prevents accidental circular use of R12 inside the nonterminal package. -/
theorem actualPartneredNaturality_fails_offLine {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ¬ ActualPartneredNaturality W := by
  intro hnat
  exact W.offLine ((actualPartneredNaturality_iff_critical W).mp hnat)

/-- All rigidities that are currently PROVED on the same real partnered case, excluding the two
relations that are not proved unconditionally: actual grammatical return at the selected
assembly location (R10) and naturality (R12). -/
structure ProvedActualPartneredRigidities {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) : Prop where
  trueMember : RhGap.IsNontrivialZetaZero (W.zero : ℂ)
  mirrorTrueMember : RhGap.IsNontrivialZetaZero (W.partnership.mirror : ℂ)
  sameHeight : (W.partnership.mirror : ℂ).im = (W.zero : ℂ).im
  orderedTrouble : RhGap.orderedInternalGapWithNext T W.trouble.gapIndex = some 0
  samePrimeGrammar :
    W.partnership.capture.primeSide =
      cast
        (by rw [W.capturePrimeWindow_starts_at_pairPrimeColumn,
              W.capturePrimeWindow_has_one_transition])
        W.junction.activeGrammar.full.core.prime.block
  assemblyStartsOnPairColumn : W.partnership.block.pStart = W.assemblyBlock.pStart
  assemblyComposition :
    (∏ n ∈ Finset.Ico W.assemblyBlock.pStart W.assemblyBlock.pEnd,
        (1 - 2 * RhGap.cross n))
      = RhGap.sigma W.assemblyBlock.pStart * RhGap.sigma W.assemblyBlock.pEnd
  pivotPrime : Nat.Prime W.assemblyPivot
  pivotBetween :
    RhGap.p W.assemblyBlock.pStart < W.assemblyPivot
      ∧ W.assemblyPivot < RhGap.p W.assemblyBlock.pEnd
  radialReadout :
    ((actualPartneredRadialTransport W).direct : ℂ) = W.partnership.operator 0 1
      ∧ ((actualPartneredRadialTransport W).reflected : ℂ) = W.partnership.operator 1 0
  mirrorReversal :
    reverse (actualPartneredRadialTransport W)
      = radialTransport W.partnership.block.ratio (-W.partnership.defect.radial)
  radialReturn : returnProduct (actualPartneredRadialTransport W) = 1
  stagePersistence :
    ∀ m : ℕ, returnProduct (actualPartneredStageRadialTransport W m) = 1
  reversalInvolutive :
    reverse (reverse (actualPartneredRadialTransport W)) = actualPartneredRadialTransport W

/-- The proved actual rigidity package is inhabited for every real welded off-line case. -/
theorem provedActualPartneredRigidities_holds {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    ProvedActualPartneredRigidities W := by
  exact {
    trueMember := W.zero.property
    mirrorTrueMember := W.partnership.mirror.property
    sameHeight := by
      rw [← W.partnership_zero]
      exact W.partnership.same_height
    orderedTrouble := W.trouble.orderedGap_eq_zero
    samePrimeGrammar := W.capturePrimeSide_eq_pairPrimeGrammar
    assemblyStartsOnPairColumn := W.partnershipCell_and_assemblyWindow_same_start
    assemblyComposition := actualAssembly_grammarComposition W
    pivotPrime := W.assemblyPivot_prime
    pivotBetween := W.assemblyPivot_between
    radialReadout := ⟨actualPartnered_direct_eq_operator W,
      actualPartnered_reflected_eq_operator W⟩
    mirrorReversal := actualPartnered_mirrorReversal W
    radialReturn := actualPartnered_radialReturn W
    stagePersistence := actualPartnered_everyStageReturns W
    reversalInvolutive := actualPartnered_reversalInvolutive W
  }

/-- Adding the actual return witness is a genuine strengthening of the proved package, not a
repackaging trick.  R12 remains absent. -/
structure ProvedActualPartneredRigiditiesWithReturn {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) : Prop where
  base : ProvedActualPartneredRigidities W
  actualReturn : ActualAssemblyReturn W
  grammaticalReturn :
    (∏ n ∈ Finset.Ico W.assemblyBlock.pStart W.assemblyBlock.pEnd,
        (1 - 2 * RhGap.cross n)) = 1

/-- Construction of the strengthened package from an independently supplied real return
witness. -/
theorem provedActualPartneredRigiditiesWithReturn_of_actualReturn {T : ℝ}
    (W : RhGap.LocalizedMirrorPairPrimeWeldCase T)
    (hret : ActualAssemblyReturn W) :
    ProvedActualPartneredRigiditiesWithReturn W := {
  base := provedActualPartneredRigidities_holds W
  actualReturn := hret
  grammaticalReturn := actualAssemblyReturn_product_eq_one W hret
}

#print axioms RhGap.SemanticTransportClosure20260821.actualPartnered_direct_eq_operator
#print axioms RhGap.SemanticTransportClosure20260821.actualPartnered_reflected_eq_operator
#print axioms RhGap.SemanticTransportClosure20260821.actualPartnered_mirrorReversal
#print axioms RhGap.SemanticTransportClosure20260821.actualPartnered_radialReturn
#print axioms RhGap.SemanticTransportClosure20260821.actualAssemblyReturn_product_eq_one
#print axioms RhGap.SemanticTransportClosure20260821.actualPartneredNaturality_iff_critical
#print axioms RhGap.SemanticTransportClosure20260821.provedActualPartneredRigidities_holds

end RhGap.SemanticTransportClosure20260821
