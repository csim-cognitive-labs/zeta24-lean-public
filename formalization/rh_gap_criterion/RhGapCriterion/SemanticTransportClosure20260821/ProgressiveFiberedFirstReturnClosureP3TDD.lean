/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP3
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedContactBetaWeld

/-!
# TDD for the unique active SI

This integration test exercises the literal August-19 32-field nonterminal TDD on the same
`X.partnership`, preserves all older P3 same-object consequences as derived theorems, and now
also exercises the exact true-contact inverse formulas on the same `X.zero`:

* one true contact + the same height recovers beta;
* a true contact pair + positive stage recovers gamma;
* the same pair + stage recovers beta through corrected E44;
* the same contact is welded to a genuine prime scale through the same zero cocycle;
* on the genuine OFF first-return context, `M^Z=M` and grammatical return coexist with
  distinct member/mirror contacts and non-return of the same member carrier.

The scientific contact/grammar/Tower fracture tests below do NOT use the SI terminal equality.
The historical SI equality is exercised separately at the end only to certify object identity.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP3TDD

/-! The refined packet is exactly the August-19 same-partnership TDD minus historical field 33. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    RhGap.FiberedPartnershipTDDMinusFidelity X.partnership :=
  h.refinedProperties

/-- Exercise all 32 fields explicitly by rebuilding the exact same packet. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    RhGap.FiberedPartnershipTDDMinusFidelity X.partnership where
  zeroCarrierSurface := h.refinedProperties.zeroCarrierSurface
  individualMemberSurface := h.refinedProperties.individualMemberSurface
  reflectedZeroSurface := h.refinedProperties.reflectedZeroSurface
  sameHeightSurface := h.refinedProperties.sameHeightSurface
  reflectedRadialSurface := h.refinedProperties.reflectedRadialSurface
  grammarRigidSurface := h.refinedProperties.grammarRigidSurface
  grammarProjectionSurface := h.refinedProperties.grammarProjectionSurface
  grammarCompositionSurface := h.refinedProperties.grammarCompositionSurface
  grammarReturnSurface := h.refinedProperties.grammarReturnSurface
  chi3GrammarSurface := h.refinedProperties.chi3GrammarSurface
  tau15Surface := h.refinedProperties.tau15Surface
  tau51Surface := h.refinedProperties.tau51Surface
  inverseTransitionSurface := h.refinedProperties.inverseTransitionSurface
  crossNonCoboundarySurface := h.refinedProperties.crossNonCoboundarySurface
  fiberPairSurface := h.refinedProperties.fiberPairSurface
  tau15FiberSurface := h.refinedProperties.tau15FiberSurface
  tau51FiberSurface := h.refinedProperties.tau51FiberSurface
  harmonicTowerSurface := h.refinedProperties.harmonicTowerSurface
  towerMultiplierSurface := h.refinedProperties.towerMultiplierSurface
  grammarTowerSupportSurface := h.refinedProperties.grammarTowerSupportSurface
  trueZeroTransportSurface := h.refinedProperties.trueZeroTransportSurface
  commonTransportSurface := h.refinedProperties.commonTransportSurface
  commonHeightPhaseSurface := h.refinedProperties.commonHeightPhaseSurface
  primeChannelSurface := h.refinedProperties.primeChannelSurface
  meromorphicSurface := h.refinedProperties.meromorphicSurface
  radialDefectSurface := h.refinedProperties.radialDefectSurface
  radialOperatorSurface := h.refinedProperties.radialOperatorSurface
  reflectionReciprocitySurface := h.refinedProperties.reflectionReciprocitySurface
  involutionSurface := h.refinedProperties.involutionSurface
  adjointSurface := h.refinedProperties.adjointSurface
  ttStarSurface := h.refinedProperties.ttStarSurface
  tStarTSurface := h.refinedProperties.tStarTSurface

/-! The packet is independently constructible for the same partnership, with no SI terminal. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    RhGap.FiberedPartnershipTDDMinusFidelity X.partnership :=
  RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership

/-! Non-regression of all older P3 consequences. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.directCarrier = RhGap.canonicalCarrier X.zero :=
  h.directCarrierSameZero

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.reflectedCarrier = RhGap.canonicalCarrier X.mirror :=
  h.reflectedCarrierSameMirror

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.directFiber =
      RhGap.PrimeHeightCrossPairFiber (X.zero : ℂ).im (X.zero : ℂ).re :=
  h.directFiberSameMember

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.reflectedFiber =
      RhGap.PrimeHeightCrossPairFiber (X.zero : ℂ).im (1 - (X.zero : ℂ).re) :=
  h.reflectedFiberSameMirror

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    (X.mirror : ℂ).im = (X.zero : ℂ).im :=
  h.sameHeight

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.defect.radial = (X.zero : ℂ).re - 1 / 2 :=
  h.radialDefectSameZero

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    (X.mirror : ℂ).re - 1 / 2 = -X.partnership.defect.radial :=
  h.mirrorRadialOpposite

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.operator =
      RhGap.blockRadialCrossOperator X.block X.partnership.defect.radial :=
  h.operatorRadialSameBlock

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X)
    (Q : RhGap.CanonicalLocalizedZeroPrimePartnership T)
    (hb : Q.block = X.partnership.block)
    (ho : Q.operator 0 1 = X.partnership.operator 0 1) :
    Q.defect.radial = X.partnership.defect.radial :=
  h.radialRecovery Q hb ho

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    RhGap.RealizesHarmonicTowerModulus
      (RhGap.trueZeroTransportCore X.zero) (X.zero : ℂ) :=
  h.harmonicTowerSameZero

/-! Exact contact-coordinate recovery on the same genuine zero.  None of these examples takes
`FiberedFirstReturnClosureP3At X` as a premise. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) (k : Int) :
    (X.zero : ℂ).re
      = (X.zero : ℂ).im /
          Real.tan ((X.zero : ℂ).im *
            Real.log (RhGap.trueZeroTangentContact X.zero k)) :=
  X.sameZero_beta_eq_gamma_div_tan_contact k

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
      = (X.zero : ℂ).im :=
  X.sameZero_gamma_recovered_from_contact_pair hm k

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
      = (X.zero : ℂ).re :=
  X.sameZero_beta_recovered_from_contact_pair hm k

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
        = (X.zero : ℂ).re
      ∧ RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m
        = (X.zero : ℂ).im :=
  X.sameZero_contact_pair_recovers_beta_gamma hm k

/-! Same member: contact -> Tower cocycle -> genuine prime scale. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) (k : Int) (n : Nat) :
    RhGap.transformedZeroScaleCocycle (X.zero : ℂ)
        (RhGap.trueZeroTangentContact X.zero k) (RhGap.p n : ℝ)
      = RhGap.towerCharacter (RhGap.p n : ℝ) (X.zero : ℂ)
          / RhGap.towerCharacter
              (RhGap.trueZeroTangentContact X.zero k) (X.zero : ℂ) :=
  X.sameZero_contact_to_prime_cocycle k n

/-! Same zero on a genuine consecutive-prime edge before aggregation. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    RhGap.zeroPrimeStepContribution X.zero X.start 0
      = RhGap.nontrivialZeroResidueTerm (RhGap.p (X.start + 1)) X.zero
          - RhGap.nontrivialZeroResidueTerm (RhGap.p X.start) X.zero :=
  X.sameZero_firstPrimeEdgeContribution

/-! Exact scientific fracture under the genuine OFF contradiction context.  This statement is
proved without `returnEq`, field 33, criticality, or RH. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) (k : Int) :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        X.block.pStart X.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen
      ∧ (∏ n ∈ Finset.Ico X.block.pStart X.block.pEnd,
            (1 - 2 * RhGap.cross n)) = 1
      ∧ RhGap.trueZeroTangentContact X.zero k
          ≠ RhGap.trueZeroTangentContact X.mirror k
      ∧ ‖RhGap.trueZeroCarrier X.zero X.finish‖
          ≠ ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  X.offLine_primeGrammar_contactTower_fracture k

/-! Literal one-partnership provenance and the full composition spine. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.zero = X.zero ∧ X.partnership.mirror = X.mirror ∧
      X.partnership.block = X.block ∧
      X.partnership.capture.source = RhGap.canonicalZetaZeroSource :=
  ⟨X.partnership_zero, rfl, X.partnership_block, X.partnership.source_canonical⟩

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.directCarrier = RhGap.canonicalCarrier X.zero ∧
      X.partnership.reflectedCarrier = RhGap.canonicalCarrier X.mirror ∧
      X.partnership.directFiber =
        RhGap.PrimeHeightCrossPairFiber (X.zero : ℂ).im (X.zero : ℂ).re ∧
      X.partnership.reflectedFiber =
        RhGap.PrimeHeightCrossPairFiber (X.zero : ℂ).im (1 - (X.zero : ℂ).re) := by
  have hzero : X.partnership.context.zero = X.zero := X.partnership_zero
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [X.partnership.directCarrier_eq, hzero]
  · rw [X.partnership.directFiber_eq, hzero]
  · rw [X.partnership.reflectedFiber_eq, hzero]

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.directCarrier.toBlockHolonomy
          X.partnership.block.pStart X.partnership.block.pEnd = X.partnership.transport 0 1 ∧
      X.partnership.reflectedCarrier.toBlockHolonomy
          X.partnership.block.pStart X.partnership.block.pEnd = X.partnership.transport 1 0 :=
  ⟨X.partnership.direct_holonomy, X.partnership.reflected_holonomy⟩

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.directCarrier.basePoint = X.partnership.zero ∧
      X.partnership.reflectedCarrier.basePoint = X.partnership.mirror ∧
      (X.partnership.zero : ℂ) ∈ X.partnership.context.members ∧
      (X.partnership.mirror : ℂ) ∈ X.partnership.context.members :=
  X.partnership.localizes_true_pair

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.partnership.mirror : ℂ).im = (X.partnership.zero : ℂ).im ∧
      X.partnership.defect.radial = (X.partnership.zero : ℂ).re - 1 / 2 :=
  ⟨X.partnership.same_height, X.partnership.radial_eq⟩

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact X.zero k)
      (RhGap.trueZeroTangentStageRight X.zero k m) m (X.zero : ℂ).re :=
  X.sameZero_contact_pair_satisfies_corrected_E44 hm k

example {T : ℝ} (X : FullyAlignedSameEventContext T) {x : ℝ} (hx : 1 < x) :=
  X.sameZero_smoothedVonMangoldt_quartet_decomposition hx

example (S : RhGap.E44GrammarArithmeticState) :
    S.rowContribution =
      RhGap.nontrivialZeroResidueTerm (RhGap.p (S.primeIndex + 1)) S.zero
        - RhGap.nontrivialZeroResidueTerm (RhGap.p S.primeIndex) S.zero :=
  S.rowContribution_is_consecutive_prime_step

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pStart : ℝ) /
        RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.zero).toBlockHolonomy X.block.pStart X.block.pEnd ∧
    RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pStart : ℝ) /
        RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.mirror).toBlockHolonomy X.block.pStart X.block.pEnd :=
  ⟨X.directPerronCarrierWeld, X.reflectedPerronCarrierWeld⟩

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :=
  X.samePartnership_primeVonMangoldt_contactTower_spine hm k

/-! P2 provenance and Gate-0 admissibility remain literal. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) : X.partnership.zero = X.zero :=
  h.p2.p1.partnershipZero

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) : X.partnership.block = X.block :=
  h.p2.p1.partnershipBlock

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.block.pStart = X.start :=
  h.p2.p1.partnershipStart

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.block.pEnd = X.finish :=
  h.p2.p1.partnershipFinish

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.capture.source = RhGap.canonicalZetaZeroSource :=
  h.p2.sourceCanonical

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    X.partnership.capture.zeroSide.members =
      RhGap.zeroOrderedMembers RhGap.canonicalZetaZeroSource T :=
  h.p2.zeroCaptureComplete

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members ∧
      (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  ⟨h.p2.sameZeroInCapture, h.p2.sameMirrorInCapture⟩

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        X.block.pStart X.block.pLen =
      RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
        RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  h.p2.primeSideEqM.symm.trans h.p2.primeSideEqMZ

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    RhGap.IsNontrivialZetaZero (X.zero : ℂ) := X.zero.property

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    0 < (X.zero : ℂ).im := X.sameZero_positiveHeight

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    |(X.zero : ℂ).im| < T :=
  RhGap.positiveRepresentative_height_lt X.base.discovery.zero_mem

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    2 ≤ X.partnership.block.pStart := X.partnership.block.start_ge_two

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    0 < X.partnership.block.pLen := X.partnership.block.len_pos

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    1 < X.partnership.block.ratio := X.partnership.block.one_lt_ratio

/-! Conservative SI equivalences remain historical force audits; they are not used by the
scientific contact/grammar/Tower fracture above. -/
example (H : FirstReturnMemberSensitiveFidelityP2) :
    FirstReturnMemberSensitiveFidelityP3 := P3_of_P2 H

example (H : FirstReturnMemberSensitiveFidelityP3) :
    FirstReturnMemberSensitiveFidelityP2 := P2_of_P3 H

example : FirstReturnMemberSensitiveFidelityP3 ↔ FirstReturnMemberSensitiveFidelityP2 :=
  P3_iff_P2

example : FirstReturnMemberSensitiveFidelityP3 ↔ FirstReturnMemberSensitiveFidelityP0 :=
  P3_iff_P0

example : FirstReturnMemberSensitiveFidelityP3 ↔ RiemannHypothesis :=
  P3_iff_riemannHypothesis

/-! Unique SI identity audit, deliberately separated from the scientific fracture theorem. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖ =
      ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  h.p2.p1.returnEq

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP3At X) : False :=
  X.liftedMemberDoesNotReturn h.p2.p1.returnEq

#print axioms RhGap.fiberedPartnershipTDDMinusFidelity_holds
#print axioms RhGap.SemanticTransportClosure20260821.P3_of_P2
#print axioms RhGap.SemanticTransportClosure20260821.P3_iff_P2
#print axioms RhGap.SemanticTransportClosure20260821.P3_iff_P0
#print axioms RhGap.SemanticTransportClosure20260821.P3_iff_riemannHypothesis
#print axioms RhGap.SemanticTransportClosure20260821.FiberedFirstReturnClosureP3At.radialRecovery
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_beta_eq_gamma_div_tan_contact
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_gamma_recovered_from_contact_pair
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_beta_recovered_from_contact_pair
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_contact_to_prime_cocycle
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.offLine_primeGrammar_contactTower_fracture
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.contradiction_of_P3
#print axioms RhGap.SemanticTransportClosure20260821.fullyAlignedSameEventContext_exists
#print axioms
  RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.liftedMemberDoesNotReturn

end RhGap.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP3TDD
