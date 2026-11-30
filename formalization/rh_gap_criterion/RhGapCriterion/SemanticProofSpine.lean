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

/-!
# Semantic proof spine

This module is the active, semantically named API for the current RH programme.
It deliberately does NOT introduce a new producer of criticality.

Historical numbered TDD/candidate names remain compiled for compatibility, but they are not
part of the active proof vocabulary exposed here.

Logical distinction:

* `OffLineMirrorTroubleCase` is the real contradiction case already constructed from
  a true zeta zero: ordered collective trouble + nonzero intrinsic mirror defect +
  localized zero-prime partnership;
* `LocalizedPartnershipCoverage` is the nonterminal information already preserved by that
  partnership, grouped by semantic role rather than by field number;
* `MirrorBranchCoincidence` is only the TERMINAL READOUT of criticality;
* the scientific missing bridge is intentionally NOT postulated here. It must be a future
  nonterminal theorem connecting the ordered zero-side trouble to a genuine localized
  prime-side constraint.
-/

open Complex Matrix Finset

noncomputable section

namespace RhGap

/-- A semantically complete off-line case at a fixed constellation cutoff.

The same true member carries simultaneously:

* membership in the positive ordered zero history;
* the off-critical assumption;
* a localized zero-prime partnership;
* an ordered collective trouble in the same constellation;
* a nonzero intrinsic radial reading of the mirror-pair separation.

No equality of mirror branches is assumed. No criticality conclusion is stored. -/
structure OffLineMirrorTroubleCase (T : ℝ) where
  zero : {z : ℂ // IsNontrivialZetaZero z}
  zero_mem : zero ∈ positiveRepresentatives T
  offLine : (zero : ℂ).re ≠ 1 / 2
  block : SelectedPrimeBlock
  zeroWindowStart : ℕ
  zeroWindowLength : ℕ
  partnership : CanonicalLocalizedZeroPrimePartnership T
  trouble : OrderedConstellationTrouble T
  partnership_zero : partnership.zero = zero
  partnership_block : partnership.block = block
  radial_nonzero : partnership.defect.radial ≠ 0

/-- Every positive true zero assumed off the critical line yields a semantically complete
`OffLineMirrorTroubleCase` on the same constellation cutoff. -/
theorem offLineMirrorTroubleCase_exists
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hρmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2)
    (B : SelectedPrimeBlock) (zs zl : ℕ) :
    Nonempty (OffLineMirrorTroubleCase T) := by
  obtain ⟨P, C, hPzero, hPblock, hrad⟩ :=
    offLine_positive_member_yields_partnership_and_ordered_trouble T ρ hρmem hoff B zs zl
  exact ⟨{
    zero := ρ
    zero_mem := hρmem
    offLine := hoff
    block := B
    zeroWindowStart := zs
    zeroWindowLength := zl
    partnership := P
    trouble := C
    partnership_zero := hPzero
    partnership_block := hPblock
    radial_nonzero := hrad
  }⟩

/-! ## Nonterminal coverage, named by semantic role -/

/-- Geometry and identity of the true member and its mirror branch. -/
structure MemberMirrorGeometry {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  directCarrierRealizesMember :
    ∀ n : ℕ, P.directCarrier.toTwistedTower n = trueZeroCarrier P.zero n
  memberIsFiberPoint :
    primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re = (P.zero : ℂ)
  mirrorIsTrueZero : IsNontrivialZetaZero (P.mirror : ℂ)
  mirrorSharesHeight : (P.mirror : ℂ).im = (P.zero : ℂ).im
  mirrorHasReflectedRadialPosition : (P.mirror : ℂ).re = 1 - (P.zero : ℂ).re
  pairOccupiesSameHeightFiber :
    IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re)
      ∧ IsNontrivialZetaZero
          (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
      ∧ (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re).im
          = (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)).im

/-- Prime-grammar identity carried by the same localized partnership. -/
structure PrimeGrammarCoverage {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  rigid : GrammarRigid (completeGrammarBlockOf piCount p gnat P.block.pStart P.block.pLen)
  gapTransitionProjection : ∀ i : ℕ,
    (gnat (P.block.pStart + i) % 6 = 0
        ↔ p (P.block.pStart + i + 1) % 6 = p (P.block.pStart + i) % 6)
      ∧ (gnat (P.block.pStart + i) % 6 = 2
        ↔ (p (P.block.pStart + i) % 6 = 5
          ∧ p (P.block.pStart + i + 1) % 6 = 1))
      ∧ (gnat (P.block.pStart + i) % 6 = 4
        ↔ (p (P.block.pStart + i) % 6 = 1
          ∧ p (P.block.pStart + i + 1) % 6 = 5))
  composition :
    (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n))
      = sigma P.block.pStart * sigma P.block.pEnd
  returnLaw :
    P.capture.primeSide.entry = P.capture.primeSide.exitState →
      (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n)) = 1
  chi3AtFirstAnchor :
    chi3 ((p P.block.pStart : ℕ) : ZMod 3) = (sigma P.block.pStart : ℂ)
  tau15FromPrimeSide : ∀ i : Fin P.capture.primeLength,
    grammarTransformIndicator Transform6.tau15 (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = Transform6.tau15 then 1 else 0
  tau51FromPrimeSide : ∀ i : Fin P.capture.primeLength,
    grammarTransformIndicator Transform6.tau51 (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = Transform6.tau51 then 1 else 0
  transitionsAreFiniteGraphEdges :
    (∀ i : Fin P.capture.primeLength, P.capture.primeSide.transitions i
        = transformOf (p (P.block.pStart + i.1) % 6)
            (p (P.block.pStart + i.1 + 1) % 6))
      ∧ (∀ {s t : ℕ}, (s = 1 ∨ s = 5) → (t = 1 ∨ t = 5) →
        (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
        (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5))
  orientedCrossNotCoboundary :
    (P.directCarrier.signedTransition = fun n =>
        grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n)
      ∧ (∀ psi : ℕ → ℝ,
        ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
          ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5))

/-- The two grammatical sector readings and the harmonic tower carried by the partnership. -/
structure FiberTowerCoverage {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  tau15FiberReading :
    P.directFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau15
      ∧ P.reflectedFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
            Transform6.tau15
  tau51FiberReading :
    P.directFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau51
      ∧ P.reflectedFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
            Transform6.tau51
  harmonicTowerRealization :
    RealizesHarmonicTowerModulus (trueZeroTransportCore P.zero) (P.zero : ℂ)
  sameTowerMechanism :
    P.directFiber.1
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
      ∧ P.directFiber.2
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
  grammarSelectsTowerSupport : ∀ m : ℕ,
    ((1 + (sigma P.block.pStart : ℂ) ^ m) ≠ 0 ↔ (sigma P.block.pStart = 1 ∨ Even m))
      ∧ ∀ k : ℕ, (towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)) ^ (2 * k)
          = (towerCharacter ((p P.block.pStart : ℝ) ^ 2) (P.zero : ℂ)) ^ k

/-- Transport and true-zero/prime provenance of the same localized partnership. -/
structure TransportProvenanceCoverage {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  carrierHolonomiesAreTransportDirections :
    P.directCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 0 1
      ∧ P.reflectedCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 1 0
  commonBlockTransport :
    P.transport 0 1
        = towerCharacter (p P.block.pEnd : ℝ) (P.zero : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)
      ∧ P.transport 1 0
        = towerCharacter (p P.block.pEnd : ℝ) (P.mirror : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.mirror : ℂ)
  commonHeightPhase :
    blockHeightPhase P.block (P.mirror : ℂ).im = blockHeightPhase P.block (P.zero : ℂ).im
      ∧ blockHeightPhase P.block (P.zero : ℂ).im ≠ 0
      ∧ P.operator = (blockHeightPhase P.block (P.zero : ℂ).im)⁻¹ • P.transport
  primeChannelAndCapture :
    (∀ {γ σ : ℝ}, 1 < σ →
        primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
          = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
              + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
            + PrimeHeightCrossFiber γ σ)
      ∧ P.capture.primeSide
          = completeGrammarBlockOf piCount p gnat P.capture.primeStart P.capture.primeLength
      ∧ P.capture.primeSide
          = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
              P.capture.primeStart P.capture.primeLength
      ∧ P.block.pStart = P.capture.primeStart
      ∧ P.block.pEnd = P.capture.primeStart + P.capture.primeLength
  trueZeroMeromorphicProvenance :
    (P.zero : ℂ).re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re)
            = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
            = ((-1 : ℤ) : WithTop ℤ)

/-- Exact transport of the intrinsic mirror-pair separation into the normalized operator. -/
structure DefectTransportCoverage {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  signedRadialReadout :
    P.operator = !![0, ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ);
                    ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ), 0]
  radialOperatorIdentity : P.operator = blockRadialCrossOperator P.block P.defect.radial

/-- Reflection reciprocity and star-structure identities that remain valid off-line. -/
structure ReflectionStarCoverage {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  mirrorReciprocity : P.operator 0 1 * P.operator 1 0 = 1
  involution : P.operator * P.operator = 1
  adjoint :
    (P.operator)ᴴ = !![0, ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ);
                       ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ), 0]
  operatorMulAdjoint :
    P.operator * (P.operator)ᴴ
      = !![((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ)]
  adjointMulOperator :
    (P.operator)ᴴ * P.operator
      = !![((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ)]

/-- Active nonterminal coverage of a localized partnership, grouped by semantic function.
There is deliberately no terminal mirror-branch equality in this structure. -/
structure LocalizedPartnershipCoverage {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  memberMirror : MemberMirrorGeometry P
  primeGrammar : PrimeGrammarCoverage P
  fiberTower : FiberTowerCoverage P
  transportProvenance : TransportProvenanceCoverage P
  defectTransport : DefectTransportCoverage P
  reflectionStar : ReflectionStarCoverage P

/-- The entire active coverage is already provable for every localized partnership.
This theorem carries no terminal force. -/
theorem localizedPartnershipCoverage_holds {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) :
    LocalizedPartnershipCoverage P := by
  let O := fiberedPartnershipTDDMinusFidelity_holds P
  exact {
    memberMirror := {
      directCarrierRealizesMember := O.zeroCarrierSurface
      memberIsFiberPoint := O.individualMemberSurface
      mirrorIsTrueZero := O.reflectedZeroSurface
      mirrorSharesHeight := O.sameHeightSurface
      mirrorHasReflectedRadialPosition := O.reflectedRadialSurface
      pairOccupiesSameHeightFiber := O.fiberPairSurface
    }
    primeGrammar := {
      rigid := O.grammarRigidSurface
      gapTransitionProjection := O.grammarProjectionSurface
      composition := O.grammarCompositionSurface
      returnLaw := O.grammarReturnSurface
      chi3AtFirstAnchor := O.chi3GrammarSurface
      tau15FromPrimeSide := O.tau15Surface
      tau51FromPrimeSide := O.tau51Surface
      transitionsAreFiniteGraphEdges := O.inverseTransitionSurface
      orientedCrossNotCoboundary := O.crossNonCoboundarySurface
    }
    fiberTower := {
      tau15FiberReading := O.tau15FiberSurface
      tau51FiberReading := O.tau51FiberSurface
      harmonicTowerRealization := O.harmonicTowerSurface
      sameTowerMechanism := O.towerMultiplierSurface
      grammarSelectsTowerSupport := O.grammarTowerSupportSurface
    }
    transportProvenance := {
      carrierHolonomiesAreTransportDirections := O.trueZeroTransportSurface
      commonBlockTransport := O.commonTransportSurface
      commonHeightPhase := O.commonHeightPhaseSurface
      primeChannelAndCapture := O.primeChannelSurface
      trueZeroMeromorphicProvenance := O.meromorphicSurface
    }
    defectTransport := {
      signedRadialReadout := O.radialDefectSurface
      radialOperatorIdentity := O.radialOperatorSurface
    }
    reflectionStar := {
      mirrorReciprocity := O.reflectionReciprocitySurface
      involution := O.involutionSurface
      adjoint := O.adjointSurface
      operatorMulAdjoint := O.ttStarSurface
      adjointMulOperator := O.tStarTSurface
    }
  }

/-- The real off-line contradiction case satisfies all nonterminal coverage while retaining
a nonzero radial separation. This is the correct logical baseline for the missing bridge. -/
theorem OffLineMirrorTroubleCase.coverage {T : ℝ}
    (C : OffLineMirrorTroubleCase T) :
    LocalizedPartnershipCoverage C.partnership :=
  localizedPartnershipCoverage_holds C.partnership

/-! ## Terminal readout, deliberately separate from coverage -/

/-- Terminal readout: the two mirror directions of the normalized block operator coincide.

This name is intentionally explicit: it is NOT a grammatical `tau15/tau51` orientation law.
It compares the direct true-zero branch with the reflected true-zero branch. -/
def MirrorBranchCoincidence {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop :=
  P.operator 0 1 = P.operator 1 0

/-- Mirror-branch coincidence is exactly criticality of the member carried by `P`.
Therefore it is a terminal readout, not a nonterminal scientific producer. -/
theorem mirrorBranchCoincidence_iff_critical {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) :
    MirrorBranchCoincidence P ↔ (P.zero : ℂ).re = 1 / 2 := by
  exact field33_iff_critical P

/-- In a genuine off-line contradiction case, the terminal readout is false even though the
entire nonterminal coverage holds. -/
theorem mirrorBranchCoincidence_fails_in_offLine_case {T : ℝ}
    (C : OffLineMirrorTroubleCase T) :
    ¬ MirrorBranchCoincidence C.partnership := by
  intro h
  have hcritical := (mirrorBranchCoincidence_iff_critical C.partnership).mp h
  rw [C.partnership_zero] at hcritical
  exact C.offLine hcritical

/-- The terminal mirror-branch readout does not depend on the arbitrary zero-window view
stored in the decoupled capture. This makes explicit that the readout is not the missing
ordered-trouble-to-prime localization bridge. -/
theorem mirrorBranchCoincidence_independent_of_zero_window
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock)
    (zs₁ zl₁ zs₂ zl₂ : ℕ) :
    MirrorBranchCoincidence (canonicalLocalizedPartnership ρ B zs₁ zl₁)
      ↔ MirrorBranchCoincidence (canonicalLocalizedPartnership ρ B zs₂ zl₂) := by
  unfold MirrorBranchCoincidence
  rw [canonicalLocalizedPartnership_operator_independent_of_zero_window
    ρ B zs₁ zl₁ zs₂ zl₂]

/-- Universal mirror-branch coincidence closes RH. This theorem is a closure socket only;
it does not identify the missing scientific bridge. -/
theorem riemannHypothesis_of_universal_mirrorBranchCoincidence
    (H : ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z})
      (B : SelectedPrimeBlock) (zs zl : ℕ),
      MirrorBranchCoincidence (canonicalLocalizedPartnership ρ B zs zl)) :
    RiemannHypothesis := by
  intro ρ hzero htrivial hneOne
  let z : {z : ℂ // IsNontrivialZetaZero z} := ⟨ρ, ⟨hzero, htrivial, hneOne⟩⟩
  exact (mirrorBranchCoincidence_iff_critical
    (canonicalLocalizedPartnership z terminalPrimeBlock 0 0)).mp
      (H z terminalPrimeBlock 0 0)

/-- Exact force accounting for the terminal readout. It is deliberately named as an
equivalence, not as an impossibility or exhaustion theorem. -/
theorem universal_mirrorBranchCoincidence_iff_rh :
    (∀ (ρ : {z : ℂ // IsNontrivialZetaZero z})
      (B : SelectedPrimeBlock) (zs zl : ℕ),
      MirrorBranchCoincidence (canonicalLocalizedPartnership ρ B zs zl))
      ↔ RiemannHypothesis := by
  constructor
  · exact riemannHypothesis_of_universal_mirrorBranchCoincidence
  · intro hRH ρ B _ _
    exact (mirrorBranchCoincidence_iff_critical _).mpr
      (hRH (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2)

/-- Correctly named alias of the historical force-accounting theorem.
For an already proved proposition `Q`, the remaining implication to the terminal readout
carries exactly the remaining RH strength. This is NOT an exhaustion theorem. -/
theorem terminalImplicationForceAccounting (Q : Prop) (hQ : Q) :
    (Q → ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z})
      (B : SelectedPrimeBlock) (zs zl : ℕ),
      MirrorBranchCoincidence (canonicalLocalizedPartnership ρ B zs zl))
      ↔ RiemannHypothesis := by
  simpa [MirrorBranchCoincidence] using
    (unconditional_law_produces_field33_iff_rh Q hQ)

end RhGap

#check RhGap.OffLineMirrorTroubleCase
#check RhGap.offLineMirrorTroubleCase_exists
#check RhGap.LocalizedPartnershipCoverage
#check RhGap.localizedPartnershipCoverage_holds
#check RhGap.OffLineMirrorTroubleCase.coverage
#check RhGap.MirrorBranchCoincidence
#check RhGap.mirrorBranchCoincidence_iff_critical
#check RhGap.mirrorBranchCoincidence_fails_in_offLine_case
#check RhGap.mirrorBranchCoincidence_independent_of_zero_window
#check RhGap.riemannHypothesis_of_universal_mirrorBranchCoincidence
#check RhGap.universal_mirrorBranchCoincidence_iff_rh
#check RhGap.terminalImplicationForceAccounting
