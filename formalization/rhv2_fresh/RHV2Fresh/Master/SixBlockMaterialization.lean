/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.ZetaCanonicalTowerOutput
import RHV2Fresh.Master.CanonicalT1
import RHV2Fresh.Prime.ZetaLogDerivativeBridge
import RHV2Fresh.Prime.ExplicitFormula.MellinInversionBridge
import RHV2Fresh.Prime.ExplicitFormula.LogDerivativeResidues
import RHV2Fresh.Prime.ExplicitFormula.UnsmoothedPerronLocalResidue
import RHV2Fresh.Prime.ExplicitFormula.PerronConstantTerm
import RHV2Fresh.Prime.ExplicitFormula.PerronPoleOne
import RHV2Fresh.Prime.ExplicitFormula.PerronPrincipalParts
import RHV2Fresh.Prime.ExplicitFormula.FreshRectangleResidue
import RHV2Fresh.Prime.ExplicitFormula.TrivialZeroTerm
import RHV2Fresh.Prime.ExplicitFormula.RightContinuousRecovery
import RHV2Fresh.Master.Dynamics
import RHV2Fresh.Master.NonFusion
import RHV2Fresh.Master.PassageRigidities
import RHV2Fresh.Master.CanonicalStateProducer
import RHV2Fresh.Master.CanonicalEntryEvent
import RHV2Fresh.Master.CanonicalRigidityProducer
import RHV2Fresh.Master.CanonicalTerminalChain
import RHV2Fresh.Master.SemanticProofChain
import RHV2Fresh.Master.SemanticVocabulary

/-!
# RHV2 Fresh — single non-regressing six-block materialization surface

Authority:
1. current RHV2 semantic master;
2. current RHV2 mathematical master;
3. current RHV2 Lean master.

This file is the only active materialization surface accepted by
`audit_master_closure.sh -- cert`.

It deliberately contains only kernel proofs whose bodies really exist.
No certificate field, no target proposition received as an argument, no
historical import, no arbitrary canonical kappa/span, no `aesop`, no
`sorry`, no `admit`, no new axiom.

The certification script requires the missing direct producers to be added
HERE, with the exact master-facing names, before RH can be certified.  This
prevents later tours from replacing a missing body by a new abstraction.

E5 and E6 are already closed below.  E1's forward/inverse formula layer and
the proved pieces of E3/M9a are also pinned below so that they cannot regress.
-/

namespace RHV2Fresh

/-! --------------------------------------------------------------------------
E1 — zero-owned canonical state producer
---------------------------------------------------------------------------- -/

namespace SixBlockE1a

/-- Zero-only entry address relative to a positive geometric reference.  This
is a genuine producer: it depends only on the source zero and the reference,
never on a prime, rank, count, C3, T1 or psi. -/
noncomputable def directFirstEntryAddress
    (z : TUpperNonTrivialZetaZero) (A : ℝ) : ℤ :=
  fnFirstAddressAfter z A

/-- Existence and uniqueness of that entry event. -/
theorem directFirstEntryAddress_existsUnique
    (z : TUpperNonTrivialZetaZero) {A : ℝ} (hA : 0 < A) :
    ∃! k : ℤ,
      A < rTowerIncidence z k ∧
        ∀ j : ℤ, A < rTowerIncidence z j → k ≤ j :=
  thm_existsUnique_firstAddressAfter z hA

/-- The previous incidence has not crossed the same reference. -/
theorem directFirstEntryAddress_predecessor_le
    (z : TUpperNonTrivialZetaZero) {A : ℝ} (hA : 0 < A) :
    rTowerIncidence z (directFirstEntryAddress z A - 1) ≤ A := by
  simpa [directFirstEntryAddress] using
    thm_firstAddressAfter_predecessor_le z hA

end SixBlockE1a

namespace SixBlockE1

variable (P : TCanonicalStateProducer)
variable (z : TUpperNonTrivialZetaZero)

/-- The state is indexed by and returned from the member itself. -/
abbrev state : TCanonicalTowerState z := P.state z

/-- kappa and span are projections of that same state. -/
theorem state_coordinates :
    (P.state z).kappa = P.kappa z ∧ (P.state z).span = P.span z :=
  ⟨rfl, rfl⟩

/-- Span positivity is carried by the state, not hard-coded in the route. -/
theorem span_positive : 0 < P.span z :=
  P.span_pos z

/-- Entry contact is the projection of the same state. -/
theorem contactMinus_eq :
    (P.state z).contactMinus = P.contactMinus z := rfl

/-- Terminal contact is the projection of the same state. -/
theorem contactPlus_eq :
    (P.state z).contactPlus = P.contactPlus z := rfl

/-- The exact cell of the same state recovers the same zero member. -/
theorem terminalCell_recovers_member :
    (P.terminalCell z).recoveredHeight = rZeroHeight z.1 ∧
      (P.terminalCell z).recoveredRadialPosition = rZeroRadialPosition z.1 :=
  P.terminalCell_recovers_member z

/-- Exact log-diameter law retained on the producer state. -/
theorem logDiameter_eq :
    (P.terminalCell z).logDiameter =
      (P.span z : ℝ) * Real.pi / rZeroHeight z.1 :=
  P.logDiameter_eq z

end SixBlockE1


/-! --------------------------------------------------------------------------
E2 — T1 is a property of E1; C3 and place are extracted downstream
---------------------------------------------------------------------------- -/

namespace SixBlockE2

variable (P : TCanonicalStateProducer)
variable (hT1 : P.PT1)
variable (z : TUpperNonTrivialZetaZero)

include hT1 in
/-- T1 is read on exactly the E1 state. -/
theorem terminalPrimeCountOne :
    PCanonicalTerminalPrimeCountOne (P.state z) :=
  hT1 z

/-- The T1 prime is a genuine prime in the member's own cell. -/
theorem c3_spec :
    Nat.Prime (P.c3 hT1 z) ∧
      P.contactMinus z < (P.c3 hT1 z : ℝ) ∧
      (P.c3 hT1 z : ℝ) ≤ P.contactPlus z :=
  ⟨P.c3_prime hT1 z, P.c3_mem_cell hT1 z⟩

/-- The T1 prime has its canonical arithmetic rank. -/
theorem c3_eq_primeAtRank :
    P.c3 hT1 z = fnPrimeAtRank (P.c3Rank hT1 z) :=
  P.c3_eq_primeAtRank hT1 z

/-- The same cell contains no second prime. -/
theorem c3_unique {q : ℕ}
    (hq : Nat.Prime q)
    (hLeft : P.contactMinus z < (q : ℝ))
    (hRight : (q : ℝ) ≤ P.contactPlus z) :
    q = P.c3 hT1 z :=
  P.c3_unique hT1 z hq hLeft hRight

end SixBlockE2

/-! --------------------------------------------------------------------------
E3 — M9 analytic pieces already kernel-closed
---------------------------------------------------------------------------- -/

namespace SixBlockE3

open ArithmeticFunction Filter
open scoped LSeries.notation
open scoped Topology

/-- Von Mangoldt Dirichlet series = negative logarithmic derivative of zeta. -/
theorem logDerivativeBridge
    {s : ℂ} (hs : 1 < s.re) :
    L ↗Λ s = - deriv riemannZeta s / riemannZeta s :=
  thm_M9a_vonMangoldt_LSeries_eq_negLogDerivZeta hs

/-- Exact Mellin inversion is available in the active M9a chain. -/
theorem mellinInversion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (sigma : ℝ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x)
    (hf : MellinConvergent f (sigma : ℂ))
    (hVertical : Complex.VerticalIntegrable (mellin f) sigma)
    (hContinuous : ContinuousAt f x) :
    mellinInv sigma (mellin f) x = f x :=
  thm_M9a_mellinInv_mellin_eq sigma f hx hf hVertical hContinuous

/-- Every genuine non-trivial zero contributes to the logarithmic
derivative with its exact analytic multiplicity. -/
theorem nonTrivialZero_logDerivResidue
    (zZero : TNonTrivialZetaZero) :
    Tendsto
      (fun w : ℂ =>
        (w - cNonTrivialZetaZero zZero) * logDeriv riemannZeta w)
      (𝓝[≠] cNonTrivialZetaZero zZero)
      (𝓝 (nZetaZeroMultiplicity zZero : ℂ)) :=
  thm_M9a_nonTrivialZero_logDeriv_residue zZero

/-- The ordinary unsmoothed Perron kernel carries each genuine zero with its
exact analytic multiplicity. -/
theorem nonTrivialZero_unsmoothedPerron_localResidue
    {x : ℝ} (hx : 0 < x)
    (zZero : TNonTrivialZetaZero) :
    Tendsto
      (fun s : ℂ =>
        (s - cNonTrivialZetaZero zZero) *
          cUnsmoothedZetaPerronIntegrand x s)
      (𝓝[≠] cNonTrivialZetaZero zZero)
      (𝓝
        (-(nZetaZeroMultiplicity zZero : ℂ) *
          ((x : ℂ) ^ cNonTrivialZetaZero zZero /
            cNonTrivialZetaZero zZero))) :=
  thm_M9a_nonTrivialZero_unsmoothedPerron_localResidue hx zZero

/-- The s = 0 Perron coefficient is exactly the master constant
-log(2*pi). -/
theorem zeroConstantTerm
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun s : ℂ => s * cUnsmoothedZetaPerronIntegrand x s)
      (𝓝[≠] 0)
      (𝓝 (-(Real.log (2 * Real.pi) : ℂ))) :=
  thm_M9a_unsmoothedPerron_zero_constantTerm hx

/-- The s = 1 Perron coefficient is exactly the leading term x. -/
theorem onePoleTerm
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun s : ℂ =>
        (s - 1) * cUnsmoothedZetaPerronIntegrand x s)
      (𝓝[≠] (1 : ℂ))
      (𝓝 (x : ℂ)) :=
  thm_M9a_unsmoothedPerron_one_poleTerm hx

/-- The master's fourth explicit-formula term is exactly the trivial-zero sum. -/
theorem trivialZeroTerm
    {x : ℝ} (hx : 1 < x) :
    rTrivialZeroTerm x =
      ∑' n : ℕ, rTrivialZeroContribution x n :=
  thm_trivialZeroTerm_eq_tsum hx

/-- The finite zero-channel approximant with the trivial-zero contribution
expanded exactly as a convergent series. -/
theorem zeroChannelApprox_expanded
    {x : ℝ} (hx : 1 < x) (R : ℝ) :
    rZeroChannelApprox x R =
      x - (cSymmetricZeroSum x R).re -
        Real.log (2 * Real.pi) +
        ∑' n : ℕ, rTrivialZeroContribution x n :=
  thm_zeroChannelApprox_trivialZero_expansion hx R


/-- M9a-1 implies the total right-continuous zero channel identity. -/
theorem channelIdentity_of_midpoint
    (midpoint : PM9aMidpointIdentity) :
    PM9aChannelIdentity :=
  thm_M9a_total_of_midpoint midpoint

/-- M9a-1 therefore reconstructs the complete canonical prime history. -/
theorem wholePrimeHistory_of_midpoint
    (midpoint : PM9aMidpointIdentity) :
    fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar :=
  thm_M9_from_midpointIdentity midpoint

/-- Every named M9 component follows from the same midpoint identity. -/
theorem primeHistoryComponents_of_midpoint
    (midpoint : PM9aMidpointIdentity) :
    (∀ n : ℕ, 1 ≤ n →
        (fnReconstructGrammar rPsiZeroChannel).weight n =
          ArithmeticFunction.vonMangoldt n) ∧
      (fnReconstructGrammar rPsiZeroChannel).isPrime = Nat.Prime ∧
      (fnReconstructGrammar rPsiZeroChannel).counting = Nat.primeCounting ∧
      (fnReconstructGrammar rPsiZeroChannel).primeAt = fnPrimeAtRank ∧
      (∀ rank : ℕ,
        (fnReconstructGrammar rPsiZeroChannel).gapAt rank =
          nCanonicalPrimeGap (fnCanonicalPrimeEdge rank)) :=
  thm_M9b_complete_component_equalities
    (channelIdentity_of_midpoint midpoint)


end SixBlockE3


/-! --------------------------------------------------------------------------
M9-PROV — same member, same occurrence, same genuine passage
---------------------------------------------------------------------------- -/

namespace SixBlockM9PROV

variable (P : TCanonicalStateProducer)
variable (hT1 : P.PT1)

include hT1 in
private theorem hOperatorT1 :
    P.toOperator.PCanonicalT1 :=
  (P.PT1_iff_toOperator_PCanonicalT1).mp hT1

/-- Individual provenance: the reconstructed canonical history returns the
same member-attached C3 at the same member-attached rank. -/
theorem member_place_is_reconstructed
    (hMidpoint : PM9aMidpointIdentity)
    (z : TUpperNonTrivialZetaZero) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt (P.c3Rank hT1 z) =
      P.c3 hT1 z := by
  have hChannel : PM9aChannelIdentity :=
    thm_M9a_total_of_midpoint hMidpoint
  simpa [TCanonicalStateProducer.localization,
    TMemberLocalization.c3Rank, TMemberLocalization.c3,
    TCanonicalStateProducer.c3Rank, TCanonicalStateProducer.c3] using
    thm_M9PROV_place_is_reconstructed hChannel (P.localization hT1 z)

/-- Passage provenance: both reconstructed occurrences are attached to the two
actual endpoints of the same source `E`; the localization itself carries
`.passage = E` definitionally. -/
theorem passage_places_are_reconstructed
    (hMidpoint : PM9aMidpointIdentity)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    let L := P.passageLocalization hT1 E hEarlier hLater
    L.passage = E ∧
      (fnReconstructGrammar rPsiZeroChannel).primeAt L.earlier.c3Rank =
        L.earlier.c3 ∧
      (fnReconstructGrammar rPsiZeroChannel).primeAt L.later.c3Rank =
        L.later.c3 := by
  let L := P.passageLocalization hT1 E hEarlier hLater
  have hChannel : PM9aChannelIdentity :=
    thm_M9a_total_of_midpoint hMidpoint
  have hPlaces := thm_M9PROV_passage_places hChannel L
  exact ⟨rfl, hPlaces.1, hPlaces.2.1⟩

/-- The V3 semantic parent is one member-sensitive preservation arrow, not
three independent terminal hypotheses. -/
abbrev PFullSamePassagePreservation : Prop :=
  PCanonicalPrimeHistoryPreservesEveryZeroPassage
    P.toOperator (hOperatorT1 P hT1)

/-- T2-COMP is a pure consumer of the full same-passage preservation theorem:
it produces a rigidity object on exactly `E`. -/
noncomputable def rigiditiesOfFullPreservation
    (hPreserves : PFullSamePassagePreservation P hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TPassageRigidities
      (fnCentralPrimeOfZetaZero P.toOperator (hOperatorT1 P hT1))
      E hEarlier hLater :=
  fnRigidityFamilyOfPassagePreservation
    P.toOperator (hOperatorT1 P hT1) hPreserves E hEarlier hLater

/-- Terminal composition on the unique V3 preservation parent. -/
theorem riemannHypothesis_of_fullPreservation
    (hPreserves : PFullSamePassagePreservation P hT1) :
    RiemannHypothesis :=
  thm_riemannHypothesis_of_semanticPassagePreservation
    P.toOperator (hOperatorT1 P hT1) hPreserves

end SixBlockM9PROV


/-! --------------------------------------------------------------------------
E4 — T2: all downstream consequences once the same-passage rigidity is built
---------------------------------------------------------------------------- -/

namespace SixBlockE4

variable {c3 : TMemberPrimeImage}
variable {E : TZeroPassage}
variable {earlierPositive : 0 < rZeroHeight E.zZeroPassageEarlierMember}
variable {laterPositive : 0 < rZeroHeight E.zZeroPassageLaterMember}

/-- Preserved endpoint order plus empty neighbourhood gives successive primes. -/
theorem successiveCanonicalPrimes
    (rigidity :
      TPassageRigidities c3 E earlierPositive laterPositive) :
    ∃ rank : ℕ,
      rigidity.earlierEndpoint = fnPrimeAtRank rank ∧
        rigidity.laterEndpoint = fnPrimeSuccessor rank :=
  rigidity.transition_successive

/-- The two transported prime endpoints of the same genuine passage are
distinct. -/
theorem distinctPrimeEndpoints
    (rigidity :
      TPassageRigidities c3 E earlierPositive laterPositive) :
    rigidity.earlierEndpoint ≠ rigidity.laterEndpoint :=
  rigidity.transported_edge_nonnull

/-- The transported prime edge is non-zero. -/
theorem primeEdgePositive
    (rigidity :
      TPassageRigidities c3 E earlierPositive laterPositive) :
    0 < rigidity.laterEndpoint - rigidity.earlierEndpoint :=
  rigidity.occurrence_primeGap_positive

/-- The same-passage nullity preservation forces the genuine zero passage to
have a strictly positive height gap. -/
theorem zeroHeightGapPositive
    (rigidity :
      TPassageRigidities c3 E earlierPositive laterPositive) :
    0 < rZeroHeightGap E :=
  rigidity.zeroHeightGap_positive

end SixBlockE4

/-! --------------------------------------------------------------------------
E5 — M14–M18: directly materialized, no upstream scientific premise
---------------------------------------------------------------------------- -/

theorem direct_zeroGap_eq_pi_densityDelta
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rZeroHeightGap E =
      Real.pi *
        (rTowerDensity
            (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) -
          rTowerDensity
            (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier)) :=
  thm_zeroHeightGap_eq_pi_mul_densityDelta E hEarlier hLater

theorem direct_zeroGap_eq_angularVelocityDelta
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rZeroHeightGap E =
      rTowerAngularVelocity
          (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) -
        rTowerAngularVelocity
          (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) :=
  thm_zeroHeightGap_eq_angularVelocityDelta E hEarlier hLater

theorem direct_primeGapFromC3Displacement
    (S0 S1 : TCanonicalTowerPrimeState) :
    rPrimeGapFromC3Displacement S0 S1 =
      (S1.primeValue : ℝ) - (S0.primeValue : ℝ) :=
  thm_primeGapFromC3Displacement_eq_algebraicGap S0 S1

/-! --------------------------------------------------------------------------
E6 — M19: directly materialized, no upstream scientific premise
---------------------------------------------------------------------------- -/

theorem direct_sameCompleteContacts_sameMember
    {a b : TCompositeTowerCell}
    (hSpan : a.span = b.span)
    (hLeft : a.left = b.left)
    (hRight : a.right = b.right) :
    a.sourceZero = b.sourceZero :=
  thm_completeContactData_injective hSpan hLeft hRight

theorem direct_distinctMembers_cannotFuse
    {a b : TCompositeTowerCell}
    (hDistinct : a.sourceZero ≠ b.sourceZero) :
    ¬ (a.span = b.span ∧ a.left = b.left ∧ a.right = b.right) :=
  thm_distinctMembers_cannotFuse_completeContactData hDistinct

theorem direct_radialDefect_half_zero (m : ℕ) :
    rRadialDefect m (1 / 2 : ℝ) = 0 :=
  thm_radialDefect_half_eq_zero m

theorem direct_offMirror_radialDefect_negative
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {beta : ℝ}
    (hBetaPos : 0 < beta) (hBetaLt : beta < 1)
    (hOff : beta ≠ 1 / 2) :
    rRadialDefect m beta * rRadialDefect n (1 - beta) < 0 :=
  thm_offMirror_radialDefect_product_negative
    hm hn hBetaPos hBetaLt hOff

/-! Terminal certification now follows the one-arrow V3 contract.

A closed materialization must eventually supply, on this same surface:

  directCanonicalStateProducer : TCanonicalStateProducer
  directCanonicalT1 : directCanonicalStateProducer.PT1
  direct_M9_midpointIdentity : PM9aMidpointIdentity
  directPrimeHistoryPreservesEveryZeroPassage :
    PCanonicalPrimeHistoryPreservesEveryZeroPassage
      directCanonicalStateProducer.toOperator
      ((directCanonicalStateProducer.PT1_iff_toOperator_PCanonicalT1).mp
        directCanonicalT1)
  directMemberSensitivePrimeEvent :
    ∀ E hEarlier hLater,
      TPassageRigidities ... E hEarlier hLater
  RiemannHypothesis_proved : RiemannHypothesis

Order, neighbourhood/corridor and nullity remain internal projections of the
single member-sensitive same-passage preservation theorem.  They are not three
independent terminal inputs and must not be reintroduced as such.
-/

#check SixBlockE1a.directFirstEntryAddress
#check SixBlockE1a.directFirstEntryAddress_existsUnique
#check SixBlockE1a.directFirstEntryAddress_predecessor_le
#check SixBlockE1.state
#check SixBlockE1.state_coordinates
#check SixBlockE1.contactMinus_eq
#check SixBlockE1.contactPlus_eq
#check SixBlockE1.terminalCell_recovers_member
#check SixBlockE2.terminalPrimeCountOne
#check SixBlockE2.c3_eq_primeAtRank
#check SixBlockE3.logDerivativeBridge
#check SixBlockE3.trivialZeroTerm
#check SixBlockM9PROV.member_place_is_reconstructed
#check SixBlockM9PROV.passage_places_are_reconstructed
#check SixBlockM9PROV.PFullSamePassagePreservation
#check SixBlockM9PROV.rigiditiesOfFullPreservation
#check SixBlockM9PROV.riemannHypothesis_of_fullPreservation
#check direct_zeroGap_eq_pi_densityDelta
#check direct_sameCompleteContacts_sameMember

end RHV2Fresh


/-! Semantic public vocabulary audit. -/
#check RHV2Fresh.TCanonicalMemberStateProducer
#check RHV2Fresh.TCanonicalMemberStateProducer.PEveryTerminalCellContainsExactlyOnePrime
#check RHV2Fresh.PZeroExplicitFormulaReconstructsChebyshevMidpoint
#check RHV2Fresh.PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage
#check RHV2Fresh.TSameGenuineZeroPassageRigidities
#check RHV2Fresh.riemannHypothesis_of_canonicalPrimeHistoryPreservesSamePassages

#check RHV2Fresh.samePassage_hasSuccessiveCanonicalPrimes
#check RHV2Fresh.samePassage_hasDistinctCanonicalPrimeEndpoints
#check RHV2Fresh.sameGenuineZeroPassage_isNonNull
#check RHV2Fresh.sameGenuineZeroPassage_hasStrictlyPositiveHeightGap
#check RHV2Fresh.offCriticalLineUpperZero_impossible_of_samePassagePreservation
#check RHV2Fresh.allGenuineUpperZetaZeros_haveRealPartOneHalf
