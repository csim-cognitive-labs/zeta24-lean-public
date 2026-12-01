/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalMemberStateGeometry
import RHV2Fresh.Master.CanonicalTerminalChain
import RHV2Fresh.Master.CanonicalRigidityProducer
import RHV2Fresh.Master.SemanticProofChain

/-!
# RHV2 V3 — semantic public vocabulary

This file is the stable semantic facade of the active RHV2 V3 route.

Historical implementation names such as `PT1`, `PM9aMidpointIdentity`,
`M9-PROV` or `T2` remain available for source compatibility, but new active
code and agent contracts should prefer the names below, which describe the
mathematical/semantic meaning directly.

This file introduces aliases and theorem wrappers only.  It adds no hypothesis,
no axiom, no choice and no new mathematical content.
-/

namespace RHV2Fresh

noncomputable section

/-! ## 0. Public names for the genuine zero/passages themselves -/

/-- Genuine upper nontrivial zeta zero. -/
abbrev TGenuineUpperZetaZero := TUpperNonTrivialZetaZero

/-- Genuine globally-consecutive zero passage used by the terminal route. -/
abbrev TGenuineZeroPassage := TZeroPassage

/-- Genuine upper off-critical-line zero used by the OFF contradiction. -/
abbrev TOffCriticalLineGenuineUpperZero := TOffCriticalLineUpperZero

/-- Semantic nullity of a genuine zero passage. -/
abbrev PGenuineZeroPassageIsNull (E : TGenuineZeroPassage) : Prop :=
  PZeroPassageRelationNull E

/-- Semantic non-nullity of a genuine zero passage. -/
abbrev PGenuineZeroPassageIsNonNull (E : TGenuineZeroPassage) : Prop :=
  PZeroPassageRelationNonNull E

/-- Height gap of the same genuine zero passage. -/
abbrev genuineZeroPassageHeightGap (E : TGenuineZeroPassage) : ℝ :=
  rZeroHeightGap E

/-! ## 0 bis. Harmonic Tower of one genuine zero

The zero is the semantic unit of its own Tower rigidities.  These names expose
the already-proved zero-only orbit without introducing arithmetic data. -/

/-- Harmonic-Tower state: source zero plus one integer address. -/
abbrev THarmonicTowerState := TTowerState

/-- Tangential phase carried by one genuine upper zero. -/
noncomputable abbrev harmonicTowerPhase (z : TGenuineUpperZetaZero) : ℝ :=
  rTowerPhase z

/-- Half-rotation density carried by the same zero. -/
noncomputable abbrev harmonicTowerDensity (z : TGenuineUpperZetaZero) : ℝ :=
  rTowerDensity z

/-- Logarithmic ray/incidence at address k of the same harmonic Tower. -/
noncomputable abbrev harmonicTowerLogIncidence
    (z : TGenuineUpperZetaZero) (k : ℤ) : ℝ :=
  rTowerLogIncidence z k

/-- Positive real ray/incidence at address k of the same harmonic Tower. -/
noncomputable abbrev harmonicTowerIncidence
    (z : TGenuineUpperZetaZero) (k : ℤ) : ℝ :=
  rTowerIncidence z k

theorem harmonicTowerPhase_positive (z : TGenuineUpperZetaZero) :
    0 < harmonicTowerPhase z :=
  thm_rTowerPhase_positive z

theorem harmonicTowerPhase_lt_piDivTwo (z : TGenuineUpperZetaZero) :
    harmonicTowerPhase z < Real.pi / 2 :=
  thm_rTowerPhase_lt_piDivTwo z

theorem harmonicTowerDensity_positive (z : TGenuineUpperZetaZero) :
    0 < harmonicTowerDensity z :=
  thm_rTowerDensity_positive z

theorem harmonicTowerLogIncidence_successor
    (z : TGenuineUpperZetaZero) (k : ℤ) :
    harmonicTowerLogIncidence z (k + 1) -
        harmonicTowerLogIncidence z k =
      Real.pi / rZeroHeight z.1 :=
  thm_rTowerLogIncidence_successor z k

theorem harmonicTowerLogIncidence_strictOrder
    (z : TGenuineUpperZetaZero) {kLeft kRight : ℤ}
    (h : kLeft < kRight) :
    harmonicTowerLogIncidence z kLeft <
      harmonicTowerLogIncidence z kRight :=
  thm_rTowerLogIncidence_strictOrder z h

theorem harmonicTowerIncidence_positive
    (z : TGenuineUpperZetaZero) (k : ℤ) :
    0 < harmonicTowerIncidence z k :=
  thm_rTowerIncidence_positive z k

theorem harmonicTowerIncidence_strictOrder
    (z : TGenuineUpperZetaZero) {kLeft kRight : ℤ}
    (h : kLeft < kRight) :
    harmonicTowerIncidence z kLeft <
      harmonicTowerIncidence z kRight :=
  thm_rTowerIncidence_strictOrder z h

theorem harmonicTowerState_preservesSource
    (z : TGenuineUpperZetaZero) (k : ℤ) :
    (tTowerState z k).sourceZero = z :=
  thm_tTowerState_sourceZero z k

/-! ## 1. Genuine member -> its own canonical zeta/Tower state -/

/-- Prime-free, member-indexed producer of the canonical state carried by each
upper nontrivial zeta zero. -/
abbrev TCanonicalMemberStateProducer := TCanonicalStateProducer

namespace TCanonicalMemberStateProducer

variable (P : TCanonicalMemberStateProducer)

/-- The genuine member's own canonical state. -/
abbrev memberState (z : TUpperNonTrivialZetaZero) : TCanonicalTowerState z :=
  P.state z

/-- Discrete branch/address projection of the same state. -/
abbrev branchIndex (z : TUpperNonTrivialZetaZero) : ℤ :=
  P.kappa z

/-- Positive discrete span of the same state. -/
abbrev cellSpan (z : TUpperNonTrivialZetaZero) : ℕ :=
  P.span z

theorem cellSpan_positive (z : TUpperNonTrivialZetaZero) :
    0 < P.cellSpan z :=
  P.span_pos z

/-- Semantic entry address of the same canonical member state. -/
abbrev entryAddress (z : TUpperNonTrivialZetaZero) : ℤ :=
  P.branchIndex z

/-- Semantic terminal address of the same state. -/
abbrev terminalAddress (z : TUpperNonTrivialZetaZero) : ℤ :=
  (P.memberState z).terminalAddress

theorem terminalAddress_eq_entryAddress_add_cellSpan
    (z : TUpperNonTrivialZetaZero) :
    P.terminalAddress z =
      P.entryAddress z + (P.cellSpan z : ℤ) :=
  P.terminalAddress_eq z

/-- Left contact C_- of the same canonical state. -/
abbrev leftContact (z : TUpperNonTrivialZetaZero) : ℝ :=
  P.contactMinus z

/-- Right contact C_+ of the same canonical state. -/
abbrev rightContact (z : TUpperNonTrivialZetaZero) : ℝ :=
  P.contactPlus z

theorem leftContact_lt_rightContact (z : TUpperNonTrivialZetaZero) :
    P.leftContact z < P.rightContact z :=
  P.contactMinus_lt_contactPlus z

/-- Terminal cell `(C_-, C_+]` of the same member/state.

`P.terminalCell z` is already the public name: `TCanonicalMemberStateProducer`
is a reducible alias of `TCanonicalStateProducer`, so dot notation resolves to
`TCanonicalStateProducer.terminalCell` unchanged.  Re-declaring the field name
inside this namespace would shadow it, so only the semantic *recovery* theorem
is renamed here. -/
theorem terminalCell_recovers_sameMember (z : TUpperNonTrivialZetaZero) :
    (TCanonicalStateProducer.terminalCell P z).recoveredHeight = rZeroHeight z.1 ∧
      (TCanonicalStateProducer.terminalCell P z).recoveredRadialPosition
        = rZeroRadialPosition z.1 :=
  TCanonicalStateProducer.terminalCell_recovers_member P z

/-- Semantic name of the cell arithmetic theorem: every already-produced
terminal cell contains exactly one prime. -/
abbrev PEveryTerminalCellContainsExactlyOnePrime : Prop :=
  P.PT1

/-- The unique canonical prime read from the already-produced terminal cell. -/
noncomputable abbrev canonicalPrime
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime) :
    TMemberPrimeImage :=
  P.c3 hUnique

/-- Canonical place/rank of that same member-attached prime in prime history. -/
noncomputable abbrev canonicalPrimePlace
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (z : TUpperNonTrivialZetaZero) : ℕ :=
  P.c3Rank hUnique z

theorem canonicalPrime_isPrime
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (P.canonicalPrime hUnique z) :=
  P.c3_prime hUnique z

theorem canonicalPrime_liesInOwnTerminalCell
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (z : TUpperNonTrivialZetaZero) :
    P.leftContact z < (P.canonicalPrime hUnique z : ℝ) ∧
      (P.canonicalPrime hUnique z : ℝ) ≤ P.rightContact z :=
  P.c3_mem_cell hUnique z

theorem canonicalPrime_eq_primeAtOwnPlace
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (z : TUpperNonTrivialZetaZero) :
    P.canonicalPrime hUnique z =
      fnPrimeAtRank (P.canonicalPrimePlace hUnique z) :=
  P.c3_eq_primeAtRank hUnique z

/-- Member-sensitive localization of the same member/state/cell/prime/place. -/
abbrev memberLocalization
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (z : TUpperNonTrivialZetaZero) : TMemberLocalization :=
  P.localization hUnique z

/-- Localization of the two actual endpoints of the same genuine zero passage. -/
abbrev genuinePassageLocalization
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TZeroPassageLocalization :=
  P.passageLocalization hUnique E hEarlier hLater

theorem genuinePassageLocalization_isSamePassage
    (hUnique : P.PEveryTerminalCellContainsExactlyOnePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    (P.genuinePassageLocalization hUnique E hEarlier hLater).passage = E :=
  P.passageLocalization_passage hUnique E hEarlier hLater

end TCanonicalMemberStateProducer

/-! ## 2. Genuine-zero explicit formula -> the same canonical prime history -/

/-- Semantic name for the unsmoothed midpoint explicit-formula identity. -/
abbrev PZeroExplicitFormulaReconstructsChebyshevMidpoint : Prop :=
  PM9aMidpointIdentity

/-- Semantic name for the total zero-channel/Chebyshev equality. -/
abbrev PZeroChannelEqualsChebyshev : Prop :=
  PM9aChannelIdentity

/-- The complete prime grammar reconstructed from the zero channel is the
canonical prime grammar. -/
abbrev PReconstructedPrimeHistoryEqualsCanonical : Prop :=
  fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar

theorem reconstructedPrimeHistory_eq_canonical_of_zeroExplicitFormula
    (hExplicit : PZeroExplicitFormulaReconstructsChebyshevMidpoint) :
    PReconstructedPrimeHistoryEqualsCanonical :=
  thm_M9_from_midpointIdentity hExplicit

/-- Von Mangoldt/Chebyshev counting rigidity, exposed under its semantic name. -/
theorem zeroChannel_reconstructsCanonicalPrimeCounting
    (hChannel : PZeroChannelEqualsChebyshev) :
    (fnReconstructGrammar rPsiZeroChannel).counting = Nat.primeCounting :=
  (thm_M9b_complete_component_equalities hChannel).2.2.1

/-- Von Mangoldt/Chebyshev algebraic-prime-gap rigidity, exposed separately
from counting so neither component disappears from the public proof graph. -/
theorem zeroChannel_reconstructsCanonicalPrimeGaps
    (hChannel : PZeroChannelEqualsChebyshev) :
    ∀ nRank : ℕ,
      (fnReconstructGrammar rPsiZeroChannel).gapAt nRank =
        nCanonicalPrimeGap (fnCanonicalPrimeEdge nRank) :=
  (thm_M9b_complete_component_equalities hChannel).2.2.2.2

/-! ## 3. Full member-sensitive provenance of every genuine passage -/

/-- Public semantic name of the single passage-preservation parent. -/
abbrev PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime

/-- Public semantic name of the complete rigidity record carried by the SAME
source passage E. -/
abbrev TSameGenuineZeroPassageRigidities
    (canonicalPrime : TMemberPrimeImage)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :=
  TPassageRigidities canonicalPrime E hEarlier hLater

/-- The single full-history preservation theorem materializes the complete
rigidity record of exactly the same E. -/
noncomputable def samePassageRigidities_of_canonicalHistoryPreservation
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TSameGenuineZeroPassageRigidities
      (fnCentralPrimeOfZetaZero tower hUniquePrime) E hEarlier hLater :=
  fnRigidityFamilyOfPassagePreservation
    tower hUniquePrime hPreserves E hEarlier hLater

/-! ## 4. Semantic terminal consequences -/

theorem samePassage_hasSuccessiveCanonicalPrimes
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ rank : ℕ,
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) =
        fnPrimeAtRank rank ∧
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) =
        fnPrimeSuccessor rank :=
  thm_preservedZeroPassage_hasSuccessiveCanonicalPrimes
    tower hUniquePrime hPreserves E hEarlier hLater

theorem samePassage_hasDistinctCanonicalPrimeEndpoints
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) ≠
      fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater) :=
  thm_preservedZeroPassage_hasDistinctPrimeEndpoints
    tower hUniquePrime hPreserves E hEarlier hLater

theorem sameGenuineZeroPassage_isNonNull
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    PZeroPassageRelationNonNull E :=
  thm_preservedZeroPassage_isNonNull
    tower hUniquePrime hPreserves E hEarlier hLater

theorem sameGenuineZeroPassage_hasStrictlyPositiveHeightGap
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < rZeroHeightGap E :=
  thm_preservedZeroPassage_hasPositiveHeightGap
    tower hUniquePrime hPreserves E hEarlier hLater

/-! ## 4 bis. Three-zero composition facade

A genuine zero is autonomous for its own Tower.  The triple is introduced only
when composing two consecutive passages around the same already-defined middle
member. -/

/-- Semantic name of three genuine consecutive zero members. -/
abbrev TGenuineZeroTriple := TThreeConsecutiveZeros

/-- Earlier-to-middle passage of the same triple. -/
abbrev genuineTripleEarlierPassage (three : TGenuineZeroTriple) :
    TGenuineZeroPassage :=
  tZeroEarlierPassage three

/-- Middle-to-later passage of the same triple. -/
abbrev genuineTripleLaterPassage (three : TGenuineZeroTriple) :
    TGenuineZeroPassage :=
  tZeroLaterPassage three

/-- Earlier zero-height gap of the same triple. -/
abbrev genuineTripleEarlierHeightGap (three : TGenuineZeroTriple) : ℝ :=
  rEarlierZeroHeightGap three

/-- Later zero-height gap of the same triple. -/
abbrev genuineTripleLaterHeightGap (three : TGenuineZeroTriple) : ℝ :=
  rLaterZeroHeightGap three

theorem genuineZeroTriple_middleMember_isShared
    (three : TGenuineZeroTriple) :
    (genuineTripleEarlierPassage three).zZeroPassageLaterMember =
      (genuineTripleLaterPassage three).zZeroPassageEarlierMember :=
  thm_threeConsecutiveZeros_middleMember_identity three

theorem genuineZeroTriple_middleAttachedData_isShared
    (three : TGenuineZeroTriple)
    {α : Type*}
    (attached : TNonTrivialZetaZero → α) :
    attached (genuineTripleEarlierPassage three).zZeroPassageLaterMember =
      attached (genuineTripleLaterPassage three).zZeroPassageEarlierMember :=
  thm_threeConsecutiveZeros_middleAttachedData_eq three attached

theorem genuineZeroTriple_twoHeightGaps_nonnegative
    (three : TGenuineZeroTriple) :
    0 ≤ genuineTripleEarlierHeightGap three ∧
      0 ≤ genuineTripleLaterHeightGap three :=
  thm_threeConsecutiveZeros_twoHeightGaps_nonnegative three

theorem genuineZeroTriple_twoPassages_areNonNull
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (three : TGenuineZeroTriple)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    PGenuineZeroPassageIsNonNull (genuineTripleEarlierPassage three) ∧
      PGenuineZeroPassageIsNonNull (genuineTripleLaterPassage three) := by
  constructor
  · exact sameGenuineZeroPassage_isNonNull
      tower hUniquePrime hPreserves
      (genuineTripleEarlierPassage three) hEarlier hMiddle
  · exact sameGenuineZeroPassage_isNonNull
      tower hUniquePrime hPreserves
      (genuineTripleLaterPassage three) hMiddle hLater

/-- The two passage-wise successor witnesses of one genuine triple glue to
one rank because the middle member and therefore its canonical prime are
definitionally the same object in both passages. -/
theorem genuineZeroTriple_hasTwoAdjacentCanonicalPrimeEdges
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (three : TGenuineZeroTriple)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    ∃ r : ℕ,
      fnCentralPrimeOfZetaZero tower hUniquePrime
          ⟨three.zEarlierZero, hEarlier⟩ =
        fnPrimeAtRank r ∧
      fnCentralPrimeOfZetaZero tower hUniquePrime
          ⟨three.zMiddleZero, hMiddle⟩ =
        fnPrimeAtRank (r + 1) ∧
      fnCentralPrimeOfZetaZero tower hUniquePrime
          ⟨three.zLaterZero, hLater⟩ =
        fnPrimeAtRank (r + 2) := by
  obtain ⟨r, hEarlierRank, hMiddleFromLeft⟩ :=
    samePassage_hasSuccessiveCanonicalPrimes
      tower hUniquePrime hPreserves
      (genuineTripleEarlierPassage three) hEarlier hMiddle
  obtain ⟨s, hMiddleFromRight, hLaterRank⟩ :=
    samePassage_hasSuccessiveCanonicalPrimes
      tower hUniquePrime hPreserves
      (genuineTripleLaterPassage three) hMiddle hLater
  have hMiddleEq :
      fnCentralPrimeOfZetaZero tower hUniquePrime
          ⟨three.zMiddleZero, hMiddle⟩ =
        fnPrimeAtRank (r + 1) := by
    simpa [genuineTripleEarlierPassage, tZeroEarlierPassage, tUpperPassageLater,
      fnPrimeSuccessor] using hMiddleFromLeft
  have hMiddleEqRight :
      fnCentralPrimeOfZetaZero tower hUniquePrime
          ⟨three.zMiddleZero, hMiddle⟩ =
        fnPrimeAtRank s := by
    simpa [genuineTripleLaterPassage, tZeroLaterPassage, tUpperPassageEarlier] using
      hMiddleFromRight
  have hRankEq : s = r + 1 := by
    apply thm_canonicalPrimeSequence_strictlyIncreasing.injective
    calc
      fnPrimeAtRank s =
          fnCentralPrimeOfZetaZero tower hUniquePrime
            ⟨three.zMiddleZero, hMiddle⟩ := hMiddleEqRight.symm
      _ = fnPrimeAtRank (r + 1) := hMiddleEq
  refine ⟨r, ?_, hMiddleEq, ?_⟩
  · simpa [genuineTripleEarlierPassage, tZeroEarlierPassage, tUpperPassageEarlier] using
      hEarlierRank
  · have hLater :
        fnCentralPrimeOfZetaZero tower hUniquePrime
            ⟨three.zLaterZero, hLater⟩ =
          fnPrimeAtRank (s + 1) := by
      simpa [genuineTripleLaterPassage, tZeroLaterPassage, tUpperPassageLater,
        fnPrimeSuccessor] using hLaterRank
    rw [hRankEq] at hLater
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hLater

/-- Public semantic theorem keeping both zero-height positivities attached to
one triple and therefore to one definitionally shared middle member. -/
theorem genuineZeroTriple_twoHeightGaps_areStrictlyPositive
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (three : TGenuineZeroTriple)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    0 < genuineTripleEarlierHeightGap three ∧
      0 < genuineTripleLaterHeightGap three := by
  constructor
  · exact sameGenuineZeroPassage_hasStrictlyPositiveHeightGap
      tower hUniquePrime hPreserves
      (genuineTripleEarlierPassage three) hEarlier hMiddle
  · exact sameGenuineZeroPassage_hasStrictlyPositiveHeightGap
      tower hUniquePrime hPreserves
      (genuineTripleLaterPassage three) hMiddle hLater

theorem offCriticalLineUpperZero_impossible_of_samePassagePreservation
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (zOff : TOffCriticalLineUpperZero) :
    False :=
  thm_offCriticalLineZetaZero_impossible
    tower hUniquePrime hPreserves zOff

theorem allGenuineUpperZetaZeros_haveRealPartOneHalf
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime)
    (z : TGenuineUpperZetaZero) :
    rZeroRadialPosition z.1 = 1 / 2 :=
  allUpperOnCriticalLine_of_rigidities
    (fnCentralPrimeOfZetaZero tower hUniquePrime)
    (fnRigidityFamilyOfPassagePreservation
      tower hUniquePrime hPreserves)
    z

theorem riemannHypothesis_of_canonicalPrimeHistoryPreservesSamePassages
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPreserves :
      PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage tower hUniquePrime) :
    RiemannHypothesis :=
  thm_riemannHypothesis_of_semanticPassagePreservation
    tower hUniquePrime hPreserves

end

#check TGenuineUpperZetaZero
#check TGenuineZeroPassage
#check TOffCriticalLineGenuineUpperZero
#check PGenuineZeroPassageIsNull
#check PGenuineZeroPassageIsNonNull
#check genuineZeroPassageHeightGap
#check THarmonicTowerState
#check harmonicTowerPhase
#check harmonicTowerDensity
#check harmonicTowerLogIncidence
#check harmonicTowerIncidence
#check harmonicTowerState_preservesSource
#check TGenuineZeroTriple
#check genuineTripleEarlierPassage
#check genuineTripleLaterPassage
#check genuineZeroTriple_middleMember_isShared
#check genuineZeroTriple_twoHeightGaps_nonnegative
#check genuineZeroTriple_twoPassages_areNonNull
#check genuineZeroTriple_hasTwoAdjacentCanonicalPrimeEdges
#check genuineZeroTriple_twoHeightGaps_areStrictlyPositive
#check zeroChannel_reconstructsCanonicalPrimeCounting
#check zeroChannel_reconstructsCanonicalPrimeGaps
#check TCanonicalMemberStateProducer
#check TCanonicalMemberStateProducer.PEveryTerminalCellContainsExactlyOnePrime
#check TCanonicalMemberStateProducer.canonicalPrime
#check TCanonicalMemberStateProducer.canonicalPrimePlace
#check TCanonicalMemberStateProducer.memberLocalization
#check TCanonicalMemberStateProducer.genuinePassageLocalization
#check PZeroExplicitFormulaReconstructsChebyshevMidpoint
#check PZeroChannelEqualsChebyshev
#check PReconstructedPrimeHistoryEqualsCanonical
#check PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage
#check TSameGenuineZeroPassageRigidities
#check samePassageRigidities_of_canonicalHistoryPreservation
#check sameGenuineZeroPassage_hasStrictlyPositiveHeightGap
#check offCriticalLineUpperZero_impossible_of_samePassagePreservation
#check allGenuineUpperZetaZeros_haveRealPartOneHalf
#check riemannHypothesis_of_canonicalPrimeHistoryPreservesSamePassages

end RHV2Fresh
