/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalProvenance
import RHV2Fresh.Master.PassageRigidities
import RHV2Fresh.Master.TripleEventGrammar
import RHV2Fresh.Prime.ExplicitFormula.RightContinuousRecovery

/-!
# RHV2 Fresh — semantic proof chain with explicit scientific names

This module is the readable active map of the RHV2 proof.  Historical labels
such as M9a, M9b, M9-PROV and T2 are intentionally not used as scientific
names here.

The semantic chain is:

genuine zeta zero
→ member's canonical zeta/Tower output
→ terminal contacts and terminal cell
→ unique canonical prime of that cell
→ canonical prime history reconstructed from the genuine zero source
→ three consecutive zeros and their two adjacent passages
→ two shared, ordered, distinct successive-prime occurrences around one middle member
→ each passage keeps its own occurrence and nullity status
→ a genuine off-critical zero embeds a same-height null passage in such a triple
→ that same occurrence is both null and a non-null successive-prime edge
→ contradiction
→ RiemannHypothesis.

Every theorem below is a genuine composition of already kernel-proved Fresh
theorems.  Where the current development does not yet contain a producer, the
missing statement is given a semantic name and remains an explicit proposition;
it is never hidden in a certificate or renamed as if proved.

No sorry, no admit, no new axiom.
-/

namespace RHV2Fresh

/-! ## 1. Genuine zeta member → canonical Tower output -/

/-- Readable name for the family of canonical zeta/Tower outputs.

A term of this type is still only the carrier currently used by Fresh.  The
closed producer of the master's canonical operator must be supplied by the M4
transcription; this alias does not pretend otherwise. -/
abbrev TZetaTowerOutputFamily := TZetaCanonicalTowerOperator

/-! ## 2. Canonical Tower output → terminal cell → unique canonical prime -/

/-- Semantic name of the unique-prime localization theorem on every canonical
terminal cell. -/
def PEveryTerminalCellHasUniqueCanonicalPrime
    (tower : TZetaTowerOutputFamily) : Prop :=
  tower.PCanonicalT1

/-- The unique canonical prime attached to one genuine zeta zero. -/
noncomputable def fnCentralPrimeOfZetaZero
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (z : TUpperNonTrivialZetaZero) : ℕ :=
  TZetaCanonicalTowerOperator.c3 (O := tower) hUniquePrime z

/-- The attached central prime is genuinely prime. -/
theorem thm_centralPrimeOfZetaZero_isPrime
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (fnCentralPrimeOfZetaZero tower hUniquePrime z) :=
  TZetaCanonicalTowerOperator.c3_isPrime (O := tower) hUniquePrime z

/-- The attached central prime lies in the member's own terminal cell. -/
theorem thm_centralPrimeOfZetaZero_mem_terminalCell
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (z : TUpperNonTrivialZetaZero) :
    ((fnCentralPrimeOfZetaZero tower hUniquePrime z : ℕ) : ℝ) ∈
      tower.cellCarrier z :=
  TZetaCanonicalTowerOperator.c3_in_cell (O := tower) hUniquePrime z

/-! ## 3. Genuine zero source → the unique canonical prime history -/

/-- Semantic name for the remaining analytic explicit-formula identity:
the symmetric genuine-zero channel reconstructs the midpoint Chebyshev
function.  Right-continuous recovery and all deterministic prime-history
reconstruction are already proved downstream of this statement. -/
def PZetaZerosReconstructChebyshev : Prop :=
  PM9aMidpointIdentity

/-- Once the explicit formula is established, the genuine zero source
reconstructs the complete canonical prime history. -/
theorem thm_zetaZeros_reconstructCanonicalPrimeHistory
    (hZerosReconstructChebyshev : PZetaZerosReconstructChebyshev) :
    fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar :=
  thm_M9_from_midpointIdentity hZerosReconstructChebyshev

/-- The reconstructed history returns the same member's own central prime at
that member's own canonical rank. -/
theorem thm_reconstructedPrimeHistory_preservesMemberPrimePlace
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hZerosReconstructChebyshev : PZetaZerosReconstructChebyshev)
    (L : TZetaCanonicalTowerOperator.TCanonicalMemberLocalization
      tower hUniquePrime) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt L.rank = L.place :=
  TZetaCanonicalTowerOperator.prov_place_is_reconstructed_of_midpoint
    (O := tower) (hT1 := hUniquePrime)
    hZerosReconstructChebyshev L

/-! ## 4. Passage → member-sensitive prime passage

This is the exact remaining semantic bridge.  It says that after endpoint
identity, C3 localization and reconstruction of the unique prime history, every
genuine consecutive zero passage keeps its relational identity on the prime
side.

It is deliberately named by meaning rather than "T2". -/

/-- Data-level family of §23 rigidity records, one per genuine passage.

`TPassageRigidities` is a structure carrying the two endpoint values, so this
family lives in `Type`, not in `Prop`.  It is the exact argument type that
`Master/PassageRigidities.lean` consumes; the *semantic* parent obligation is
the `Prop` named `PCanonicalPrimeHistoryPreservesEveryZeroPassage` below, and
`fnRigidityFamilyOfPassagePreservation` builds this family from it.

PARENT_SEMANTIC_THEOREM = PCanonicalPrimeHistoryPreservesEveryZeroPassage -/
abbrev TZeroPassageRigidityFamily
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Type :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    TPassageRigidities
      (fnCentralPrimeOfZetaZero tower hUniquePrime)
      E hEarlier hLater

/-! ## 4 bis. The passage-preservation arrow, decomposed by meaning -/

/-- **Order preservation.**  On every genuine consecutive zero passage, the
central prime of the earlier member is strictly before the central prime of the
later member in the canonical prime history. -/
def PCentralPrimeOrderPreservesZeroPassages
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) <
      fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater)

/-- **Neighbourhood preservation.**  No canonical prime lies strictly between
the central-prime places of two genuine consecutive zero members. -/
def PNoPrimeBetweenCentralPrimesOfConsecutiveZeros
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (q : ℕ),
    Nat.Prime q →
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) < q →
    q < fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater) →
    False

/-- **Nullity preservation.**  If the genuine zero passage is null, then the
two member-attached prime places are the same place in the canonical history.
This is the exact statement that collides with order preservation on a genuine
OFF passage; that collision is the intended terminal contradiction. -/
def PZeroPassageNullityPreservedByCentralPrimePlaces
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PZeroPassageRelationNull E →
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) =
        fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater)

/-- **The canonical prime history preserves every genuine zero passage.**

This is the parent semantic obligation of clause 5-7 of the final
demonstration.  It is a genuine `Prop`, and it is exactly the conjunction of
the three named relations: the endpoint prime places are the member-attached
ones (that is definitional, `fnCentralPrimeOfZetaZero`), they are prime
(already a theorem from unique localization), and the passage keeps its order,
its neighbourhood and its nullity.

Nothing here is called T2 and nothing here is a certificate field. -/
def PCanonicalPrimeHistoryPreservesEveryZeroPassage
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime ∧
    PNoPrimeBetweenCentralPrimesOfConsecutiveZeros tower hUniquePrime ∧
    PZeroPassageNullityPreservedByCentralPrimePlaces tower hUniquePrime

/-- The three semantic passage relations construct the full member-sensitive
passage correspondence.  Prime endpoint identity and primality come from the
unique-prime localization; non-nullity on the prime side is derived from order.

Nothing called T2 is assumed here. -/
noncomputable def fnMemberSensitivePrimePassageCorrespondence
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hOrder : PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime)
    (hNeighbourhood :
      PNoPrimeBetweenCentralPrimesOfConsecutiveZeros tower hUniquePrime)
    (hNullity :
      PZeroPassageNullityPreservedByCentralPrimePlaces tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TPassageRigidities
      (fnCentralPrimeOfZetaZero tower hUniquePrime)
      E hEarlier hLater where
  earlierEndpoint :=
    fnCentralPrimeOfZetaZero tower hUniquePrime
      (tUpperPassageEarlier E hEarlier)
  laterEndpoint :=
    fnCentralPrimeOfZetaZero tower hUniquePrime
      (tUpperPassageLater E hLater)
  earlierEndpoint_eq := rfl
  laterEndpoint_eq := rfl
  earlierIsPrime :=
    thm_centralPrimeOfZetaZero_isPrime tower hUniquePrime
      (tUpperPassageEarlier E hEarlier)
  laterIsPrime :=
    thm_centralPrimeOfZetaZero_isPrime tower hUniquePrime
      (tUpperPassageLater E hLater)
  orderPreserved := fun _ => hOrder E hEarlier hLater
  corridorEmpty := fun q hq hLeft hRight =>
    hNeighbourhood E hEarlier hLater q hq hLeft hRight
  nullityPreserved := hNullity E hEarlier hLater
  nonNullityPreserved := fun _ =>
    Nat.ne_of_lt (hOrder E hEarlier hLater)

/-- The same three semantic theorems yield preservation for every genuine
passage. -/
theorem thm_canonicalPrimeHistory_preservesEveryZeroPassage_of_relations
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hOrder : PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime)
    (hNeighbourhood :
      PNoPrimeBetweenCentralPrimesOfConsecutiveZeros tower hUniquePrime)
    (hNullity :
      PZeroPassageNullityPreservedByCentralPrimePlaces tower hUniquePrime) :
    PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime :=
  ⟨hOrder, hNeighbourhood, hNullity⟩

/-- From the parent `Prop` obligation, rebuild the data-level §23 rigidity
family that `Master/PassageRigidities.lean` consumes.

PARENT_SEMANTIC_THEOREM = PCanonicalPrimeHistoryPreservesEveryZeroPassage -/
noncomputable def fnRigidityFamilyOfPassagePreservation
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime) :
    TZeroPassageRigidityFamily tower hUniquePrime :=
  fun E hEarlier hLater =>
    fnMemberSensitivePrimePassageCorrespondence tower hUniquePrime
      hPassages.1 hPassages.2.1 hPassages.2.2 E hEarlier hLater

/-! ## 5. Preserved passage → successive distinct primes -/

/-- A preserved genuine zero passage lands on two successive canonical primes. -/
theorem thm_preservedZeroPassage_hasSuccessiveCanonicalPrimes
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ rank : ℕ,
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) =
        fnPrimeAtRank rank ∧
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) =
        fnPrimeSuccessor rank := by
  let R :=
    fnRigidityFamilyOfPassagePreservation tower hUniquePrime hPassages
      E hEarlier hLater
  obtain ⟨rank, hEarlierRank, hLaterRank⟩ := R.transition_successive
  refine ⟨rank, ?_, ?_⟩
  · exact R.earlierEndpoint_eq.symm.trans hEarlierRank
  · exact R.laterEndpoint_eq.symm.trans hLaterRank

/-- The corresponding prime edge is non-null. -/
theorem thm_preservedZeroPassage_hasDistinctPrimeEndpoints
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) ≠
      fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater) := by
  let R :=
    fnRigidityFamilyOfPassagePreservation tower hUniquePrime hPassages
      E hEarlier hLater
  intro hEq
  apply R.transported_edge_nonnull
  rw [R.earlierEndpoint_eq, R.laterEndpoint_eq]
  exact hEq

/-! ## 6. Distinct prime edge → same zero passage non-null → positive height gap -/

/-- The same genuine zero passage is non-null, because nullity preservation
would force equality of its already-distinct canonical prime endpoints. -/
theorem thm_preservedZeroPassage_isNonNull
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    PZeroPassageRelationNonNull E := by
  let R :=
    fnRigidityFamilyOfPassagePreservation tower hUniquePrime hPassages
      E hEarlier hLater
  intro hNull
  exact R.transported_edge_nonnull (R.nullityPreserved hNull)

/-- Hence every genuine ordered passage with positive-height endpoints has a
strictly positive height gap. -/
theorem thm_preservedZeroPassage_hasPositiveHeightGap
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < rZeroHeightGap E :=
  (fnRigidityFamilyOfPassagePreservation tower hUniquePrime hPassages
      E hEarlier hLater).zeroHeightGap_positive

/-! ## 7. Genuine OFF → same passage has zero gap and positive gap → contradiction -/

/-- A genuine off-critical upper zero is impossible once the member-sensitive
prime history is proved to preserve every genuine zero passage. -/
theorem thm_offCriticalLineZetaZero_impossible
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime)
    (zOff : TOffCriticalLineUpperZero) :
    False :=
  thm_offPassage_rigidities_contradiction
    (fnCentralPrimeOfZetaZero tower hUniquePrime)
    (fnRigidityFamilyOfPassagePreservation tower hUniquePrime hPassages) zOff

/-! ## 7 bis. Exact localization of the terminal contradiction

Clause 11 of the final semantic demonstration says that a genuine off-critical
zero produces a consecutive same-height passage of gap `0`.  The converse is
proved here: a genuine null passage can exist only if some genuine zero is off
the critical line.  Clause 11 is therefore an exact equivalence, and the whole
residual strength of the chain sits on the *null* — that is, same-height —
passages.

PARENT_SEMANTIC_THEOREM = thm_offCriticalLineZetaZero_impossible -/

/-- A genuine null zero passage carries two distinct members at the same
height, so at least one of them is off the critical line.

PARENT_SEMANTIC_THEOREM = thm_offCriticalLineZetaZero_impossible -/
theorem thm_nullZeroPassage_hasOffCriticalLineMember
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E) :
    PIsOffCriticalLine E.zZeroPassageEarlierMember ∨
      PIsOffCriticalLine E.zZeroPassageLaterMember := by
  by_contra hBoth
  obtain ⟨hEarlierOff, hLaterOff⟩ := not_or.mp hBoth
  have hEarlierCentral :
      rZeroRadialPosition E.zZeroPassageEarlierMember = 1 / 2 :=
    not_not.mp hEarlierOff
  have hLaterCentral :
      rZeroRadialPosition E.zZeroPassageLaterMember = 1 / 2 :=
    not_not.mp hLaterOff
  have hHeight :
      rZeroHeight E.zZeroPassageEarlierMember =
        rZeroHeight E.zZeroPassageLaterMember := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    linarith
  have hRadial :
      rZeroRadialPosition E.zZeroPassageEarlierMember =
        rZeroRadialPosition E.zZeroPassageLaterMember := by
    rw [hEarlierCentral, hLaterCentral]
  have hSame :
      E.zZeroPassageEarlierMember = E.zZeroPassageLaterMember :=
    thm_zeroMember_eq_of_height_eq_and_radialPosition_eq hHeight hRadial
  have hPrecedes := E.hConsecutive.1
  rw [hSame] at hPrecedes
  exact thm_zeroMemberPrecedes_irreflexive _ hPrecedes

/-- A genuine null passage with positive endpoint heights yields a genuine
off-critical **upper** zero, the exact object clause 11 consumes.

PARENT_SEMANTIC_THEOREM = thm_offCriticalLineZetaZero_impossible -/
theorem thm_nullZeroPassage_hasOffCriticalLineUpperZero
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hNull : PZeroPassageRelationNull E) :
    Nonempty TOffCriticalLineUpperZero := by
  rcases thm_nullZeroPassage_hasOffCriticalLineMember E hNull with hOff | hOff
  · exact ⟨⟨tUpperPassageEarlier E hEarlier, hOff⟩⟩
  · exact ⟨⟨tUpperPassageLater E hLater, hOff⟩⟩

/-- **Clause 11 is an exact equivalence.**  A genuine null zero passage exists
if and only if a genuine off-critical upper zero exists.

PARENT_SEMANTIC_THEOREM = thm_offCriticalLineZetaZero_impossible -/
theorem thm_nullZeroPassage_exists_iff_offCriticalLineUpperZero_exists :
    (∃ E : TZeroPassage,
        0 < rZeroHeight E.zZeroPassageEarlierMember ∧
          0 < rZeroHeight E.zZeroPassageLaterMember ∧
          PZeroPassageRelationNull E) ↔
      Nonempty TOffCriticalLineUpperZero := by
  constructor
  · rintro ⟨E, hEarlier, hLater, hNull⟩
    exact thm_nullZeroPassage_hasOffCriticalLineUpperZero E hEarlier hLater hNull
  · rintro ⟨zOff⟩
    obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
        _hGapZero, hNull⟩ :=
      thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOff
    obtain ⟨hEarlierPositive, hLaterPositive⟩ :=
      offPassage_endpoints_positive' zOff E hEarlierFiber hLaterFiber
    exact ⟨E, hEarlierPositive, hLaterPositive, hNull⟩

/-! ### The minimal residual obligation

Order preservation is only *used* on null passages.  Isolating that restriction
shows exactly where the residual strength of the chain sits: neighbourhood
preservation and order preservation on non-null passages are not needed for the
terminal contradiction. -/

/-- **Order preservation restricted to null passages.**  On a genuine passage
of height gap `0` the two member-attached central primes are strictly ordered.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
def PCentralPrimeOrderOnNullZeroPassages
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PZeroPassageRelationNull E →
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) <
      fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater)

/-- Full order preservation restricts to the null passages.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_centralPrimeOrder_restrictsToNullPassages
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hOrder : PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime) :
    PCentralPrimeOrderOnNullZeroPassages tower hUniquePrime :=
  fun E hEarlier hLater _ => hOrder E hEarlier hLater

/-- **Sharpened terminal composition.**  `RiemannHypothesis` already follows
from order preservation *on null passages only*, together with nullity
preservation.  Neighbourhood preservation and order preservation on non-null
passages are not consumed.

This does not weaken anything: it is the exact minimal subset of the three
semantic relations that the OFF contradiction actually uses, and
`thm_riemannHypothesis_of_primeHistoryPassageRelations` still holds through
`thm_centralPrimeOrder_restrictsToNullPassages`.

PARENT_SEMANTIC_THEOREM = thm_riemannHypothesis_of_primeHistoryPassageRelations -/
theorem thm_riemannHypothesis_of_nullPassageOrder_and_nullity
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hOrderOnNull :
      PCentralPrimeOrderOnNullZeroPassages tower hUniquePrime)
    (hNullity :
      PZeroPassageNullityPreservedByCentralPrimePlaces tower hUniquePrime) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine ?_
  intro zZero
  by_contra hOff
  obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      _hGapZero, hNull⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage
      ⟨zZero, hOff⟩
  obtain ⟨hEarlierPositive, hLaterPositive⟩ :=
    offPassage_endpoints_positive' ⟨zZero, hOff⟩ E hEarlierFiber hLaterFiber
  have hLt := hOrderOnNull E hEarlierPositive hLaterPositive hNull
  have hEq := hNullity E hEarlierPositive hLaterPositive hNull
  omega

/-! ### What order preservation forces on the canonical contacts

Order preservation is a statement about the two *prime* places.  Because each
place is the unique prime of its own terminal cell, it immediately forces a
purely geometric constraint on the canonical output: the right contact must
strictly increase along every genuine passage.  This is the first exact
requirement the still-to-be-produced canonical operator has to meet. -/

/-- **Order preservation forces the terminal contact to increase.**

If the later member's right contact did not exceed the earlier member's, the
later member's central prime would already lie in the earlier member's own
terminal cell, and unique localization would identify the two places —
contradicting the strict order.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hLt :
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) <
        fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater)) :
    tower.contactPlus (tUpperPassageEarlier E hEarlier) <
      tower.contactPlus (tUpperPassageLater E hLater) := by
  by_contra hNotLt
  push_neg at hNotLt
  obtain ⟨_, hEarlierLeft, _⟩ :=
    TZetaCanonicalTowerOperator.c3_spec (O := tower) hUniquePrime
      (tUpperPassageEarlier E hEarlier)
  obtain ⟨hLaterPrime, _, hLaterRight⟩ :=
    TZetaCanonicalTowerOperator.c3_spec (O := tower) hUniquePrime
      (tUpperPassageLater E hLater)
  have hCast :
      ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) : ℕ) : ℝ) <
        ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) : ℕ) : ℝ) := by
    exact_mod_cast hLt
  have hInCellLeft :
      tower.contactMinus (tUpperPassageEarlier E hEarlier) <
        ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) : ℕ) : ℝ) :=
    lt_trans hEarlierLeft hCast
  have hInCellRight :
      ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) : ℕ) : ℝ) ≤
        tower.contactPlus (tUpperPassageEarlier E hEarlier) :=
    le_trans hLaterRight hNotLt
  have hSame :
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) =
        fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) :=
    TZetaCanonicalTowerOperator.prime_in_cell_eq_c3 (O := tower)
      hUniquePrime (tUpperPassageEarlier E hEarlier)
      hLaterPrime hInCellLeft hInCellRight
  omega

/-- Order preservation therefore forces the whole canonical contact sequence to
increase along every genuine passage.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_centralPrimeOrder_forces_contactPlus_strictOrder
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hOrder : PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    tower.contactPlus (tUpperPassageEarlier E hEarlier) <
      tower.contactPlus (tUpperPassageLater E hLater) :=
  thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder tower hUniquePrime
    E hEarlier hLater (hOrder E hEarlier hLater)

/-! ### A height-only canonical output cannot exist

The canonical output is a function of the whole member, not of its height.
The following theorem makes that mandatory rather than stylistic: an operator
whose entry address and span depend on the height alone provably contradicts
order preservation, because on a same-height passage the *earlier* member (the
one with the smaller radial position) has the *larger* tangential phase and
therefore the larger right contact. -/

/-- An operator whose discrete coordinates depend only on the member's height.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
def PHeightOnlyCanonicalOutput (tower : TZetaTowerOutputFamily) : Prop :=
  ∀ zLeft zRight : TUpperNonTrivialZetaZero,
    rZeroHeight zLeft.1 = rZeroHeight zRight.1 →
      tower.kappa zLeft = tower.kappa zRight ∧
        tower.span zLeft = tower.span zRight

/-- On a null passage the earlier member has the strictly larger tangential
phase, because it has the same height and a strictly smaller radial position.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_nullZeroPassage_earlierPhase_gt
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rTowerPhase (tUpperPassageLater E hLater) <
      rTowerPhase (tUpperPassageEarlier E hEarlier) := by
  have hHeight :
      rZeroHeight E.zZeroPassageEarlierMember =
        rZeroHeight E.zZeroPassageLaterMember := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    linarith
  have hRadial :
      rZeroRadialPosition E.zZeroPassageEarlierMember <
        rZeroRadialPosition E.zZeroPassageLaterMember := by
    rcases (thm_zeroMemberPrecedes_iff_height_radial_lex _ _).mp
      E.hConsecutive.1 with hHeightLt | ⟨_, hRadialLt⟩
    · exact absurd hHeight (ne_of_lt hHeightLt)
    · exact hRadialLt
  have hEarlierRadial :
      0 < rZeroRadialPosition E.zZeroPassageEarlierMember :=
    thm_towerRadialPosition_positive (tUpperPassageEarlier E hEarlier)
  have hLaterRadial :
      0 < rZeroRadialPosition E.zZeroPassageLaterMember :=
    thm_towerRadialPosition_positive (tUpperPassageLater E hLater)
  have hQuotient :
      rZeroHeight E.zZeroPassageLaterMember /
          rZeroRadialPosition E.zZeroPassageLaterMember <
        rZeroHeight E.zZeroPassageEarlierMember /
          rZeroRadialPosition E.zZeroPassageEarlierMember := by
    rw [hHeight]
    gcongr
  show Real.arctan _ < Real.arctan _
  exact Real.arctan_lt_arctan_iff.mpr hQuotient

/-- **A height-only canonical output cannot satisfy order preservation on the
passages where the chain actually needs it.**

The hypotheses are exactly the OFF configuration: a genuine null passage exists
precisely when a genuine off-critical zero exists
(`thm_nullZeroPassage_exists_iff_offCriticalLineUpperZero_exists`), and that is
the only place where order preservation is consumed
(`thm_riemannHypothesis_of_nullPassageOrder_and_nullity`).

Together with `thm_riemannHypothesis_of_nullPassageOrder_and_nullity` this
pins the shape of the still-missing canonical operator: its entry address must
genuinely depend on the member's radial position, in exactly the way that makes
the right contact increase along the member-sensitive order.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_heightOnlyCanonicalOutput_violates_nullPassageOrder
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hHeightOnly : PHeightOnlyCanonicalOutput tower)
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hOrderOnNull :
      PCentralPrimeOrderOnNullZeroPassages tower hUniquePrime) :
    False := by
  set zE := tUpperPassageEarlier E hEarlier with hzE
  set zL := tUpperPassageLater E hLater with hzL
  have hHeight : rZeroHeight zE.1 = rZeroHeight zL.1 := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    show rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight E.zZeroPassageLaterMember
    linarith
  obtain ⟨hKappa, hSpan⟩ := hHeightOnly zE zL hHeight
  have hPhase : rTowerPhase zL < rTowerPhase zE :=
    thm_nullZeroPassage_earlierPhase_gt E hNull hEarlier hLater
  have hHeightPos : 0 < rZeroHeight zL.1 := by rw [← hHeight]; exact hEarlier
  have hContact : tower.contactPlus zL < tower.contactPlus zE := by
    rw [TZetaCanonicalTowerOperator.contactPlus_eq_incidence,
      TZetaCanonicalTowerOperator.contactPlus_eq_incidence]
    apply Real.exp_lt_exp.mpr
    show (rTowerPhase zL + ((tower.kappa zL + (tower.span zL : ℤ) : ℤ) : ℝ)
        * Real.pi) / rZeroHeight zL.1 <
      (rTowerPhase zE + ((tower.kappa zE + (tower.span zE : ℤ) : ℤ) : ℝ)
        * Real.pi) / rZeroHeight zE.1
    rw [hKappa, hSpan, ← hHeight]
    gcongr
  have hStrict :=
    thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder tower
      hUniquePrime E hEarlier hLater
      (hOrderOnNull E hEarlier hLater hNull)
  rw [← hzE, ← hzL] at hStrict
  linarith

/-! ### A sufficient condition: the entry contact only has to move forward

The necessary direction above says the terminal contact must strictly increase.
The sufficient direction is cheaper than it looks: only the *entry* contact has
to be non-decreasing.  Together with the fact that the two member-attached
places are different, that already gives order preservation.

This turns clause 6 into a single inequation on the canonical output plus a
distinctness statement, with no prime-side quantifier left. -/

/-- **Entry contacts that do not move backwards already order the places.**

If the later member's entry contact is at least the earlier member's, the two
central primes are ordered non-strictly: otherwise the later place would sit
inside the earlier member's own terminal cell and unique localization would
identify them.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_monotoneContactMinus_forces_centralPrime_monotone
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hMinus :
      tower.contactMinus (tUpperPassageEarlier E hEarlier) ≤
        tower.contactMinus (tUpperPassageLater E hLater)) :
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) ≤
      fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater) := by
  by_contra hNotLe
  push_neg at hNotLe
  obtain ⟨_, _, hEarlierRight⟩ :=
    TZetaCanonicalTowerOperator.c3_spec (O := tower) hUniquePrime
      (tUpperPassageEarlier E hEarlier)
  obtain ⟨hLaterPrime, hLaterLeft, _⟩ :=
    TZetaCanonicalTowerOperator.c3_spec (O := tower) hUniquePrime
      (tUpperPassageLater E hLater)
  have hCast :
      ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) : ℕ) : ℝ) <
        ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) : ℕ) : ℝ) := by
    exact_mod_cast hNotLe
  have hInCellLeft :
      tower.contactMinus (tUpperPassageEarlier E hEarlier) <
        ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) : ℕ) : ℝ) :=
    lt_of_le_of_lt hMinus hLaterLeft
  have hInCellRight :
      ((fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) : ℕ) : ℝ) ≤
        tower.contactPlus (tUpperPassageEarlier E hEarlier) :=
    le_trans (le_of_lt hCast) hEarlierRight
  have hSame :
      fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageLater E hLater) =
        fnCentralPrimeOfZetaZero tower hUniquePrime
          (tUpperPassageEarlier E hEarlier) :=
    TZetaCanonicalTowerOperator.prime_in_cell_eq_c3 (O := tower)
      hUniquePrime (tUpperPassageEarlier E hEarlier)
      hLaterPrime hInCellLeft hInCellRight
  omega

/-- **The canonical entry contact never moves backwards.**

A purely geometric statement about the canonical output: no prime, no count, no
`psi`, no `C3`.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
def PCanonicalEntryContactMonotone (tower : TZetaTowerOutputFamily) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    tower.contactMinus (tUpperPassageEarlier E hEarlier) ≤
      tower.contactMinus (tUpperPassageLater E hLater)

/-- **The two member-attached places of a genuine passage are different.**

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
def PCentralPrimePlacesDistinctOnPassages
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageEarlier E hEarlier) ≠
      fnCentralPrimeOfZetaZero tower hUniquePrime
        (tUpperPassageLater E hLater)

/-- **Order preservation, reduced.**

`PCentralPrimeOrderPreservesZeroPassages` follows from a monotone canonical
entry contact plus distinctness of the two attached places.  Neither ingredient
mentions the order of the prime places, so this is a genuine reduction of
clause 6 and not a restatement.

PARENT_SEMANTIC_THEOREM = PCentralPrimeOrderPreservesZeroPassages -/
theorem thm_centralPrimeOrder_of_entryContactMonotone_and_placesDistinct
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hMonotone : PCanonicalEntryContactMonotone tower)
    (hDistinct : PCentralPrimePlacesDistinctOnPassages tower hUniquePrime) :
    PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime := by
  intro E hEarlier hLater
  have hLe :=
    thm_monotoneContactMinus_forces_centralPrime_monotone tower hUniquePrime
      E hEarlier hLater (hMonotone E hEarlier hLater)
  exact lt_of_le_of_ne hLe (hDistinct E hEarlier hLater)

/-- **Audit composition through a sufficient reduced order condition.**

This theorem is retained only as an auxiliary implication.  Contact monotonicity
and place distinctness are not steps of the terminal semantic proof and do not
replace member-sensitive preservation of the genuine zero passage.

ROLE = AUXILIARY / NOT_TERMINAL_ROUTE
PARENT_SEMANTIC_THEOREM = thm_riemannHypothesis_of_primeHistoryPassageRelations -/
theorem thm_riemannHypothesis_of_entryContactMonotone_placesDistinct_nullity
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hMonotone : PCanonicalEntryContactMonotone tower)
    (hDistinct : PCentralPrimePlacesDistinctOnPassages tower hUniquePrime)
    (hNullity :
      PZeroPassageNullityPreservedByCentralPrimePlaces tower hUniquePrime) :
    RiemannHypothesis :=
  thm_riemannHypothesis_of_nullPassageOrder_and_nullity tower hUniquePrime
    (thm_centralPrimeOrder_restrictsToNullPassages tower hUniquePrime
      (thm_centralPrimeOrder_of_entryContactMonotone_and_placesDistinct
        tower hUniquePrime hMonotone hDistinct))
    hNullity

/-! ## 7 ter. Three-zero rigidity — foundation of the terminal RH route

The terminal semantic proof requires the genuine consecutive triple and both
adjacent gaps around its middle member.  This section establishes the shared
middle-member identity; `Master/TripleEventGrammar.lean` carries the two prime
edges simultaneously.

ROLE = TERMINAL_STRUCTURAL_FOUNDATION
REQUIRED_FOR_FINAL_RH = true

When three consecutive zeros are nevertheless considered, the middle member is
stored once, so deterministic data attached to it agree from both passage views. -/

/-- **Auxiliary rigidity:** the middle zero of a three-zero composition has one
canonical state.  No side-dependent redefinition of kappa, span, phase,
contacts or C3 is possible.  This theorem is not consumed by the terminal RH
composition. -/
theorem thm_threeConsecutiveZeros_middleCanonicalState_shared
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (three : TThreeConsecutiveZeros)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero) :
    let hLeft :
        0 <
          rZeroHeight
            (tZeroEarlierPassage three).zZeroPassageLaterMember := by
      simpa [tZeroEarlierPassage] using hMiddle
    let hRight :
        0 <
          rZeroHeight
            (tZeroLaterPassage three).zZeroPassageEarlierMember := by
      simpa [tZeroLaterPassage] using hMiddle
    let zFromLeft :=
      tUpperPassageLater (tZeroEarlierPassage three) hLeft
    let zFromRight :=
      tUpperPassageEarlier (tZeroLaterPassage three) hRight
    tower.kappa zFromLeft = tower.kappa zFromRight ∧
      tower.span zFromLeft = tower.span zFromRight ∧
      tower.phase zFromLeft = tower.phase zFromRight ∧
      tower.contactMinus zFromLeft = tower.contactMinus zFromRight ∧
      tower.contactPlus zFromLeft = tower.contactPlus zFromRight ∧
      fnCentralPrimeOfZetaZero tower hUniquePrime zFromLeft =
        fnCentralPrimeOfZetaZero tower hUniquePrime zFromRight := by
  dsimp only
  have hUpperEq :
      tUpperPassageLater (tZeroEarlierPassage three)
          (by simpa [tZeroEarlierPassage] using hMiddle) =
        tUpperPassageEarlier (tZeroLaterPassage three)
          (by simpa [tZeroLaterPassage] using hMiddle) := by
    apply Subtype.ext
    rfl
  exact
    ⟨congrArg tower.kappa hUpperEq,
      congrArg tower.span hUpperEq,
      congrArg (fun z => tower.phase z) hUpperEq,
      congrArg (fun z => tower.contactMinus z) hUpperEq,
      congrArg (fun z => tower.contactPlus z) hUpperEq,
      congrArg (fnCentralPrimeOfZetaZero tower hUniquePrime) hUpperEq⟩

/-! ## 8. Legacy pairwise projection of the terminal triple contract

The declarations below remain valid projections for either edge of a triple.
They are not by themselves the active terminal unit, which is represented by
`TTripleEventGrammar`.

Each projection consumes one edge of the active triple grammar.  Terminal
closure additionally requires the simultaneous two-edge object, the shared
middle member, non-fusion of the occurrences, and insertion of the OFF edge
into a genuine consecutive triple.

-/

/-! ## 8. No OFF → RiemannHypothesis -/

/-- Terminal semantic composition.

There is no candidate window, no reference anchoring, no synthetic OFF and no
stored T1/T2 certificate in this theorem.  Its sole scientific boundary is the
still-to-be-produced theorem that the canonical prime history preserves every
genuine zero passage. -/
theorem thm_riemannHypothesis_of_semanticPassagePreservation
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hPassages :
      PCanonicalPrimeHistoryPreservesEveryZeroPassage tower hUniquePrime) :
    RiemannHypothesis :=
  riemannHypothesis_of_rigidities
    (fnCentralPrimeOfZetaZero tower hUniquePrime)
    (fnRigidityFamilyOfPassagePreservation tower hUniquePrime hPassages)

/-- Decomposition helper for the single semantic passage-preservation arrow.
The separate Lean predicates for order, neighbourhood and nullity are an
internal factorization of member-sensitive preservation of the same genuine
passage; they are not three additional semantic premises. -/
theorem thm_riemannHypothesis_of_primeHistoryPassageRelations
    (tower : TZetaTowerOutputFamily)
    (hUniquePrime : PEveryTerminalCellHasUniqueCanonicalPrime tower)
    (hOrder : PCentralPrimeOrderPreservesZeroPassages tower hUniquePrime)
    (hNeighbourhood :
      PNoPrimeBetweenCentralPrimesOfConsecutiveZeros tower hUniquePrime)
    (hNullity :
      PZeroPassageNullityPreservedByCentralPrimePlaces tower hUniquePrime) :
    RiemannHypothesis :=
  thm_riemannHypothesis_of_semanticPassagePreservation
    tower hUniquePrime
    (thm_canonicalPrimeHistory_preservesEveryZeroPassage_of_relations
      tower hUniquePrime hOrder hNeighbourhood hNullity)

/-! Surface audit with scientific names. -/

#check TZetaTowerOutputFamily
#check PEveryTerminalCellHasUniqueCanonicalPrime
#check fnCentralPrimeOfZetaZero
#check PZetaZerosReconstructChebyshev
#check thm_zetaZeros_reconstructCanonicalPrimeHistory
#check PCentralPrimeOrderPreservesZeroPassages
#check PNoPrimeBetweenCentralPrimesOfConsecutiveZeros
#check PZeroPassageNullityPreservedByCentralPrimePlaces
#check fnMemberSensitivePrimePassageCorrespondence
#check fnRigidityFamilyOfPassagePreservation
#check PCanonicalPrimeHistoryPreservesEveryZeroPassage
#check thm_preservedZeroPassage_hasSuccessiveCanonicalPrimes
#check thm_preservedZeroPassage_hasPositiveHeightGap
#check thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder
#check thm_centralPrimeOrder_forces_contactPlus_strictOrder
#check PHeightOnlyCanonicalOutput
#check thm_heightOnlyCanonicalOutput_violates_nullPassageOrder
#check thm_threeConsecutiveZeros_middleCanonicalState_shared
#check thm_monotoneContactMinus_forces_centralPrime_monotone
#check thm_centralPrimeOrder_of_entryContactMonotone_and_placesDistinct
#check thm_riemannHypothesis_of_entryContactMonotone_placesDistinct_nullity
#check thm_nullZeroPassage_hasOffCriticalLineMember
#check thm_nullZeroPassage_exists_iff_offCriticalLineUpperZero_exists
#check thm_riemannHypothesis_of_nullPassageOrder_and_nullity
#check thm_offCriticalLineZetaZero_impossible
#check thm_riemannHypothesis_of_semanticPassagePreservation
#check thm_riemannHypothesis_of_primeHistoryPassageRelations

end RHV2Fresh
