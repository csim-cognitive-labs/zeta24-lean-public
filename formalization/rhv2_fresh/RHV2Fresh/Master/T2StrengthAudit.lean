/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.PassageRigidities
import RHV2Fresh.Master.Closure

/-!
# RHV2 Fresh — logical-strength audit of the decomposed T2

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

`Master/Closure.lean` proved that the old bundled T2 predicate is exactly
RH-strength.  `Master/PassageRigidities.lean` replaced it by separate
rigidities.  This module measures, in the kernel, the strength of each piece,
so that the architecture cannot silently reintroduce an RH-strength premise.

The result is a precise localization:

* **nullity preservation alone is vacuous** — inhabited by a constant image,
  with no consequence for zeta (`thm_nullityRigidity_alone_is_vacuous`);

* **the empty corridor alone is vacuous** — same constant witness;

* **order preservation alone does not close the OFF passage** — the OFF passage
  is null, and order preservation says nothing about a null passage's prime
  places (`thm_orderRigidity_alone_does_not_close_offPassage`);

* **order + nullity together are RH-strength**
  (`thm_orderAndNullity_imply_riemannHypothesis`).

So the RH strength of T2 is not an artifact of the old bundling: it is intrinsic
to the master's §23, which asserts both order preservation and nullity
preservation of the same passage.  The architectural consequence is stated in
`thm_decomposedT2_still_RHStrength_so_must_be_derived`: T2 may never be
*assumed*; it has to be *derived* from I1, T1 and M9.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-! ## 1. The individually vacuous rigidities

The constant image `fun _ => 2` satisfies nullity preservation and the empty
corridor for every passage, with no hypothesis on zeta whatsoever.  Hence
neither rigidity carries any RH strength on its own. -/

/-- Nullity preservation alone is satisfiable by a constant member image. -/
theorem thm_nullityRigidity_alone_is_vacuous :
    ∃ c3 : TMemberPrimeImage,
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        PZeroPassageRelationNull E →
          c3 (tUpperPassageEarlier E hEarlier) =
            c3 (tUpperPassageLater E hLater) :=
  ⟨fun _ => 2, fun _ _ _ _ => rfl⟩

/-- The empty-corridor rigidity alone is satisfiable by the same constant
image: there is no prime strictly between `2` and `2`. -/
theorem thm_corridorRigidity_alone_is_vacuous :
    ∃ c3 : TMemberPrimeImage,
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
        (q : ℕ), Nat.Prime q →
          c3 (tUpperPassageEarlier E hEarlier) < q →
          q < c3 (tUpperPassageLater E hLater) → False := by
  refine ⟨fun _ => 2, ?_⟩
  intro _ _ _ q _ hLeft hRight
  dsimp only at hLeft hRight
  omega

/-- Presence (primality of both places) alone is likewise satisfiable by the
constant image. -/
theorem thm_presenceRigidity_alone_is_vacuous :
    ∃ c3 : TMemberPrimeImage,
      ∀ z : TUpperNonTrivialZetaZero, Nat.Prime (c3 z) :=
  ⟨fun _ => 2, fun _ => Nat.prime_two⟩

/-! ## 2. Order preservation alone does not close the OFF passage

The OFF passage produced by `Zero/FiberOrder.lean` is a *null* passage: its two
endpoints share a height.  Order preservation constrains the prime places of
such a passage only through the zero-side strict order, which the OFF passage
does satisfy; it yields `p < q`, which is consistent.  The following theorem
records exactly that: from order preservation one obtains a strict inequality
and nothing contradictory. -/

/-- On the OFF passage, order preservation yields a consistent strict
inequality: no contradiction is available from it alone. -/
theorem thm_orderRigidity_alone_does_not_close_offPassage
    (c3 : TMemberPrimeImage)
    (hOrder :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        PZeroMemberPrecedes
            E.zZeroPassageEarlierMember E.zZeroPassageLaterMember →
          c3 (tUpperPassageEarlier E hEarlier) <
            c3 (tUpperPassageLater E hLater))
    (zOffUpper : TOffCriticalLineUpperZero) :
    ∃ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      PZeroPassageRelationNull E ∧
        c3 (tUpperPassageEarlier E hEarlier) <
          c3 (tUpperPassageLater E hLater) := by
  obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      hGapZero, _hNull⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOffUpper
  obtain ⟨hEarlierPositive, hLaterPositive⟩ :=
    offPassage_endpoints_positive' zOffUpper E hEarlierFiber hLaterFiber
  exact ⟨E, hEarlierPositive, hLaterPositive, hGapZero,
    hOrder E hEarlierPositive hLaterPositive E.hConsecutive.1⟩

/-! ## 3. Order and nullity together are RH-strength -/

/-- The two rigidities that actually collide.  Together they already produce
`RiemannHypothesis`, without presence, corridor or non-nullity. -/
theorem thm_orderAndNullity_imply_riemannHypothesis
    (c3 : TMemberPrimeImage)
    (hOrder :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        PZeroMemberPrecedes
            E.zZeroPassageEarlierMember E.zZeroPassageLaterMember →
          c3 (tUpperPassageEarlier E hEarlier) <
            c3 (tUpperPassageLater E hLater))
    (hNullity :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        PZeroPassageRelationNull E →
          c3 (tUpperPassageEarlier E hEarlier) =
            c3 (tUpperPassageLater E hLater)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine ?_
  intro zZero
  by_contra hOffPoint
  obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      hGapZero, _hNull⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage
      ⟨zZero, hOffPoint⟩
  obtain ⟨hEarlierPositive, hLaterPositive⟩ :=
    offPassage_endpoints_positive' ⟨zZero, hOffPoint⟩ E hEarlierFiber hLaterFiber
  have hStrict :=
    hOrder E hEarlierPositive hLaterPositive E.hConsecutive.1
  have hEqual := hNullity E hEarlierPositive hLaterPositive hGapZero
  omega

/-- The full decomposed T2 is therefore still RH-strength, since it contains
both colliding rigidities. -/
theorem thm_decomposedT2_implies_riemannHypothesis
    (c3 : TMemberPrimeImage)
    (hRigidities :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        TPassageRigidities c3 E hEarlier hLater) :
    RiemannHypothesis :=
  riemannHypothesis_of_rigidities c3 hRigidities

/-- **Architectural verdict.**

The RH strength of T2 is intrinsic to the master's §23, not an artifact of the
old bundled predicate: any faithful transcription contains both order
preservation and nullity preservation, and those two alone give RH.

Hence the correct architecture is *not* a weaker T2 predicate.  It is that T2
must never appear as a hypothesis: the rigidity object must be **produced** by
the I1 -> T1 -> M9 chain.  Formally, the honest target is a term of type

    (E : TZeroPassage) -> (hEarlier) -> (hLater) -> TPassageRigidities c3 E _ _

built from `canonicalC3OfState`, not taken as an argument.

This theorem records the audit conclusion as an implication that is true, so
that no later refactoring can claim to have produced a "weaker" T2 that still
faithfully transcribes §23. -/
theorem thm_decomposedT2_still_RHStrength_so_must_be_derived
    (c3 : TMemberPrimeImage) :
    (∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        TPassageRigidities c3 E hEarlier hLater) →
      RiemannHypothesis :=
  thm_decomposedT2_implies_riemannHypothesis c3

/-! ## 4. The decomposition is not a strengthening

The old bundled predicate implies every new rigidity, so replacing it loses
nothing that the previous transcription actually had. -/

/-- The old bundled predicate produces the new rigidity object.  The
decomposition is therefore a faithful refactoring, not a strengthening. -/
noncomputable def rigiditiesOfBundledCorrespondence
    (c3 : TMemberPrimeImage)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hBundled :
      PPassagePrimeEventCorrespondence E
        (c3 (tUpperPassageEarlier E hEarlier))
        (c3 (tUpperPassageLater E hLater))) :
    TPassageRigidities c3 E hEarlier hLater where
  earlierEndpoint := c3 (tUpperPassageEarlier E hEarlier)
  laterEndpoint := c3 (tUpperPassageLater E hLater)
  earlierEndpoint_eq := rfl
  laterEndpoint_eq := rfl
  earlierIsPrime := hBundled.1
  laterIsPrime := hBundled.2.1
  orderPreserved := fun _ => hBundled.2.2.1
  corridorEmpty := fun q hq hLeft hRight =>
    hBundled.2.2.2.1 ⟨q, hq, hLeft, hRight⟩
  nullityPreserved := fun hNull => hBundled.2.2.2.2.mp hNull
  nonNullityPreserved := fun hNonNull hEq =>
    hNonNull (hBundled.2.2.2.2.mpr hEq)

/-! Surface audit. -/

#check thm_nullityRigidity_alone_is_vacuous
#check thm_corridorRigidity_alone_is_vacuous
#check thm_presenceRigidity_alone_is_vacuous
#check thm_orderRigidity_alone_does_not_close_offPassage
#check thm_orderAndNullity_imply_riemannHypothesis
#check thm_decomposedT2_still_RHStrength_so_must_be_derived
#check rigiditiesOfBundledCorrespondence

end RHV2Fresh
