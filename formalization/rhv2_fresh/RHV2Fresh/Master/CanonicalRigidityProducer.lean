/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalStateProducer
import RHV2Fresh.Master.MemberLocalization

/-!
# RHV2 master — grounding `TPassageRigidities` in a `TCanonicalStateProducer`

ACTIVE_ROUTE — closes the one remaining joint of the V3 terminal chain.

`Master/PassageRigidities.lean` proves the terminal theorem
`riemannHypothesis_of_rigidities` from an arbitrary member-attached prime image
`c3 : TMemberPrimeImage` together with a supply of `TPassageRigidities c3 E
hEarlier hLater` for every passage.  `Master/CanonicalStateProducer.lean`
produces a genuine such `c3` from any `TCanonicalStateProducer` together with a
proof of `PT1`, and it already isolates order rigidity (`PC3Increasing`) as a
named property of the producer.

This module supplies the missing bridge:

* **Block 1** — the localization objects of `Master/MemberLocalization.lean`
  (`TMemberLocalization`, `TZeroPassageLocalization`), built directly from a
  producer's own state and the same passage, with the object identities the
  masters require: the same `z`, the same `E`, never a reconstructed pair.
* **Block 2** — the two remaining producer requirements, `PCorridorEmpty` and
  `PNullityPreserved`, stated as explicit named properties of the producer.
  Together with the already-existing `PC3Increasing` these are the ONLY new
  hypotheses this module introduces, and they are exactly the still-open
  mathematics of §23.
* **Block 3** — `rigidities`, the producer of `TPassageRigidities` from the
  three named requirements, and the terminal corollary
  `riemannHypothesis_of_requirements`.
* **Block 4** — audit theorems making explicit what the three requirements,
  taken together, already force: a null passage becomes impossible, and every
  passage's two endpoints are canonically successive primes.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

noncomputable section

namespace TCanonicalStateProducer

variable (P : TCanonicalStateProducer)

/-! ## Block 1 — localization bridge -/

/-- The member's own localization: the same member `z`, the same state
`P.state z`, and the same T1 proof `h z`.  No reconstruction. -/
def localization (h : P.PT1) (z : TUpperNonTrivialZetaZero) : TMemberLocalization :=
  ⟨z, P.state z, h z⟩

/-- The localization is really of `z` itself. -/
theorem localization_member (h : P.PT1) (z : TUpperNonTrivialZetaZero) :
    (P.localization h z).member = z := rfl

/-- The localization's place is the producer's own `c3` at `z`. -/
theorem localization_c3 (h : P.PT1) (z : TUpperNonTrivialZetaZero) :
    (P.localization h z).c3 = P.c3 h z := rfl

/-- The localization's rank is the producer's own `c3Rank` at `z`. -/
theorem localization_c3Rank (h : P.PT1) (z : TUpperNonTrivialZetaZero) :
    (P.localization h z).c3Rank = P.c3Rank h z := rfl

/-- The passage localization of a passage `E`: the localizations of `E`'s own
two endpoint members, never of a reconstructed pair. `earlier_is_endpoint` and
`later_is_endpoint` discharge by `rfl` because `localization` reports its own
argument as `.member` (`localization_member`). -/
def passageLocalization (h : P.PT1) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TZeroPassageLocalization where
  passage := E
  earlierPositive := hEarlier
  laterPositive := hLater
  earlier := P.localization h (tUpperPassageEarlier E hEarlier)
  later := P.localization h (tUpperPassageLater E hLater)
  earlier_is_endpoint := rfl
  later_is_endpoint := rfl

/-- The passage identity is preserved: the localization is of `E` itself. -/
theorem passageLocalization_passage (h : P.PT1) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    (P.passageLocalization h E hEarlier hLater).passage = E := rfl

/-! ## Block 2 — the named producer requirements

These, together with the already-existing `PC3Increasing`, are the ONLY new
hypotheses in this module.  All three are genuinely open properties of an
arbitrary producer: nothing below proves any of them. -/

/-- **Neighbourhood / corridor emptiness**, as a property of the producer: no
prime lies strictly between the two endpoint images of any passage. -/
def PCorridorEmpty (h : P.PT1) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (q : ℕ), Nat.Prime q →
      P.c3 h (tUpperPassageEarlier E hEarlier) < q →
      q < P.c3 h (tUpperPassageLater E hLater) → False

/-- **Nullity preservation**, as a property of the producer: a zero-height-null
passage forces equal endpoint images. -/
def PNullityPreserved (h : P.PT1) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PZeroPassageRelationNull E →
      P.c3 h (tUpperPassageEarlier E hEarlier) = P.c3 h (tUpperPassageLater E hLater)

/-! ## Block 3 — the producer of rigidities -/

/-- **The bridge.**  Given the three named producer requirements, every
passage carries a full `TPassageRigidities` object for the producer's own
`c3`.  `nonNullityPreserved` is derived from `hOrd` and the passage's own
zero-side strict order alone — it is never assumed. -/
def rigidities (h : P.PT1) (hOrd : P.PC3Increasing h) (hCor : P.PCorridorEmpty h)
    (hNull : P.PNullityPreserved h) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TPassageRigidities (P.c3 h) E hEarlier hLater where
  earlierEndpoint := P.c3 h (tUpperPassageEarlier E hEarlier)
  laterEndpoint := P.c3 h (tUpperPassageLater E hLater)
  earlierEndpoint_eq := rfl
  laterEndpoint_eq := rfl
  earlierIsPrime := P.c3_prime h _
  laterIsPrime := P.c3_prime h _
  orderPreserved :=
    hOrd (tUpperPassageEarlier E hEarlier) (tUpperPassageLater E hLater)
  corridorEmpty := hCor E hEarlier hLater
  nullityPreserved := hNull E hEarlier hLater
  nonNullityPreserved := fun _ =>
    Nat.ne_of_lt
      (hOrd (tUpperPassageEarlier E hEarlier) (tUpperPassageLater E hLater)
        E.hConsecutive.1)

/-- **Terminal corollary.**  The three named producer requirements alone
suffice for `RiemannHypothesis`, via `riemannHypothesis_of_rigidities`. -/
theorem riemannHypothesis_of_requirements (h : P.PT1) (hOrd : P.PC3Increasing h)
    (hCor : P.PCorridorEmpty h) (hNull : P.PNullityPreserved h) :
    RiemannHypothesis :=
  riemannHypothesis_of_rigidities (P.c3 h)
    (fun E hEarlier hLater => P.rigidities h hOrd hCor hNull E hEarlier hLater)

/-! ## Block 4 — audit theorems -/

/-- **A null passage is impossible under `hOrd` and `hNull` alone.**  Order
rigidity forces the two endpoint images strictly apart; nullity preservation
would force them equal on any null passage; the two collide. This isolates,
independently of `PCorridorEmpty`, exactly how much of §23's terminal
contradiction the order and nullity requirements already deliver. -/
theorem nullity_forces_no_null_passage (h : P.PT1) (hOrd : P.PC3Increasing h)
    (hNull : P.PNullityPreserved h) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ PZeroPassageRelationNull E := by
  intro hNullE
  have hEq := hNull E hEarlier hLater hNullE
  have hLt :=
    hOrd (tUpperPassageEarlier E hEarlier) (tUpperPassageLater E hLater)
      E.hConsecutive.1
  exact (Nat.ne_of_lt hLt) hEq

/-- **Every passage's two endpoints are canonically successive primes**,
under order rigidity and corridor emptiness alone.  This is the same
underlying arithmetic lemma that `TPassageRigidities.transition_successive`
uses; it is reproduced directly here because building a full
`TPassageRigidities` value would additionally require `PNullityPreserved`,
which this theorem does not need. -/
theorem successive_places (h : P.PT1) (hOrd : P.PC3Increasing h)
    (hCor : P.PCorridorEmpty h) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ rank : ℕ,
      P.c3 h (tUpperPassageEarlier E hEarlier) = fnPrimeAtRank rank ∧
        P.c3 h (tUpperPassageLater E hLater) = fnPrimeSuccessor rank :=
  existsRank_of_prime_pair_noIntermediate
    (P.c3_prime h (tUpperPassageEarlier E hEarlier))
    (P.c3_prime h (tUpperPassageLater E hLater))
    (hOrd (tUpperPassageEarlier E hEarlier) (tUpperPassageLater E hLater)
      E.hConsecutive.1)
    (by
      rintro ⟨q, hq, hLeft, hRight⟩
      exact hCor E hEarlier hLater q hq hLeft hRight)

end TCanonicalStateProducer

end

/-! Surface audit. -/

#check TCanonicalStateProducer.localization
#check TCanonicalStateProducer.passageLocalization
#check TCanonicalStateProducer.passageLocalization_passage
#check TCanonicalStateProducer.PCorridorEmpty
#check TCanonicalStateProducer.PNullityPreserved
#check TCanonicalStateProducer.rigidities
#check TCanonicalStateProducer.riemannHypothesis_of_requirements
#check TCanonicalStateProducer.nullity_forces_no_null_passage
#check TCanonicalStateProducer.successive_places

end RHV2Fresh
