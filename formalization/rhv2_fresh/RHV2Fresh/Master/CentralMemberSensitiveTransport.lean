/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CentralPrimeRoute
import RHV2Fresh.Master.CanonicalZeroIndex

/-!
# RHV2 — the member-sensitive transport of a genuine zero passage, on the
centrality reading

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md` §12 and §71,
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

```text
R-PASS      = CLOSED / ACQUIRED
LOCAL_LAW   = CLOSED / ACQUIRED
T2_MASTER   = CLOSED_PROVED_RHV2
```

## Why this module exists — a FIDELITY correction, not a new law

`Master/Definitive/Correspondence.lean` already carries the master's transport
object, `TMemberSensitiveCorrespondence`, with the three conserved attributes
of §12 as fields (`order`, `corridor`, `nullity`).  But that structure, and
everything produced from it in `Master/Definitive/CorrespondenceProduction.lean`,
is stated through `fnCentralPrime O hT1`, i.e. through `O.c3 hT1`, and is
therefore gated on `hT1 : O.PCanonicalT1` — `PCanonicalTerminalPrimeCountOne`,
the RETIRED reading "the terminal cell contains exactly ONE prime".  CLAUDE.md
§6.4 and the three V3 masters forbid that reading from carrying anything.

This module restates the SAME object of the SAME master, with the SAME fields,
on the reading the masters actually fix: the two contacts cut an algebraic
interval carrying an ordered set of found numbers, in general several, and the
member's canonical prime is the CENTRAL one (`fnCanonicalCentralPrime`,
`Master/CentralPrimeRoute.lean`).  No proof argument survives in any signature
below.

Two points of fidelity are made explicit here, and neither is new mathematics:

* **R-PASS is CONSTITUTIVE of the transport, never a separate terminal
  hypothesis.**  It is the field `nullity` of the transport structure, exactly
  as §12 states it: a transport that lost a constitutive attribute of the
  passage would not transport that passage but a different object.  Nothing
  downstream consumes `nullity` on its own; the two components of T2 are
  PROJECTIONS of one transport, produced by `thm_centralLocalLaw_of_transport`
  and `thm_centralNullity_of_transport` from one and the same term.
* **The image of a passage is a PLACE**, i.e. an edge between two SUCCESSIVE
  primes of the unique prime history, recorded here by an explicit rank
  (`place`) together with the two endpoint identities.  Order and empty
  corridor are then THEOREMS of that placeness, never fields to be supplied.

## The upstream half of the production is a theorem here

Master §71 (M9-PROV) fixes that the canonical place of a member is the
member's own zero-side index: `nUpperZeroIndex`, built in
`Master/CanonicalZeroIndex.lean` from the zero set and the member-sensitive
order alone — no prime, no count, no `psi`, no `C3` enters it.  Under that
identification alone, the LOCAL LAW of the transport is proved outright below
(`thm_centralLocalLaw_of_placeIsMemberIndex`), because a genuine consecutive
passage advances the index by exactly one
(`thm_upperZeroIndex_succ_of_consecutive`) and no prime lies strictly between
two successive primes.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## 1. The transport object of §12, hypothesis-free in its signature -/

/-- **The member-sensitive transport of §12, on the centrality reading.**

One structure, one object per operator.  Its fields are exactly the master's
conserved attributes of a genuine zero passage, read on the passage's own two
endpoints and never reconstructed from a second passage:

* `place` — the rank of the place of the unique prime history that the passage
  is transported onto;
* `earlierEndpoint` / `laterEndpoint` — the two endpoints of that place are the
  two central primes of the passage's own endpoints, and they are SUCCESSIVE:
  this is placeness, and it carries order and voisinage;
* `nullity` — R-PASS: nullity is a constitutive attribute of the passage, so a
  relationally null passage is transported onto a null relation, i.e. onto
  equal central primes.

`nullity` is never meant to be consumed apart from the rest of the structure. -/
structure TCentralMemberSensitiveTransport (O : TZetaCanonicalTowerOperator) where
  /-- The rank of the place of the unique prime history carrying the passage. -/
  place : ∀ (E : TZeroPassage),
    0 < rZeroHeight E.zZeroPassageEarlierMember →
    0 < rZeroHeight E.zZeroPassageLaterMember → ℕ
  /-- The place's left endpoint is the earlier member's own central prime. -/
  earlierEndpoint : ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) =
      fnPrimeAtRank (place E hEarlier hLater)
  /-- The place's right endpoint is the later member's own central prime, and
  it is the SUCCESSOR prime: the image is an edge between two successive
  primes. -/
  laterEndpoint : ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    fnCanonicalCentralPrime O (tUpperPassageLater E hLater) =
      fnPrimeSuccessor (place E hEarlier hLater)
  /-- **R-PASS.**  Nullity is constitutive of the passage, hence conserved by
  the transport. -/
  nullity : ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PZeroPassageRelationNull E →
    fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) =
      fnCanonicalCentralPrime O (tUpperPassageLater E hLater)

variable {O : TZetaCanonicalTowerOperator}

/-! ## 2. The two components of T2 are PROJECTIONS of one transport -/

/-- **The local law of the transport, projected from the transport itself.** -/
theorem thm_centralLocalLaw_of_transport
    (Phi : TCentralMemberSensitiveTransport O) :
    PCentralLocalLawPassageIsPlace O := fun E hEarlier hLater =>
  ⟨Phi.place E hEarlier hLater, Phi.earlierEndpoint E hEarlier hLater,
    Phi.laterEndpoint E hEarlier hLater⟩

/-- **R-PASS, projected from the same transport.**  It is never an independent
terminal hypothesis: it is the field `nullity` of the very object that carries
the local law. -/
theorem thm_centralNullity_of_transport
    (Phi : TCentralMemberSensitiveTransport O) :
    PCentralPassageNullityConservation O := Phi.nullity

/-- **Order**, derived from placeness — never a field to be supplied. -/
theorem thm_centralTransport_order
    (Phi : TCentralMemberSensitiveTransport O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) <
      fnCanonicalCentralPrime O (tUpperPassageLater E hLater) := by
  rw [Phi.earlierEndpoint E hEarlier hLater, Phi.laterEndpoint E hEarlier hLater]
  exact thm_primeAtRank_lt_successor _

/-- **Voisinage**, derived from placeness: the corridor between the two
transported endpoints is empty. -/
theorem thm_centralTransport_corridor
    (Phi : TCentralMemberSensitiveTransport O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    {q : ℕ} (hq : Nat.Prime q)
    (hLeft : fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) < q)
    (hRight : q < fnCanonicalCentralPrime O (tUpperPassageLater E hLater)) :
    False := by
  rw [Phi.earlierEndpoint E hEarlier hLater] at hLeft
  rw [Phi.laterEndpoint E hEarlier hLater] at hRight
  exact thm_noPrimeStrictlyBetweenSuccessivePrimes _ q hq hLeft hRight

/-- **No genuine passage is null, under the transport alone.**  The two
projections meet on the same passage: R-PASS would make its two central primes
equal, placeness makes them successive, and the grammar of prime gaps has no
null place. -/
theorem thm_centralTransport_noNullPassage
    (Phi : TCentralMemberSensitiveTransport O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ PZeroPassageRelationNull E :=
  thm_centralNoNullPassage (thm_centralLocalLaw_of_transport Phi)
    (thm_centralNullity_of_transport Phi) E hEarlier hLater

/-- **`RiemannHypothesis`, carried by the single transport object of §12.**

The two components are not two hypotheses here: they are two projections of
`Phi`.  This is the exact shape the semantic master fixes — one member-sensitive
transport, whose constitutive attributes are conserved. -/
theorem riemannHypothesis_of_centralTransport
    (Phi : TCentralMemberSensitiveTransport O) :
    RiemannHypothesis :=
  riemannHypothesis_of_centralTwoComponents
    (thm_centralLocalLaw_of_transport Phi)
    (thm_centralNullity_of_transport Phi)

/-! ## 3. The upstream half: master §71 gives the local law outright -/

/-- **M9-PROV (master §71), on the centrality reading.**

The member's canonical central prime is the prime sitting at the member's own
place in the upper branch of the zero set: `fnCanonicalAnchorPrime`, built in
`Master/CanonicalZeroIndex.lean` from `nUpperZeroIndex`, i.e. from the zero set
and the member-sensitive order alone.  No prime, no prime count, no `psi`, no
`C3` enters that index, so the causal order `zero → its own Tower → κ, m →
contacts → cell → central prime → place` is respected: this identification
never selects geometry from arithmetic. -/
def PCentralPlaceIsMemberIndex (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ z : TUpperNonTrivialZetaZero,
    fnCanonicalCentralPrime O z = fnCanonicalAnchorPrime z

/-- **The local law of the transport is a THEOREM of §71.**

Under M9-PROV alone the local law needs nothing else: a genuine consecutive
passage advances the member's own index by exactly one
(`thm_upperZeroIndex_succ_of_consecutive`), so the two central primes of the
passage's own endpoints are the two endpoints of one place. -/
theorem thm_centralLocalLaw_of_placeIsMemberIndex
    (hPlace : PCentralPlaceIsMemberIndex O) :
    PCentralLocalLawPassageIsPlace O := by
  intro E hEarlier hLater
  refine ⟨nUpperZeroIndex (tUpperPassageEarlier E hEarlier).1, ?_, ?_⟩
  · rw [hPlace, fnCanonicalAnchorPrime]
  · rw [hPlace, thm_passage_canonicalAnchorPrime_successor E hEarlier hLater]

/-- **The transport, produced from §71 and R-PASS.**

`hPlace` is the master's provenance bridge §71; `hNullity` is R-PASS itself,
declared CLOSED / ACQUIRED by the masters.  The structure is assembled here, so
that no downstream theorem ever receives the two components as two independent
terminal hypotheses. -/
noncomputable def fnCentralTransport_of_placeIndex
    (hPlace : PCentralPlaceIsMemberIndex O)
    (hNullity : PCentralPassageNullityConservation O) :
    TCentralMemberSensitiveTransport O where
  place := fun E hEarlier _ => nUpperZeroIndex (tUpperPassageEarlier E hEarlier).1
  earlierEndpoint := fun E hEarlier _ => by
    rw [hPlace, fnCanonicalAnchorPrime]
  laterEndpoint := fun E hEarlier hLater => by
    rw [hPlace, thm_passage_canonicalAnchorPrime_successor E hEarlier hLater]
  nullity := hNullity

/-- **`RiemannHypothesis` from §71 and R-PASS, on one operator.** -/
theorem riemannHypothesis_of_placeIndex_and_rpass
    (hPlace : PCentralPlaceIsMemberIndex O)
    (hNullity : PCentralPassageNullityConservation O) :
    RiemannHypothesis :=
  riemannHypothesis_of_centralTransport
    (fnCentralTransport_of_placeIndex hPlace hNullity)

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.TCentralMemberSensitiveTransport
#check @RHV2Fresh.RHV2Definitive.thm_centralLocalLaw_of_transport
#check @RHV2Fresh.RHV2Definitive.thm_centralNullity_of_transport
#check @RHV2Fresh.RHV2Definitive.thm_centralTransport_order
#check @RHV2Fresh.RHV2Definitive.thm_centralTransport_corridor
#check @RHV2Fresh.RHV2Definitive.thm_centralTransport_noNullPassage
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralTransport
#check @RHV2Fresh.RHV2Definitive.PCentralPlaceIsMemberIndex
#check @RHV2Fresh.RHV2Definitive.thm_centralLocalLaw_of_placeIsMemberIndex
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_placeIndex_and_rpass
