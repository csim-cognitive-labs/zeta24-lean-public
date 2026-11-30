/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.Correspondence
import RHV2Fresh.Master.CanonicalZeroIndex

/-!
# RHV2 Definitive — C5 derived: the provenance bridge (M9-PROV, §71)

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

`Correspondence.lean` declares `TMemberSensitiveCorrespondence` as a
structure with three fields `order`, `corridor`, `nullity`.  Read alone, that
structure is an ACQUIRED entry: nothing forces its three fields to come from
anything upstream, and a caller could in principle construct one out of thin
air, short-circuiting the causal chain `zero -> Tower -> C3 -> place`.  This
module removes that possibility by *producing* the structure from strictly
upstream mathematics:

```text
C3/C4 (Localization.lean)      : the central prime is the prime at its own
                                  canonical rank.
M9-PROV (this file, (a))       : that rank IS the member's own zero-side
                                  index (§71) — a single provenance bridge,
                                  used only as a hypothesis, never as a
                                  substitute for a field.
CanonicalZeroIndex.lean         : the zero-side index advances by exactly one
                                  on a genuine consecutive passage, with an
                                  empty prime corridor between the two
                                  resulting canonical primes.
CanonicalProvenance.lean §71    : the transition token of the same passage
                                  carries nullity under the M9a midpoint
                                  identity and the §71 nullity-preservation
                                  token.
```

`order` and `corridor` become THEOREMS of `PCanonicalPlaceIsMemberIndex`
alone.  `nullity` becomes a THEOREM of the M9a midpoint identity plus the
§71 transition-nullity token.  None of the three is ever again a free field
of an acquired structure; each is a proof term consuming named upstream
hypotheses, and `thm_C5_correspondence_of_provenance` composes the three into
the same structure `Correspondence.lean` already fixes — no new field, no
weakened statement.

`PCanonicalPlaceIsMemberIndex` and `O.PTransitionNullityPreserved hT1` both
carry residual mathematical content that this file does not discharge: this
is not a proof of `RiemannHypothesis`, and it is not claimed to be one.

No `sorry`, no `admit`, no new `axiom`, no new intermediate "bridge"
structure: `PCanonicalPlaceIsMemberIndex` is a `Prop`-valued hypothesis, never
consumed as a substitute for `order`, `corridor` or `nullity`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-- **M9-PROV, the single provenance bridge (master §71).**

The central prime's canonical rank `C3Rank(rho)` — already known by C4
(`thm_C4_place_eq_primeAtRank`) to determine the central prime as
`fnPrimeAtRank` of that rank — IS the member's own zero-side index
`nUpperZeroIndex`, i.e. the count of upper members strictly preceding `rho`.
`nUpperZeroIndex` is built in `Master/CanonicalZeroIndex.lean` from the zero
set alone: no prime, no prime count, no `psi`, no `C3` enters its
definition.  The causal order `zero -> Tower -> C3 -> place` is therefore
respected: this bridge identifies the arithmetic place of `C3(rho)` with an
index the zero already possesses, it never selects geometry from arithmetic.
This proposition is used only as a HYPOTHESIS below; it is never a substitute
for `order`, `corridor` or `nullity`. -/
def PCanonicalPlaceIsMemberIndex
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) : Prop :=
  ∀ z : TUpperNonTrivialZetaZero, nCentralPrimeRank O hT1 z = nUpperZeroIndex z.1

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-- **The central prime is the canonical anchor prime.**  Immediate from C4
(`thm_C4_place_eq_primeAtRank`) once the rank is identified, by
`PCanonicalPlaceIsMemberIndex`, with the member's own zero-side index. -/
theorem thm_C5_centralPrime_eq_anchor
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (z : TUpperNonTrivialZetaZero) :
    fnCentralPrime O hT1 z = fnCanonicalAnchorPrime z := by
  rw [thm_C4_place_eq_primeAtRank, hPlace z, fnCanonicalAnchorPrime]

/-- **C5, order — derived.**  The earlier endpoint's central prime strictly
precedes the later endpoint's central prime.  This is no longer a free field:
it is `thm_passage_canonicalAnchorPrime_strictMono` read through the
provenance bridge. -/
theorem thm_C5_order_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) <
      fnCentralPrime O hT1 (tUpperPassageLater E hLater) := by
  rw [thm_C5_centralPrime_eq_anchor hPlace, thm_C5_centralPrime_eq_anchor hPlace]
  exact thm_passage_canonicalAnchorPrime_strictMono E hEarlier hLater

/-- **C5, corridor — derived.**  No third prime meets the open interval
strictly between the passage's two central primes.  Derived from
`thm_passage_canonicalAnchorPrime_corridorEmpty` through the same provenance
bridge. -/
theorem thm_C5_corridor_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (q : ℕ) (hq : Nat.Prime q)
    (hLeft : fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) < q)
    (hRight : q < fnCentralPrime O hT1 (tUpperPassageLater E hLater)) :
    False := by
  rw [thm_C5_centralPrime_eq_anchor hPlace] at hLeft
  rw [thm_C5_centralPrime_eq_anchor hPlace] at hRight
  exact thm_passage_canonicalAnchorPrime_corridorEmpty E hEarlier hLater hq hLeft hRight

/-- **C5, nullity — derived.**  A relationally null passage forces its two
endpoints' central primes to coincide.  Derived from the §71 transition
token: under the M9a midpoint identity, the reconstructed transition token of
the same passage equals its canonical transition token
(`prov_reconstructedTransition_eq_canonical`), so a preserved-nullity token
(`hToken`) forces the two central primes to coincide
(`prov_remainingNullityTransport_of_token`).  `hToken` still carries residual
RH-strength: this theorem is not a proof of `RiemannHypothesis`. -/
theorem thm_C5_nullity_of_token
    (hM9 : PM9aMidpointIdentity)
    (hToken : O.PTransitionNullityPreserved hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    PZeroPassageRelationNull E →
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
        fnCentralPrime O hT1 (tUpperPassageLater E hLater) := by
  exact TZetaCanonicalTowerOperator.prov_remainingNullityTransport_of_token
    hM9 hToken
    (⟨E, hEarlier, hLater⟩ :
      TZetaCanonicalTowerOperator.TCanonicalPassageLocalization O hT1)

/-- **C5, produced.**  `TMemberSensitiveCorrespondence` is no longer an
acquired structure with three free fields: it is built here from strictly
upstream mathematics — C3/C4 (`Localization.lean`), the single provenance
bridge `PCanonicalPlaceIsMemberIndex` (M9-PROV, master §71), the M9a midpoint
identity, and the §71 transition-nullity token.  `hM9`, `hPlace` and
`hToken` all carry mathematical content acquired by the two RHV2 masters and
not discharged here; `hToken` in particular still carries residual
RH-strength.  This theorem is not a proof of `RiemannHypothesis`. -/
theorem thm_C5_correspondence_of_provenance
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1)
    (hM9 : PM9aMidpointIdentity)
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (hToken : O.PTransitionNullityPreserved hT1) :
    TMemberSensitiveCorrespondence O hT1 :=
  { order := thm_C5_order_of_placeIndex hPlace
    corridor := thm_C5_corridor_of_placeIndex hPlace
    nullity := thm_C5_nullity_of_token hM9 hToken }

end RHV2Definitive

end RHV2Fresh

/-! Surface audit. -/

#check @RHV2Fresh.RHV2Definitive.PCanonicalPlaceIsMemberIndex
#check @RHV2Fresh.RHV2Definitive.thm_C5_centralPrime_eq_anchor
#check @RHV2Fresh.RHV2Definitive.thm_C5_order_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.thm_C5_corridor_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.thm_C5_nullity_of_token
#check @RHV2Fresh.RHV2Definitive.thm_C5_correspondence_of_provenance
