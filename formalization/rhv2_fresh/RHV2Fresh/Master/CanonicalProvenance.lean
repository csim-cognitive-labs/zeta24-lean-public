/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalT1
import RHV2Fresh.Master.EventCorrespondence
import RHV2Fresh.Prime.ExplicitFormula.RightContinuousRecovery

/-!
# RHV2 Fresh — M9-PROV on the canonical zeta/Tower output (V4)

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` (§53, §§63–64), then
`docs/RHV2_STRATEGIE_LEAN.md` (V4 §K).

The master's provenance list is

```text
endpoint identity, presence/absence, order, neighbourhood,
entry/exit, transition, occurrence, nullity/non-nullity
```

and Lean V4 §K requires a member-sensitive localization carrying source zero,
canonical Tower output, contacts, cell, `C3`, rank and environment.

This module builds that localization **on the canonical output operator** and
then discharges the list item by item, each as its own named lemma rather than
as one opaque bundle.

## Derived here

| master item        | lemma                                              |
|--------------------|----------------------------------------------------|
| endpoint identity  | `prov_endpoint_identity`                           |
| presence           | `prov_presence`                                    |
| entry / exit       | `prov_entry_exit`                                  |
| occurrence         | `prov_occurrence`, `prov_internal_incidence`       |
| neighbourhood      | `prov_neighbourhood_empty`                         |
| absence            | `prov_absence_outside_cell`                        |
| non-substitution   | `prov_no_member_substitution`                      |
| M9 transport       | `prov_place_is_reconstructed`                      |

## Not derived here

`order` and `nullity` remain, and only those two.  `transition` and
`non-nullity` are *not* separate residuals: they follow from `order` plus the
empty corridor, which `Master/CanonicalSuccessionT2.lean` derives from pure
Tower geometry.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace TZetaCanonicalTowerOperator

/-! ## 1. Member localization on the canonical output -/

/-- **`Loc(Z)` of master §53, V4 form.**  Nothing is stored that could hide a
conclusion: the member and the operator are the only data, and every other
component is a projection already proved. -/
structure TCanonicalMemberLocalization
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) where
  member : TUpperNonTrivialZetaZero

namespace TCanonicalMemberLocalization

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-- Entry contact of the localized member. -/
noncomputable def contactMinus
    (L : TCanonicalMemberLocalization O hT1) : ℝ :=
  O.contactMinus L.member

/-- Terminal contact of the localized member. -/
noncomputable def contactPlus
    (L : TCanonicalMemberLocalization O hT1) : ℝ :=
  O.contactPlus L.member

/-- The member's own canonical cell. -/
noncomputable def cellCarrier
    (L : TCanonicalMemberLocalization O hT1) : Set ℝ :=
  O.cellCarrier L.member

/-- The member's own prime place. -/
noncomputable def place (L : TCanonicalMemberLocalization O hT1) : ℕ :=
  c3 hT1 L.member

/-- The member's own canonical rank. -/
noncomputable def rank (L : TCanonicalMemberLocalization O hT1) : ℕ :=
  c3Rank hT1 L.member

end TCanonicalMemberLocalization

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-! ## 2. The provenance list, item by item -/

/-- **Endpoint identity.**  The localized place is the member's own `C3`,
never a free prime. -/
theorem prov_endpoint_identity (L : TCanonicalMemberLocalization O hT1) :
    L.place = c3 hT1 L.member := rfl

/-- **Presence.**  The place is a genuine canonical prime occurrence. -/
theorem prov_presence (L : TCanonicalMemberLocalization O hT1) :
    Nat.Prime L.place := c3_isPrime hT1 L.member

/-- **Entry / exit.**  The place enters strictly after the entry contact and
does not pass the terminal contact. -/
theorem prov_entry_exit (L : TCanonicalMemberLocalization O hT1) :
    L.contactMinus < (L.place : ℝ) ∧ (L.place : ℝ) ≤ L.contactPlus :=
  ⟨(c3_spec hT1 L.member).2.1, (c3_spec hT1 L.member).2.2⟩

/-- **Occurrence.**  The place is the canonical prime at the member's own
rank. -/
theorem prov_occurrence (L : TCanonicalMemberLocalization O hT1) :
    L.place = fnPrimeAtRank L.rank := c3_eq_primeAtRank hT1 L.member

/-- **Occurrence, internal form** (master §64).  The place sits at internal
incidence `l` with `0 < l <= m` inside the member's own window. -/
theorem prov_internal_incidence (L : TCanonicalMemberLocalization O hT1) :
    0 < internalIncidence hT1 L.member ∧
      internalIncidence hT1 L.member ≤ (O.span L.member : ℝ) :=
  internalIncidence_mem_Ioc hT1 L.member

/-- **Neighbourhood.**  Inside the member's own cell there is no prime other
than its own place. -/
theorem prov_neighbourhood_empty
    (L : TCanonicalMemberLocalization O hT1)
    {q : ℕ} (hq : Nat.Prime q) (hNe : q ≠ L.place) :
    (q : ℝ) ≤ L.contactMinus ∨ L.contactPlus < (q : ℝ) :=
  cell_neighbourhood_empty hT1 L.member hq hNe

/-- **Absence.**  Equivalently: any prime meeting the member's own cell is the
member's own place. -/
theorem prov_absence_outside_cell
    (L : TCanonicalMemberLocalization O hT1)
    {q : ℕ} (hq : Nat.Prime q) (hMem : (q : ℝ) ∈ L.cellCarrier) :
    q = L.place :=
  prime_in_cell_eq_c3 hT1 L.member hq hMem.1 hMem.2

/-- **Non-substitution.**  Two localizations presenting the same canonical span
and the same two contacts are localizations of the *same* member.  This is the
inversion rigidity of the canonical output, and it is what forbids swapping one
member's occurrence for another's. -/
theorem prov_no_member_substitution
    (L L' : TCanonicalMemberLocalization O hT1)
    (hSpan : O.span L.member = O.span L'.member)
    (hMinus : L.contactMinus = L'.contactMinus)
    (hPlus : L.contactPlus = L'.contactPlus) :
    L.member = L'.member :=
  O.sameCanonicalData_sameMember hSpan hMinus hPlus

/-- Consequently the place itself cannot be substituted. -/
theorem prov_place_not_substitutable
    (L L' : TCanonicalMemberLocalization O hT1)
    (hSpan : O.span L.member = O.span L'.member)
    (hMinus : L.contactMinus = L'.contactMinus)
    (hPlus : L.contactPlus = L'.contactPlus) :
    L.place = L'.place := by
  have hMember := prov_no_member_substitution L L' hSpan hMinus hPlus
  show c3 hT1 L.member = c3 hT1 L'.member
  rw [hMember]

/-! ## 3. Transport through the zero channel (M9a + M9b) -/

/-- **M9 transport.**  Under the M9a channel identity, the prime history
reconstructed from the genuine zero source returns exactly the localized
member's own place, at that member's own rank.  Nothing is averaged and no
member is substituted. -/
theorem prov_place_is_reconstructed
    (hChannel : PM9aChannelIdentity)
    (L : TCanonicalMemberLocalization O hT1) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt L.rank = L.place := by
  rw [thm_M9a_M9b_composition hChannel]
  show fnPrimeAtRankFromPsi Chebyshev.psi L.rank = L.place
  rw [thm_primeAtRankFromPsi_chebyshev_eq]
  exact (prov_occurrence L).symm

/-- **M9 transport from the single analytic input.**  Because
`Prime/ExplicitFormula/RightContinuousRecovery.lean` proves M9a-2 from M9a-1,
the whole M9 block — channel, reconstruction and member provenance — rests on
the midpoint explicit formula alone. -/
theorem prov_place_is_reconstructed_of_midpoint
    (hMidpoint : PM9aMidpointIdentity)
    (L : TCanonicalMemberLocalization O hT1) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt L.rank = L.place :=
  prov_place_is_reconstructed (thm_M9a_total_of_midpoint hMidpoint) L

/-! ## 4. Passage localization -/

/-- **`Phi_0(E)` of master §53, V4 form.**  The two localizations are the
passage's own endpoints by construction, so a passage can never be paired with
a foreign member's localization. -/
structure TCanonicalPassageLocalization
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) where
  passage : TZeroPassage
  earlierPositive : 0 < rZeroHeight passage.zZeroPassageEarlierMember
  laterPositive : 0 < rZeroHeight passage.zZeroPassageLaterMember

namespace TCanonicalPassageLocalization

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-- Localization of the earlier endpoint. -/
def earlier (P : TCanonicalPassageLocalization O hT1) :
    TCanonicalMemberLocalization O hT1 :=
  ⟨tUpperPassageEarlier P.passage P.earlierPositive⟩

/-- Localization of the later endpoint. -/
def later (P : TCanonicalPassageLocalization O hT1) :
    TCanonicalMemberLocalization O hT1 :=
  ⟨tUpperPassageLater P.passage P.laterPositive⟩

end TCanonicalPassageLocalization

/-- **Endpoints.**  The two localized members are the passage's own endpoints
and are distinct. -/
theorem prov_passage_endpoints_distinct
    (P : TCanonicalPassageLocalization O hT1) :
    P.earlier.member ≠ P.later.member := by
  intro hEq
  exact thm_zeroPassage_members_distinct P.passage (congrArg Subtype.val hEq)

/-- **Zero-side order** is carried by the passage itself, with no prime-side
input whatsoever. -/
theorem prov_passage_zeroSide_order
    (P : TCanonicalPassageLocalization O hT1) :
    PZeroMemberPrecedes
      P.passage.zZeroPassageEarlierMember
      P.passage.zZeroPassageLaterMember :=
  P.passage.hConsecutive.1

/-- The order transport, named separately so that no module can receive it
implicitly. -/
def PRemainingOrderTransport
    (P : TCanonicalPassageLocalization O hT1) : Prop :=
  P.earlier.place < P.later.place

/-- The nullity transport, named separately. -/
def PRemainingNullityTransport
    (P : TCanonicalPassageLocalization O hT1) : Prop :=
  PZeroPassageRelationNull P.passage → P.earlier.place = P.later.place

/-! ## 5. The transition token of the same passage (master §71)

A passage is not two independent endpoints: it is **one** relational
occurrence.  The object below is that occurrence — the transition token — and
nullity is a property *of the token*, not something recomposed afterwards from
two separately reconstructed endpoints.  This is the exact place where §71's
member-sensitive correspondence lives. -/

/-- **Canonical transition token of the passage**: the ordered pair of the two
places the passage's own endpoints carry. -/
noncomputable def canonicalPrimeTransition
    (P : TCanonicalPassageLocalization O hT1) : ℕ × ℕ :=
  (P.earlier.place, P.later.place)

/-- **Reconstructed transition token**: the ordered pair the prime history
reconstructed from the genuine zero source attributes to the two endpoints of
the *same* passage. -/
noncomputable def reconstructedTransition
    (P : TCanonicalPassageLocalization O hT1) : ℕ × ℕ :=
  ((fnReconstructGrammar rPsiZeroChannel).primeAt P.earlier.rank,
    (fnReconstructGrammar rPsiZeroChannel).primeAt P.later.rank)

/-- **The reconstructed token is the canonical token.**  Under M9a the
reconstruction does not recombine two foreign endpoints: on the same source
passage it returns the same token.  This is
`reconstructedTransition_eq_of_sameSourcePassage`. -/
theorem prov_reconstructedTransition_eq_canonical
    (hMidpoint : PM9aMidpointIdentity)
    (P : TCanonicalPassageLocalization O hT1) :
    reconstructedTransition P = canonicalPrimeTransition P := by
  unfold reconstructedTransition canonicalPrimeTransition
  rw [prov_place_is_reconstructed_of_midpoint hMidpoint P.earlier,
    prov_place_is_reconstructed_of_midpoint hMidpoint P.later]

/-- Nullity of a prime-side transition token: the token is diagonal. -/
def PPrimeTransitionNull (tToken : ℕ × ℕ) : Prop :=
  tToken.1 = tToken.2

/-- **§71 — the same passage keeps its nullity, as a property of its token.**
This is the remaining member-sensitive obligation, stated on the relational
occurrence itself rather than on the two endpoints separately. -/
def PTransitionNullityPreserved
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) : Prop :=
  ∀ P : TCanonicalPassageLocalization O hT1,
    PZeroPassageRelationNull P.passage →
      PPrimeTransitionNull (reconstructedTransition P)

/-- **Nullity transported through the token.**  Once the token of the same
passage is null, the two `C3` of that passage coincide — with no separate
reconstruction of the two endpoints. -/
theorem prov_nullity_of_transition
    (hMidpoint : PM9aMidpointIdentity)
    (P : TCanonicalPassageLocalization O hT1)
    (hNull : PPrimeTransitionNull (reconstructedTransition P)) :
    P.earlier.place = P.later.place := by
  have hToken := prov_reconstructedTransition_eq_canonical hMidpoint P
  unfold PPrimeTransitionNull at hNull
  rw [hToken] at hNull
  exact hNull

/-- The remaining nullity transport of §71, obtained from the token
formulation. -/
theorem prov_remainingNullityTransport_of_token
    (hMidpoint : PM9aMidpointIdentity)
    (hToken : PTransitionNullityPreserved O hT1)
    (P : TCanonicalPassageLocalization O hT1) :
    PRemainingNullityTransport P := by
  intro hNull
  exact prov_nullity_of_transition hMidpoint P (hToken P hNull)

end TZetaCanonicalTowerOperator

/-! Surface audit. -/

#check @TZetaCanonicalTowerOperator.TCanonicalMemberLocalization
#check @TZetaCanonicalTowerOperator.prov_presence
#check @TZetaCanonicalTowerOperator.prov_entry_exit
#check @TZetaCanonicalTowerOperator.prov_occurrence
#check @TZetaCanonicalTowerOperator.prov_neighbourhood_empty
#check @TZetaCanonicalTowerOperator.prov_no_member_substitution
#check @TZetaCanonicalTowerOperator.prov_place_is_reconstructed
#check @TZetaCanonicalTowerOperator.TCanonicalPassageLocalization
#check @TZetaCanonicalTowerOperator.prov_reconstructedTransition_eq_canonical
#check @TZetaCanonicalTowerOperator.prov_nullity_of_transition

end RHV2Fresh
