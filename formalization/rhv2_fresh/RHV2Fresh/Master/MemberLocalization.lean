/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.T1ArithmeticConsequence
import RHV2Fresh.Master.PassageRigidities
import RHV2Fresh.Prime.ExplicitFormula.PsiZeroChannel

/-!
# RHV2 Fresh — M9-PROV: member localization and individual provenance

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §53 isolates the raccord that the global identity
`psi_Z = psi` does **not** by itself supply: which member carries which prime
occurrence.  The master's objects are

    Loc(Z)   = (Z, W(Z), C_-(Z), C_+(Z), C_3(Z), r(Z)),
    Phi_0(E) = (Loc(Z_i), Loc(Z_{i+1})).

This module builds both, with the discipline the mission requires: **every
field is either data already constructed or accompanied by a genuine proof.**
There is no bare `Prop` field standing in for a rigidity, no stored T1, and no
stored T2.

## What is proved

The provenance list of §53 splits into two halves, and this module is explicit
about which half it settles.

*Settled here, unconditionally or from M9a:*

* **member identity** — a localization determines its member, and the member
  determines its prime place (`thm_localization_member_determines_place`);
* **endpoint identity** — the place is the member's own `C3`, by construction;
* **presence** — the place is a genuine canonical prime occurrence;
* **occurrence / rank** — the place is `p_r` at the member's own canonical rank;
* **absence / neighbourhood** — no other prime lies in the member's own window
  (`thm_localization_neighbourhood_empty`), which is T1 read as a provenance
  statement;
* **transport through the zero channel** — under M9a the *reconstructed* history
  returns exactly the member's own place at the member's own rank
  (`thm_M9PROV_place_is_reconstructed`), with no substitution of member.

*Not settled here, and not assumed anywhere:*

* **order** and **nullity/non-nullity** across a passage.  These are exactly the
  two remaining fields of `TPassageRigidities`, and
  `Master/T1T2QuantitativeObstruction.lean` measures what they would cost.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-! ## 1. Localization of one member -/

/-- **`Loc(Z)` of master §53.**  The member, its canonical Tower window, and a
genuine proof that the window satisfies T1.  Contacts, `C3` and the canonical
rank are *derived*, never stored, so no conclusion can hide in a field. -/
structure TMemberLocalization where
  member : TUpperNonTrivialZetaZero
  window : TCanonicalTowerState member
  windowSatisfiesT1 : PCanonicalTerminalPrimeCountOne window

namespace TMemberLocalization

variable (L : TMemberLocalization)

/-- Entry contact of the localized member. -/
noncomputable def contactMinus : ℝ := L.window.contactMinus

/-- Terminal contact of the localized member. -/
noncomputable def contactPlus : ℝ := L.window.contactPlus

/-- The member's own canonical prime place. -/
noncomputable def c3 : ℕ :=
  canonicalC3OfState L.window L.windowSatisfiesT1

/-- The member's own canonical rank. -/
noncomputable def c3Rank : ℕ :=
  canonicalC3RankOfState L.window L.windowSatisfiesT1

/-- **Presence.**  The localized place is a genuine prime. -/
theorem place_isPrime : Nat.Prime L.c3 :=
  (canonicalC3OfState_spec L.window L.windowSatisfiesT1).1

/-- **Endpoint identity.**  The place sits inside the member's own window. -/
theorem place_in_own_window :
    L.contactMinus < (L.c3 : ℝ) ∧ (L.c3 : ℝ) ≤ L.contactPlus :=
  ⟨(canonicalC3OfState_spec L.window L.windowSatisfiesT1).2.1,
    (canonicalC3OfState_spec L.window L.windowSatisfiesT1).2.2⟩

/-- **Occurrence.**  The place is the canonical prime at the member's own rank. -/
theorem place_eq_primeAtRank : L.c3 = fnPrimeAtRank L.c3Rank :=
  canonicalC3OfState_eq_primeAtRank L.window L.windowSatisfiesT1

end TMemberLocalization

/-- **Absence / neighbourhood.**  No prime other than the member's own place
lies in the member's own window.  This is T1 restated as the provenance fact
that the window addresses exactly one occurrence. -/
theorem thm_localization_neighbourhood_empty
    (L : TMemberLocalization) {q : ℕ} (hq : Nat.Prime q) (hNe : q ≠ L.c3) :
    (q : ℝ) ≤ L.contactMinus ∨ L.contactPlus < (q : ℝ) := by
  by_contra hNot
  push Not at hNot
  obtain ⟨hLeft, hRight⟩ := hNot
  exact hNe
    (thm_T1_prime_in_cell_eq_C3 L.window L.windowSatisfiesT1 hq hLeft hRight)

/-- **Member identity.**  Two localizations of the same member with the same
window carry the same place: the place is a function of the member's own data
and of nothing else. -/
theorem thm_localization_member_determines_place
    (L L' : TMemberLocalization)
    (hMember : L.member = L'.member)
    (hWindow : HEq L.window L'.window) :
    L.c3 = L'.c3 := by
  obtain ⟨m, w, h⟩ := L
  obtain ⟨m', w', h'⟩ := L'
  cases hMember
  cases hWindow
  rfl

/-! ## 2. Localization of a passage -/

/-- **`Phi_0(E)` of master §53.**  A passage together with the localizations of
its two endpoints, pinned to those endpoints by equations.  The passage cannot
be paired with the localization of a different member. -/
structure TZeroPassageLocalization where
  passage : TZeroPassage
  earlierPositive : 0 < rZeroHeight passage.zZeroPassageEarlierMember
  laterPositive : 0 < rZeroHeight passage.zZeroPassageLaterMember
  earlier : TMemberLocalization
  later : TMemberLocalization
  earlier_is_endpoint :
    earlier.member = tUpperPassageEarlier passage earlierPositive
  later_is_endpoint :
    later.member = tUpperPassageLater passage laterPositive

namespace TZeroPassageLocalization

variable (P : TZeroPassageLocalization)

/-- **Endpoints.**  The two localized members really are the two endpoints of
the passage, and they are distinct. -/
theorem endpoints_distinct : P.earlier.member ≠ P.later.member := by
  rw [P.earlier_is_endpoint, P.later_is_endpoint]
  intro hEq
  exact thm_zeroPassage_members_distinct P.passage
    (congrArg Subtype.val hEq)

/-- **Order (zero side).**  The passage's own strict order is available on the
localization without any prime-side input. -/
theorem zeroSide_order :
    PZeroMemberPrecedes
      P.passage.zZeroPassageEarlierMember
      P.passage.zZeroPassageLaterMember :=
  P.passage.hConsecutive.1

end TZeroPassageLocalization

/-! ## 3. Provenance through the zero channel

This is the raccord the master asks for: the *global* reconstruction, applied
to the zero channel, returns each member's *own* place at that member's *own*
rank.  Nothing is averaged, nothing is substituted. -/

/-- **M9-PROV, transport half.**  Under the M9a channel identity, the prime
history reconstructed from the zeros returns exactly the localized member's own
canonical place. -/
theorem thm_M9PROV_place_is_reconstructed
    (hChannel : PM9aChannelIdentity)
    (L : TMemberLocalization) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt L.c3Rank = L.c3 := by
  have hGrammar := thm_M9a_M9b_composition hChannel
  rw [hGrammar]
  show fnPrimeAtRankFromPsi Chebyshev.psi L.c3Rank = L.c3
  rw [thm_primeAtRankFromPsi_chebyshev_eq]
  exact (L.place_eq_primeAtRank).symm

/-- **M9-PROV, non-substitution half.**  On a passage, the reconstruction
returns the earlier member's place at the earlier rank and the later member's
place at the later rank; distinct places force distinct ranks, so the two
endpoints cannot be conflated by the aggregation. -/
theorem thm_M9PROV_passage_places
    (hChannel : PM9aChannelIdentity)
    (P : TZeroPassageLocalization) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt P.earlier.c3Rank =
        P.earlier.c3 ∧
      (fnReconstructGrammar rPsiZeroChannel).primeAt P.later.c3Rank =
        P.later.c3 ∧
      (P.earlier.c3 ≠ P.later.c3 → P.earlier.c3Rank ≠ P.later.c3Rank) := by
  refine ⟨thm_M9PROV_place_is_reconstructed hChannel P.earlier,
    thm_M9PROV_place_is_reconstructed hChannel P.later, ?_⟩
  intro hNe hRankEq
  exact hNe (by
    rw [P.earlier.place_eq_primeAtRank, P.later.place_eq_primeAtRank, hRankEq])

/-- **Exactly what M9-PROV still owes T2.**

Given a passage localization, the two rigidity fields that are *not* produced by
M9a, M9b or T1 are the order transport and the nullity transport.  This
definition names them, so that no downstream module can silently receive them. -/
def PPassageOrderAndNullityTransport (P : TZeroPassageLocalization) : Prop :=
  (PZeroMemberPrecedes
      P.passage.zZeroPassageEarlierMember
      P.passage.zZeroPassageLaterMember →
    P.earlier.c3 < P.later.c3) ∧
  (PZeroPassageRelationNull P.passage → P.earlier.c3 = P.later.c3)

/-- Once — and only once — the two missing transports are available for a
passage, together with the empty corridor that T1 already gives, the passage
carries the full §23 rigidity object with the member-attached image. -/
noncomputable def fnRigiditiesOfTransports
    (c3 : TMemberPrimeImage)
    (P : TZeroPassageLocalization)
    (hEarlierImage :
      c3 (tUpperPassageEarlier P.passage P.earlierPositive) = P.earlier.c3)
    (hLaterImage :
      c3 (tUpperPassageLater P.passage P.laterPositive) = P.later.c3)
    (hTransports : PPassageOrderAndNullityTransport P)
    (hCorridor :
      ∀ q : ℕ, Nat.Prime q → P.earlier.c3 < q → q < P.later.c3 → False)
    (hNonNull :
      PZeroPassageRelationNonNull P.passage → P.earlier.c3 ≠ P.later.c3) :
    TPassageRigidities c3 P.passage P.earlierPositive P.laterPositive where
  earlierEndpoint := P.earlier.c3
  laterEndpoint := P.later.c3
  earlierEndpoint_eq := hEarlierImage.symm
  laterEndpoint_eq := hLaterImage.symm
  earlierIsPrime := P.earlier.place_isPrime
  laterIsPrime := P.later.place_isPrime
  orderPreserved := hTransports.1
  corridorEmpty := hCorridor
  nullityPreserved := hTransports.2
  nonNullityPreserved := hNonNull

/-! Surface audit. -/

#check TMemberLocalization
#check TZeroPassageLocalization
#check thm_localization_neighbourhood_empty
#check thm_M9PROV_place_is_reconstructed
#check thm_M9PROV_passage_places
#check fnRigiditiesOfTransports

end RHV2Fresh
