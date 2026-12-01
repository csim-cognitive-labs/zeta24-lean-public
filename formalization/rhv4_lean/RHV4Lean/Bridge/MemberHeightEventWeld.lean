/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Prime.HeightEventPrimeGap
import RHV4Lean.Global.M9Port
import RHV4Lean.Prime.TwoSidedCorrespondence

/-!
# RHV4 — member-sensitive passage vs distinct-height event

This module isolates the corrected terminal weld.

There are two already-produced canonical views:

* member-sensitive M9 occurrence, indexed by `nZeroSourceIndex`;
* height-event M9 occurrence, indexed by distinct inhabited heights.

For a genuine same-height passage, the height-event view does NOT advance.
For a genuine member-sensitive passage, the member-sensitive M9 view advances
to the prime successor.

No contradiction may be claimed until one proves that the two views refer to
the same canonical event for the SAME passage/member.  The conditional theorem
at the end records exactly that missing weld; it is diagnostic only and is not a
terminal premise.
-/

namespace RHV4Lean

open RHV3Lean

/-- Same-height endpoints of an authentic upper passage determine the same
height-event prime event. -/
theorem thm_sameHeightPassage_sameHeightPrimeEvent
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember)
    (hSameHeight :
      rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember) :
    heightEventPrimeEvent
        (heightEventOf ⟨P.zLaterMember, hLaterUpper⟩) =
      heightEventPrimeEvent
        (heightEventOf ⟨P.zEarlierMember, hEarlierUpper⟩) := by
  exact thm_rhv4_sameHeight_samePrimeEvent hSameHeight

/-- The same-height passage therefore has the same reconstructed prime on the
height-event channel. -/
theorem thm_sameHeightPassage_sameHeightEventOccurrence
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember)
    (hSameHeight :
      rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember) :
    nHeightEventMZOccurrence
        (heightEventOf ⟨P.zLaterMember, hLaterUpper⟩) =
      nHeightEventMZOccurrence
        (heightEventOf ⟨P.zEarlierMember, hEarlierUpper⟩) := by
  exact thm_rhv4_betaChange_does_not_increment_primeEvent hSameHeight

/-- In contrast, the already-produced member-sensitive M9 channel sends an
authentic upper passage to successive canonical prime occurrences. -/
theorem thm_memberSensitivePassage_occurrence_succ
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    memberMZOccurrence ⟨P.zLaterMember, hLaterUpper⟩ =
      fnPrimeSuccessor (nZeroSourceIndex P.zEarlierMember) := by
  exact thm_M9_memberOccurrence_succ_of_passage
    P hEarlierUpper hLaterUpper

/-- The earlier endpoint on the member-sensitive channel is the canonical
prime at its member index. -/
theorem thm_memberSensitivePassage_entryOccurrence
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember) :
    memberMZOccurrence ⟨P.zEarlierMember, hEarlierUpper⟩ =
      fnPrimeAtRank (nZeroSourceIndex P.zEarlierMember) := by
  exact (thm_M9_memberOccurrence_eq_canonicalAnchor
    ⟨P.zEarlierMember, hEarlierUpper⟩).trans
      (thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex
        ⟨P.zEarlierMember, hEarlierUpper⟩)

/-- Diagnostic closure theorem.

If, for BOTH endpoints of one authentic same-height passage, the member-sensitive
M9 occurrence is proved to be the same canonical occurrence as the height-event
M9 occurrence, then contradiction follows: the height-event channel is equal
while the member-sensitive channel is injective on two distinct members.

The two weld equalities are intentionally explicit hypotheses HERE so that this
theorem identifies the exact missing scientific bridge.  They must NOT be
passed to the final RH theorem; the active task is to produce them independently
from CONTACT-GRAMMAR / SAME-EVENT / provenance. -/
theorem thm_sameHeightPassage_false_of_memberHeightEventWeld
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember)
    (hSameHeight :
      rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember)
    (hWeldEarlier :
      memberMZOccurrence ⟨P.zEarlierMember, hEarlierUpper⟩ =
        nHeightEventMZOccurrence
          (heightEventOf ⟨P.zEarlierMember, hEarlierUpper⟩))
    (hWeldLater :
      memberMZOccurrence ⟨P.zLaterMember, hLaterUpper⟩ =
        nHeightEventMZOccurrence
          (heightEventOf ⟨P.zLaterMember, hLaterUpper⟩)) :
    False := by
  have hHeightEq :=
    thm_sameHeightPassage_sameHeightEventOccurrence
      P hEarlierUpper hLaterUpper hSameHeight
  have hMemberEq :
      memberMZOccurrence ⟨P.zLaterMember, hLaterUpper⟩ =
        memberMZOccurrence ⟨P.zEarlierMember, hEarlierUpper⟩ := by
    calc
      memberMZOccurrence ⟨P.zLaterMember, hLaterUpper⟩ =
          nHeightEventMZOccurrence
            (heightEventOf ⟨P.zLaterMember, hLaterUpper⟩) := hWeldLater
      _ = nHeightEventMZOccurrence
            (heightEventOf ⟨P.zEarlierMember, hEarlierUpper⟩) := hHeightEq
      _ = memberMZOccurrence ⟨P.zEarlierMember, hEarlierUpper⟩ :=
        hWeldEarlier.symm
  have hSubtype :
      (⟨P.zLaterMember, hLaterUpper⟩ : TUpperNonTrivialZetaZero) =
        ⟨P.zEarlierMember, hEarlierUpper⟩ :=
    thm_M9_memberOccurrence_injective hMemberEq
  have hBase : P.zLaterMember = P.zEarlierMember :=
    congrArg Subtype.val hSubtype
  exact (thm_consecutive_members_distinct P.hConsecutive) hBase.symm

end RHV4Lean
