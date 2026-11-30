/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.Canonical
import RHV2Fresh.Zeta.ZeroDomain

/-!
# Prime occurrence: the unitary object O5

This module formalizes the RHV2 unitary object O5, THE PRIME OCCURRENCE, exactly as fixed
by the semantic master.

A prime occurrence is NOT a bare prime number.  It is the prime equipped with its full
position in the prime history as it was actually read.  Its constitutive attributes, a
closed list, are: the prime itself; its rank; its two edge endpoints; its orientation;
its gap; and its READING PROVENANCE, i.e. the cell that read it.

This module also formalizes the transport rigidity R-ATT attached to O5, together with its
EXACT SCOPE: R-ATT never separates the prime numbers themselves.  A dedicated theorem,
`thm_RATT_does_not_separate_primes`, exhibits two distinct occurrences carrying the same
prime, precisely to forbid any later use of R-ATT to conclude prime distinction.
-/

namespace RHV2Fresh

/-- **O5, the prime occurrence.**

A prime occurrence is not a bare prime number: it is a prime number equipped with its
complete position in the prime history as effectively read.  The constitutive attributes
are, as a closed list: the prime itself (`oPrime`); its rank in the prime history
(`oRank`); its reading provenance (`oProvenance`), i.e. the member whose cell read this
occurrence; together with the primality of `oPrime` and the fact that `oPrime` is indeed
the canonical prime at rank `oRank`.  The two edge endpoints, the orientation and the gap
are derived attributes, defined below from `oRank` alone. -/
structure TPrimeOccurrence where
  /-- The prime itself. Not, on its own, an occurrence: see the O5 docstring above. -/
  oPrime : ℕ
  /-- The rank of `oPrime` in the canonical prime history. -/
  oRank : ℕ
  /-- The reading provenance of O5: the member whose cell read this occurrence. -/
  oProvenance : TUpperNonTrivialZetaZero
  /-- `oPrime` is genuinely prime. -/
  hPrime : Nat.Prime oPrime
  /-- `oPrime` is exactly the canonical prime at rank `oRank`. -/
  hRank : oPrime = fnPrimeAtRank oRank

/-- The left edge endpoint of a prime occurrence: the prime at its own rank.
This is one of the two edge endpoints constitutive of O5. -/
noncomputable def TPrimeOccurrence.edgeLeft (tOcc : TPrimeOccurrence) : ℕ :=
  fnPrimeAtRank tOcc.oRank

/-- The right edge endpoint of a prime occurrence: the canonical successor prime.
This is the other edge endpoint constitutive of O5. -/
noncomputable def TPrimeOccurrence.edgeRight (tOcc : TPrimeOccurrence) : ℕ :=
  fnPrimeSuccessor tOcc.oRank

/-- The gap of a prime occurrence, the natural distance between its two edge endpoints.
This is the O5 attribute `écart`. -/
noncomputable def TPrimeOccurrence.gap (tOcc : TPrimeOccurrence) : ℕ :=
  tOcc.edgeRight - tOcc.edgeLeft

/-- The two edge endpoints of a prime occurrence are in strict order.
This materializes O6, the primitive property that no place of the prime grammar is null:
every edge between successive primes has a genuine left-to-right orientation. -/
theorem thm_occurrence_edge_strictOrder (tOcc : TPrimeOccurrence) :
    tOcc.edgeLeft < tOcc.edgeRight :=
  thm_primeAtRank_lt_successor tOcc.oRank

/-- The gap of a prime occurrence is strictly positive.
This is the O6 fact that the prime grammar contains no null place: every gap between
successive canonical primes is a genuine, nonzero distance. -/
theorem thm_occurrence_gap_positive (tOcc : TPrimeOccurrence) :
    0 < tOcc.gap :=
  Nat.sub_pos_of_lt (thm_occurrence_edge_strictOrder tOcc)

/-- Two prime occurrences of distinct rank are never merged by an accidental numerical
coincidence of their gaps.  Equality of the O5 attribute `écart` never entails equality of
the occurrences: the reading provenance and the rank remain free to differ. -/
theorem thm_occurrence_no_merge_on_equal_gap
    {tOccLeft tOccRight : TPrimeOccurrence}
    (hRank : tOccLeft.oRank ≠ tOccRight.oRank)
    (_hGap : tOccLeft.gap = tOccRight.gap) :
    tOccLeft ≠ tOccRight := by
  intro hEq
  exact hRank (congrArg TPrimeOccurrence.oRank hEq)

/-- Construction of a prime occurrence from a reading member and the data of its reading,
namely the rank that member's cell read.  The reading provenance is set to the member
itself: this is exactly the O5 attribute `oProvenance`. -/
noncomputable def fnOccurrenceOfMember
    (zMember : TUpperNonTrivialZetaZero) (nRank : ℕ) : TPrimeOccurrence where
  oPrime := fnPrimeAtRank nRank
  oRank := nRank
  oProvenance := zMember
  hPrime := thm_canonicalPrimeAtRank_isPrime nRank
  hRank := rfl

/-- **R-ATT.** Two distinct members always yield two distinct occurrences, because the
reading provenance is a constitutive attribute of O5.  The proof goes through the
provenance field alone: it never touches `oPrime`, so it never claims that distinct
members read distinct primes. -/
theorem occurrenceProvenance_injective
    {zMemberLeft zMemberRight : TUpperNonTrivialZetaZero}
    {nRankLeft nRankRight : ℕ}
    (hDistinct : zMemberLeft ≠ zMemberRight) :
    fnOccurrenceOfMember zMemberLeft nRankLeft ≠
      fnOccurrenceOfMember zMemberRight nRankRight := by
  intro hEq
  exact hDistinct (congrArg TPrimeOccurrence.oProvenance hEq)

/-- **Exact scope of R-ATT.** R-ATT (`occurrenceProvenance_injective`) never gives, on its
own, the distinction of the prime numbers themselves: this theorem exhibits two distinct
occurrences, read by two distinct members at the very same rank, that carry the SAME
`oPrime`.  This is precisely why R-ATT must never be invoked, by itself, to conclude that
distinct occurrences carry distinct primes.

The genuine distinction of prime numbers comes from elsewhere: from the local law of
transport, which sends every real passage onto a PLACE of the unique prime history, a
place being an edge between two successive primes, and hence an edge with distinct
endpoints. -/
theorem thm_RATT_does_not_separate_primes
    {zMemberLeft zMemberRight : TUpperNonTrivialZetaZero}
    (hDistinct : zMemberLeft ≠ zMemberRight) (nRank : ℕ) :
    ∃ oLeft oRight : TPrimeOccurrence,
      oLeft ≠ oRight ∧ oLeft.oPrime = oRight.oPrime :=
  ⟨fnOccurrenceOfMember zMemberLeft nRank, fnOccurrenceOfMember zMemberRight nRank,
    occurrenceProvenance_injective hDistinct, rfl⟩

end RHV2Fresh
