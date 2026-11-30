/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CentralPrimeRoute
import RHV2Fresh.Zero.ThreeZeros

/-!
# The demonstration at its own unit: the triple and its two gaps

This module transcribes the RHV2 demonstration in the exact shape the masters
give it, which is NOT the shape of a single isolated passage:

> Three genuine consecutive zeros determine two passages around the same middle
> member; their three own Towers, their contacts and their cells attach them to
> two ADJACENT prime occurrences of the unique prime history, which von
> Mangoldt/Chebyshev rigidifies by the counting, the order, the neighbourhood
> and the gaps between successive primes.
>
> These two prime occurrences are non-null, so the member-sensitive
> correspondence forces the two corresponding zero passages to be non-null as
> well; since their height gaps are already non-negative, the two gaps of the
> triple are necessarily strictly positive.
>
> But a genuine off-critical-line zero has, by symmetry, a distinct mirror at
> exactly the same height, which produces a genuine consecutive passage of null
> gap; the same passage would then be both null by OFF and strictly positive by
> the preceding rigidity — contradiction — hence no non-trivial zero lies off
> the critical line.

The minimal unit of composition is therefore the TRIPLE, and the object carried
is the PAIR OF GAPS.  Everything below is stated on that unit.

The canonical prime is read by the CENTRALITY law of the masters
(`fnCanonicalCentralPrime`, `Master/CentralPrimeRoute.lean`): the prime at the
centre of the ordered set of found numbers of the member's own algebraic
interval.  The retired reading "the cell contains exactly one prime" appears
nowhere.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-- **The local law at the unit of the demonstration: the triple.**

The three own Towers, contacts and cells of three genuine consecutive zeros
attach them to TWO ADJACENT prime occurrences of the unique prime history: the
three central primes are the primes of ranks `r`, `r + 1`, `r + 2`, so the two
occurrences are the edges `(p_r, p_{r+1})` and `(p_{r+1}, p_{r+2})`, glued on
the SAME middle prime `p_{r+1}`, exactly as the two passages are glued on the
same middle member.

Adjacency is constitutive here and must never be dropped: it is what makes each
occurrence an edge between two SUCCESSIVE primes, that is a PLACE of the
grammar, and the grammar contains no null place. -/
def PTripleAdjacentPrimeOccurrences (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero),
    ∃ r : ℕ,
      fnCanonicalCentralPrime O ⟨three.zEarlierZero, hEarlier⟩ =
          fnPrimeAtRank r ∧
        fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ =
          fnPrimeAtRank (r + 1) ∧
          fnCanonicalCentralPrime O ⟨three.zLaterZero, hLater⟩ =
            fnPrimeAtRank (r + 2)

variable {O : TZetaCanonicalTowerOperator}

/-- **The two prime occurrences of the triple are non-null.**

Both edges have distinct endpoints, because successive canonical primes are
strictly increasing.  This is the primitive property of the prime gap grammar:
no place is null, and that fact is prior to any zero. -/
theorem thm_tripleTwoOccurrences_nonNull
    (hTriple : PTripleAdjacentPrimeOccurrences O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    fnCanonicalCentralPrime O ⟨three.zEarlierZero, hEarlier⟩ ≠
        fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ ∧
      fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ ≠
        fnCanonicalCentralPrime O ⟨three.zLaterZero, hLater⟩ := by
  obtain ⟨r, hE, hM, hL⟩ := hTriple three hEarlier hMiddle hLater
  refine ⟨?_, ?_⟩
  · rw [hE, hM]
    exact Nat.ne_of_lt (thm_primeAtRank_lt_successor r)
  · rw [hM, hL]
    exact Nat.ne_of_lt (thm_primeAtRank_lt_successor (r + 1))

/-- **The two passages of the triple are non-null.**

The member-sensitive correspondence conserves the constitutive nullity of the
passage (R-PASS).  A null passage would therefore carry equal central primes;
the two occurrences of the triple have distinct endpoints; hence neither
passage is null. -/
theorem thm_tripleTwoPassages_nonNull
    (hTriple : PTripleAdjacentPrimeOccurrences O)
    (hNullity : PCentralPassageNullityConservation O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    ¬ PZeroPassageRelationNull (tZeroEarlierPassage three) ∧
      ¬ PZeroPassageRelationNull (tZeroLaterPassage three) := by
  obtain ⟨hEarlierNe, hLaterNe⟩ :=
    thm_tripleTwoOccurrences_nonNull hTriple three hEarlier hMiddle hLater
  exact ⟨fun hNull =>
      hEarlierNe (hNullity (tZeroEarlierPassage three) hEarlier hMiddle hNull),
    fun hNull =>
      hLaterNe (hNullity (tZeroLaterPassage three) hMiddle hLater hNull)⟩

/-- **The two gaps of the triple are strictly positive.**

The two passages are non-null, and their height gaps are already non-negative
(`thm_threeConsecutiveZeros_twoHeightGaps_nonnegative`, `Zero/ThreeZeros.lean`);
a non-negative quantity that is not zero is strictly positive.

This is the exact conclusion the masters draw at the unit of the demonstration:
not one gap, but the PAIR of gaps of the same triple, glued on the same middle
member. -/
theorem thm_tripleTwoHeightGaps_positive
    (hTriple : PTripleAdjacentPrimeOccurrences O)
    (hNullity : PCentralPassageNullityConservation O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    0 < rEarlierZeroHeightGap three ∧ 0 < rLaterZeroHeightGap three := by
  obtain ⟨hEarlierNonNull, hLaterNonNull⟩ :=
    thm_tripleTwoPassages_nonNull hTriple hNullity three hEarlier hMiddle hLater
  obtain ⟨hEarlierNonneg, hLaterNonneg⟩ :=
    thm_threeConsecutiveZeros_twoHeightGaps_nonnegative three
  exact ⟨lt_of_le_of_ne hEarlierNonneg (fun h => hEarlierNonNull h.symm),
    lt_of_le_of_ne hLaterNonneg (fun h => hLaterNonNull h.symm)⟩

/-- **A triple carrying a null passage is impossible.**

This is the terminal contradiction stated on the unit of the demonstration: the
same passage would be null and, by the preceding rigidity, strictly positive.

An off-critical-line zero manufactures, through its functional mirror, a
genuine consecutive passage of null gap; whenever that passage is one of the
two passages of a triple, this theorem closes the contradiction directly at the
level of the triple. -/
theorem thm_tripleWithNullPassage_impossible
    (hTriple : PTripleAdjacentPrimeOccurrences O)
    (hNullity : PCentralPassageNullityConservation O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero)
    (hNull : PZeroPassageRelationNull (tZeroEarlierPassage three) ∨
      PZeroPassageRelationNull (tZeroLaterPassage three)) : False := by
  obtain ⟨hEarlierNonNull, hLaterNonNull⟩ :=
    thm_tripleTwoPassages_nonNull hTriple hNullity three hEarlier hMiddle hLater
  exact hNull.elim hEarlierNonNull hLaterNonNull

/-- **The triple law implies the passage-level local law.**

The two passages of a triple are transported onto the two adjacent occurrences,
so each of them separately lands on a place.  This records that the triple
route is a strengthening of the passage route of
`Master/CentralPrimeRoute.lean`, never a competitor to it: everything proved
there remains available here. -/
theorem thm_centralLocalLaw_of_tripleLaw_onEarlierPassage
    (hTriple : PTripleAdjacentPrimeOccurrences O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    ∃ r : ℕ,
      fnCanonicalCentralPrime O ⟨three.zEarlierZero, hEarlier⟩ =
          fnPrimeAtRank r ∧
        fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ =
          fnPrimeSuccessor r := by
  obtain ⟨r, hE, hM, _⟩ := hTriple three hEarlier hMiddle hLater
  exact ⟨r, hE, hM⟩

/-! ## The triple law is DERIVED, never posited

`PTripleAdjacentPrimeOccurrences` is not an independent law.  It follows from
the passage-level local law alone, by the recollage on the middle member.

This records the correction of an over-strong reading.  Closing the triple does
NOT require identifying the ABSOLUTE counters — the rank of a member's central
prime with the member's own index among the upper members.  That identity is
strictly stronger, because it also fixes the ORIGIN of both indexations.  The
triple needs only their RELATIVE displacement along one passage, and the local
law already gives exactly that.
-/

/-- **The triple law, DERIVED from the passage-level local law.**

The earlier passage is sent onto a place `(p_r, p_{r+1})`; the later passage,
independently, onto a place `(p_s, p_{s+1})`.  SAME-MIDDLE forces the middle
member to be literally the same object in both passages, so its central prime
is the same number read twice: `p_s = p_{r+1}`.  The canonical prime sequence is
strictly increasing, hence injective, so `s = r + 1`, and the third member
carries `p_{r+2}`.

No absolute index of the zeros intervenes anywhere in this proof. -/
theorem thm_tripleAdjacent_of_centralLocalLaw
    (hLocal : PCentralLocalLawPassageIsPlace O) :
    PTripleAdjacentPrimeOccurrences O := by
  intro three hEarlier hMiddle hLater
  obtain ⟨r, hZeroRank, hMiddleFromLeft⟩ :=
    hLocal (tZeroEarlierPassage three) hEarlier hMiddle
  obtain ⟨s, hMiddleFromRight, hLaterRank⟩ :=
    hLocal (tZeroLaterPassage three) hMiddle hLater
  have hMiddleLeft :
      fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ =
        fnPrimeAtRank (r + 1) := hMiddleFromLeft
  have hMiddleRight :
      fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ =
        fnPrimeAtRank s := hMiddleFromRight
  have hRankEq : s = r + 1 :=
    thm_canonicalPrimeSequence_strictlyIncreasing.injective
      (hMiddleRight.symm.trans hMiddleLeft)
  have hZeroAtRank :
      fnCanonicalCentralPrime O ⟨three.zEarlierZero, hEarlier⟩ =
        fnPrimeAtRank r := hZeroRank
  have hLaterAtRank :
      fnCanonicalCentralPrime O ⟨three.zLaterZero, hLater⟩ =
        fnPrimeAtRank (s + 1) := hLaterRank
  refine ⟨r, hZeroAtRank, hMiddleLeft, ?_⟩
  rw [hLaterAtRank, hRankEq]

/-- **The two gaps of the triple are strictly positive, from the local law and
R-PASS alone**, the triple law no longer assumed but derived. -/
theorem thm_tripleTwoHeightGaps_positive_of_localLaw
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    0 < rEarlierZeroHeightGap three ∧ 0 < rLaterZeroHeightGap three :=
  thm_tripleTwoHeightGaps_positive
    (thm_tripleAdjacent_of_centralLocalLaw hLocal) hNullity three hEarlier
    hMiddle hLater

end RHV2Definitive

end RHV2Fresh
