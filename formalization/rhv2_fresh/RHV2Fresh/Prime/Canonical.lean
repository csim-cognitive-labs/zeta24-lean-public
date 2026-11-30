/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.PrimeCounting

/-!
# Canonical prime arithmetic

This module is the zero-independent arithmetic branch of RHV2 Fresh.

Ranks are Lean-natural, hence zero-based: `fnPrimeAtRank 0 = 2`.  Thus the
Lean value at rank `nPrimeRank` is the scientific prime `p_{nPrimeRank + 1}`.
No one-based rank is used anywhere in this module.

`Nat.primeCounting` follows the standard inclusive convention: it counts
primes less than or equal to its argument.  Consequently the prime at Lean
rank `nPrimeRank` has count `nPrimeRank + 1`.
-/

namespace RHV2Fresh

/-- The prime at zero-based canonical rank `nPrimeRank`. -/
noncomputable def fnPrimeAtRank (nPrimeRank : ℕ) : ℕ :=
  Nat.nth Nat.Prime nPrimeRank

@[simp]
theorem thm_canonicalPrimeAtRank_zero : fnPrimeAtRank 0 = 2 := by
  exact Nat.nth_prime_zero_eq_two

/-- Every value of the canonical prime enumeration is prime. -/
@[simp]
theorem thm_canonicalPrimeAtRank_isPrime (nPrimeRank : ℕ) :
    Nat.Prime (fnPrimeAtRank nPrimeRank) := by
  exact Nat.prime_nth_prime nPrimeRank

/-- The canonical prime enumeration is strictly increasing in its zero-based rank. -/
theorem thm_canonicalPrimeSequence_strictlyIncreasing :
    StrictMono fnPrimeAtRank := by
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Pointwise strict growth of canonical primes. -/
theorem thm_canonicalPrimeAtRank_lt_of_rank_lt
    {nRankLeft nRankRight : ℕ} (hRank : nRankLeft < nRankRight) :
    fnPrimeAtRank nRankLeft < fnPrimeAtRank nRankRight :=
  thm_canonicalPrimeSequence_strictlyIncreasing hRank

/-- The canonical prime enumeration is injective. -/
theorem thm_canonicalPrimeSequence_injective :
    Function.Injective fnPrimeAtRank :=
  thm_canonicalPrimeSequence_strictlyIncreasing.injective

/-- The canonical successor value of the prime at rank `nPrimeRank`. -/
noncomputable def fnPrimeSuccessor (nPrimeRank : ℕ) : ℕ :=
  fnPrimeAtRank (nPrimeRank + 1)

/-- The canonical predecessor value, used under `0 < nPrimeRank`. -/
noncomputable def fnPrimePredecessor (nPrimeRank : ℕ) : ℕ :=
  fnPrimeAtRank (nPrimeRank - 1)

@[simp]
theorem thm_primeSuccessor_isPrime (nPrimeRank : ℕ) :
    Nat.Prime (fnPrimeSuccessor nPrimeRank) := by
  exact thm_canonicalPrimeAtRank_isPrime (nPrimeRank + 1)

@[simp]
theorem thm_primePredecessor_isPrime (nPrimeRank : ℕ) :
    Nat.Prime (fnPrimePredecessor nPrimeRank) := by
  exact thm_canonicalPrimeAtRank_isPrime (nPrimeRank - 1)

theorem thm_primeAtRank_lt_successor (nPrimeRank : ℕ) :
    fnPrimeAtRank nPrimeRank < fnPrimeSuccessor nPrimeRank := by
  apply thm_canonicalPrimeSequence_strictlyIncreasing
  omega

theorem thm_primePredecessor_lt_atRank {nPrimeRank : ℕ}
    (hRankPositive : 0 < nPrimeRank) :
    fnPrimePredecessor nPrimeRank < fnPrimeAtRank nPrimeRank := by
  apply thm_canonicalPrimeSequence_strictlyIncreasing
  omega

theorem thm_successiveCanonicalPrimes_distinct (nPrimeRank : ℕ) :
    fnPrimeAtRank nPrimeRank ≠ fnPrimeSuccessor nPrimeRank :=
  (thm_primeAtRank_lt_successor nPrimeRank).ne

/-- A canonical prime occurrence is determined solely by its zero-based rank. -/
structure TCanonicalPrimeOccurrence where
  nPrimeRank : ℕ
deriving DecidableEq

/-- A prime edge is the same rank-identified occurrence, read as an oriented edge. -/
abbrev TCanonicalPrimeEdge := TCanonicalPrimeOccurrence

/-- Deterministic construction of the canonical occurrence at a rank. -/
def fnCanonicalPrimeOccurrence (nPrimeRank : ℕ) : TCanonicalPrimeOccurrence :=
  ⟨nPrimeRank⟩

/-- Deterministic construction of the canonical edge at a rank. -/
def fnCanonicalPrimeEdge (nPrimeRank : ℕ) : TCanonicalPrimeEdge :=
  fnCanonicalPrimeOccurrence nPrimeRank

/-- Left endpoint of a rank-identified prime occurrence. -/
noncomputable def TCanonicalPrimeOccurrence.nPrimeValue
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) : ℕ :=
  fnPrimeAtRank tPrimeOccurrence.nPrimeRank

/-- Right endpoint of a rank-identified prime occurrence. -/
noncomputable def TCanonicalPrimeOccurrence.nPrimeSuccessorValue
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) : ℕ :=
  fnPrimeSuccessor tPrimeOccurrence.nPrimeRank

/-- Natural-valued gap of a canonical prime occurrence. -/
noncomputable def nCanonicalPrimeGap
    (tPrimeEdge : TCanonicalPrimeEdge) : ℕ :=
  tPrimeEdge.nPrimeSuccessorValue - tPrimeEdge.nPrimeValue

/-- A rank and two values form the unique canonical successive pair at that rank. -/
def PIsCanonicalPrimeOccurrence
    (nPrimeRank nPrimeValue nPrimeSuccessorValue : ℕ) : Prop :=
  nPrimeValue = fnPrimeAtRank nPrimeRank ∧
    nPrimeSuccessorValue = fnPrimeSuccessor nPrimeRank

/-- Two numerical endpoints are successive when they arise at one canonical rank. -/
def PIsSuccessivePrimePair (nPrimeValue nPrimeSuccessorValue : ℕ) : Prop :=
  ∃ nPrimeRank, PIsCanonicalPrimeOccurrence
    nPrimeRank nPrimeValue nPrimeSuccessorValue

@[simp]
theorem thm_canonicalPrimeOccurrence_satisfiesPredicate (nPrimeRank : ℕ) :
    PIsCanonicalPrimeOccurrence nPrimeRank
      (fnPrimeAtRank nPrimeRank) (fnPrimeSuccessor nPrimeRank) := by
  exact ⟨rfl, rfl⟩

theorem thm_canonicalPrimeEndpoints_areSuccessive (nPrimeRank : ℕ) :
    PIsSuccessivePrimePair
      (fnPrimeAtRank nPrimeRank) (fnPrimeSuccessor nPrimeRank) := by
  exact ⟨nPrimeRank, thm_canonicalPrimeOccurrence_satisfiesPredicate nPrimeRank⟩

@[simp]
theorem thm_canonicalPrimeOccurrence_leftEndpoint
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) :
    tPrimeOccurrence.nPrimeValue = fnPrimeAtRank tPrimeOccurrence.nPrimeRank := rfl

@[simp]
theorem thm_canonicalPrimeOccurrence_rightEndpoint
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) :
    tPrimeOccurrence.nPrimeSuccessorValue =
      fnPrimeAtRank (tPrimeOccurrence.nPrimeRank + 1) := rfl

@[simp]
theorem thm_canonicalPrimeOccurrence_leftPrime
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) :
    Nat.Prime tPrimeOccurrence.nPrimeValue := by
  exact thm_canonicalPrimeAtRank_isPrime tPrimeOccurrence.nPrimeRank

@[simp]
theorem thm_canonicalPrimeOccurrence_rightPrime
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) :
    Nat.Prime tPrimeOccurrence.nPrimeSuccessorValue := by
  exact thm_primeSuccessor_isPrime tPrimeOccurrence.nPrimeRank

theorem thm_canonicalPrimeOccurrence_strictOrientation
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) :
    tPrimeOccurrence.nPrimeValue < tPrimeOccurrence.nPrimeSuccessorValue := by
  exact thm_primeAtRank_lt_successor tPrimeOccurrence.nPrimeRank

@[simp]
theorem thm_canonicalPrimeOccurrence_gap
    (tPrimeOccurrence : TCanonicalPrimeOccurrence) :
    nCanonicalPrimeGap tPrimeOccurrence =
      tPrimeOccurrence.nPrimeSuccessorValue - tPrimeOccurrence.nPrimeValue := rfl

/-- Every canonical prime edge has a strictly positive natural gap. -/
theorem thm_successivePrimeGap_positive (tPrimeEdge : TCanonicalPrimeEdge) :
    0 < nCanonicalPrimeGap tPrimeEdge := by
  rw [thm_canonicalPrimeOccurrence_gap]
  exact Nat.sub_pos_of_lt
    (thm_canonicalPrimeOccurrence_strictOrientation tPrimeEdge)

/-- No prime lies strictly between primes at consecutive canonical ranks. -/
theorem thm_noPrimeStrictlyBetweenSuccessivePrimes
    (nPrimeRank q : ℕ) (hPrimeQ : Nat.Prime q)
    (hLeft : fnPrimeAtRank nPrimeRank < q)
    (hRight : q < fnPrimeSuccessor nPrimeRank) : False := by
  have hNthCount : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q :=
    Nat.nth_count hPrimeQ
  have hRankLeft : nPrimeRank < Nat.count Nat.Prime q := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, hNthCount]
    exact hLeft
  have hRankRight : Nat.count Nat.Prime q < nPrimeRank + 1 := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, hNthCount]
    exact hRight
  omega

/-- Inclusive prime counting at the prime of zero-based rank `nPrimeRank`. -/
theorem thm_primeCounting_canonicalPrimeAtRank (nPrimeRank : ℕ) :
    Nat.primeCounting (fnPrimeAtRank nPrimeRank) = nPrimeRank + 1 := by
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime nPrimeRank

/-- With inclusive `Nat.primeCounting`, consecutive canonical primes differ in count by one. -/
theorem thm_primeCounting_successivePrime_difference_one (nPrimeRank : ℕ) :
    Nat.primeCounting (fnPrimeSuccessor nPrimeRank) -
      Nat.primeCounting (fnPrimeAtRank nPrimeRank) = 1 := by
  unfold fnPrimeSuccessor
  rw [thm_primeCounting_canonicalPrimeAtRank,
    thm_primeCounting_canonicalPrimeAtRank]
  omega

/-- Rank extensionality for canonical prime occurrences. -/
@[ext]
theorem thm_canonicalPrimeOccurrence_ext
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hRank : tOccurrenceLeft.nPrimeRank = tOccurrenceRight.nPrimeRank) :
    tOccurrenceLeft = tOccurrenceRight := by
  cases tOccurrenceLeft
  cases tOccurrenceRight
  cases hRank
  rfl

theorem thm_sameRank_sameCanonicalPrimeOccurrence
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hRank : tOccurrenceLeft.nPrimeRank = tOccurrenceRight.nPrimeRank) :
    tOccurrenceLeft = tOccurrenceRight :=
  thm_canonicalPrimeOccurrence_ext hRank

/-- Equality of canonical left endpoints recovers the zero-based rank. -/
theorem thm_sameCanonicalLeftEndpoint_sameRank
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hLeftEndpoint : tOccurrenceLeft.nPrimeValue =
      tOccurrenceRight.nPrimeValue) :
    tOccurrenceLeft.nPrimeRank = tOccurrenceRight.nPrimeRank :=
  thm_canonicalPrimeSequence_injective hLeftEndpoint

/-- Equal canonical endpoint pairs recover the rank. -/
theorem thm_sameCanonicalEndpoints_sameRank
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hLeftEndpoint : tOccurrenceLeft.nPrimeValue =
      tOccurrenceRight.nPrimeValue)
    (_hRightEndpoint : tOccurrenceLeft.nPrimeSuccessorValue =
      tOccurrenceRight.nPrimeSuccessorValue) :
    tOccurrenceLeft.nPrimeRank = tOccurrenceRight.nPrimeRank :=
  thm_sameCanonicalLeftEndpoint_sameRank hLeftEndpoint

/-- Equal canonical endpoint pairs identify the occurrence. -/
theorem thm_sameCanonicalEndpoints_sameOccurrence
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hLeftEndpoint : tOccurrenceLeft.nPrimeValue =
      tOccurrenceRight.nPrimeValue)
    (hRightEndpoint : tOccurrenceLeft.nPrimeSuccessorValue =
      tOccurrenceRight.nPrimeSuccessorValue) :
    tOccurrenceLeft = tOccurrenceRight := by
  apply thm_canonicalPrimeOccurrence_ext
  exact thm_sameCanonicalEndpoints_sameRank hLeftEndpoint hRightEndpoint

/-- Distinct ranks always identify distinct occurrences. -/
theorem thm_distinctRanks_distinctCanonicalPrimeOccurrences
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hRank : tOccurrenceLeft.nPrimeRank ≠ tOccurrenceRight.nPrimeRank) :
    tOccurrenceLeft ≠ tOccurrenceRight := by
  intro hOccurrence
  exact hRank (congrArg TCanonicalPrimeOccurrence.nPrimeRank hOccurrence)

/-- Even equal numerical gap values do not merge occurrences at distinct ranks. -/
theorem thm_equalPrimeGap_doesNotMergeDistinctOccurrences
    {tOccurrenceLeft tOccurrenceRight : TCanonicalPrimeOccurrence}
    (hRank : tOccurrenceLeft.nPrimeRank ≠ tOccurrenceRight.nPrimeRank)
    (_hGap : nCanonicalPrimeGap tOccurrenceLeft =
      nCanonicalPrimeGap tOccurrenceRight) :
    tOccurrenceLeft ≠ tOccurrenceRight :=
  thm_distinctRanks_distinctCanonicalPrimeOccurrences hRank

end RHV2Fresh
