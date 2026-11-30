/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.PrimeLocalization
import RHV2Fresh.Zero.ThreeZeros

/-!
# RHV2 Fresh: member-sensitive passage / prime-event relation

This module no longer receives a global `hT2` theorem as an argument.
Instead it defines the exact pointwise relation that must be proved for the
same zero passage and derives all of its arithmetic consequences.

Nothing here chooses a Tower, a contact cell, or a prime label.
-/

namespace RHV2Fresh

/-- Exact pointwise event relation required by the mathematical master.

The two prime endpoints are explicit values attached to the same passage.
The relation preserves primality, strict order, empty intermediate prime
neighborhood, and nullity/non-nullity of that same passage. -/
def PPassagePrimeEventCorrespondence
    (E : TZeroPassage) (pEarlier pLater : ℕ) : Prop :=
  Nat.Prime pEarlier ∧
    Nat.Prime pLater ∧
    pEarlier < pLater ∧
    (¬ ∃ q : ℕ,
      Nat.Prime q ∧ pEarlier < q ∧ q < pLater) ∧
    (PZeroPassageRelationNull E ↔ pEarlier = pLater)

/-- Pure prime-history lemma: ordered primes with no intermediate prime are
successive canonical primes. -/
theorem existsRank_of_prime_pair_noIntermediate
    {p q : ℕ}
    (hp : Nat.Prime p)
    (hq : Nat.Prime q)
    (hpq : p < q)
    (hNoIntermediate :
      ¬ ∃ r : ℕ, Nat.Prime r ∧ p < r ∧ r < q) :
    ∃ rank : ℕ,
      p = fnPrimeAtRank rank ∧ q = fnPrimeSuccessor rank := by
  let pRank : ℕ := Nat.count Nat.Prime p
  let qRank : ℕ := Nat.count Nat.Prime q
  have hpAtRank : fnPrimeAtRank pRank = p := by
    unfold fnPrimeAtRank pRank
    exact Nat.nth_count hp
  have hqAtRank : fnPrimeAtRank qRank = q := by
    unfold fnPrimeAtRank qRank
    exact Nat.nth_count hq
  have hRankOrder : pRank < qRank := by
    have hValues : fnPrimeAtRank pRank < fnPrimeAtRank qRank := by
      simpa [hpAtRank, hqAtRank] using hpq
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (by simpa [fnPrimeAtRank] using hValues)
  have hSuccessorRank : qRank = pRank + 1 := by
    by_contra hNe
    have hGap : pRank + 1 < qRank := by omega
    let r : ℕ := fnPrimeAtRank (pRank + 1)
    have hrPrime : Nat.Prime r :=
      thm_canonicalPrimeAtRank_isPrime (pRank + 1)
    have hpr : p < r := by
      calc
        p = fnPrimeAtRank pRank := hpAtRank.symm
        _ < fnPrimeAtRank (pRank + 1) :=
          thm_canonicalPrimeAtRank_lt_of_rank_lt (Nat.lt_succ_self pRank)
        _ = r := rfl
    have hrq : r < q := by
      calc
        r = fnPrimeAtRank (pRank + 1) := rfl
        _ < fnPrimeAtRank qRank :=
          thm_canonicalPrimeAtRank_lt_of_rank_lt hGap
        _ = q := hqAtRank
    exact hNoIntermediate ⟨r, hrPrime, hpr, hrq⟩
  refine ⟨pRank, hpAtRank.symm, ?_⟩
  unfold fnPrimeSuccessor
  rw [← hSuccessorRank]
  exact hqAtRank.symm

/-- Pointwise correspondence gives exact prime succession. -/
theorem primeEvents_successive_of_correspondence
    {E : TZeroPassage} {pEarlier pLater : ℕ}
    (hEvent :
      PPassagePrimeEventCorrespondence E pEarlier pLater) :
    ∃ rank : ℕ,
      pEarlier = fnPrimeAtRank rank ∧
        pLater = fnPrimeSuccessor rank := by
  exact existsRank_of_prime_pair_noIntermediate
    hEvent.1 hEvent.2.1 hEvent.2.2.1 hEvent.2.2.2.1

/-- The corresponding canonical prime edge is strictly positive. -/
theorem correspondingPrimeGap_positive_of_correspondence
    {E : TZeroPassage} {pEarlier pLater : ℕ}
    (hEvent :
      PPassagePrimeEventCorrespondence E pEarlier pLater) :
    0 < pLater - pEarlier :=
  Nat.sub_pos_of_lt hEvent.2.2.1

/-- Member-sensitive nullity preservation plus strict prime order forces the
same zero passage to be non-null. -/
theorem zeroPassage_relation_nonnull_of_correspondence
    {E : TZeroPassage} {pEarlier pLater : ℕ}
    (hEvent :
      PPassagePrimeEventCorrespondence E pEarlier pLater) :
    ¬ PZeroPassageRelationNull E := by
  intro hNull
  have hEq : pEarlier = pLater := hEvent.2.2.2.2.mp hNull
  exact (ne_of_lt hEvent.2.2.1) hEq

/-- Therefore the height gap of the same passage is strictly positive. -/
theorem zeroPassage_heightGap_positive_of_correspondence
    {E : TZeroPassage} {pEarlier pLater : ℕ}
    (hEvent :
      PPassagePrimeEventCorrespondence E pEarlier pLater) :
    0 < rZeroHeightGap E := by
  have hGapNe : rZeroHeightGap E ≠ 0 := by
    intro hZero
    exact zeroPassage_relation_nonnull_of_correspondence hEvent hZero
  exact lt_of_le_of_ne
    (thm_zeroPassage_heightGap_nonnegative E)
    (Ne.symm hGapNe)

/-- The same stored middle member remains definitionally the same object in
both adjacent passages; any deterministic attached data therefore agrees. -/
theorem threeZeros_middleAttachedData_shared
    (tThree : TThreeConsecutiveZeros)
    {TData : Type*}
    (attached : TNonTrivialZetaZero → TData) :
    attached (tZeroEarlierPassage tThree).zZeroPassageLaterMember =
      attached (tZeroLaterPassage tThree).zZeroPassageEarlierMember :=
  thm_threeConsecutiveZeros_middleAttachedData_eq tThree attached


/-! ## Endpoint-attached RHV2 T2 shape -/

/-- Upper view of the earlier endpoint of a positive-height passage. -/
def tUpperPassageEarlier
    (E : TZeroPassage)
    (hPositive : 0 < rZeroHeight E.zZeroPassageEarlierMember) :
    TUpperNonTrivialZetaZero :=
  ⟨E.zZeroPassageEarlierMember, hPositive⟩

/-- Upper view of the later endpoint of a positive-height passage. -/
def tUpperPassageLater
    (E : TZeroPassage)
    (hPositive : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TUpperNonTrivialZetaZero :=
  ⟨E.zZeroPassageLaterMember, hPositive⟩

/-- Exact endpoint-attached T2 proposition.

The prime endpoints are definitionally the C3 values of the intrinsic terminal
states of the two passage members; callers cannot substitute an unrelated
prime pair. -/
def PMemberAttachedPassagePrimeEventCorrespondence
    (E : TZeroPassage)
    (hEarlierPositive :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLaterPositive :
      0 < rZeroHeight E.zZeroPassageLaterMember)
    (earlierState :
      TCanonicalTowerState (tUpperPassageEarlier E hEarlierPositive))
    (laterState :
      TCanonicalTowerState (tUpperPassageLater E hLaterPositive))
    (hEarlierT1 : PCanonicalTerminalPrimeCountOne earlierState)
    (hLaterT1 : PCanonicalTerminalPrimeCountOne laterState) : Prop :=
  PPassagePrimeEventCorrespondence E
    (canonicalC3OfState earlierState hEarlierT1)
    (canonicalC3OfState laterState hLaterT1)

/-- Endpoint-attached T2 immediately yields canonical succession. -/
theorem thm_memberAttachedCorrespondence_successive
    {E : TZeroPassage}
    {hEarlierPositive :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLaterPositive :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    {earlierState :
      TCanonicalTowerState (tUpperPassageEarlier E hEarlierPositive)}
    {laterState :
      TCanonicalTowerState (tUpperPassageLater E hLaterPositive)}
    {hEarlierT1 : PCanonicalTerminalPrimeCountOne earlierState}
    {hLaterT1 : PCanonicalTerminalPrimeCountOne laterState}
    (hEvent :
      PMemberAttachedPassagePrimeEventCorrespondence E
        hEarlierPositive hLaterPositive
        earlierState laterState hEarlierT1 hLaterT1) :
    ∃ rank : ℕ,
      canonicalC3OfState earlierState hEarlierT1 =
          fnPrimeAtRank rank ∧
        canonicalC3OfState laterState hLaterT1 =
          fnPrimeSuccessor rank := by
  exact primeEvents_successive_of_correspondence hEvent

/-- Endpoint-attached T2 forces non-nullity of the exact same zero passage. -/
theorem thm_memberAttachedCorrespondence_zeroRelation_nonnull
    {E : TZeroPassage}
    {hEarlierPositive :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLaterPositive :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    {earlierState :
      TCanonicalTowerState (tUpperPassageEarlier E hEarlierPositive)}
    {laterState :
      TCanonicalTowerState (tUpperPassageLater E hLaterPositive)}
    {hEarlierT1 : PCanonicalTerminalPrimeCountOne earlierState}
    {hLaterT1 : PCanonicalTerminalPrimeCountOne laterState}
    (hEvent :
      PMemberAttachedPassagePrimeEventCorrespondence E
        hEarlierPositive hLaterPositive
        earlierState laterState hEarlierT1 hLaterT1) :
    ¬ PZeroPassageRelationNull E :=
  zeroPassage_relation_nonnull_of_correspondence hEvent

/-- Endpoint-attached T2 derives strict positivity of the same passage. -/
theorem thm_memberAttachedCorrespondence_zeroHeightGap_positive
    {E : TZeroPassage}
    {hEarlierPositive :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLaterPositive :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    {earlierState :
      TCanonicalTowerState (tUpperPassageEarlier E hEarlierPositive)}
    {laterState :
      TCanonicalTowerState (tUpperPassageLater E hLaterPositive)}
    {hEarlierT1 : PCanonicalTerminalPrimeCountOne earlierState}
    {hLaterT1 : PCanonicalTerminalPrimeCountOne laterState}
    (hEvent :
      PMemberAttachedPassagePrimeEventCorrespondence E
        hEarlierPositive hLaterPositive
        earlierState laterState hEarlierT1 hLaterT1) :
    0 < rZeroHeightGap E :=
  zeroPassage_heightGap_positive_of_correspondence hEvent

end RHV2Fresh
