/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.EventCorrespondence
import RHV2Fresh.Prime.Canonical

/-!
# RHV2 Fresh — the member's own canonical index in the upper zero branch

Authority: `docs/RHV2_STRATEGIE_SEMANTIQUE.md` §34, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §71.

A genuine upper member carries, from the zero side alone, its own place in the
canonical order of the upper branch: the number of upper members strictly
preceding it.  Nothing arithmetic enters this definition — no prime, no prime
count, no `psi`, no `C3`.  It is a reading of the zero set and of the
member-sensitive order already fixed in `Zero/FiberOrder.lean`.

The point of this module is the transport law of §71:

    a genuine consecutive zero passage advances the index by exactly one.

That is the zero-side half of the member-sensitive passage correspondence, and
it is a theorem here, not a hypothesis.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Set

/-! ## 1. The down-set of a member inside the upper branch -/

/-- Upper members strictly preceding `z` in the canonical member order. -/
def sUpperZerosBelow (z : TNonTrivialZetaZero) : Set TNonTrivialZetaZero :=
  {w | 0 < rZeroHeight w ∧ w < z}

/-- A member's own down-set inside the upper branch is finite: it embeds in the
ordinate window `(0, Im z]`, which carries only finitely many genuine zeros. -/
theorem thm_upperZerosBelow_finite (z : TNonTrivialZetaZero) :
    (sUpperZerosBelow z).Finite := by
  have hWindow :=
    thm_nonTrivialZetaZerosInOrdinateWindow_finite 0 (rZeroHeight z)
  have hImage :
      cNonTrivialZetaZero '' sUpperZerosBelow z ⊆
        sNonTrivialZetaZerosInOrdinateWindow 0 (rZeroHeight z) := by
    rintro cPoint ⟨w, ⟨hUpper, hLt⟩, rfl⟩
    refine ⟨w.2, hUpper, ?_⟩
    have hOrder := (thm_zeroMemberPrecedes_iff_height_radial_lex w z).mp hLt
    rcases hOrder with hStrict | hEqual
    · exact le_of_lt hStrict
    · exact le_of_eq hEqual.1
  have hInjective : Function.Injective cNonTrivialZetaZero := by
    intro wLeft wRight hEq
    exact Subtype.ext hEq
  exact Set.Finite.of_finite_image (hWindow.subset hImage)
    (hInjective.injOn)

/-- **The member's own canonical index**: how many upper members precede it. -/
noncomputable def nUpperZeroIndex (z : TNonTrivialZetaZero) : ℕ :=
  (thm_upperZerosBelow_finite z).toFinset.card

/-! ## 2. A genuine consecutive passage advances the index by exactly one -/

/-- The down-set of the later endpoint of a genuine passage is the down-set of
the earlier endpoint together with the earlier endpoint itself. -/
theorem thm_upperZerosBelow_of_consecutive
    {zEarlier zLater : TNonTrivialZetaZero}
    (hEarlierUpper : 0 < rZeroHeight zEarlier)
    (hConsecutive : PZeroMembersConsecutive zEarlier zLater) :
    sUpperZerosBelow zLater = insert zEarlier (sUpperZerosBelow zEarlier) := by
  ext w
  constructor
  · rintro ⟨hUpper, hLt⟩
    rcases lt_trichotomy w zEarlier with hBefore | hEq | hAfter
    · exact Set.mem_insert_of_mem _ ⟨hUpper, hBefore⟩
    · exact hEq ▸ Set.mem_insert _ _
    · exact absurd ⟨w, hAfter, hLt⟩ hConsecutive.2
  · intro hMem
    rcases Set.mem_insert_iff.mp hMem with hEq | ⟨hUpper, hBefore⟩
    · exact hEq ▸ ⟨hEarlierUpper, hConsecutive.1⟩
    · exact ⟨hUpper, lt_trans hBefore hConsecutive.1⟩

/-- **§71 zero-side transport.**  On a genuine consecutive passage whose
earlier endpoint is an upper member, the canonical index of the later endpoint
is the successor of the canonical index of the earlier one. -/
theorem thm_upperZeroIndex_succ_of_consecutive
    {zEarlier zLater : TNonTrivialZetaZero}
    (hEarlierUpper : 0 < rZeroHeight zEarlier)
    (hConsecutive : PZeroMembersConsecutive zEarlier zLater) :
    nUpperZeroIndex zLater = nUpperZeroIndex zEarlier + 1 := by
  classical
  have hSet :=
    thm_upperZerosBelow_of_consecutive hEarlierUpper hConsecutive
  have hNotMem : zEarlier ∉ (thm_upperZerosBelow_finite zEarlier).toFinset := by
    simp [sUpperZerosBelow]
  have hFinsetEq :
      (thm_upperZerosBelow_finite zLater).toFinset =
        insert zEarlier (thm_upperZerosBelow_finite zEarlier).toFinset := by
    ext w
    simp [Set.Finite.mem_toFinset, hSet]
  rw [nUpperZeroIndex, nUpperZeroIndex, hFinsetEq,
    Finset.card_insert_of_notMem hNotMem]

/-- Passage form of the same transport law. -/
theorem thm_passage_upperZeroIndex_succ
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    nUpperZeroIndex (tUpperPassageLater E hLater).1 =
      nUpperZeroIndex (tUpperPassageEarlier E hEarlier).1 + 1 :=
  thm_upperZeroIndex_succ_of_consecutive hEarlier E.hConsecutive

/-! ## 3. The member-sensitive anchor read off the member's own index -/

/-- **The canonical anchor prime of a member**: the canonical prime sitting at
the member's own place in the upper branch.  It is member-sensitive by
construction and depends on the zero set only. -/
noncomputable def fnCanonicalAnchorPrime (z : TUpperNonTrivialZetaZero) : ℕ :=
  fnPrimeAtRank (nUpperZeroIndex z.1)

theorem thm_canonicalAnchorPrime_isPrime (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (fnCanonicalAnchorPrime z) :=
  thm_canonicalPrimeAtRank_isPrime _

/-- **The anchor advances to the successor prime on a genuine passage.** -/
theorem thm_passage_canonicalAnchorPrime_successor
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCanonicalAnchorPrime (tUpperPassageLater E hLater) =
      fnPrimeSuccessor
        (nUpperZeroIndex (tUpperPassageEarlier E hEarlier).1) := by
  rw [fnCanonicalAnchorPrime, thm_passage_upperZeroIndex_succ E hEarlier hLater,
    fnPrimeSuccessor]

/-- Strict order of the two anchors of the same passage. -/
theorem thm_passage_canonicalAnchorPrime_strictMono
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCanonicalAnchorPrime (tUpperPassageEarlier E hEarlier) <
      fnCanonicalAnchorPrime (tUpperPassageLater E hLater) := by
  rw [thm_passage_canonicalAnchorPrime_successor E hEarlier hLater,
    fnCanonicalAnchorPrime]
  exact thm_primeAtRank_lt_successor _

/-- No canonical prime lies strictly between the two anchors of the same
genuine passage. -/
theorem thm_passage_canonicalAnchorPrime_corridorEmpty
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    {q : ℕ} (hq : Nat.Prime q)
    (hLeft : fnCanonicalAnchorPrime (tUpperPassageEarlier E hEarlier) < q)
    (hRight : q < fnCanonicalAnchorPrime (tUpperPassageLater E hLater)) :
    False := by
  rw [thm_passage_canonicalAnchorPrime_successor E hEarlier hLater] at hRight
  rw [fnCanonicalAnchorPrime] at hLeft
  exact
    thm_noPrimeStrictlyBetweenSuccessivePrimes
      (nUpperZeroIndex (tUpperPassageEarlier E hEarlier).1) q hq hLeft hRight

#check thm_upperZerosBelow_finite
#check thm_upperZeroIndex_succ_of_consecutive
#check thm_passage_canonicalAnchorPrime_successor
#check thm_passage_canonicalAnchorPrime_corridorEmpty

/-! ## 4. The member's own index is strictly monotone and injective (§71,
Tour 3bis, E60 §6) -/

/-- **The down-set of a later upper member strictly contains the down-set of
an earlier one.**  Inclusion holds by transitivity of the member order;
strictness holds because `z₁` itself belongs to the later down-set (it is
upper and precedes `z₂`) but never to its own down-set (irreflexivity). -/
theorem thm_upperZerosBelow_ssubset_of_lt
    {z₁ z₂ : TNonTrivialZetaZero}
    (h₁ : 0 < rZeroHeight z₁) (hLt : z₁ < z₂) :
    sUpperZerosBelow z₁ ⊂ sUpperZerosBelow z₂ := by
  have hSubset : sUpperZerosBelow z₁ ⊆ sUpperZerosBelow z₂ := by
    intro w hw
    exact ⟨hw.1, lt_trans hw.2 hLt⟩
  rw [Set.ssubset_iff_of_subset hSubset]
  refine ⟨z₁, ⟨h₁, hLt⟩, fun hSelf => ?_⟩
  exact thm_zeroMemberPrecedes_irreflexive z₁ hSelf.2

/-- **The member's own canonical index is strictly monotone on the upper
branch.**  A genuine strict precedence between two upper members strictly
increases the count of upper members strictly preceding them, via the strict
inclusion of down-sets and `Finset.card_lt_card`. -/
theorem thm_upperZeroIndex_strictMono
    {z₁ z₂ : TNonTrivialZetaZero}
    (h₁ : 0 < rZeroHeight z₁) (hLt : z₁ < z₂) :
    nUpperZeroIndex z₁ < nUpperZeroIndex z₂ := by
  have hFinsetSSubset :
      (thm_upperZerosBelow_finite z₁).toFinset ⊂
        (thm_upperZerosBelow_finite z₂).toFinset :=
    Set.Finite.toFinset_ssubset_toFinset.mpr
      (thm_upperZerosBelow_ssubset_of_lt h₁ hLt)
  exact Finset.card_lt_card hFinsetSSubset

/-- **The member's own canonical index is injective on the upper branch
(E60 §6, injectivity half).**  Two upper members sharing the same zero-side
index must coincide: trichotomy on the member order together with strict
monotonicity of the index rules out both strict orientations, leaving
equality. -/
theorem thm_upperZeroIndex_injective
    {z₁ z₂ : TUpperNonTrivialZetaZero}
    (h : nUpperZeroIndex z₁.1 = nUpperZeroIndex z₂.1) : z₁ = z₂ := by
  rcases lt_trichotomy z₁.1 z₂.1 with hLt | hEq | hGt
  · exact absurd h (ne_of_lt (thm_upperZeroIndex_strictMono z₁.2 hLt))
  · exact Subtype.ext hEq
  · exact absurd h.symm (ne_of_lt (thm_upperZeroIndex_strictMono z₂.2 hGt))

#check thm_upperZerosBelow_ssubset_of_lt
#check thm_upperZeroIndex_strictMono
#check thm_upperZeroIndex_injective

end RHV2Fresh
