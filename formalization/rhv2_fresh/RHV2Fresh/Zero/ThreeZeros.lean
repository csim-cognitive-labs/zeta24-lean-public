/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zero.FiberOrder

/-!
# RHV2 Fresh: composition of three consecutive genuine zeros

One structure stores three members and the two consecutive relations.  Its
left and right passages are deterministic projections of that single object,
so the middle member is shared by construction rather than copied and later
identified by an extra hypothesis.
-/

namespace RHV2Fresh

/-- The minimal three-member composition unit. -/
structure TThreeConsecutiveZeros where
  zEarlierZero : TNonTrivialZetaZero
  zMiddleZero : TNonTrivialZetaZero
  zLaterZero : TNonTrivialZetaZero
  hEarlierMiddleConsecutive :
    PZeroMembersConsecutive zEarlierZero zMiddleZero
  hMiddleLaterConsecutive :
    PZeroMembersConsecutive zMiddleZero zLaterZero

/-- Passage from the earlier member to the unique stored middle member. -/
def tZeroEarlierPassage (tThreeZeros : TThreeConsecutiveZeros) :
    TZeroPassage :=
  ⟨tThreeZeros.zEarlierZero, tThreeZeros.zMiddleZero,
    tThreeZeros.hEarlierMiddleConsecutive⟩

/-- Passage from the same stored middle member to the later member. -/
def tZeroLaterPassage (tThreeZeros : TThreeConsecutiveZeros) :
    TZeroPassage :=
  ⟨tThreeZeros.zMiddleZero, tThreeZeros.zLaterZero,
    tThreeZeros.hMiddleLaterConsecutive⟩

theorem thm_threeConsecutiveZeros_earlierPassage_endpoints
    (tThreeZeros : TThreeConsecutiveZeros) :
    (tZeroEarlierPassage tThreeZeros).zZeroPassageEarlierMember =
        tThreeZeros.zEarlierZero ∧
      (tZeroEarlierPassage tThreeZeros).zZeroPassageLaterMember =
        tThreeZeros.zMiddleZero :=
  ⟨rfl, rfl⟩

theorem thm_threeConsecutiveZeros_laterPassage_endpoints
    (tThreeZeros : TThreeConsecutiveZeros) :
    (tZeroLaterPassage tThreeZeros).zZeroPassageEarlierMember =
        tThreeZeros.zMiddleZero ∧
      (tZeroLaterPassage tThreeZeros).zZeroPassageLaterMember =
        tThreeZeros.zLaterZero :=
  ⟨rfl, rfl⟩

/-- The right endpoint of the earlier passage is exactly the one stored middle
member. -/
theorem thm_earlierPassage_laterMember_eq_middle
    (tThreeZeros : TThreeConsecutiveZeros) :
    (tZeroEarlierPassage tThreeZeros).zZeroPassageLaterMember =
      tThreeZeros.zMiddleZero :=
  rfl

/-- The left endpoint of the later passage is exactly the same stored middle
member. -/
theorem thm_laterPassage_earlierMember_eq_middle
    (tThreeZeros : TThreeConsecutiveZeros) :
    (tZeroLaterPassage tThreeZeros).zZeroPassageEarlierMember =
      tThreeZeros.zMiddleZero :=
  rfl

/-- Both passage views expose definitionally the same genuine middle member. -/
theorem thm_threeConsecutiveZeros_middleMember_identity
    (tThreeZeros : TThreeConsecutiveZeros) :
    (tZeroEarlierPassage tThreeZeros).zZeroPassageLaterMember =
      (tZeroLaterPassage tThreeZeros).zZeroPassageEarlierMember :=
  rfl

/-- Any data deterministically attached to a genuine zero has the same value
when the middle member is viewed from the earlier or later passage. -/
theorem thm_threeConsecutiveZeros_middleAttachedData_eq
    (tThreeZeros : TThreeConsecutiveZeros)
    {TAttachedData : Type*}
    (fnAttachedData : TNonTrivialZetaZero → TAttachedData) :
    fnAttachedData
        (tZeroEarlierPassage tThreeZeros).zZeroPassageLaterMember =
      fnAttachedData
        (tZeroLaterPassage tThreeZeros).zZeroPassageEarlierMember :=
  rfl

/-- Height gap of the earlier-to-middle passage. -/
def rEarlierZeroHeightGap (tThreeZeros : TThreeConsecutiveZeros) : ℝ :=
  rZeroHeightGap (tZeroEarlierPassage tThreeZeros)

/-- Height gap of the middle-to-later passage. -/
def rLaterZeroHeightGap (tThreeZeros : TThreeConsecutiveZeros) : ℝ :=
  rZeroHeightGap (tZeroLaterPassage tThreeZeros)

theorem thm_threeConsecutiveZeros_earlierHeightGap_formula
    (tThreeZeros : TThreeConsecutiveZeros) :
    rEarlierZeroHeightGap tThreeZeros =
      rZeroHeight tThreeZeros.zMiddleZero -
        rZeroHeight tThreeZeros.zEarlierZero :=
  rfl

theorem thm_threeConsecutiveZeros_laterHeightGap_formula
    (tThreeZeros : TThreeConsecutiveZeros) :
    rLaterZeroHeightGap tThreeZeros =
      rZeroHeight tThreeZeros.zLaterZero -
        rZeroHeight tThreeZeros.zMiddleZero :=
  rfl

theorem thm_threeConsecutiveZeros_twoHeightGaps_nonnegative
    (tThreeZeros : TThreeConsecutiveZeros) :
    0 ≤ rEarlierZeroHeightGap tThreeZeros ∧
      0 ≤ rLaterZeroHeightGap tThreeZeros :=
  ⟨thm_zeroPassage_heightGap_nonnegative (tZeroEarlierPassage tThreeZeros),
    thm_zeroPassage_heightGap_nonnegative (tZeroLaterPassage tThreeZeros)⟩

theorem thm_threeConsecutiveZeros_order
    (tThreeZeros : TThreeConsecutiveZeros) :
    PZeroMemberPrecedes tThreeZeros.zEarlierZero
        tThreeZeros.zMiddleZero ∧
      PZeroMemberPrecedes tThreeZeros.zMiddleZero
        tThreeZeros.zLaterZero ∧
      PZeroMemberPrecedes tThreeZeros.zEarlierZero
        tThreeZeros.zLaterZero := by
  have hEarlierMiddle := tThreeZeros.hEarlierMiddleConsecutive.1
  have hMiddleLater := tThreeZeros.hMiddleLaterConsecutive.1
  exact ⟨hEarlierMiddle, hMiddleLater,
    thm_zeroMemberPrecedes_transitive hEarlierMiddle hMiddleLater⟩

theorem thm_threeConsecutiveZeros_members_pairwiseDistinct
    (tThreeZeros : TThreeConsecutiveZeros) :
    tThreeZeros.zEarlierZero ≠ tThreeZeros.zMiddleZero ∧
      tThreeZeros.zEarlierZero ≠ tThreeZeros.zLaterZero ∧
      tThreeZeros.zMiddleZero ≠ tThreeZeros.zLaterZero := by
  have hOrder := thm_threeConsecutiveZeros_order tThreeZeros
  exact ⟨ne_of_lt hOrder.1, ne_of_lt hOrder.2.2, ne_of_lt hOrder.2.1⟩

/-- The three member fields determine the structure; proposition-valued
consecutivity proofs create no duplicate composition object. -/
@[ext]
theorem TThreeConsecutiveZeros.ext
    {tLeftThree tRightThree : TThreeConsecutiveZeros}
    (hEarlier : tLeftThree.zEarlierZero = tRightThree.zEarlierZero)
    (hMiddle : tLeftThree.zMiddleZero = tRightThree.zMiddleZero)
    (hLater : tLeftThree.zLaterZero = tRightThree.zLaterZero) :
    tLeftThree = tRightThree := by
  cases tLeftThree
  cases tRightThree
  cases hEarlier
  cases hMiddle
  cases hLater
  rfl

end RHV2Fresh
