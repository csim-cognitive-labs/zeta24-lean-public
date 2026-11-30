/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Data.Prod.Lex
import RHV2Fresh.Zeta.MirrorSystem

/-!
# RHV2 Fresh: height fibers, member-sensitive order, and zero passages

The carrier throughout is the F01 subtype of genuine non-trivial zeta-zero
points.  Multiplicity is not part of the carrier.  The strict order is exactly
the lexicographic order on `(height, radial position)`.  Passage nullity is
derived from its height gap and is never stored in the passage structure.
-/

namespace RHV2Fresh

open Set

noncomputable section

/-- The exact fiber of genuine zero members at height `rHeight`. -/
def sZeroHeightFiber (rHeight : ℝ) : Set TNonTrivialZetaZero :=
  {zZero | rZeroHeight zZero = rHeight}

/-- Lexicographic scientific key: height first, radial position second. -/
def fnZeroOrderKey (zZero : TNonTrivialZetaZero) : Lex (ℝ × ℝ) :=
  toLex (rZeroHeight zZero, rZeroRadialPosition zZero)

/-- Equality of height and radial position identifies the complex support and
hence the genuine F01 zero member. -/
theorem thm_zeroMember_eq_of_height_eq_and_radialPosition_eq
    {zLeftZero zRightZero : TNonTrivialZetaZero}
    (hHeight : rZeroHeight zLeftZero = rZeroHeight zRightZero)
    (hRadial : rZeroRadialPosition zLeftZero =
      rZeroRadialPosition zRightZero) :
    zLeftZero = zRightZero := by
  apply lem_sameComplexSupport_sameNonTrivialZetaZero
  apply Complex.ext
  · exact hRadial
  · exact hHeight

lemma lem_zeroOrderKey_injective : Function.Injective fnZeroOrderKey := by
  intro zLeftZero zRightZero hKey
  have hPair :
      (rZeroHeight zLeftZero, rZeroRadialPosition zLeftZero) =
        (rZeroHeight zRightZero, rZeroRadialPosition zRightZero) :=
    toLex.injective hKey
  exact thm_zeroMember_eq_of_height_eq_and_radialPosition_eq
    (congrArg Prod.fst hPair) (congrArg Prod.snd hPair)

/-- The canonical linear order on genuine zero members, lifted injectively
from their exact scientific lexicographic key. -/
noncomputable instance instLinearOrderNonTrivialZetaZero :
    LinearOrder TNonTrivialZetaZero :=
  LinearOrder.lift' fnZeroOrderKey lem_zeroOrderKey_injective

/-- Strict member-sensitive precedence. -/
def PZeroMemberPrecedes
    (zEarlier zLater : TNonTrivialZetaZero) : Prop :=
  zEarlier < zLater

/-- The public order is exactly height-first, radial-position-second. -/
theorem thm_zeroMemberPrecedes_iff_height_radial_lex
    (zEarlier zLater : TNonTrivialZetaZero) :
    PZeroMemberPrecedes zEarlier zLater ↔
      rZeroHeight zEarlier < rZeroHeight zLater ∨
        (rZeroHeight zEarlier = rZeroHeight zLater ∧
          rZeroRadialPosition zEarlier < rZeroRadialPosition zLater) := by
  change fnZeroOrderKey zEarlier < fnZeroOrderKey zLater ↔ _
  exact Prod.Lex.toLex_lt_toLex

theorem thm_zeroMemberPrecedes_irreflexive
    (zZero : TNonTrivialZetaZero) :
    ¬ PZeroMemberPrecedes zZero zZero :=
  lt_irrefl zZero

theorem thm_zeroMemberPrecedes_transitive
    {zFirst zSecond zThird : TNonTrivialZetaZero}
    (hFirstSecond : PZeroMemberPrecedes zFirst zSecond)
    (hSecondThird : PZeroMemberPrecedes zSecond zThird) :
    PZeroMemberPrecedes zFirst zThird :=
  lt_trans hFirstSecond hSecondThird

theorem thm_zeroMemberPrecedes_asymmetric
    {zEarlier zLater : TNonTrivialZetaZero}
    (hEarlierLater : PZeroMemberPrecedes zEarlier zLater) :
    ¬ PZeroMemberPrecedes zLater zEarlier :=
  LT.lt.asymm hEarlierLater

theorem thm_distinctZeroMembers_comparable
    {zLeftZero zRightZero : TNonTrivialZetaZero}
    (hDistinct : zLeftZero ≠ zRightZero) :
    PZeroMemberPrecedes zLeftZero zRightZero ∨
      PZeroMemberPrecedes zRightZero zLeftZero :=
  lt_or_gt_of_ne hDistinct

/-- Consecutivity in the global order of all genuine non-trivial zeta zeros. -/
def PZeroMembersConsecutive
    (zEarlier zLater : TNonTrivialZetaZero) : Prop :=
  PZeroMemberPrecedes zEarlier zLater ∧
    ¬ ∃ zBetween : TNonTrivialZetaZero,
      PZeroMemberPrecedes zEarlier zBetween ∧
        PZeroMemberPrecedes zBetween zLater

/-- A passage stores only its ordered endpoints and their genuine global
consecutivity.  Gap and relational nullity remain derived data. -/
structure TZeroPassage where
  zZeroPassageEarlierMember : TNonTrivialZetaZero
  zZeroPassageLaterMember : TNonTrivialZetaZero
  hConsecutive : PZeroMembersConsecutive
    zZeroPassageEarlierMember zZeroPassageLaterMember

/-- Exact oriented height gap of a zero passage. -/
def rZeroHeightGap (tPassage : TZeroPassage) : ℝ :=
  rZeroHeight tPassage.zZeroPassageLaterMember -
    rZeroHeight tPassage.zZeroPassageEarlierMember

/-- Relational nullity is derived exactly from the passage height gap. -/
def PZeroPassageRelationNull (tPassage : TZeroPassage) : Prop :=
  rZeroHeightGap tPassage = 0

/-- Relational non-nullity is the negation of derived nullity. -/
def PZeroPassageRelationNonNull (tPassage : TZeroPassage) : Prop :=
  ¬ PZeroPassageRelationNull tPassage

theorem thm_zeroPassage_members_distinct (tPassage : TZeroPassage) :
    tPassage.zZeroPassageEarlierMember ≠
      tPassage.zZeroPassageLaterMember :=
  ne_of_lt tPassage.hConsecutive.1

theorem thm_zeroPassage_heightGap_nonnegative (tPassage : TZeroPassage) :
    0 ≤ rZeroHeightGap tPassage := by
  have hOrder := tPassage.hConsecutive.1
  rw [thm_zeroMemberPrecedes_iff_height_radial_lex] at hOrder
  unfold rZeroHeightGap
  rcases hOrder with hHeightStrict | hHeightEqual
  · exact sub_nonneg.mpr (le_of_lt hHeightStrict)
  · exact sub_nonneg.mpr hHeightEqual.1.le

theorem thm_zeroPassage_sameHeight_heightGap_zero
    (tPassage : TZeroPassage)
    (hSameHeight :
      rZeroHeight tPassage.zZeroPassageEarlierMember =
        rZeroHeight tPassage.zZeroPassageLaterMember) :
    rZeroHeightGap tPassage = 0 := by
  exact sub_eq_zero.mpr hSameHeight.symm

theorem thm_zeroPassage_heightGap_zero_iff_sameHeight
    (tPassage : TZeroPassage) :
    rZeroHeightGap tPassage = 0 ↔
      rZeroHeight tPassage.zZeroPassageEarlierMember =
        rZeroHeight tPassage.zZeroPassageLaterMember := by
  unfold rZeroHeightGap
  exact sub_eq_zero.trans eq_comm

/-- Every exact height fiber is finite, by injection into the F01 bounded
ordinate window `(T-1,T]`. -/
theorem thm_zeroHeightFiber_finite (rHeight : ℝ) :
    (sZeroHeightFiber rHeight).Finite := by
  have hImageFinite :
      (cNonTrivialZetaZero '' sZeroHeightFiber rHeight).Finite := by
    apply (thm_nonTrivialZetaZerosInOrdinateWindow_finite
      (rHeight - 1) rHeight).subset
    intro cPoint hImage
    rcases hImage with ⟨zZero, hFiber, rfl⟩
    refine ⟨zZero.2, ?_, ?_⟩
    · change rHeight - 1 < rZeroHeight zZero
      rw [hFiber]
      linarith
    · exact hFiber.le
  exact Set.Finite.of_finite_image hImageFinite (by
    intro zLeftZero hLeftFiber zRightZero hRightFiber hSupport
    exact lem_sameComplexSupport_sameNonTrivialZetaZero hSupport)

/-- Generic finite-order adjacency: a finite subset of a linear order with
two distinct members contains an internally adjacent oriented pair. -/
theorem thm_finiteLinearOrderSet_existsConsecutivePair
    {TMember : Type*} [LinearOrder TMember]
    (sMembers : Set TMember) (hFinite : sMembers.Finite)
    {zFirst zSecond : TMember}
    (hFirstMember : zFirst ∈ sMembers)
    (hSecondMember : zSecond ∈ sMembers)
    (hDistinct : zFirst ≠ zSecond) :
    ∃ zEarlier ∈ sMembers, ∃ zLater ∈ sMembers,
      zEarlier < zLater ∧
        ¬ ∃ zBetween ∈ sMembers,
          zEarlier < zBetween ∧ zBetween < zLater := by
  classical
  let zLower := min zFirst zSecond
  have hLowerMember : zLower ∈ sMembers := by
    rcases le_total zFirst zSecond with h | h
    · simpa [zLower, min_eq_left h] using hFirstMember
    · simpa [zLower, min_eq_right h] using hSecondMember
  have hSomeAbove : ∃ zMember ∈ sMembers, zLower < zMember := by
    rcases lt_or_gt_of_ne hDistinct with hFirstSecond | hSecondFirst
    · exact ⟨zSecond, hSecondMember, by simpa [zLower, min_eq_left hFirstSecond.le]⟩
    · exact ⟨zFirst, hFirstMember, by simpa [zLower, min_eq_right hSecondFirst.le]⟩
  let sAbove : Set TMember := {zMember | zMember ∈ sMembers ∧ zLower < zMember}
  have hAboveFinite : sAbove.Finite := hFinite.subset (by
    intro zMember hMember
    exact hMember.1)
  have hAboveNonempty : sAbove.Nonempty := by
    rcases hSomeAbove with ⟨zMember, hMember, hAbove⟩
    exact ⟨zMember, hMember, hAbove⟩
  let fAbove := hAboveFinite.toFinset
  have hFinsetAboveNonempty : fAbove.Nonempty := by
    simpa [fAbove] using hAboveNonempty
  let zLeastAbove := fAbove.min' hFinsetAboveNonempty
  have hLeastAboveSet : zLeastAbove ∈ sAbove := by
    simpa [fAbove, zLeastAbove] using
      (Finset.min'_mem fAbove hFinsetAboveNonempty)
  refine ⟨zLower, hLowerMember, zLeastAbove, hLeastAboveSet.1,
    hLeastAboveSet.2, ?_⟩
  rintro ⟨zBetween, hBetweenMember, hLowerBetween, hBetweenLeast⟩
  have hBetweenAbove : zBetween ∈ sAbove :=
    ⟨hBetweenMember, hLowerBetween⟩
  have hLeastLeBetween : zLeastAbove ≤ zBetween := by
    exact Finset.min'_le _ _ (by simpa [fAbove] using hBetweenAbove)
  exact (not_lt_of_ge hLeastLeBetween) hBetweenLeast

lemma lem_betweenSameHeight_membership
    {rHeight : ℝ} {zEarlier zBetween zLater : TNonTrivialZetaZero}
    (hEarlierFiber : zEarlier ∈ sZeroHeightFiber rHeight)
    (hLaterFiber : zLater ∈ sZeroHeightFiber rHeight)
    (hEarlierBetween : PZeroMemberPrecedes zEarlier zBetween)
    (hBetweenLater : PZeroMemberPrecedes zBetween zLater) :
    zBetween ∈ sZeroHeightFiber rHeight := by
  rw [thm_zeroMemberPrecedes_iff_height_radial_lex] at hEarlierBetween hBetweenLater
  change rZeroHeight zBetween = rHeight
  change rZeroHeight zEarlier = rHeight at hEarlierFiber
  change rZeroHeight zLater = rHeight at hLaterFiber
  rcases hEarlierBetween with hEarlierHeight | hEarlierEqual
  · rcases hBetweenLater with hLaterHeight | hLaterEqual
    · rw [hEarlierFiber] at hEarlierHeight
      rw [hLaterFiber] at hLaterHeight
      linarith
    · exact hLaterEqual.1.trans hLaterFiber
  · exact hEarlierEqual.1.symm.trans hEarlierFiber

/-- A finite exact fiber containing two distinct members has a pair that is
consecutive in the global zero order, not merely in the induced fiber order. -/
theorem thm_zeroHeightFiber_twoMembers_existsGlobalConsecutivePair
    (rHeight : ℝ) {zFirst zSecond : TNonTrivialZetaZero}
    (hFirstFiber : zFirst ∈ sZeroHeightFiber rHeight)
    (hSecondFiber : zSecond ∈ sZeroHeightFiber rHeight)
    (hDistinct : zFirst ≠ zSecond) :
    ∃ zEarlier ∈ sZeroHeightFiber rHeight,
      ∃ zLater ∈ sZeroHeightFiber rHeight,
        PZeroMembersConsecutive zEarlier zLater := by
  rcases thm_finiteLinearOrderSet_existsConsecutivePair
      (sZeroHeightFiber rHeight) (thm_zeroHeightFiber_finite rHeight)
      hFirstFiber hSecondFiber hDistinct with
    ⟨zEarlier, hEarlierFiber, zLater, hLaterFiber,
      hEarlierLater, hNoFiberBetween⟩
  refine ⟨zEarlier, hEarlierFiber, zLater, hLaterFiber,
    hEarlierLater, ?_⟩
  rintro ⟨zBetween, hEarlierBetween, hBetweenLater⟩
  exact hNoFiberBetween ⟨zBetween,
    lem_betweenSameHeight_membership hEarlierFiber hLaterFiber
      hEarlierBetween hBetweenLater,
    hEarlierBetween, hBetweenLater⟩

/-- F03's actual OFF source and its actual functional mirror are two distinct
members of the exact source-height fiber. -/
theorem thm_offCriticalLineUpperZero_hasTwoDistinctFiberMembers
    (zOffUpper : TOffCriticalLineUpperZero) :
    zOffUpperOriginal zOffUpper ∈
        sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper)) ∧
      zOffUpperMirror zOffUpper ∈
        sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper)) ∧
      zOffUpperOriginal zOffUpper ≠ zOffUpperMirror zOffUpper := by
  have hMirror :=
    thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror zOffUpper
  exact ⟨rfl, hMirror.2.2.2.2.2.1, hMirror.2.2.1⟩

/-- An upper OFF zero yields at least one genuine internal globally consecutive
passage in its exact fiber; that same passage has zero height gap and derived
null relation.  No uniqueness among all possible fiber passages is asserted. -/
theorem thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage
    (zOffUpper : TOffCriticalLineUpperZero) :
    ∃ tPassage : TZeroPassage,
      tPassage.zZeroPassageEarlierMember ∈
          sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper)) ∧
        tPassage.zZeroPassageLaterMember ∈
          sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper)) ∧
        tPassage.zZeroPassageEarlierMember ≠
          tPassage.zZeroPassageLaterMember ∧
        rZeroHeight tPassage.zZeroPassageEarlierMember =
          rZeroHeight tPassage.zZeroPassageLaterMember ∧
        rZeroHeightGap tPassage = 0 ∧
        PZeroPassageRelationNull tPassage := by
  rcases thm_offCriticalLineUpperZero_hasTwoDistinctFiberMembers zOffUpper with
    ⟨hOriginalFiber, hMirrorFiber, hDistinct⟩
  rcases thm_zeroHeightFiber_twoMembers_existsGlobalConsecutivePair
      (rZeroHeight (zOffUpperOriginal zOffUpper))
      hOriginalFiber hMirrorFiber hDistinct with
    ⟨zEarlier, hEarlierFiber, zLater, hLaterFiber, hConsecutive⟩
  let tPassage : TZeroPassage := ⟨zEarlier, zLater, hConsecutive⟩
  have hSameHeight : rZeroHeight zEarlier = rZeroHeight zLater := by
    exact hEarlierFiber.trans hLaterFiber.symm
  have hGapZero : rZeroHeightGap tPassage = 0 :=
    thm_zeroPassage_sameHeight_heightGap_zero tPassage hSameHeight
  exact ⟨tPassage, hEarlierFiber, hLaterFiber,
    thm_zeroPassage_members_distinct tPassage,
    hSameHeight, hGapZero, hGapZero⟩

/-- Passage proof fields are propositions: fixed endpoints determine one
passage value. -/
@[ext]
theorem TZeroPassage.ext
    {tLeftPassage tRightPassage : TZeroPassage}
    (hEarlier : tLeftPassage.zZeroPassageEarlierMember =
      tRightPassage.zZeroPassageEarlierMember)
    (hLater : tLeftPassage.zZeroPassageLaterMember =
      tRightPassage.zZeroPassageLaterMember) :
    tLeftPassage = tRightPassage := by
  cases tLeftPassage
  cases tRightPassage
  cases hEarlier
  cases hLater
  rfl

end

end RHV2Fresh
