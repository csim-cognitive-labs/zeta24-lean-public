/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prelude
import RHV2Fresh.Zeta.ZeroDomain
import RHV2Fresh.Zeta.ReflectionAnalytic

/-!
# RHV2 Fresh: concrete mirror system of zeta zeros

The carrier is exactly the F01 set of genuine open-strip zeros.  Reflection,
conjugation, multiplicity, and bounded-window finiteness are packages of the
theorems already proved in F01/F02.  An off-critical quartet stores only its
upper source; all four members are deterministic symmetry images.
-/

namespace RHV2Fresh

open Complex Set
open scoped ComplexConjugate

noncomputable section

/-- Being off the critical line is a property of an existing genuine F01 zero. -/
def PIsOffCriticalLine (zZero : TNonTrivialZetaZero) : Prop :=
  rZeroRadialPosition zZero ≠ 1 / 2

/-- A package of already-proved facts about a concrete family of distinct
zero points.  Its multiplicity has the typed F01 member as domain and therefore
cannot duplicate carrier members. -/
structure TCriticalZeroFamily where
  sCarrier : Set ℂ
  fnMultiplicity : TNonTrivialZetaZero → ℕ
  fnMirror : TNonTrivialZetaZero → TNonTrivialZetaZero
  hMirrorSupport : ∀ zZero,
    cNonTrivialZetaZero (fnMirror zZero) =
      fnCriticalMirror (cNonTrivialZetaZero zZero)
  hMirrorMultiplicity : ∀ zZero,
    fnMultiplicity (fnMirror zZero) = fnMultiplicity zZero
  hWindowFinite : ∀ rLowerHeight rUpperHeight,
    {cPoint | cPoint ∈ sCarrier ∧
      rLowerHeight < cPoint.im ∧ cPoint.im ≤ rUpperHeight}.Finite

/-- The unique concrete family used by RHV2: precisely the F01 zeros, with
F01 multiplicity and the F02 functional mirror. -/
def tRiemannCriticalZeroFamily : TCriticalZeroFamily where
  sCarrier := sNonTrivialZetaZeroPoints
  fnMultiplicity := nZetaZeroMultiplicity
  fnMirror := fnMirrorNonTrivialZetaZero
  hMirrorSupport := lem_mirrorNonTrivialZetaZero_complexSupport
  hMirrorMultiplicity := thm_criticalMirror_preservesZetaZeroMultiplicity
  hWindowFinite := by
    intro rLowerHeight rUpperHeight
    simpa [sNonTrivialZetaZeroPoints,
      sNonTrivialZetaZerosInOrdinateWindow, and_assoc] using
      thm_nonTrivialZetaZerosInOrdinateWindow_finite
        rLowerHeight rUpperHeight

theorem thm_riemannCriticalZeroFamily_carrier_exact :
    tRiemannCriticalZeroFamily.sCarrier = sNonTrivialZetaZeroPoints :=
  rfl

theorem thm_riemannCriticalZeroFamily_multiplicity_exact
    (zZero : TNonTrivialZetaZero) :
    tRiemannCriticalZeroFamily.fnMultiplicity zZero =
      nZetaZeroMultiplicity zZero :=
  rfl

theorem thm_riemannCriticalZeroFamily_window_finite
    (rLowerHeight rUpperHeight : ℝ) :
    {cPoint |
      cPoint ∈ tRiemannCriticalZeroFamily.sCarrier ∧
        rLowerHeight < cPoint.im ∧ cPoint.im ≤ rUpperHeight}.Finite :=
  tRiemannCriticalZeroFamily.hWindowFinite rLowerHeight rUpperHeight

theorem thm_riemannCriticalZeroFamily_closedUnderMirror
    (zZero : TNonTrivialZetaZero) :
    cNonTrivialZetaZero (tRiemannCriticalZeroFamily.fnMirror zZero) ∈
      tRiemannCriticalZeroFamily.sCarrier := by
  exact (tRiemannCriticalZeroFamily.fnMirror zZero).2

@[simp]
theorem thm_typedCriticalMirror_sameHeight (zZero : TNonTrivialZetaZero) :
    rZeroHeight (fnMirrorNonTrivialZetaZero zZero) = rZeroHeight zZero := by
  simp [rZeroHeight, lem_mirrorNonTrivialZetaZero_complexSupport]

@[simp]
theorem thm_typedCriticalMirror_radialPosition_complement
    (zZero : TNonTrivialZetaZero) :
    rZeroRadialPosition (fnMirrorNonTrivialZetaZero zZero) =
      1 - rZeroRadialPosition zZero := by
  simp [rZeroRadialPosition, lem_mirrorNonTrivialZetaZero_complexSupport]

theorem thm_typedCriticalMirror_fixed_iff_centrality
    (zZero : TNonTrivialZetaZero) :
    fnMirrorNonTrivialZetaZero zZero = zZero ↔
      rZeroRadialPosition zZero = 1 / 2 := by
  constructor
  · intro hFixed
    have hSupport := congrArg cNonTrivialZetaZero hFixed
    rw [lem_mirrorNonTrivialZetaZero_complexSupport] at hSupport
    exact (thm_criticalMirror_fixed_iff_realPart_half
      (cNonTrivialZetaZero zZero)).mp hSupport
  · intro hCentral
    apply lem_sameComplexSupport_sameNonTrivialZetaZero
    rw [lem_mirrorNonTrivialZetaZero_complexSupport]
    apply (thm_criticalMirror_fixed_iff_realPart_half
      (cNonTrivialZetaZero zZero)).mpr
    simpa [rZeroRadialPosition] using hCentral

/-- The typed mirror is an involution with the exact height and radial
coordinate laws used by the concrete family. -/
theorem thm_typedCriticalMirror_involution_height_radial
    (zZero : TNonTrivialZetaZero) :
    fnMirrorNonTrivialZetaZero (fnMirrorNonTrivialZetaZero zZero) = zZero ∧
    rZeroHeight (fnMirrorNonTrivialZetaZero zZero) = rZeroHeight zZero ∧
    rZeroRadialPosition (fnMirrorNonTrivialZetaZero zZero) =
      1 - rZeroRadialPosition zZero := by
  refine ⟨?_, thm_typedCriticalMirror_sameHeight zZero,
    thm_typedCriticalMirror_radialPosition_complement zZero⟩
  apply lem_sameComplexSupport_sameNonTrivialZetaZero
  rw [lem_mirrorNonTrivialZetaZero_complexSupport,
    lem_mirrorNonTrivialZetaZero_complexSupport,
    thm_criticalMirror_involutive]

theorem thm_offCriticalLineZero_hasDistinctMirror
    (zZero : TNonTrivialZetaZero) (hOff : PIsOffCriticalLine zZero) :
    zZero ≠ fnMirrorNonTrivialZetaZero zZero := by
  intro hEqual
  apply hOff
  exact (thm_typedCriticalMirror_fixed_iff_centrality zZero).mp hEqual.symm

/-- An upper zero together with the fact that this genuine member is OFF. -/
structure TOffCriticalLineUpperZero where
  zUpperZero : TUpperNonTrivialZetaZero
  hOffCriticalLine : PIsOffCriticalLine zUpperZero.1

def zOffUpperOriginal (zOffUpper : TOffCriticalLineUpperZero) :
    TNonTrivialZetaZero :=
  zOffUpper.zUpperZero.1

def zOffUpperMirror (zOffUpper : TOffCriticalLineUpperZero) :
    TNonTrivialZetaZero :=
  fnMirrorNonTrivialZetaZero (zOffUpperOriginal zOffUpper)

/-- An upper OFF source produces two genuine, distinct zeros at exactly the
same positive height, with complementary radial positions. -/
theorem thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror
    (zOffUpper : TOffCriticalLineUpperZero) :
    cNonTrivialZetaZero (zOffUpperOriginal zOffUpper) ∈
        tRiemannCriticalZeroFamily.sCarrier ∧
      cNonTrivialZetaZero (zOffUpperMirror zOffUpper) ∈
        tRiemannCriticalZeroFamily.sCarrier ∧
      zOffUpperOriginal zOffUpper ≠ zOffUpperMirror zOffUpper ∧
      0 < rZeroHeight (zOffUpperOriginal zOffUpper) ∧
      0 < rZeroHeight (zOffUpperMirror zOffUpper) ∧
      rZeroHeight (zOffUpperMirror zOffUpper) =
        rZeroHeight (zOffUpperOriginal zOffUpper) ∧
      rZeroRadialPosition (zOffUpperMirror zOffUpper) =
        1 - rZeroRadialPosition (zOffUpperOriginal zOffUpper) := by
  refine ⟨(zOffUpperOriginal zOffUpper).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (zOffUpperMirror zOffUpper).2
  · exact thm_offCriticalLineZero_hasDistinctMirror _
      zOffUpper.hOffCriticalLine
  · change 0 < zOffUpper.zUpperZero.1.1.im
    exact zOffUpper.zUpperZero.2
  · unfold zOffUpperMirror
    rw [thm_typedCriticalMirror_sameHeight]
    change 0 < zOffUpper.zUpperZero.1.1.im
    exact zOffUpper.zUpperZero.2
  · exact thm_typedCriticalMirror_sameHeight _
  · exact thm_typedCriticalMirror_radialPosition_complement _

/-- A deterministic quartet: only the genuine upper OFF source is stored.
The other three members are definitionally obtained by F02 symmetries. -/
structure TOffCriticalLineQuartet where
  zSource : TOffCriticalLineUpperZero

def zQuartetUpperOriginal (tQuartet : TOffCriticalLineQuartet) :
    TNonTrivialZetaZero :=
  zOffUpperOriginal tQuartet.zSource

def zQuartetUpperMirror (tQuartet : TOffCriticalLineQuartet) :
    TNonTrivialZetaZero :=
  zOffUpperMirror tQuartet.zSource

def zQuartetLowerOriginal (tQuartet : TOffCriticalLineQuartet) :
    TNonTrivialZetaZero :=
  fnConjugateNonTrivialZetaZero (zQuartetUpperOriginal tQuartet)

def zQuartetLowerMirror (tQuartet : TOffCriticalLineQuartet) :
    TNonTrivialZetaZero :=
  fnConjugateNonTrivialZetaZero (zQuartetUpperMirror tQuartet)

theorem thm_offCriticalLineQuartet_exists
    (zUpperZero : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine zUpperZero.1) :
    ∃ tQuartet : TOffCriticalLineQuartet,
      zQuartetUpperOriginal tQuartet = zUpperZero.1 ∧
      zQuartetUpperMirror tQuartet =
        fnMirrorNonTrivialZetaZero zUpperZero.1 ∧
      zQuartetLowerOriginal tQuartet =
        fnConjugateNonTrivialZetaZero zUpperZero.1 ∧
      zQuartetLowerMirror tQuartet =
        fnConjugateNonTrivialZetaZero
          (fnMirrorNonTrivialZetaZero zUpperZero.1) := by
  exact ⟨⟨⟨zUpperZero, hOff⟩⟩, rfl, rfl, rfl, rfl⟩

@[simp]
lemma lem_typedConjugate_radialPosition (zZero : TNonTrivialZetaZero) :
    rZeroRadialPosition (fnConjugateNonTrivialZetaZero zZero) =
      rZeroRadialPosition zZero := by
  simp [rZeroRadialPosition, lem_conjugateNonTrivialZetaZero_complexSupport]

@[simp]
lemma lem_typedConjugate_height (zZero : TNonTrivialZetaZero) :
    rZeroHeight (fnConjugateNonTrivialZetaZero zZero) =
      -rZeroHeight zZero := by
  simp [rZeroHeight, lem_conjugateNonTrivialZetaZero_complexSupport]

private lemma lem_positiveHeight_member_ne_conjugate
    (zZero : TNonTrivialZetaZero) (hHeightPositive : 0 < rZeroHeight zZero) :
    zZero ≠ fnConjugateNonTrivialZetaZero zZero := by
  intro hEqual
  have hHeight := congrArg rZeroHeight hEqual
  rw [lem_typedConjugate_height] at hHeight
  linarith

private lemma lem_positiveHeight_member_ne_conjugateOfSameHeight
    (zUpper zSameHeight : TNonTrivialZetaZero)
    (hUpperPositive : 0 < rZeroHeight zUpper)
    (hSameHeight : rZeroHeight zSameHeight = rZeroHeight zUpper) :
    zUpper ≠ fnConjugateNonTrivialZetaZero zSameHeight := by
  intro hEqual
  have hHeight := congrArg rZeroHeight hEqual
  rw [lem_typedConjugate_height, hSameHeight] at hHeight
  linarith

/-- Under positive height and OFF, all six pairwise distinctions of the four
deterministically derived quartet members follow from their coordinates. -/
theorem thm_offCriticalLineQuartet_members_pairwiseDistinct
    (tQuartet : TOffCriticalLineQuartet) :
    zQuartetUpperOriginal tQuartet ≠ zQuartetUpperMirror tQuartet ∧
    zQuartetUpperOriginal tQuartet ≠ zQuartetLowerOriginal tQuartet ∧
    zQuartetUpperOriginal tQuartet ≠ zQuartetLowerMirror tQuartet ∧
    zQuartetUpperMirror tQuartet ≠ zQuartetLowerOriginal tQuartet ∧
    zQuartetUpperMirror tQuartet ≠ zQuartetLowerMirror tQuartet ∧
    zQuartetLowerOriginal tQuartet ≠ zQuartetLowerMirror tQuartet := by
  have hOff := tQuartet.zSource.hOffCriticalLine
  have hPositive := tQuartet.zSource.zUpperZero.2
  have hSameHeight :
      rZeroHeight (zQuartetUpperMirror tQuartet) =
        rZeroHeight (zQuartetUpperOriginal tQuartet) := by
    exact thm_typedCriticalMirror_sameHeight _
  have hUpperDistinct :
      zQuartetUpperOriginal tQuartet ≠ zQuartetUpperMirror tQuartet :=
    thm_offCriticalLineZero_hasDistinctMirror _ hOff
  refine ⟨hUpperDistinct,
    lem_positiveHeight_member_ne_conjugate _ hPositive,
    lem_positiveHeight_member_ne_conjugateOfSameHeight _ _ hPositive hSameHeight,
    ?_, lem_positiveHeight_member_ne_conjugate _ (hSameHeight.symm ▸ hPositive), ?_⟩
  · exact lem_positiveHeight_member_ne_conjugateOfSameHeight _ _
      (hSameHeight.symm ▸ hPositive) hSameHeight.symm
  · intro hLowerEqual
    apply hUpperDistinct
    apply lem_sameComplexSupport_sameNonTrivialZetaZero
    have hSupport := congrArg cNonTrivialZetaZero hLowerEqual
    simp only [zQuartetLowerOriginal, zQuartetLowerMirror,
      lem_conjugateNonTrivialZetaZero_complexSupport] at hSupport
    exact (starRingEnd ℂ).injective hSupport

/-- Every quartet member has the analytic multiplicity of its upper source;
no new multiplicity principle is introduced. -/
theorem thm_offCriticalLineQuartet_multiplicity_locked
    (tQuartet : TOffCriticalLineQuartet) :
    nZetaZeroMultiplicity (zQuartetUpperMirror tQuartet) =
        nZetaZeroMultiplicity (zQuartetUpperOriginal tQuartet) ∧
    nZetaZeroMultiplicity (zQuartetLowerOriginal tQuartet) =
        nZetaZeroMultiplicity (zQuartetUpperOriginal tQuartet) ∧
    nZetaZeroMultiplicity (zQuartetLowerMirror tQuartet) =
        nZetaZeroMultiplicity (zQuartetUpperOriginal tQuartet) := by
  refine ⟨thm_criticalMirror_preservesZetaZeroMultiplicity _,
    thm_complexConjugate_preservesZetaZeroMultiplicity _, ?_⟩
  unfold zQuartetLowerMirror zQuartetUpperMirror zOffUpperMirror
    zQuartetUpperOriginal zOffUpperOriginal
  rw [thm_complexConjugate_preservesZetaZeroMultiplicity,
    thm_criticalMirror_preservesZetaZeroMultiplicity]

/-- The lower conjugates neither delete nor fuse the two upper identities.
This is purely a statement about finite sets of members, with no numerical
sum or compensating constellation. -/
theorem thm_offCriticalLineQuartet_upperPair_notFusedByConjugates
    (tQuartet : TOffCriticalLineQuartet) :
    zQuartetUpperOriginal tQuartet ≠ zQuartetUpperMirror tQuartet ∧
    Disjoint
      ({zQuartetUpperOriginal tQuartet,
        zQuartetUpperMirror tQuartet} : Set TNonTrivialZetaZero)
      ({zQuartetLowerOriginal tQuartet,
        zQuartetLowerMirror tQuartet} : Set TNonTrivialZetaZero) := by
  rcases thm_offCriticalLineQuartet_members_pairwiseDistinct tQuartet with
    ⟨hUpper, hUpperOriginalLowerOriginal, hUpperOriginalLowerMirror,
      hUpperMirrorLowerOriginal, hUpperMirrorLowerMirror, hLower⟩
  constructor
  · exact hUpper
  · rw [Set.disjoint_left]
    intro zZero hUpperMember hLowerMember
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hUpperMember hLowerMember
    rcases hUpperMember with hUpperMember | hUpperMember <;>
      rcases hLowerMember with hLowerMember | hLowerMember
    · exact hUpperOriginalLowerOriginal
        (hUpperMember.symm.trans hLowerMember)
    · exact hUpperOriginalLowerMirror
        (hUpperMember.symm.trans hLowerMember)
    · exact hUpperMirrorLowerOriginal
        (hUpperMember.symm.trans hLowerMember)
    · exact hUpperMirrorLowerMirror
        (hUpperMember.symm.trans hLowerMember)

end

end RHV2Fresh
