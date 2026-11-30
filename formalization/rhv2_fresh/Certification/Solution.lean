/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Certification.ChallengeDeps

namespace RHV2Fresh.CertificationF03

theorem comparatorF03_mirror_preserves_true_zero
    (zZero : TNonTrivialZetaZero) :
    PIsNonTrivialZetaZero
      (fnCriticalMirror (cNonTrivialZetaZero zZero)) := by
  exact thm_criticalMirror_preservesNonTrivialZetaZero zZero

theorem comparatorF03_mirror_preserves_multiplicity
    (zZero : TNonTrivialZetaZero) :
    nZetaZeroMultiplicity (fnMirrorNonTrivialZetaZero zZero) =
      nZetaZeroMultiplicity zZero := by
  exact thm_criticalMirror_preservesZetaZeroMultiplicity zZero

theorem comparatorF03_mirror_involution_height_radial
    (zZero : TNonTrivialZetaZero) :
    fnMirrorNonTrivialZetaZero (fnMirrorNonTrivialZetaZero zZero) = zZero ∧
    rZeroHeight (fnMirrorNonTrivialZetaZero zZero) = rZeroHeight zZero ∧
    rZeroRadialPosition (fnMirrorNonTrivialZetaZero zZero) =
      1 - rZeroRadialPosition zZero := by
  exact thm_typedCriticalMirror_involution_height_radial zZero

theorem comparatorF03_zero_window_finite
    (rLowerHeight rUpperHeight : ℝ) :
    {cPoint |
      cPoint ∈ tRiemannCriticalZeroFamily.sCarrier ∧
        rLowerHeight < cPoint.im ∧ cPoint.im ≤ rUpperHeight}.Finite := by
  exact thm_riemannCriticalZeroFamily_window_finite
    rLowerHeight rUpperHeight

theorem comparatorF03_off_upper_distinct_same_height_pair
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
  exact thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror zOffUpper

theorem comparatorF03_off_quartet_constructed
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
  exact thm_offCriticalLineQuartet_exists zUpperZero hOff

theorem comparatorF03_quartet_multiplicity_locked
    (tQuartet : TOffCriticalLineQuartet) :
    nZetaZeroMultiplicity (zQuartetUpperMirror tQuartet) =
        nZetaZeroMultiplicity (zQuartetUpperOriginal tQuartet) ∧
    nZetaZeroMultiplicity (zQuartetLowerOriginal tQuartet) =
        nZetaZeroMultiplicity (zQuartetUpperOriginal tQuartet) ∧
    nZetaZeroMultiplicity (zQuartetLowerMirror tQuartet) =
        nZetaZeroMultiplicity (zQuartetUpperOriginal tQuartet) := by
  exact thm_offCriticalLineQuartet_multiplicity_locked tQuartet

end RHV2Fresh.CertificationF03
