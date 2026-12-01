/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.EffectiveContact

/-!
# Miroir sur les contacts fournis : conséquences intrinsèques

Les deux états restent des entrées explicites : ce module ne prétend pas
construire leurs contacts depuis le zéro. Aucune comparaison d'orientation
entre leurs contacts n'est postulée. La même hauteur produit la même largeur,
et OFF impose des contacts inférieurs distincts par certification inverse.
-/

namespace RHV5Fresh
open RHV3Lean

theorem thm_effectiveMirror_coordinates (z : TUpperNonTrivialZetaZero) :
    (trueTowerCoordinates (zUpperMirrorZero z)).height =
        (trueTowerCoordinates z).height ∧
      (trueTowerCoordinates (zUpperMirrorZero z)).beta =
        1 - (trueTowerCoordinates z).beta :=
  ⟨thm_mirror_sameHeight z.1, thm_mirror_radialPosition z.1⟩

/-- Les Tours sources existent sans état de contacts supposé. -/
theorem thm_off_sourceTowers_distinct
    (z : TUpperNonTrivialZetaZero)
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    tTowerState (zUpperMirrorZero z) ≠ tTowerState z := by
  intro h
  have hz := thm_tTowerState_injective h
  exact thm_offCriticalLine_mirror_distinct hOff (Subtype.ext_iff.mp hz)

theorem thm_effectiveMirror_widths
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (W : TTrueHarmonicTowerState (zUpperMirrorZero z)) :
    Real.log (effectiveContactPlus W) - Real.log (effectiveContactMinus W) =
      Real.log (effectiveContactPlus S) - Real.log (effectiveContactMinus S) := by
  rw [thm_effectiveContacts_width, thm_effectiveContacts_width,
    (thm_effectiveMirror_coordinates z).1]

theorem thm_effectiveMirror_contactMinus_ne
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (W : TTrueHarmonicTowerState (zUpperMirrorZero z))
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    effectiveContactMinus S ≠ effectiveContactMinus W := by
  intro h
  have hz := thm_sameHeight_sameEffectiveMinus_sameMember S W
    (thm_mirror_sameHeight z.1) h
  exact thm_offCriticalLine_mirror_distinct hOff (Subtype.ext_iff.mp hz.symm)

end RHV5Fresh
