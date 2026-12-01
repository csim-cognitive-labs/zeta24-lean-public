/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Zeta.TrueOffMirror
import RHV5Fresh.Prime.HeightEventPrimeGap
import RHV3Lean.Objects.OffFibreAndPassage

/-!
# RHV4 — OFF produces a genuine same-height consecutive member passage

The functional symmetry does not allow us to assume that the original member
and its mirror are themselves globally adjacent.  The existing fibre argument
extracts a genuine globally consecutive passage inside the same height fibre.

The corrected RHV4 event semantics is imported explicitly: same height means
the same HEIGHT EVENT and therefore no increment of the prime EVENT.  This file
does not identify the grammatical bond with `π/T` and does not use the old
full-step route.
-/

namespace RHV5Fresh

open RHV3Lean

/-- An upper OFF zero produces a genuine consecutive member passage whose two
members both lie at the source OFF height. -/
theorem thm_rhv4_off_exists_sameHeight_consecutivePassage
    (zOff : {z : TUpperNonTrivialZetaZero // PIsOffCriticalLine z.1}) :
    ∃ P : TZeroPassage,
      rZeroHeight P.zEarlierMember = rZeroHeight zOff.1.1 ∧
      rZeroHeight P.zLaterMember = rZeroHeight zOff.1.1 := by
  obtain ⟨zMirror, hDistinct, hSameHeight, _⟩ := trueOffMirror zOff.1 zOff.2
  have hDistinctMember : zOff.1.1 ≠ zMirror.1 := by
    intro h
    exact hDistinct (Subtype.ext h.symm)
  obtain ⟨zEarlier, zLater, hEarlier, hLater, hConsecutive⟩ :=
    thm_existsConsecutiveInFiber hDistinctMember hSameHeight.symm
  exact ⟨⟨zEarlier, zLater, hConsecutive⟩, hEarlier, hLater⟩

/-- The endpoints of the extracted passage have distinct radial positions.
Otherwise same height + same radial position would be the same genuine zero,
contradicting consecutivity. -/
theorem thm_rhv4_sameHeightPassage_radial_ne
    (P : TZeroPassage)
    (hSameHeight : rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember) :
    rZeroRadialPosition P.zLaterMember ≠
      rZeroRadialPosition P.zEarlierMember := by
  intro hRadial
  have hSupport :
      cZeroSupport P.zLaterMember = cZeroSupport P.zEarlierMember := by
    apply Complex.ext
    · exact hRadial
    · exact hSameHeight
  have hMembers : P.zLaterMember = P.zEarlierMember :=
    thm_zero_identity_of_sameSupport hSupport
  exact (thm_consecutive_members_distinct P.hConsecutive) hMembers.symm

/-- Full OFF member-passage package: authentic passage, common positive height,
and distinct radial positions. -/
theorem thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage
    (zOff : {z : TUpperNonTrivialZetaZero // PIsOffCriticalLine z.1}) :
    ∃ P : TZeroPassage,
      0 < rZeroHeight P.zEarlierMember ∧
      rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember ∧
      rZeroRadialPosition P.zLaterMember ≠
        rZeroRadialPosition P.zEarlierMember := by
  obtain ⟨P, hEarlier, hLater⟩ :=
    thm_rhv4_off_exists_sameHeight_consecutivePassage zOff
  have hPos : 0 < rZeroHeight P.zEarlierMember := by
    rw [hEarlier]
    exact zOff.1.2
  have hSame : rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember :=
    hLater.trans hEarlier.symm
  exact ⟨P, hPos, hSame, thm_rhv4_sameHeightPassage_radial_ne P hSame⟩

end RHV5Fresh
