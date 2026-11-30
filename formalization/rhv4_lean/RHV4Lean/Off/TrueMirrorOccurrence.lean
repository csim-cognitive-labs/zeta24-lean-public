/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Prime.TwoSidedCorrespondence
import RHV4Lean.Zeta.TrueOffMirror

/-!
# RHV4 L7: miroir vrai, avec occurrence membre-sensible propre

Ce module construit le vrai miroir de zêta. Il établit qu'un miroir OFF est
distinct, de même hauteur, mais conserve une occurrence `M^Z` propre et
distincte. Aucune compatibilité du miroir avec l'occurrence du médian original
n'est formulée.
-/

namespace RHV4Lean

open RHV3Lean

noncomputable def trueMirrorOf
    (z : TUpperNonTrivialZetaZero) : TUpperNonTrivialZetaZero :=
  zUpperMirrorZero z

theorem thm_rhv4_trueMirror_height
    (z : TUpperNonTrivialZetaZero) :
    rZeroHeight (trueMirrorOf z).1 = rZeroHeight z.1 :=
  thm_mirror_sameHeight z.1

theorem thm_rhv4_trueMirror_beta
    (z : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition (trueMirrorOf z).1 =
      1 - rZeroRadialPosition z.1 :=
  thm_mirror_radialPosition z.1

theorem thm_rhv4_trueMirror_distinct_of_off
    (z : TUpperNonTrivialZetaZero)
    (hoff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    trueMirrorOf z ≠ z := by
  intro h
  exact thm_offCriticalLine_mirror_distinct hoff (Subtype.ext_iff.mp h)

/-- `M^Z=M WITH FIBER` ne fusionne pas le miroir et le membre original : sous
OFF leurs occurrences membre-sensibles sont distinctes, bien qu'elles vivent
dans la même histoire première canonique. -/
theorem thm_rhv4_trueMirror_ownMZOccurrence
    (z : TUpperNonTrivialZetaZero)
    (hoff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    nMemberMZOccurrence (trueMirrorOf z) ≠ nMemberMZOccurrence z :=
  thm_rhv4_distinctMembers_distinctMZOccurrences
    (thm_rhv4_trueMirror_distinct_of_off z hoff)

end RHV4Lean
