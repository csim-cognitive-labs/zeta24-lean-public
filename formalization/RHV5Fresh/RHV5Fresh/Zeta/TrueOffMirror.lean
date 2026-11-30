/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.FunctionalMirror

/-!
# RHV4 L0 — vrai zéro supérieur et miroir fonctionnel

`trueOffMirror` ne fabrique aucun point synthétique. Son témoin est exactement
`zUpperMirrorZero z`, construit dans RHV3 depuis `riemannZeta_conj` et
`riemannZeta_one_sub`.
-/

namespace RHV5Fresh

open RHV3Lean

/-!
SEMANTIC_CONTRACT: L0 / TRUE-OFF-MIRROR.
MATHEMATICAL_PARENT: M0, symétrie fonctionnelle de zêta.
LEAN_INPUTS: un vrai zéro supérieur et l'hypothèse locale qu'il est OFF.
LEAN_OUTPUT: un vrai zéro supérieur miroir, distinct, de même hauteur et de
position radiale `1-beta`.
SAME_MEMBER_CHECK: le premier membre du résultat reste `z`.
SAME_FIBER_CHECK: l'égalité de hauteur est produite par `thm_mirror_sameHeight`.
SAME_PASSAGE_CHECK: sans objet à L0.
SAME_CONTACT_STATE_CHECK: sans objet à L0.
SAME_GAP_CHECK: sans objet à L0.
NO_CIRCULARITY_CHECK: aucun premier, rang, gap, contact ou état de Tour.
FORBIDDEN_DEPENDENCIES: point OFF synthétique, RH, samePrime.
NEXT_CONSUMER: L1 et L9.
-/
theorem trueOffMirror
    (z : TUpperNonTrivialZetaZero)
    (hoff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    ∃ zMirror : TUpperNonTrivialZetaZero,
      zMirror ≠ z ∧
      rZeroHeight zMirror.1 = rZeroHeight z.1 ∧
      rZeroRadialPosition zMirror.1 =
        1 - rZeroRadialPosition z.1 := by
  refine Exists.intro (zUpperMirrorZero z) ?_
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro hSame
    exact thm_offCriticalLine_mirror_distinct hoff (Subtype.ext_iff.mp hSame)
  · exact thm_mirror_sameHeight z.1
  · exact thm_mirror_radialPosition z.1

/-! The height positivity used by every RHV4 Tower is a projection of the same
upper zero; it is not a separately supplied scientific premise. -/
theorem thm_trueMember_height_positive
    (z : TUpperNonTrivialZetaZero) :
    0 < rZeroHeight z.1 :=
  thm_upperZeroHeight_positive z

end RHV5Fresh
