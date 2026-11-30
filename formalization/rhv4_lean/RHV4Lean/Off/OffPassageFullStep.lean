/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Off.OffSameHeightPassage
import RHV4Lean.Off.SameHeightFullStep

/-!
# RHV4 — le vrai passage OFF extrait ne peut réaliser un full-step inter-Tours

Cette composition reste purement analytique du côté du déplacement : OFF sert
uniquement à produire un vrai passage consécutif de même hauteur et de positions
radiales distinctes.  Pour ce passage réel, le calcul de phase montre qu'aucun
choix de coordonnées entières `kEarlier,kLater` ne peut rendre le déplacement
inter-Tours égal à `pi/T`.

Le théorème ne dit PAS encore que la grammaire exige ce déplacement : cette
identification appartient au raccord M3/provenance, qui doit porter sur le même
passage authentique.
-/

namespace RHV4Lean

open RHV3Lean

/-- Un OFF supérieur produit un passage authentique dont le déplacement réel
inter-Tours, à n'importe quelles adresses internes, diffère du full-step. -/
theorem thm_rhv4_off_exists_passage_shift_ne_fullStep
    (zOff : TOffCriticalLineUpperZero) :
    ∃ P : TZeroPassage,
      0 < rZeroHeight P.zEarlierMember ∧
      rZeroHeight P.zLaterMember = rZeroHeight P.zEarlierMember ∧
      rZeroRadialPosition P.zLaterMember ≠
        rZeroRadialPosition P.zEarlierMember ∧
      ∀ kEarlier kLater : ℤ,
        (towerPhase (rZeroRadialPosition P.zLaterMember)
            (rZeroHeight P.zEarlierMember) -
          towerPhase (rZeroRadialPosition P.zEarlierMember)
            (rZeroHeight P.zEarlierMember) +
          (((kLater - kEarlier : ℤ) : ℝ) * Real.pi)) /
            rZeroHeight P.zEarlierMember ≠
          Real.pi / rZeroHeight P.zEarlierMember := by
  obtain ⟨P, hT, hSame, hBetaNe⟩ :=
    thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage zOff
  refine ⟨P, hT, hSame, hBetaNe, ?_⟩
  intro kEarlier kLater
  exact thm_sameHeightDistinctBeta_shift_ne_fullStep
    (thm_zeroRadialPosition_positive P.zEarlierMember)
    (thm_zeroRadialPosition_positive P.zLaterMember)
    hT hBetaNe kEarlier kLater

end RHV4Lean
