/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GeneratedFrequency
import RHV6Fresh.Terminal.RegimeTransportAudit
open RHV3Lean
namespace RHV6Fresh

/-- Sonde hors build (E326) : le but affiché après `frequencyTaken_of_arithmeticMeeting` est RÉFUTABLE dans le contexte du
théorème ouvert : sous `β_w < 1/2`, `ArithmeticMeeting T_w (lineContact T_w 0)` est faux (le signal de `w` lui-même est dans
toute représentation). Le but affiché est donc `False` déguisé. -/
theorem displayed_goal_refuted (w : TrueZero) (hZone : rZeroRadialPosition w.1 < 1 / 2) :
    ¬ ArithmeticMeeting (rZeroHeight w.1) (lineContact (rZeroHeight w.1) 0) := by
  intro h
  have hm := (arithmeticMeeting_iff_meetingOnLine _).mp h w rfl
  have := (meeting_on_line_iff w).mp hm
  linarith

/-- Sonde hors build (E326) : réduction de `w` au zéro d'arrivée lui-même. Sous l'historique ON, un zéro bas `w` à la hauteur
de l'arrivée qui n'est pas l'arrivée ne peut que la suivre (sinon il la précède et est ON) ; et l'arrivée est au plus aussi basse
que tout zéro de sa fibre ; donc l'arrivée elle-même est sous un demi. Le paramètre `w` général n'ajoute rien. -/
theorem arrival_low_of_low_in_fiber (p : TZeroPassage) (hV : VerticalPassage p) (w : TrueZero)
    (hw : rZeroHeight w.1 = rZeroHeight p.zLaterMember) (hZone : rZeroRadialPosition w.1 < 1 / 2) :
    rZeroRadialPosition p.zLaterMember < 1 / 2 :=
  lt_of_le_of_lt (arrival_radial_le_fiber p hV w.1 hw) hZone

end RHV6Fresh
