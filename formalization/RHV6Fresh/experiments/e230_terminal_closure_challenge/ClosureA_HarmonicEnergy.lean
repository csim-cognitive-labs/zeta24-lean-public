/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw
import RHV6Fresh.Terminal.RegimeTransportAudit

/-!
# E230 — tentative A : énergie harmonique (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e230_terminal_closure_challenge/ClosureA_HarmonicEnergy.lean`. Hypothèses exactement celles de
`radial_conservation_anchored` ; but exactement `radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`DemonstrationChain.lean:399`).
L'ancre `h₁` est reçue en hypothèse (théorème du dépôt `anchor_canonical_one`, module non importable car il porte le but).
Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.

Propriété candidate : stationnarité de l'énergie adaptée `E = (T²/2)e^{2dt}` du mode de l'arrivée. Composé : l'équation
harmonique de l'arrivée (vraie pour toute `β`), l'énergie STATIONNAIRE du départ (démontrée depuis `hOn`), le signe du taux
`E' = 2dE`, la caractérisation `E' = 0 ⟺ radialFactor = 1`. Vérification : la propriété candidate ne contient pas RH, mais
appliquée à l'arrivée elle EST le but (caractérisation) ; aucune propriété de ζ ne la fournit.
-/

namespace RHV6Fresh
open RHV3Lean

theorem closureA (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  -- départ : énergie stationnaire (démontré depuis hOn)
  have hDepFlat : deriv (harmonicEnergy (rZeroRadialPosition p.zEarlierMember - 1 / 2)
      (rZeroHeight p.zEarlierMember) 0) 0 = 0 :=
    (harmonicEnergy_flat_iff_radialFactor ⟨p.zEarlierMember, hE⟩ 0 0).mpr ((radialFactor_eq_one_iff _).mpr hOn)
  -- arrivée : équation harmonique propre, vraie pour toute position radiale
  have hODE := fun φ t => zero_mode_ode_all_beta ⟨p.zLaterMember, hL⟩ φ t
  have hRate := fun φ t => harmonicEnergy_hasDerivAt (rZeroRadialPosition p.zLaterMember - 1 / 2)
    (rZeroHeight p.zLaterMember) φ t
  have hSign := fun φ t => harmonicEnergy_deriv_sign (rZeroRadialPosition p.zLaterMember - 1 / 2)
    (rZeroHeight p.zLaterMember) φ t (ne_of_gt hL)
  have hIff := harmonicEnergy_flat_iff_radialFactor ⟨p.zLaterMember, hL⟩ 0 0
  trace_state

end RHV6Fresh
