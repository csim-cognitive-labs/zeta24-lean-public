/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.ExactSignalArchitecture

/-!
# E242 — sonde ProbeE242_ExactCurrent (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e242_exact_signal_audit/ProbeE242_ExactCurrent.lean`. Hypothèses exactement celles de
`radial_conservation_anchored` (`DemonstrationChain.lean:399`). Route : signal EXACT `x^ρ/ρ` (coefficients `1/ρ` restaurés) ;
le but est RÉÉCRIT exactement en l'égalité du rapport des courants EXACTS aux deux premiers contacts du départ
(`exact_current_transport_iff_radialFactor`). En contexte : forme polaire, courant croisé exact, interférence exacte,
contacts absolus (`exact_contacts_determine_parameters`), conversion unitaire. Le but non fermé est VOLONTAIRE : aucun `sorry`,
aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE242_ExactCurrent (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  rw [← exact_current_transport_iff_radialFactor ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩ hOn
    (log_contact_ne ⟨p.zEarlierMember, hE⟩ (k := 0) (k' := 1) (by norm_num))]
  have hExactRatio := exactCurrentRatio_eq (exactSignalOf ⟨p.zEarlierMember, hE⟩) (exactSignalOf ⟨p.zLaterMember, hL⟩)
    (thm_zeroRadialPosition_positive _) (thm_zeroRadialPosition_positive _) hE
  have hPolar := exactSignal_polar (exactSignalOf ⟨p.zLaterMember, hL⟩) (thm_zeroRadialPosition_positive _)
  have hCross := exactCross_eq (exactSignalOf ⟨p.zEarlierMember, hE⟩) (exactSignalOf ⟨p.zLaterMember, hL⟩)
    (thm_zeroRadialPosition_positive _) (thm_zeroRadialPosition_positive _)
  have hInterf := exact_interference_normSq (exactSignalOf ⟨p.zEarlierMember, hE⟩) (exactSignalOf ⟨p.zLaterMember, hL⟩)
    (thm_zeroRadialPosition_positive _) (thm_zeroRadialPosition_positive _)
  have hContacts := exact_contacts_determine_parameters ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩
  have hZeroTerm := fun {x : ℝ} (hx : 0 < x) => zeroTerm_eq_exactSignal ⟨p.zLaterMember, hL⟩ hx
  have hMirrorExact := @exact_mirror_cross_lt_double
  trace_state

end RHV6Fresh
