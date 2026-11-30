/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicCrossCurrent

/-!
# E239–E241 — sonde ProbeE240_TwoContactCurrent (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e240_harmonic_current/ProbeE240_TwoContactCurrent.lean`. Hypothèses exactement celles de `radial_conservation_anchored`
(`DemonstrationChain.lean:399`). Route : égalité du rapport des courants réduits aux deux premiers contacts du départ ; le but est RÉÉCRIT exactement en cette égalité (`contact_current_transport_iff`).
Composé : théorèmes FERMÉS du dépôt. Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE240_TwoContactCurrent (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  rw [← contact_current_transport_iff ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩ hOn (k := 0) (k' := 1) (by norm_num)]
  have hRatio := currentRatio_eq (zeroDepth ⟨p.zEarlierMember, hE⟩) (zeroDepth ⟨p.zLaterMember, hL⟩)
  have hMono := @currentRatio_strictMono
  have hWindingFree := @winding_admissible_current_free
  have hNormRatio := @two_point_current_iff_norm_ratio
  have hTowerRatioSq := fun {x : ℝ} (hx : 0 < x) =>
    currentRatio_eq_tower_ratio_sq ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩ hx
  trace_state

end RHV6Fresh
