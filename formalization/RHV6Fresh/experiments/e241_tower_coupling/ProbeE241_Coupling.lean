/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicCrossCurrent

/-!
# E239–E241 — sonde ProbeE241_Coupling (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e241_tower_coupling/ProbeE241_Coupling.lean`. Hypothèses exactement celles de `radial_conservation_anchored`
(`DemonstrationChain.lean:399`). Route : courant croisé départ / arrivée, partie symétrique, paire miroir, courant collectif, contre-modèle d'enroulement.
Composé : théorèmes FERMÉS du dépôt. Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE241_Coupling (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  have hCross := fun t : ℝ => crossCurrent_symm_eq 0 (rZeroHeight p.zEarlierMember)
    (zeroDepth ⟨p.zLaterMember, hL⟩) (rZeroHeight p.zLaterMember) t
  have hMirrorBlind := fun t : ℝ =>
    mirror_cross_current_blind (zeroDepth ⟨p.zLaterMember, hL⟩) (rZeroHeight p.zLaterMember) t
  have hMirrorEqDouble := fun t : ℝ =>
    cross_current_mirror_eq_double (zeroDepth ⟨p.zLaterMember, hL⟩) (rZeroHeight p.zLaterMember) t
  have hPairCurrent := fun t : ℝ =>
    mirror_pair_current_eq (zeroDepth ⟨p.zLaterMember, hL⟩) (rZeroHeight p.zLaterMember) t
  have hCollective := @collectiveCurrent_eq_sum
  have hWindingFree := @winding_admissible_current_free
  have hPhaseLock := @crossCurrent_eq_zero_iff
  trace_state

end RHV6Fresh
