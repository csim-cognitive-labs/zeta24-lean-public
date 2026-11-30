/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicCrossCurrent

/-!
# E239–E241 — sonde ProbeE239_FirstZero (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e239_first_zero_causality/ProbeE239_FirstZero.lean`. Hypothèses exactement celles de `radial_conservation_anchored`
(`DemonstrationChain.lean:399`). Route : propriétés du premier zéro (ON, mode borné, courant réduit plat) et leur transmission à l'arrivée.
Composé : théorèmes FERMÉS du dépôt. Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE239_FirstZero (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  have hFirstBounded : ∃ C : ℝ, ∀ t : ℝ,
      ‖complexMode (zeroDepth (canonicalZero 1)) (rZeroHeight (canonicalZero 1).1) t‖ ≤ C :=
    (complexMode_bounded_iff _ _).mpr (by rw [zeroDepth, h₁, sub_self])
  have hFirstCurrentFlat : ∀ t₁ t₂ : ℝ,
      currentRatio (zeroDepth (canonicalZero 1)) (zeroDepth (canonicalZero 1)) t₁ =
        currentRatio (zeroDepth (canonicalZero 1)) (zeroDepth (canonicalZero 1)) t₂ :=
    (currentRatio_const_iff _ _).mpr rfl
  have hTransportFromFirst := fun {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) =>
    two_point_current_transport_iff_radialFactor (canonicalZero 1) ⟨p.zLaterMember, hL⟩ h₁ ht
  have hDepartureTransport := fun {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) =>
    two_point_current_transport_iff_radialFactor ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩ hOn ht
  trace_state

end RHV6Fresh
