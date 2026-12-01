/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw
import RHV6Fresh.Terminal.RegimeTransportAudit

/-!
# E230 — tentative E : stabilité spectrale des modes (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e230_terminal_closure_challenge/ClosureE_SpectralModes.lean`. Hypothèses exactement celles de
`radial_conservation_anchored` ; but exactement `radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`DemonstrationChain.lean:399`).
L'ancre `h₁` est reçue en hypothèse (théorème du dépôt `anchor_canonical_one`, module non importable car il porte le but).
Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.

Propriété candidate : stabilité du mode (borné sur toute la droite `t = log x`, soit `x → 0⁺` et `x → ∞`). Composé :
stabilité démontrée du mode du départ (depuis `hOn`), caractérisation « mode borné ⟺ `radialFactor = 1` » pour l'arrivée.
Aucun opérateur explicite autoadjoint dont le spectre serait les zéros n'est construit (ni dans Mathlib, ni dans le dépôt) :
le théorème spectral n'a pas d'objet auquel s'appliquer.
-/

namespace RHV6Fresh
open RHV3Lean

theorem closureE (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  have hDepStable : ∃ C : ℝ, ∀ t : ℝ,
      ‖complexMode (rZeroRadialPosition p.zEarlierMember - 1 / 2) (rZeroHeight p.zEarlierMember) t‖ ≤ C :=
    (zero_mode_bounded_iff_radialFactor ⟨p.zEarlierMember, hE⟩).mpr ((radialFactor_eq_one_iff _).mpr hOn)
  have hArrIff := zero_mode_bounded_iff_radialFactor ⟨p.zLaterMember, hL⟩
  have hArrMode := fun x (hx : (0 : ℝ) < x) => zeroTerm_normalized_mode ⟨p.zLaterMember, hL⟩ hx
  trace_state

end RHV6Fresh
