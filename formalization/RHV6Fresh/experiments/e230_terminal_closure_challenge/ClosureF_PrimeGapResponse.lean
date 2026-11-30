/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw
import RHV6Fresh.Terminal.RegimeTransportAudit

/-!
# E230 — tentative F : réponse harmonique sur les écarts premiers (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e230_terminal_closure_challenge/ClosureF_PrimeGapResponse.lean`. Hypothèses exactement celles de
`radial_conservation_anchored` ; but exactement `radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`DemonstrationChain.lean:399`).
L'ancre `h₁` est reçue en hypothèse (théorème du dépôt `anchor_canonical_one`, module non importable car il porte le but).
Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.

Propriété candidate : la réponse du mode de l'arrivée sur tous les écarts premiers. Composé : représentation intégrale
de la variation sur un écart, compatibilité avec tous les écarts pour l'arrivée ET pour le profil décalé `ρ_l + 1/4`
(`gap_signature_constraint_vacuous`), télescopage. Les obligations des écarts valent pour toute signature de partie réelle
`> 0` : elles ne contraignent pas `β_l`.
-/

namespace RHV6Fresh
open RHV3Lean

theorem closureF (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  have hIntegral := fun a b => gapVariation_eq_integral ⟨p.zLaterMember, hL⟩ a b
  have hq : StrictMono (fun n : ℕ => ((n : ℝ) + 2)) := fun a b h => by
    simp only; exact_mod_cast Nat.add_lt_add_right h 2
  have hArr := gap_signature_constraint_vacuous (zeroPoint_re_pos ⟨p.zLaterMember, hL⟩) (fun n : ℕ => ((n : ℝ) + 2))
    (by norm_num) hq
  have hpos : 0 < (zeroPoint ⟨p.zLaterMember, hL⟩ + (1 / 4 : ℝ)).re := by
    simp; linarith [zeroPoint_re_pos ⟨p.zLaterMember, hL⟩]
  have hShift := gap_signature_constraint_vacuous hpos (fun n : ℕ => ((n : ℝ) + 2)) (by norm_num) hq
  trace_state

end RHV6Fresh
