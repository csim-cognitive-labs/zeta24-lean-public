/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.TwoGapWindow
import RHV6Fresh.Terminal.HarmonicRestoringLaw
import RHV6Fresh.Terminal.RegimeTransportAudit
import RHV6Fresh.Terminal.StageCell
import RHV6Fresh.Terminal.InsertionExclusion
import RHV6Fresh.Terminal.ArrivalFiberHypotheses
import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.RegimeWindow
import RHV6Fresh.Terminal.AuthenticPassageProfile

/-!
# E231–E238 — sonde ProbeE235_Determinant : déterminant de deux écarts (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e231_e238_lean_closure_probes/ProbeE235_Determinant.lean`. Hypothèses exactement celles de `radial_conservation_anchored` ;
but exactement `radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`DemonstrationChain.lean:399`, sous `hBelow` il équivaut à `False`).
Composé : théorèmes FERMÉS du dépôt. Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probeE235_Determinant (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  have hSelf := fun q₀ q₁ q₂ => twoGapDet_self (zeroPoint ⟨p.zLaterMember, hL⟩) q₀ q₁ q₂
  have hSwap := fun q₀ q₁ q₂ => twoGapDet_swap (zeroPoint ⟨p.zLaterMember, hL⟩)
    (1 - (starRingEnd ℂ) (zeroPoint ⟨p.zLaterMember, hL⟩)) q₀ q₁ q₂
  have hBlind := fun q₀ q₁ q₂ => twoGap_reading_swap_blind (zeroPoint ⟨p.zLaterMember, hL⟩)
    (1 - (starRingEnd ℂ) (zeroPoint ⟨p.zLaterMember, hL⟩)) q₀ q₁ q₂
  have hNeverZero := @signatureGap_ne_zero
  trace_state

end RHV6Fresh
