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
# E231–E238 — sonde ProbeE232_TwoGapCharge : charge radiale et deux écarts (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e231_e238_lean_closure_probes/ProbeE232_TwoGapCharge.lean`. Hypothèses exactement celles de `radial_conservation_anchored` ;
but exactement `radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`DemonstrationChain.lean:399`, sous `hBelow` il équivaut à `False`).
Composé : théorèmes FERMÉS du dépôt. Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probeE232_TwoGapCharge (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  -- réduction exacte du but à la nullité de la charge sur le triplet (2, 3, 5) : le but est la charge nulle
  refine (radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩).mpr ?_
  have hCharge := windowCharge_log_eq_zero_iff Nat.prime_two Nat.prime_three (by norm_num : Nat.Prime 5)
    (by norm_num) (by norm_num) (1 / 2 - rZeroRadialPosition p.zLaterMember)
  have hNe := @windowChargeLog_ne_zero
  have hProduct := @fibre_transport_product_off
  suffices hc : (1 / 2 - rZeroRadialPosition p.zLaterMember) *
      Real.log (((3 : ℕ) : ℝ) ^ 2 / (((2 : ℕ) : ℝ) * ((5 : ℕ) : ℝ))) = 0 by
    have := hCharge.mp hc
    linarith
  trace_state

end RHV6Fresh
