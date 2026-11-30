/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GapDemandStability
import RHV6Fresh.Terminal.AuthenticPassageProfile

/-! Sonde E351, HORS graphe de build : cinq tentatives directes de la fermeture « les écarts premiers réclament la
stabilité du régime engagé ». Chaque tentative compose les acquis (départ ON, passage qui monte, historique ON, profil du
passage, reconstruction exacte, dérive ≤ 0 de l'arrivée) et laisse son but résiduel tel que Lean l'écrit. -/

namespace RHV6Fresh
open RHV3Lean

/-- A. Stabilité de fenêtre sur UN écart. -/
theorem probeA_window_stability (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) (r : ℕ) :
    windowDrift ⟨p.zLaterMember, hL⟩ r 1 = 0 := by
  have hProfile := engaged_passage_profile p hE hL hV hOn
  have hNonpos := arrival_drift_nonpos p hV hL r 1
  have hTele := window_drift_telescopes ⟨p.zLaterMember, hL⟩ r 1
  have hImposed := fun {x : ℝ} (hx : 1 < x) => imposed_contribution_eq ⟨p.zLaterMember, hL⟩ hx
  have hSync := localSynchronization
  have hBudget := gapBudget_pos r 1 one_pos
  done

/-- B. Demande transportée du départ à l'arrivée. -/
theorem probeB_transport (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) :
    DemandTransported p hE hL := by
  have hDepartStable : WindowStable ⟨p.zEarlierMember, hE⟩ := (windowStable_iff_onLine _).mpr hOn
  have hProfile := engaged_passage_profile p hE hL hV hOn
  intro a m
  have hDepart := hDepartStable a m
  rw [hDepart]
  have hNonpos := arrival_drift_nonpos p hV hL a m
  done

/-- C. Échelle imposée stable sur UN écart. -/
theorem probeC_imposed_scale (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) (r : ℕ) :
    ‖smoothedRemainder (fnPrimeSuccessor r : ℝ) - othersSum ⟨p.zLaterMember, hL⟩ (fnPrimeSuccessor r : ℝ)‖ /
      ‖smoothedRemainder (fnPrimeAtRank r : ℝ) - othersSum ⟨p.zLaterMember, hL⟩ (fnPrimeAtRank r : ℝ)‖ =
      Real.exp (1 / 2 * rPrimeGapLogRatio r) := by
  have hDrift := imposed_contribution_drift ⟨p.zLaterMember, hL⟩ r
  rw [hDrift.1]
  have hle := passage_entry_radial_le_half p hV
  done

/-- D. Forme la plus faible : la dérive de l'arrivée ne descend pas sur UN écart. -/
theorem probeD_drift_nonneg (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) (r : ℕ) :
    0 ≤ windowDrift ⟨p.zLaterMember, hL⟩ r 1 := by
  rw [window_drift_telescopes ⟨p.zLaterMember, hL⟩ r 1]
  have hNonpos := arrival_drift_nonpos p hV hL r 1
  have hBudget := gapBudget_pos r 1 one_pos
  have hle := passage_entry_radial_le_half p hV
  done

/-- E. Forme collective : la demande de l'écart (premiers seuls) moins la réponse de l'historique ON est portée à
l'échelle commune par la fibre et la queue ; but écrit sur la dérive de l'arrivée. -/
theorem probeE_collective (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) (I : PrimeGapInterval) :
    windowDrift ⟨p.zLaterMember, hL⟩ I.rank 1 = 0 := by
  have hDemand := gapDemand_eq_sum I
  have hResidual := fun s => localResidual_eq_tail s I
  have hNonpos := arrival_drift_nonpos p hV hL I.rank 1
  rw [window_drift_telescopes ⟨p.zLaterMember, hL⟩ I.rank 1]
  done

/-- Contrôle TDD : avec la stabilité réclamée en hypothèse, la fermeture positive compile (déjà dans le module). -/
theorem probe_control (p q : TZeroPassage) (hJ : p.zLaterMember = q.zEarlierMember) (hV : VerticalPassage p)
    (hL : 0 < rZeroHeight p.zLaterMember) (hStable : windowDrift ⟨p.zLaterMember, hL⟩ 0 1 = 0) :
    rZeroRadialPosition p.zLaterMember = 1 / 2 ∧ VerticalPassage q :=
  regime_stable_of_window hJ hV hL 0 1 one_pos hStable

end RHV6Fresh
