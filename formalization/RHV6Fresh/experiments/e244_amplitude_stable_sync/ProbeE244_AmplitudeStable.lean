/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.AmplitudeStableSynchronization

/-!
# E244 — sonde ProbeE244_AmplitudeStable (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e244_amplitude_stable_sync/ProbeE244_AmplitudeStable.lean`. Hypothèses exactement
celles de `radial_conservation_anchored` (`DemonstrationChain.lean:399`). Route : contrat « amplitude stable, fréquences
seules » (`AmplitudeStableSync`), sa fermeture du but (`amplitudeStableSync_closes`), son équivalence avec RH sous l'ancre
(`amplitudeStable_history_law_iff_riemannHypothesis`), la réfutation de tout remplacement d'un point (changement
d'amplitude, de fréquence), la loi par écart démontrée (`prime_gap_synchronization`) et la représentation exacte du reste
(`authentic_family_reconstructs_any_radial`, sans hypothèse de position). Le but non fermé est VOLONTAIRE : aucun `sorry`,
aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE244_AmplitudeStable (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  -- le contrat de l'auteur fermerait le but ; il n'est dérivé d'aucun théorème
  have hClosesIfSync := amplitudeStableSync_closes p hL hOn
  have hSyncIff := amplitudeStableSync_iff p
  have hFreqOnly := frequency_only_iff p
  -- quantifié sur tous les passages d'historique ON, le contrat ÉQUIVAUT à RH
  have hLawIffRH := amplitudeStable_history_law_iff_riemannHypothesis h₁
  -- aucun remplacement du point atteint ne reconstruit (amplitude ou fréquence)
  have hAmp := @amplitude_change_not_reconstruct
  have hFreq := @frequency_change_not_reconstruct
  -- le vrai membre atteint reconstruit, quelle que soit sa partie réelle ; loi par écart
  have hAuthentic := fun {x : ℝ} (hx : 1 < x) => authentic_family_reconstructs_any_radial p hx
  have hGapLaw := prime_gap_synchronization
  trace_state

end RHV6Fresh

/-! ## Contrôle TDD : le contrat en hypothèse ferme le corps (caractérisation, pas une preuve) -/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE244_control (p : TZeroPassage) (hL : 0 < rZeroHeight p.zLaterMember)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2) (hSync : AmplitudeStableSync p) :
    radialFactor ⟨p.zLaterMember, hL⟩ = 1 :=
  amplitudeStableSync_closes p hL hOn hSync

end RHV6Fresh
