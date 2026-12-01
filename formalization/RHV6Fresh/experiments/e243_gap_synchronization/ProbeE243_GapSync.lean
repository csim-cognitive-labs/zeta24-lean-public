/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GapSynchronization

/-!
# E243 — sonde ProbeE243_GapSync (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/e243_gap_synchronization/ProbeE243_GapSync.lean`. Hypothèses exactement celles de
`radial_conservation_anchored` (`DemonstrationChain.lean:399`). Route : synchronisation des Tours sur chaque écart premier
(`prime_gap_synchronization`, loi démontrée, somme sur tous les vrais zéros) ; amplitude commune des densités exactes
(`common_amplitude_mirror_iff`) ; argument « le miroir OFF est un passage de même hauteur, donc non vertical » : la règle
de verticalité compilée (`engaged_regime_kept`) exige le membre atteint EN LIGNE (c'est le but), et la règle sur tout
passage équivaut à RH (`no_sameHeight_iff_riemannHypothesis`). Le but non fermé est VOLONTAIRE : aucun `sorry`, aucun
`admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE243_GapSync (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  -- loi de synchronisation sur chaque écart premier (démontrée, tous les vrais zéros)
  have hGapLaw := prime_gap_synchronization
  -- amplitude commune de la densité du membre atteint et de son miroir ⟺ partie réelle 1/2
  have hCommon := fun {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) =>
    common_amplitude_mirror_iff p.zLaterMember.1 hx hx1
  -- argument du miroir OFF : la règle de verticalité au membre atteint a pour antécédent le but
  have hVerticalRule := fun (q : TZeroPassage) (hJ : p.zLaterMember = q.zEarlierMember)
    (hOnL : rZeroRadialPosition p.zLaterMember = 1 / 2) => engaged_regime_kept hJ hV hOnL
  have hRuleEverywhere := no_sameHeight_iff_riemannHypothesis
  have hShift := gapTerm_shift
  have hLinear := @gap_sum_linear
  trace_state

end RHV6Fresh

/-! ## Contrôle TDD : quelle synchronisation fermerait le but ?

On AJOUTE l'hypothèse « la densité du membre atteint a l'amplitude commune de celle du départ en `x = 2` » (`hSync`).
Le corps se ferme : c'est `common_amplitude_iff`, une CARACTÉRISATION. `hSync` n'est fournie par aucun théorème, et
la loi par écart (`prime_gap_synchronization`, en contexte de la sonde précédente) ne la contient pas. -/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE243_control (p : TZeroPassage)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hSync : ‖((2 : ℝ) : ℂ) ^ (p.zLaterMember.1 - 1)‖ = ‖((2 : ℝ) : ℂ) ^ (p.zEarlierMember.1 - 1)‖) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember :=
  (common_amplitude_iff _ _ (by norm_num) (by norm_num)).mp hSync

end RHV6Fresh
