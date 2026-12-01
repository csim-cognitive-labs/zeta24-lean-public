/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.LocalPrimeGapSynchronization

/-!
# E264–E300 — sonde ProbeE264_LocalSync (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/E264_E300_LocalSynchronization/ProbeE264_LocalSync.lean`. Hypothèses exactement
celles de `radial_conservation_anchored` (`DemonstrationChain.lean:399`). Route C126 : synchronisation locale sur chaque
écart premier (`localSynchronization`), résidu de troncature = queue (`localResidual_eq_tail`), rigidité des contributions
locales (`local_contribution_rigidity`, aveugle à `β` : `rigidity_identifies_any_radial`), facteur hyperbolique de la paire miroir
(`countingGapTerm_mirror_pair`), formule réelle de l'auteur (`zeroLocalContribution_eq_real_integral`), zéros de la
densité (`realCountingDensity_eq_zero_iff`, `contact_vs_densitySignChange`), lecture ON des contributions locales (`localOnScale_iff`, `localOnScale_closes`), équivalence
avec RH de la loi quantifiée (`local_on_law_iff_riemannHypothesis`). Le but non fermé est VOLONTAIRE : aucun `sorry`,
aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE264_LocalSync (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn, ← radialFactor_eq_one_iff ⟨p.zLaterMember, hL⟩]
  -- C126 : synchronisation locale exacte sur CHAQUE écart premier, toute position radiale
  have hLocalSync := fun I : PrimeGapInterval => localSynchronization I
  have hTail := fun (s : Finset ExplicitIndex) (I : PrimeGapInterval) => localResidual_eq_tail s I
  -- rigidité : les contributions locales identifient le membre atteint, quelle que soit sa partie réelle
  have hRigidity := fun I : PrimeGapInterval => (c126_holds_any_radial p I).2.1
  have hBlind := fun (T : ℝ) {a : ℝ} (ha : 0 < a) => rigidity_identifies_any_radial T ha
  -- paire miroir hypothétique : facteur hyperbolique exact
  have hHyperbolic := @countingGapTerm_mirror_pair
  -- formule réelle de l'auteur, dérivée partielle = densité, zéros de la densité (hauteur seule), écart aux contacts
  have hRealForm := @zeroLocalContribution_eq_real_integral
  have hPartial := @partialContribution_hasDerivAt
  have hSignChanges := @realCountingDensity_eq_zero_iff
  have hContactOffset := contact_vs_densitySignChange ⟨p.zLaterMember, hL⟩
  -- la contribution locale VOIT β : dérivée radiale, injectivité en β de la densité (théorème A), inversion à deux points
  have hRadialDeriv := @zeroLocalContribution_radial_derivative
  have hThmA := @density_radial_injective
  have hInversion := @radial_inversion_two_points
  -- la lecture ON des contributions locales de l'arrivée fermerait le but ; elle n'est dérivée d'aucun théorème
  have hClosesIfOn := localOnScale_closes p hL
  have hOnIff := localOnScale_iff ⟨p.zLaterMember, hL⟩
  -- quantifiée sur tous les passages d'historique ON, cette lecture ÉQUIVAUT à RH
  have hLawIffRH := local_on_law_iff_riemannHypothesis h₁
  trace_state

end RHV6Fresh

/-! ## Contrôle TDD : la lecture ON en hypothèse ferme le corps (caractérisation, pas une preuve) -/

namespace RHV6Fresh
open RHV3Lean

theorem probe_ProbeE264_control (p : TZeroPassage) (hL : 0 < rZeroHeight p.zLaterMember)
    (hSync : LocalOnScale ⟨p.zLaterMember, hL⟩) :
    radialFactor ⟨p.zLaterMember, hL⟩ = 1 :=
  localOnScale_closes p hL hSync

end RHV6Fresh
