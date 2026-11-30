/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.SynchronizationAudit
import RHV6Fresh.Terminal.OnRegimeInduction
import RHV6Fresh.Terminal.ArrivalFiberHypotheses
import RHV6Fresh.Terminal.RaccordDetector

/-!
# E301 — sondes du but `:399` (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul : `lake env lean experiments/E301_AuditContradictoire/ProbeE301_Goal399.lean`. Hypothèses : sous-ensemble, utilisé par chaque route, de celles de
`radial_conservation_anchored` (`DemonstrationChain.lean:395`) et la rupture `hBelow`, d'où `hLowFiber` comme dans la chaîne.
Cinq routes cherchent une contradiction entre `hLowFiber` et une propriété AUTHENTIQUE de ζ démontrée sans RH (comptage,
symétrie, produit eulérien, formule explicite, progression). Aucune n'ajoute `LocalOnScale`, `AmplitudeStableSync` ni égalité
de normes. Chaque route va jusqu'à sa conséquence la plus forte, puis laisse `False` VOLONTAIREMENT ouvert (aucun `sorry`).
Contrôle final (fermé) : les conséquences numériques extraites sont toutes satisfaites par `β = 1/4`.
-/

namespace RHV6Fresh
open RHV3Lean

/-- Route 1, comptage : la rupture coûte deux unités au-dessus de `N(T_e)` ; aucune borne supérieure de `N(T_l)`. -/
theorem probe_counting (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2) : False := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  have hLowFiber : 1 ≤ lowFiberCount (rZeroHeight p.zLaterMember) := one_le_lowFiberCount_of_low ⟨p.zLaterMember, hL⟩ hBelow
  have hFiber2 : 2 ≤ fiberCountWithMultiplicity (rZeroHeight p.zLaterMember) :=
    two_le_fiberCount_of_low ⟨p.zLaterMember, hL⟩ hBelow
  have hStep := passage_count_step_eq_fiber p hV
  have hCost : upperCountWithMultiplicity (rZeroHeight p.zEarlierMember) + 2 ≤
      upperCountWithMultiplicity (rZeroHeight p.zLaterMember) := by omega

/-- Route 2, symétrie : le miroir de l'arrivée est un vrai zéro de même hauteur, de partie réelle `1 − β_l > 1/2`. -/
theorem probe_symmetry (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2) : False := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  have hMirH := mirrorMember_ordinate ⟨p.zLaterMember, hL⟩
  have hMirR := mirrorMember_radial ⟨p.zLaterMember, hL⟩
  have hMirHigh : 1 / 2 < rZeroRadialPosition (mirrorMember ⟨p.zLaterMember, hL⟩).1 := by rw [hMirR]; linarith

/-- Route 3, produit eulérien : `ζ ≠ 0` sur `Re ≥ 1` (Mathlib) appliqué au miroir donne seulement `β_l > 0`. -/
theorem probe_euler (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2) : False := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  set m := mirrorMember ⟨p.zLaterMember, hL⟩
  have hz : riemannZeta (zeroPoint m) = 0 := m.1.2.1
  have hMirLt : (zeroPoint m).re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have hPos : 0 < rZeroRadialPosition p.zLaterMember := by
    have := mirrorMember_radial ⟨p.zLaterMember, hL⟩
    rw [zeroPoint_re] at hMirLt; linarith

/-- Route 4, formule explicite : synchronisation sur chaque écart et borne de queue d'exposant 1 (toute position). -/
theorem probe_explicit_formula (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2) : False := by
  have hSync := fun I : PrimeGapInterval => localSynchronization I
  have hTailBound := fun I : PrimeGapInterval => localHeightResidual_bound (rZeroHeight p.zEarlierMember) I
  have hAnyFamily := @tail_bound_any_family
  have hOffAdmitted := fun (w : ℂ) {x : ℝ} (hx : 1 ≤ x) =>
    tail_bound_admits_offline_point (rZeroHeight p.zLaterMember) w hx

/-- Route 5, progression : l'arrivée d'un passage qui monte est `≤ 1/2` et la plus basse de sa fibre ; rien de plus. -/
theorem probe_progression (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2) : False := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  have hLe := passage_entry_radial_le_half p hV
  have hProbes := regime_probes_equivalent p hV hL hHist

/-- **Contrôle (fermé)** : toutes les conséquences numériques extraites par les cinq routes sont satisfaites par `β = 1/4`
(`0 < β < 1/2`, miroir `1/2 < 1 − β < 1`, `β ≤ 1/2`, `max(β, 1 − β) ≤ 1`) : aucune n'est contradictoire. -/
theorem probe_consistency : ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧ 1 / 2 < 1 - β ∧ 1 - β < 1 ∧ β ≤ 1 / 2 ∧ max β (1 - β) ≤ 1 :=
  ⟨1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end RHV6Fresh
