/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.RegimeTransportAudit
import RHV6Fresh.Terminal.RegimeWindow

/-!
# E217 — sondes de la propriété manquante (module EXPÉRIMENTAL, HORS du graphe de build)

Non importé par `RHV6Fresh.lean`, hors du glob du lakefile. Compilé seul :
`lake env lean experiments/e217_missing_property_probes/MissingPropertyProbes.lean`.
Les buts non fermés sont VOLONTAIRES (aucun `sorry`, `admit`, axiome) : ils affichent l'obligation résiduelle exacte.
Chaque sonde compose d'abord les théorèmes disponibles, puis s'arrête sur le but que rien ne ferme.
-/

namespace RHV6Fresh
open RHV3Lean

/-- **Sonde A — inclusion globale.** Depuis un passage qui monte, parti d'un membre ON, d'historique ON : la Tour suivante sous
la précédente sur tout `x > 0`. Réduction : `x ≥ 1` = support ; `0 < x ≤ 1` = arrivée ON (`passage_inclusion_split`). -/
theorem probeA_global_inclusion (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    ∀ x : ℝ, 0 < x → ‖zeroTerm ⟨p.zLaterMember, lt_trans hE hV⟩ x‖ ≤ ‖zeroTerm ⟨p.zEarlierMember, hE⟩ x‖ := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_trans hE hV
  rw [whole_winding_iff_onLine p hE hL hOn]
  have hSplit := passage_inclusion_split p hE hV hOn
  have hProbes := arrival_fiber_interval_equivalent p hV hL
  have hLe := passage_entry_radial_le_half p hV
  -- but résiduel : la partie réelle de l'arrivée vaut un demi (zone `0 < x < 1`, aucun premier)
  show rZeroRadialPosition p.zLaterMember = 1 / 2

/-- **Sonde B — saturation du comptage.** Depuis un historique ON : `ΔD(T_e, T_l) = 0`. -/
theorem probeB_counting_saturation (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    lineDefect (rZeroHeight p.zEarlierMember) (rZeroHeight p.zLaterMember) = 0 := by
  rw [passage_lineDefect_eq_fiber p hV]
  have hParity := offLine_fiber_contribution_even (rZeroHeight p.zLaterMember)
  suffices h : lowFiberCount (rZeroHeight p.zLaterMember) = 0 by omega
  rw [lowFiberCount_eq_zero_iff]
  -- but résiduel : aucun membre bas à la hauteur d'arrivée
  intro z hz

/-- **Sonde C — fibre entière.** Depuis une arrivée ON d'un passage qui monte : toute la fibre est ON. FERMÉE (le classement
lexicographique et la consécutivité suffisent, `arrival_onLine_iff_fiber_onLine`). -/
theorem probeC_entire_fiber (p : TZeroPassage) (hV : VerticalPassage p) (hL : 0 < rZeroHeight p.zLaterMember)
    (hOnL : rZeroRadialPosition p.zLaterMember = 1 / 2) :
    ∀ z : TrueZero, rZeroHeight z.1 = rZeroHeight p.zLaterMember → rZeroRadialPosition z.1 = 1 / 2 :=
  (arrival_onLine_iff_fiber_onLine p hV hL).mp hOnL

/-- **Sonde C′ — `arrival_on_implies_entire_fiber_on` SANS le classement.** Un membre ON quelconque (pas une arrivée) : sa
fibre entière ON. Faux dans le modèle de fibre mixte (E213, configuration D) ; aucun théorème ne le ferme. -/
theorem arrival_on_implies_entire_fiber_on (z : TrueZero) (hz : rZeroRadialPosition z.1 = 1 / 2) :
    ∀ w : TrueZero, rZeroHeight w.1 = rZeroHeight z.1 → rZeroRadialPosition w.1 = 1 / 2 := by
  intro w hw
  have hm := mirrorMember_radial w
  -- but résiduel : un membre de même hauteur qu'un membre ON est ON (exclusion de la fibre mixte)
  show rZeroRadialPosition w.1 = 1 / 2

/-- **Sonde D — raccord énergétique.** Identités exactes de transport en deux raccords `M₁ < M₂` (vraies pour toute partie
réelle) ; conserver la partie réelle sans poser l'égalité des rapports de normes. -/
theorem probeD_energy_raccord (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hV : VerticalPassage p)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2) {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₁₂ : M₁ < M₂) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_trans hE hV
  have hT₁ := norm_zeroTerm_eq ⟨p.zLaterMember, hL⟩ h₁
  have hT₂ := norm_zeroTerm_eq ⟨p.zLaterMember, hL⟩ (lt_trans h₁ h₁₂)
  rw [← transport_ratio_eq_at_two_points_iff ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩ h₁ h₁₂]
  -- but résiduel : la même valeur du rapport des normes aux deux raccords

/-- **Sonde E — fenêtre E158.** Cellule `a → e → l → b` (trois passages, deux écarts, trois hauteurs), profondeur `d > 0` ;
une contrainte sur `d` qui ne soit pas `d = 0`. On compose charge, lecture paire et bornes ; on demande `False`. -/
theorem probeE_window (C : RegimeCell) : False := by
  have hCharge := C.log_charge_eq
  have hChargeLe := C.abs_log_charge_le
  have hPair := C.central_pair_term
  have hEven := fun q => mirrorPairTerm_even q (rZeroHeight C.e.1) C.offset
  have hd := C.offset_pos
  have hd' := C.offset_lt_half
  have hSpan := C.rank_span
  have hHeights := C.heights_three_for_four
  -- but résiduel : `False` (aucune identité de la cellule ne contraint `d` hors de `]0, 1/2[`)
  show False

end RHV6Fresh
