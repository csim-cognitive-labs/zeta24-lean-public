# E308 — Chaîne finale vers RH

| Maillon | Énoncé | Statut |
|---|---|---|
| 1 | premier zéro ON, `N(15) = 1` | compilé (`anchor_canonical_one`, rectangles de ζ, axiomes standard) |
| 2 | trois premiers zéros ON (coupures 15/22/28) | compilé |
| 3 | sous historique ON, la partie haute est exclue (miroir) | compilé (`high_member_mirror_low_precedes`) |
| 4 | loi : départ ON + historique ON + passage qui monte ⟹ arrivée de même partie réelle | **NON DÉMONTRÉE** (but `:401`, `⊢ False` sous `β_l < 1/2`) |
| 5 | ancre ∧ loi ⟹ tout membre ON ⟹ RH | compilé (`riemannHypothesis_of_anchor_and_history_conservation`) |
| 6 | sous l'ancre, loi ⟺ RH | compilé (`radial_conservation_law_iff_riemannHypothesis`, E308) |

Première implication non démontrée : le maillon 4, au premier changement supposé de régime (arrivée basse).
Par le maillon 6, le démontrer revient à démontrer RH.

Correction apportée par E308 au maillon 4 : la réduction E304 (séparation stricte `‖J‖ + ‖ΔL_{Sᶜ}‖ < ‖ΔL_S‖`) était fausse dans
son contexte (`strict_separation_impossible`) ; elle est retirée de la chaîne.

`RH_FOUND=FALSE`.
