# E216 — énergie et raccords : les deux égalités de normes d'E116

Script : `../e216_energy_raccords.py` (< 2 s). Sorties : `e216_output.md` (4 PASS, 0 FAIL), `e216_raccords.csv` (299 passages réels ×
4 profondeurs : premiers `Occ(l) = p_min(e)` et `p_min(l)`, rapports `‖u_l(q)‖/‖u_e(q)‖`, égalités), `e216_metrics.json`.

## Reconstitution historique (E212, `e212_archaeology/E212_archeologie_historique.md`)

Sondes P3c et P6 (commits `03848069`, `098662cc`, 2026-09-28), après injection de tout le contexte du passage : deux buts restants,
`Occ(l)^{β_e}/‖ρ_e‖ = Occ(l)^{β_l}/‖ρ_l‖` et la même égalité en `p_min(l)`. Blocage consigné alors : `energy_balance_two_primes_false`
(incompatibles si `β_e < β_l`), la reconstruction `psiRecoveredFromZeros` est une somme et ne lit aucun terme isolé, et l'objection de
l'auteur (`e07756e3`) : ces premiers ne sont pas des rayons des Tours. Reprises : `PVerticalEnergyPush`, `PVerticalDominatesAtRaccord`
(⟺ RH, retirées en `fb8b2508`).

## Résultat (nouveau, `Terminal/RegimeTransportAudit.lean`)

- `raccord_norm_equalities_iff` : les deux égalités ⟺ même partie réelle ET même module de support.
- `raccord_norm_equalities_false_of_vertical` : sur tout passage qui monte, elles sont FAUSSES, **arrivée ON comprise**. Ce n'était
  pas une loi manquante mais un énoncé faux entre deux membres de hauteurs différentes ; l'origine du blocage est une comparaison de
  termes ISOLÉS à des modules différents, pas une propriété analytique non démontrée.
- Ce qui reste comparable est l'égalité des RAPPORTS en deux raccords, ⟺ même partie réelle (`transport_ratio_eq_at_two_points_iff`) :
  la même conservation radiale que l'inclusion entière (`whole_tower_inside_iff`). Les deux pistes n'ont pas d'hypothèses
  indépendantes : elles demandent la même chose.

![raccords](e216_fig_raccords.png)

Gauche : rapport `‖u_l‖/‖u_e‖` en `q = Occ(l)` : < 1 sur les 299 passages ON réels (= `|ρ_e|/|ρ_l|`) et pour toute profondeur.
Droite (gros plan, `n ≤ 30`) : rapport des deux rapports = `(p_min(l)/Occ(l))^{−d}`, égal à 1 seulement pour `d = 0`.
ENERGY_RACCORD = NOT_PROVED (l'égalité des rapports est la conclusion ; les égalités historiques sont fausses).
