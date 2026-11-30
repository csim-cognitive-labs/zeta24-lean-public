# E208 — Ancrage du régime ON et premiers passages

Script : `../e208_on_regime_anchor.py` (≈ 8 min ; mpmath ; 300 zéros publiés d'Odlyzko). Résultats : `e208_output.md` (10 PASS,
0 FAIL), `e208_registre_zeros.csv` (registre des 300 premiers zéros : hauteur, changement de signe de `Z`, `Z'`, simplicité
numérique, `N`, `N₀` par signes, `D`, `θ/π + 1`, `S`, miroir, statut de certification), `e208_zgrid.npz` (grille de `Z`, `θ`),
`e208_metrics.json`.

Trois statuts, affichés séparément :
- **DÉMONTRÉ (Lean, axiomes standard)** : `N(15) = 1`, `N(22) = 2`, `N(28) = 3` ; les trois premiers membres sont ON, simples, miroir
  annulé (`upperCountWithMultiplicity_fifteen`, `_twentytwo`, `_twentyeight`, `first_three_zeros_control`) ; `D(T) = 2W(T) ≥ 0`
  croissant ; la contribution hors ligne d'une fibre est paire (`offLine_fiber_contribution_even`, nouveau).
- **CERTIFIÉ HORS LEAN (Arb)** : `N(14, 17, 23, 28) = 0, 1, 2, 3` (E176) ; liste exhaustive sous 543,09 (E174).
- **NUMÉRIQUE (ce script)** : `N(T)` par la méthode de Turing de mpmath, changements de signe de `Z` sur une grille de pas 0,01
  raffinés par bissection, points de Gram, `S(T) = N − θ/π − 1`.

## Figure A — comptage total, comptage sur la ligne, défaut

![comptages et défaut](e208_figA_comptages_defaut.png)

Gros plans sur `T₁`, `T₂`, `T₃`, puis dix, cent et trois cents zéros. `N(T)` (Turing), `N₀(T)` lu par les changements de signe de `Z`,
`D = N − N₀` : nul partout. Les coupures Lean 15, 22, 28 sont marquées. Résultats : 300 changements de signe aux hauteurs publiées
(écart ≤ 5e−10) ; `N(milieu_n) = n` pour `n = 0..300` ; `D(milieu_n) = 0`.

## Figure B — fonction de Hardy : changements de signe et événements de comptage, séparés

![Hardy, signes, événements](e208_figB_hardy_signes_evenements.png)

Cercles : changements de signe de `Z` (détecteur d'existence d'un zéro ON d'ordre impair). Traits : événements de comptage (sauts de
`N`). Carrés : points de Gram. Les deux familles coïncident sur la plage ; rien ne l'impose en général : l'absence de changement de
signe ne prouve pas l'absence de zéro, et un zéro ON d'ordre pair n'en produit aucun.

## Figure C — argument `S(T)`, coupures, parité

![argument et coupures](e208_figC_argument_coupures.png)

`|S(T)|` dépasse 1 sous `T₃₀₀` (première fois en `T ≈ 282,5`, maximum 1,14) : la borne « `|S| < 1` » n'est qu'une observation sur une plage plus courte, et la
borne « `|S| < 3/2` » sur cette plage n'est pas davantage une loi (`S` est non bornée). La loi de Gram est violée 7 fois sur 299
points (première violation `n = 126`). Parité : `N ≡ N₀ (mod 2)` (THÉORÈME `upperCount_mod_two`).

## Figure D — statut de certification par tranche, structure miroir

![certification et miroir](e208_figD_certification_miroir.png)

Vert : démontré dans Lean (0–28) ; orange : certifié hors Lean (28–543) ; rouge : numérique seul. Les trois premiers zéros coïncident
avec leur miroir (`β = 1/2`).

## Ce qui rend `D(T) = 0` sur chaque intervalle certifié

- Sous 28 : Lean démontre `N = 1, 2, 3` ; chaque pas de comptage vaut UN et une rupture coûterait DEUX (membre bas + miroir,
  `lowCount_eq_zero_of_count_step`). C'est la PARITÉ du pas qui annule `D`, jamais une lecture directe de `N₀`.
- Sous 543 : la liste exhaustive (Arb) et les changements de signe donnent `N = N₀(signes)` numériquement ; aucune de ces égalités
  n'est un théorème du dépôt.
- La propriété exacte qui annule `D` sur `]T, U]` est une CARACTÉRISATION : `ΔD(T, U) = 0 ⟺` aucun membre hors ligne de hauteur
  dans `]T, U]` (`counting_increment_eq_iff_noOffInInterval`). Elle dit ce qu'il faut interdire ; elle ne le dérive pas.
- Reconstruction du premier zéro : rectangle `[−1, 2] × [0, 15]` sur la fonction entière, intégrale de bord certifiée par rectangles
  de ζ, absence de zéro à hauteur 15 par Euler–Maclaurin ⟹ `N(15) = 1` ⟹ membre unique égal à son miroir. La fonction de Hardy ne
  sert à aucune étape de la certification Lean.
