# E109 — écart de coordonnée de pivot entre deux Tours de même hauteur T, à q = p_min(z) (Odlyzko zeros1, 300 hauteurs publiées ; β = 0,4 / 0,6 / 0,8 ordonnés par l'auteur)

Théorème compilé testé (`Direct/PivotCell.lean`, `pivotCoordinate_sameHeight_shift_le_one`) : |k(w, q) − k(z, q)| ≤ 1 pour toute paire de même hauteur T et tout q > 0. Mesuré ici sur q = p_min(z) exactement (le cas du passage nul, `EventHeightProgression.lean`).

## β = 0.4 (paire 0.4 ↔ 0.6)

- écart de coordonnée = 0 : 300/300
- écart de coordonnée = ±1 : 0/300
- écart max observé : 0 (borne prouvée : ≤ 1)

## β = 0.6 (paire 0.4 ↔ 0.6)

- écart de coordonnée = 0 : 300/300
- écart de coordonnée = ±1 : 0/300
- écart max observé : 0 (borne prouvée : ≤ 1)

## β = 0.8 (paire 0.19999999999999996 ↔ 0.8)

- écart de coordonnée = 0 : 299/300
- écart de coordonnée = ±1 : 1/300
- écart max observé : 1 (borne prouvée : ≤ 1)
- exemples d'écart non nul (rang, écart) : [(3, 1)]

## Comparaison à l'écart RÉEL entre deux premiers consécutifs (nombre de premiers, pas de coordonnées)

| rang | T (Odlyzko) | Occ = p_(n) | p_min = p_(n+1) | écart en NOMBRE de premiers (toujours 1, par définition de p_min) | écart en VALEUR (p_min − Occ) |
|---|---|---|---|---|---|
| 1 | 14.1347 | 2 | 3 | 1 | 1 |
| 2 | 21.0220 | 3 | 5 | 1 | 2 |
| 50 | 143.1118 | 229 | 233 | 1 | 4 |
| 150 | 318.8531 | 863 | 877 | 1 | 14 |
| 300 | 541.8474 | 1987 | 1993 | 1 | 6 |

L'écart de COORDONNÉE (≤ 1, indice de grille, log) et l'écart de VALEUR entre deux premiers consécutifs (toujours 1 premier de rang, mais une valeur qui croît, ici jusqu'à des centaines) ne sont PAS la même quantité : un même écart de coordonnée ≤ 1 correspond à un écart de valeur qui grandit avec le rang, jamais à un écart de valeur ≤ 1 entre les premiers eux-mêmes.

RÉFUTÉ : rien. BORNÉ : l'écart de coordonnée est ici mesuré (souvent 0, jamais > 1), confirmant numériquement le théorème compilé ; il ne se compare pas directement à un écart de valeur entre premiers, échelle différente. SÉLECTIONS : Direct/PivotCell.lean, e085 (cité, non rejoué). RH_FOUND=FALSE.
