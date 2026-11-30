# E40 — audit du sélecteur indépendant et de l’inversion

## A. Cellules produites depuis la hauteur seule

| zéro | hauteur | cellules dans le domaine | cellules contenant un seul premier |
|---:|---:|---:|---:|
| 1 | 14.134725141735 | 29 | 8 |
| 2 | 21.022039638772 | 42 | 11 |
| 3 | 25.010857580146 | 50 | 10 |
| 4 | 30.424876125860 | 61 | 16 |
| 5 | 32.935061587739 | 66 | 18 |
| 6 | 37.586178158826 | 76 | 22 |
| 7 | 40.918719012147 | 82 | 22 |
| 8 | 43.327073280915 | 86 | 24 |
| 9 | 48.005150881167 | 96 | 26 |
| 10 | 49.773832477672 | 99 | 25 |
| 11 | 52.970321477714 | 105 | 25 |
| 12 | 56.446247697063 | 113 | 29 |
| 13 | 59.347044002602 | 118 | 23 |
| 14 | 60.831778524610 | 122 | 30 |
| 15 | 65.112544048082 | 130 | 31 |

La hauteur engendre une suite de cellules indexées. Aucun champ intrinsèque de l’objet courant n’en sélectionne une. Chaque zéro possède plusieurs cellules contenant exactement un premier dans le domaine gelé.

## B. Déformation hors ligne synthétique

- comparaisons : 20 ;
- changements du dernier premier gauche : 0 ;
- changements du dernier premier droit : 1.

L’unique différence du dernier premier droit est produite par la troncature discontinue au seuil premier : le contact passe de juste au-dessus du seuil à juste au-dessous. Elle ne démontre aucune déformation arithmétique transportée. Ces points sont des contrôles synthétiques, pas de vrais zéros.

## C. Inversion depuis le premier

| premier | candidats avec partie réelle centrale | candidats toutes parties réelles | erreur du candidat frontière le plus proche |
|---:|---:|---:|---:|
| 3 | 101 | 505 | 1.301968768586 |
| 5 | 101 | 505 | 0.541402172808 |
| 7 | 101 | 505 | 0.002989995397 |
| 11 | 101 | 505 | 0.356779013139 |
| 13 | 101 | 505 | 0.483427112930 |

Un premier et une partie réelle fixée donnent une hauteur différente pour chaque indice de cellule. Lorsque la partie réelle est également inconnue, l’indétermination augmente.

## Verdict

~~~text
INTRINSIC_CELL_SELECTOR_EXISTS = false
UNIQUE_SINGLE_PRIME_CELL_PER_ZERO = false
SINGLE_PRIME_CELL_COUNTS = [8, 11, 10, 16, 18, 22, 22, 24, 26, 25, 25, 29, 23, 30, 31]
OFFLINE_TERMINAL_PRIME_CHANGES = 1_OF_20
OFFLINE_CUTOFF_TRUNCATION_CHANGES = 1_OF_20
OFFLINE_TRANSPORT_CHANGE_PROVED = false
PRIME_TO_GAMMA_UNIQUE_WITHOUT_CELL_INDEX = false
PRIME_TO_BETA_GAMMA_UNIQUE = false
FIVE_PAIR_RELATION_INDEPENDENTLY_CONFIRMED = false
RIEMANN_HYPOTHESIS_PROVED = false
~~~
