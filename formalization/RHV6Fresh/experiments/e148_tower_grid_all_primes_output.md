# E148 — la Tour d'un membre est une grille de tous les premiers

17984 premiers ≤ 200000. Positions Π(β, T, q) = (T log q − arctan(T/β))/π ; cellule = ⌈Π⌉ − 1.

| hauteur | β | écart OFF − ON (min / max, en cellules) | prédit (arctan 2T − arctan(T/β))/π | premiers changeant de cellule | cellules non vides | premiers par cellule non vide (max) | cellules vides entre 2 et 200 000 |
|---|---|---|---|---|---|---|---|
| T_1 = 14.135 | 0.4 | -0.002250 / -0.002250 | -0.002250 | 35 | 49 | 3006 | 4 |
| T_1 = 14.135 | 0.2 | -0.006752 / -0.006752 | -0.006752 | 115 | 49 | 3006 | 4 |
| T_10 = 49.774 | 0.4 | -0.000639 / -0.000639 | -0.000639 | 15 | 143 | 965 | 40 |
| T_10 = 49.774 | 0.2 | -0.001918 / -0.001918 | -0.001918 | 35 | 143 | 965 | 40 |
| T_100 = 236.524 | 0.4 | -0.000135 / -0.000135 | -0.000135 | 2 | 532 | 215 | 336 |
| T_100 = 236.524 | 0.2 | -0.000404 / -0.000404 | -0.000404 | 10 | 532 | 215 | 336 |
| T_300 = 541.847 | 0.4 | -0.000059 / -0.000059 | -0.000059 | 3 | 1037 | 98 | 949 |
| T_300 = 541.847 | 0.2 | -0.000176 / -0.000176 | -0.000176 | 7 | 1037 | 98 | 949 |

Cellule = intervalle multiplicatif (C_k, C_k·e^{π/T}] ; à T_1, e^{π/T} = 1.2489 ; à T_300, 1.005815.
- T_1 : dernière cellule vide sous 200 000 : k = 9 (C_k ≈ 8.2) ; 4 cellules vides au total.
- T_300 : dernière cellule vide sous 200 000 : k = 1379 (C_k ≈ 2975.7) ; 949 cellules vides au total.
