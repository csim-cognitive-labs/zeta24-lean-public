# E093 -- N=8 Tours ON reelles consecutives, axe horizontal = T (largeur ∝ ΔT), progression p_min

| n | T_n | ΔT_n = T_{n+1}-T_n | largeur cellule exp(π/T_n) | p_min(z_n) |
|---|---|---|---|---|
| 1 | 14.134725 | 6.887314 | 1.248897 | 3 |
| 2 | 21.022040 | 3.988818 | 1.161187 | 5 |
| 3 | 25.010858 | 5.414019 | 1.133839 | 7 |
| 4 | 30.424876 | 2.510185 | 1.108777 | 11 |
| 5 | 32.935062 | 4.651117 | 1.100085 | 13 |
| 6 | 37.586178 | 3.332541 | 1.087176 | 17 |
| 7 | 40.918719 | 2.408354 | 1.079801 | 19 |
| 8 | 43.327073 | — | 1.075202 | 23 |

- progression stricte p_min(z_n) < p_min(z_{n+1}) sur les 7 passages consecutifs : 7/7 (illustration de `expectedMinimumPrime_succ_of_passage`, deja compile, ne peut pas echouer).
- largeur de cellule exp(π/T_n) : 1.2489 (n=1) -> 1.0752 (n=8) : decroit globalement (φ->π/2 quand T croit), sans etre monotone terme a terme (ΔT reels fluctuent, pas de raison qu'ils soient monotones).
- Ce que ce schema ajoute par rapport aux 3 schemas d'E088 : ΔT_n est ici une DISTANCE HORIZONTALE reelle dans l'image (largeur de panneau), et la progression est une LIGNE UNIQUE a cheval sur deux panneaux -- ni l'un ni l'autre n'existe dans un schema a un seul T fixe. Aucun theoreme nouveau, aucun beta synthetique, aucune donnee rejouee : assemblage geometrique nouveau de faits deja compiles.

STATUS = VERIFICATION -- progression et ΔT rendus visibles graphiquement, aucune contradiction, rien de nouveau prouve
