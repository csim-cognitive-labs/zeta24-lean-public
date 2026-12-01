# E201 -- comparaison directe de l'arrivee au premier zero par les contacts (observation numerique, hors Lean)

Temps : 1.7 s. Contrôles : 19/19 PASS. Zéros Odlyzko (5000), ON numériquement. Aucune dérivation.

Identité (auteur) : log(C_{l,k}/C_{1,k}) = log λ_l + (arctan(2T_l)+kπ)/T_l − (arctan(2T_1)+kπ)/T_1 ; trois termes : déplacement radial, changement de hauteur, contacts fixes du premier zéro. Aucune marge n'intervient.

## Résumé PASS/FAIL

| # | contrôle | résultat | détail |
|---|---|---|---|
| 1 | identite log(C_l/C_1) = log lambda + heightShift (300 x 7 x 261 indices) | PASS | err max 7.1e-15 |
| 2 | meme identite vers le depart e (ON) | PASS | err max 5.3e-15 |
| 3 | heightShift strictement decroissant en k (300 passages, k=-60..200) | PASS |  |
| 4 | heightShift(T1,T_l,k) < 0 pour tout k >= 0 (300 passages) | PASS | max sur k>=0 : -3.504e-02 |
| 5 | deplacement radial log lambda >= 0, = 0 ssi beta = 1/2 | PASS |  |
| 6 | racine k_c de heightShift (vs premier zero) < 0 sur 4999 arrivees | PASS | max -0.4812, min -0.4887 |
| 7 | racine k_c de heightShift (vs depart consecutif) < 0 sur 4999 passages | PASS | max -0.4812, min -0.4999 |
| 8 | aux indices k <= k_c : contacts < 1 (x < 1, aucun premier) pour les 7 grilles | PASS |  |
| 9 | aux indices k <= k_c : l'arrivee ON elle-meme ne satisfait pas C_l < C_1 | PASS |  |
| 10 | borne superieure composee de log lambda > 0 sur 4999 arrivees (jamais egale a 0 = lambda=1) | PASS | min 2.484e-09 (n=4766), med 5.424e-08 |
| 11 | plus petite beta admissible sous TOUTES les comparaisons de contacts < 1/2 partout (jamais 1/2) | PASS | beta_min : min 5.00e-10, med 5.00e-10, max 0.4321 ; borne composee >= max realisable (toute beta admise) sur 4914/4999 |
| 12 | vs premier zero : fenetre 1/(2T^2) <= g0 (ordre a tout k>=0 consequence de la fenetre) sur 4999 | PASS | min g0/fenetre 31.0 |
| 13 | vs depart consecutif : la fenetre seule entraine l'ordre a partir d'un indice k_w (k_w = 0 majoritaire) | PASS | k_w : 0 sur 4914/4999, max 4, >0 sur 85 passages (dT < 0.318) |
| 14 | 7 grilles (ON et 6 decalees) emboitees dans le premier zero a tout k>=0 sur 4999/4999 arrivees | PASS | {0.5: 4999, 0.45: 4999, 0.4: 4999, 0.3: 4999, 0.2: 4999, 0.1: 4999, 0.01: 4999} |
| 15 | grille du theoreme (beta = T cot(arctan 2T + eta), eta = min(T g0, pi/2 - arctan 2T)/2 ; ici le second terme lie, beta ~ 1/4) : 0 < beta < 1/2, lambda > 1, emboitee k>=0 sur 4999 | PASS | beta : min 0.2500, max 0.2500 ; log lambda/fenetre med 0.500 |
| 16 | vs depart : violations de l'emboitement k>=1 (E200 : 5 pour beta<=0.2, dT<0.1) | PASS | {0.5: 0, 0.45: 0, 0.4: 0, 0.3: 0, 0.2: 1, 0.1: 1, 0.01: 3} |
| 17 | chaque violation vs depart : log lambda >= -heightShift a l'indice viole (lecture du signe exacte) | PASS | 5 couples |
| 18 | temoin : membre bas (lambda>1) et membre haut (lambda<1) tous deux emboites dans le premier zero a tout k>=0 | PASS | [(0.05, 4999, 4999, 0.09999999754464853), (0.1, 4999, 4999, 0.1999999955781906), (0.25, 4999, 4999, 0.4999999920721057)] |
| 19 | deplacement radial / ecart de hauteur vers le premier zero < 1e-2 pour toute grille (4999) | PASS | max des medianes 4.93e-07 |

## Borne supérieure composée de log λ_l (4999 arrivées)

- Bornes composées : fenêtre `1/(2T²)`, ordre vs premier zéro (k ≥ 0, k ≥ 1), ordre vs départ consécutif (k ≥ 0, k ≥ 1) ; contact > 1 : aucune borne.
- Borne liante : {'fenetre': 4914, 'ordre_e_k0': 85}.
- min de la borne composée 2.484e-09, médiane 5.424e-08 ; rapport composée/fenêtre : min 0.136, méd 1.000.
- β_min admissible (inversion) : min 5.0e-10, méd 5.0e-10, max 0.4321 : jamais 1/2 ; sur 4914/4999 arrivées la borne composée dépasse le plus grand déplacement réalisable (toute β ∈ ]0, 1/2] admise).

## Indices où une comparaison forcerait λ ≤ 1

- racine k_c (vs premier zéro) : min -0.489, max -0.481 ; (vs départ) : min -0.500, max -0.481 : toutes < 0 ; contacts < 1 ; l'arrivée ON y a C_l ≥ C_1.

## Déplacement radial contre terme de hauteur

| β | log λ méd | log λ / g0(z1) méd | log λ / g1(e) méd | log λ / g1(e) max | log λ / fenêtre méd |
|---|---|---|---|---|---|
| 0.5 | 0.000e+00 | 0.00e+00 | 0.000 | 0.000 | 0.000 |
| 0.45 | 5.436e-09 | 5.03e-08 | 0.010 | 0.245 | 0.100 |
| 0.4 | 1.087e-08 | 1.01e-07 | 0.021 | 0.491 | 0.200 |
| 0.3 | 2.174e-08 | 2.01e-07 | 0.042 | 0.981 | 0.400 |
| 0.2 | 3.262e-08 | 3.02e-07 | 0.063 | 1.472 | 0.600 |
| 0.1 | 4.349e-08 | 4.02e-07 | 0.084 | 1.962 | 0.800 |
| 0.01 | 5.327e-08 | 4.93e-07 | 0.103 | 2.404 | 0.980 |

## Témoin W_δ

| δ | bas emboîté (k≥0) | haut emboîté | log λ_bas / fenêtre méd |
|---|---|---|---|
| 0.05 | 4999/4999 | 4999/4999 | 0.100 |
| 0.1 | 4999/4999 | 4999/4999 | 0.200 |
| 0.25 | 4999/4999 | 4999/4999 | 0.500 |

Observé : toute comparaison de contacts compilée (fenêtre, ordre vers le premier zéro, ordre vers le départ) laisse une borne supérieure de log λ_l strictement positive ; la seule région où une comparaison C_l ≤ C_1 forcerait λ ≤ 1 est k ≤ k_c < 0 (contacts < 1), où l'arrivée ON elle-même viole la comparaison stricte. Les grilles translatées (et le témoin, bas et haut) sont emboîtées dans le premier zéro à tout k ≥ 0.

Figures : fig1_identity_bounds.png, fig2_beta_min.png. CSV : k_cross, composed_upper_bound, violations_vs_prev, radial_vs_height.
