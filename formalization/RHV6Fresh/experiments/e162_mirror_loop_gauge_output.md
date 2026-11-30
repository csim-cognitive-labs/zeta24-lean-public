# E162 — trajectoire d'une Tour et boucle miroir

## 1. La Tour comme trajectoire (u de log 2 à log 10^6)

| membre | vitesse angulaire mesurée | hauteur | taux radial mesuré d log r/du | profondeur | sens |
|---|---|---|---|---|---|
| zêta T_1 | 14.134725 | 14.134725 | +0.000000 | +0.00 | rayon constant |
| zêta T_100 | 236.524230 | 236.524230 | -0.000000 | +0.00 | rayon constant |
| W_0,1 T_1 (+) | 14.134725 | 14.134725 | +0.100000 | +0.10 | rayon croissant |
| W_0,1 T_1 (−) | 14.134725 | 14.134725 | -0.100000 | -0.10 | rayon décroissant |

## 2. Boucle membre par membre

| membre | défaut de l'identité de boucle | module de l'étalon | point d'arrivée | même membre |
|---|---|---|---|---|
| zêta T_1 | 4.0e-16 | 1.000000000 | 0.5 + 14.1347 i | oui |
| zêta T_10 | 3.6e-16 | 1.000000000 | 0.5 + 49.7738 i | oui |
| zêta T_100 | 4.1e-16 | 1.000000000 | 0.5 + 236.5242 i | oui |
| W_0,1 T_1 (+) | 3.8e-16 | 0.999500251 | 0.4 + 14.1347 i | non (membre miroir) |
| W_0,1 T_1 (−) | 4.3e-16 | 1.000499999 | 0.6 + 14.1347 i | non (membre miroir) |
| W_0,4 T_1 (+) | 3.7e-16 | 0.998003995 | 0.1 + 14.1347 i | non (membre miroir) |

## 3. Niveau collectif

Famille stable par la réflexion : somme après boucle = somme sur la même famille, coefficients 1/(1 − sigma).

| famille | membres hors ligne | défaut de la fermeture collective |
|---|---|---|
| zêta, 200 membres et conjugués | 0/400 | 0.0e+00 |
| W_0,1, 200 hauteurs, quadruplets | 800/800 | 2.7e-15 |
| W_0,4, 200 hauteurs, quadruplets | 800/800 | 2.7e-15 |

L'objet après boucle n'est pas l'objet de départ : côté premier (zêta, 5000 zéros et conjugués), au point x :

| x | somme d'origine (zéros) | poids exacts : (x − psi − log 2pi)/sqrt x | somme après boucle (zéros) | poids/n : sqrt x (somme Lambda/n − log x + gamma) |
|---|---|---|---|---|
| 100.5 | +0.4630 | +0.4605 | -0.4768 | -0.4744 |
| 1000.5 | +0.0658 | +0.0626 | -0.0756 | -0.0724 |
| 10000.5 | -0.1404 | -0.1473 | +0.1396 | +0.1465 |

Lecture : la boucle envoie chaque membre sur son miroir (lui-même en ligne), avec un étalon de module un exactement
en ligne. La somme après boucle est fermée sur la même famille dans zêta comme dans le monde décalé, où tous les
membres sont hors ligne : la fermeture collective est la symétrie de l'ensemble des membres, pas l'invariance de
chaque membre. L'objet arithmétique après boucle est la somme des poids divisés par l'entier, un autre objet que la
somme des poids, en ligne compris.

Durée : 0.5 s
