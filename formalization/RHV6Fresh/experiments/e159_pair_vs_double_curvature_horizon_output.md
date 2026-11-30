# E159 — paire miroir contre double en ligne : courbure radiale et horizon de lecture

Zéros d'Odlyzko ; premiers <= 1e7 ; reste exact de psi. Référence = double membre en ligne de même hauteur.

## A. Défaut exact contre atome de courbure

| hauteur | d | x | |défaut| | |atome/point| | erreur relative | borne compilée |d|(x^{1/2+d}+x^{1/2-d})/T² rel. |
|---|---|---|---|---|---|---|
| 14.13 | 0.4 | 1e+02 | 3.153e+00 | 3.159e+00 | 3.89e-02 | 4.11e-02 |
| 14.13 | 0.4 | 1e+04 | 2.671e+02 | 2.675e+02 | 2.97e-02 | 2.99e-02 |
| 14.13 | 0.4 | 1e+07 | 1.404e+05 | 1.406e+05 | 2.84e-02 | 2.84e-02 |
| 14.13 | 0.1 | 1e+02 | 1.524e-01 | 1.526e-01 | 3.13e-02 | 7.28e-02 |
| 14.13 | 0.1 | 1e+04 | 6.430e+00 | 6.434e+00 | 1.64e-02 | 2.27e-02 |
| 14.13 | 0.1 | 1e+07 | 7.177e+02 | 7.180e+02 | 1.06e-02 | 1.15e-02 |
| 14.13 | 0.01 | 1e+02 | 1.498e-03 | 1.500e-03 | 3.07e-02 | 6.69e-01 |
| 14.13 | 0.01 | 1e+04 | 5.999e-02 | 6.002e-02 | 1.54e-02 | 1.68e-01 |
| 14.13 | 0.01 | 1e+07 | 5.819e+00 | 5.821e+00 | 8.79e-03 | 5.51e-02 |
| 77.14 | 0.4 | 1e+02 | 5.791e-01 | 5.792e-01 | 7.14e-03 | 7.51e-03 |
| 77.14 | 0.4 | 1e+04 | 4.904e+01 | 4.904e+01 | 5.45e-03 | 5.46e-03 |
| 77.14 | 0.4 | 1e+07 | 2.578e+04 | 2.578e+04 | 5.20e-03 | 5.20e-03 |
| 77.14 | 0.1 | 1e+02 | 2.798e-02 | 2.798e-02 | 5.73e-03 | 1.33e-02 |
| 77.14 | 0.1 | 1e+04 | 1.180e+00 | 1.180e+00 | 3.01e-03 | 4.15e-03 |
| 77.14 | 0.1 | 1e+07 | 1.316e+02 | 1.316e+02 | 1.94e-03 | 2.10e-03 |
| 77.14 | 0.01 | 1e+02 | 2.749e-04 | 2.749e-04 | 5.63e-03 | 1.22e-01 |
| 77.14 | 0.01 | 1e+04 | 1.100e-02 | 1.100e-02 | 2.82e-03 | 3.07e-02 |
| 77.14 | 0.01 | 1e+07 | 1.067e+00 | 1.067e+00 | 1.61e-03 | 1.01e-02 |
| 236.52 | 0.4 | 1e+02 | 1.889e-01 | 1.889e-01 | 2.33e-03 | 2.45e-03 |
| 236.52 | 0.4 | 1e+04 | 1.600e+01 | 1.600e+01 | 1.78e-03 | 1.78e-03 |
| 236.52 | 0.4 | 1e+07 | 8.409e+03 | 8.409e+03 | 1.70e-03 | 1.70e-03 |
| 236.52 | 0.1 | 1e+02 | 9.126e-03 | 9.126e-03 | 1.87e-03 | 4.34e-03 |
| 236.52 | 0.1 | 1e+04 | 3.847e-01 | 3.847e-01 | 9.82e-04 | 1.35e-03 |
| 236.52 | 0.1 | 1e+07 | 4.294e+01 | 4.294e+01 | 6.34e-04 | 6.86e-04 |
| 236.52 | 0.01 | 1e+02 | 8.968e-05 | 8.968e-05 | 1.84e-03 | 3.99e-02 |
| 236.52 | 0.01 | 1e+04 | 3.589e-03 | 3.589e-03 | 9.19e-04 | 1.00e-02 |
| 236.52 | 0.01 | 1e+07 | 3.481e-01 | 3.481e-01 | 5.26e-04 | 3.29e-03 |

## B. Lecture côté premier à horizon X : séparation normalisée paire / double

Borne compilée (toute lecture linéaire portée par n <= X) : 2(cosh(d log X) − 1). Lecture alignée à poids Lambda(n)/n :
moyenne de 2(cosh(d log n) − 1) pondérée par Lambda(n) n^{-1/2}.

| d | X | borne 2(cosh(d log X)−1) | (d log X)² | lecture alignée Lambda |
|---|---|---|---|---|
| 0.4 | 1e3 | 1.391e+01 | 7.635e+00 | 7.314e+00 |
| 0.4 | 1e5 | 9.801e+01 | 2.121e+01 | 5.383e+01 |
| 0.4 | 1e7 | 6.290e+02 | 4.157e+01 | 3.487e+02 |
| 0.1 | 1e3 | 4.964e-01 | 4.772e-01 | 2.991e-01 |
| 0.1 | 1e5 | 1.479e+00 | 1.325e+00 | 1.035e+00 |
| 0.1 | 1e7 | 3.211e+00 | 2.598e+00 | 2.427e+00 |
| 0.03 | 1e3 | 4.310e-02 | 4.295e-02 | 2.621e-02 |
| 0.03 | 1e5 | 1.205e-01 | 1.193e-01 | 8.607e-02 |
| 0.03 | 1e7 | 2.384e-01 | 2.338e-01 | 1.860e-01 |
| 0.01 | 1e3 | 4.774e-03 | 4.772e-03 | 2.906e-03 |
| 0.01 | 1e5 | 1.327e-02 | 1.325e-02 | 9.497e-03 |
| 0.01 | 1e7 | 2.604e-02 | 2.598e-02 | 2.038e-02 |
| 0.001 | 1e3 | 4.772e-05 | 4.772e-05 | 2.905e-05 |
| 0.001 | 1e5 | 1.325e-04 | 1.325e-04 | 9.488e-05 |
| 0.001 | 1e7 | 2.598e-04 | 2.598e-04 | 2.034e-04 |

Horizon nécessaire pour une séparation normalisée 1 (2(cosh u − 1) = 1, u = 0,9624) : log X = 0,9624/d.

| d | log X requis | X requis |
|---|---|---|
| 0.4 | 2.4 | 10^1.0 |
| 0.1 | 9.6 | 10^4.2 |
| 0.03 | 32.1 | 10^13.9 |
| 0.01 | 96.2 | 10^41.8 |
| 0.001 | 962.4 | 10^418.0 |

## C. Horizon d'émergence contre le reste exact de psi

RMS local de (psi − x)/√x : médiane 0.214, min 0.153, max 0.373.

Enveloppe du défaut paire − double dans psi : 2|défaut| (moitié supérieure et conjuguée). Horizon = premier x où
2|défaut|/√x dépasse le RMS local ; prédiction par la courbure : 4(cosh(d log x) − 1)/|s0| = RMS.

| hauteur | d | horizon mesuré | prédit (courbure) | d · log horizon |
|---|---|---|---|---|
| 14.13 | 0.4 | 35 | 18.4 | 1.42 |
| 14.13 | 0.3 | 66 | 48.4 | 1.26 |
| 14.13 | 0.2 | 317 | 337 | 1.15 |
| 14.13 | 0.1 | 7.51e+04 | 1.14e+05 | 1.12 |
| 14.13 | 0.05 | > 1e7 | 1.29e+10 | nan |
| 77.14 | 0.4 | 316 | 330 | 2.30 |
| 77.14 | 0.3 | 1.82e+03 | 2.28e+03 | 2.25 |
| 77.14 | 0.2 | 7.51e+04 | 1.09e+05 | 2.25 |
| 77.14 | 0.1 | > 1e7 | 1.18e+10 | nan |
| 77.14 | 0.05 | > 1e7 | 1.39e+20 | nan |
| 236.52 | 0.4 | 3.69e+03 | 3.9e+03 | 3.29 |
| 236.52 | 0.3 | 4.51e+04 | 6.13e+04 | 3.22 |
| 236.52 | 0.2 | 8.25e+06 | 1.52e+07 | 3.19 |
| 236.52 | 0.1 | > 1e7 | 2.3e+14 | nan |
| 236.52 | 0.05 | > 1e7 | 5.31e+28 | nan |
| 1419.42 | 0.4 | 2.15e+05 | 2.95e+05 | 4.91 |
| 1419.42 | 0.3 | 8.96e+06 | 1.96e+07 | 4.80 |
| 1419.42 | 0.2 | > 1e7 | 8.68e+10 | nan |
| 1419.42 | 0.1 | > 1e7 | 7.54e+21 | nan |
| 1419.42 | 0.05 | > 1e7 | 5.68e+43 | nan |

## D. Comptage : la paire et le double ne se séparent pas

Double membre en ligne en T : le comptage avec multiplicité saute de 2 en T ; la fonction réelle de la ligne s'annule à
l'ordre 2, sans changement de signe. Paire 1/2 ± d + iT : le comptage saute de 2 en T ; la fonction réelle de la ligne
ne s'annule pas près de T, sans changement de signe. Comptage et changements de signe sont identiques ; l'écart E147
(+1 par intervalle) sépare la paire du membre simple, pas du double. Le rang par membre distinct (étiquette) les
distingue, mais ce n'est pas une lecture côté premier.

## E. Les deux signes : paires en ligne serrées réelles contre paire hors ligne de même écart

Pour les plus petits écarts entre zéros consécutifs (1..5000), h = demi-écart ; courbures lues contre le double à
l'horizon X : 2(cos(h log X) − 1) (paire en ligne, réelle) et 2(cosh(h log X) − 1) (paire hors ligne de profondeur h).

| rang | T | h | X | en ligne (réel) | hors ligne (même écart) | (h log X)² |
|---|---|---|---|---|---|---|
| 4765 | 5229.22 | 0.0216 | 1e+03 | -0.0223 | +0.0224 | 0.0223 |
| 4765 | 5229.22 | 0.0216 | 1e+07 | -0.1203 | +0.1227 | 0.1215 |
| 3777 | 4292.77 | 0.0454 | 1e+03 | -0.0976 | +0.0992 | 0.0984 |
| 3777 | 4292.77 | 0.0454 | 1e+07 | -0.5122 | +0.5600 | 0.5357 |
| 1496 | 1977.22 | 0.0488 | 1e+03 | -0.1123 | +0.1145 | 0.1134 |
| 1496 | 1977.22 | 0.0488 | 1e+07 | -0.5863 | +0.6499 | 0.6174 |
| 4510 | 4990.40 | 0.0521 | 1e+03 | -0.1282 | +0.1310 | 0.1296 |
| 4510 | 4990.40 | 0.0521 | 1e+07 | -0.6650 | +0.7479 | 0.7055 |
| 4087 | 4589.70 | 0.0527 | 1e+03 | -0.1310 | +0.1339 | 0.1324 |
| 4087 | 4589.70 | 0.0527 | 1e+07 | -0.6787 | +0.7654 | 0.7210 |

Durée : 2.5 s
