# E160 — les deux continuations de la configuration dégénérée et leur interaction avec les Tours engagées

Zéros d'Odlyzko (5000) ; premiers <= 1e7 ; grille log-uniforme de 190 000 points sur [1e2, 1e7].
Référence = double membre en ligne (point de comparaison) ; continuation radiale eps = +d², verticale eps = −h².

## A. Factorisation et signe de l'interaction, Tour par Tour

Pour la référence au rang k (hauteur T_k), Tours engagées = membres j ≠ k (j < 1000). Interaction intégrée sur la
fenêtre [1e3, 1e5] (mesure d log x / x). Rapport changement exact / (courbure × interaction du double) et part des
Tours d'interaction positive avec le double.

| k | T_k | d = h | rapport radial | rapport vertical | radial × vertical < 0 | part des Tours positives |
|---|---|---|---|---|---|---|
| 1 | 14.13 | 0.1 | 0.996 | 0.997 | oui | 0.512 |
| 1 | 14.13 | 0.01 | 0.997 | 0.997 | oui | 0.512 |
| 10 | 49.77 | 0.1 | 0.995 | 0.995 | oui | 0.483 |
| 10 | 49.77 | 0.01 | 0.995 | 0.995 | oui | 0.483 |
| 100 | 236.52 | 0.1 | 1.000 | 1.000 | oui | 0.514 |
| 100 | 236.52 | 0.01 | 1.000 | 1.000 | oui | 0.514 |

(rapports : changement exact avec dénominateurs / atome courbure × interaction, sur 200 Tours engagées.)

## B. Interaction avec tout le côté premier, au premier ordre en eps

J(T, fenêtre) = ∫ (log x)² · canal du membre de hauteur T · reste du monde, d log x / x. Changement radial ≈ +d²·J,
vertical ≈ −h²·J. Hauteurs : les 300 premiers membres de zêta. Part des hauteurs où J > 0 (0,5 = signe libre) et
|moyenne|/écart-type.

| monde | fenêtre | part J > 0 | |moyenne|/écart-type |
|---|---|---|---|
| zêta (reste exact de psi) | [1e+03, 1e+05] | 1.000 | 0.21 |
| zêta (reste exact de psi) | [1e+05, 1e+07] | 1.000 | 0.21 |
| zêta, premiers seuls (theta) | [1e+03, 1e+05] | 0.997 | 0.24 |
| zêta, premiers seuls (theta) | [1e+05, 1e+07] | 0.993 | 0.19 |
| écarts permutés (ordre détruit) | [1e+03, 1e+05] | 0.493 | 0.04 |
| écarts permutés (ordre détruit) | [1e+05, 1e+07] | 0.513 | 0.05 |
| signes aléatoires sur Lambda | [1e+03, 1e+05] | 0.493 | 0.07 |
| signes aléatoires sur Lambda | [1e+05, 1e+07] | 0.527 | 0.05 |
| W_δ, δ = 0.1 | [1e+03, 1e+05] | 1.000 | 0.21 |
| W_δ, δ = 0.1 | [1e+05, 1e+07] | 1.000 | 0.21 |
| zêta sans le terme propre | [1e+03, 1e+05] | 0.463 | 0.06 |
| zêta sans le terme propre | [1e+05, 1e+07] | 0.467 | 0.03 |

Terme propre seul (le membre de zêta lu contre lui-même, fenêtre haute) : toujours > 0, moyenne 0.7.

## C. Raffinement : courbure verticale bornée, courbure radiale non bornée

| eps (= d² ou h²) | X | max courbure radiale sur [2, X] | min courbure verticale sur [2, X] |
|---|---|---|---|
| 1e-02 | 1e+03 | 4.964e-01 | -0.458 |
| 1e-02 | 1e+07 | 3.211e+00 | -2.082 |
| 1e-02 | 1e+30 | 9.980e+02 | -4.000 |
| 1e-02 | 1e+300 | 1.000e+30 | -4.000 |
| 1e-04 | 1e+03 | 4.774e-03 | -0.005 |
| 1e-04 | 1e+07 | 2.604e-02 | -0.026 |
| 1e-04 | 1e+30 | 4.964e-01 | -0.458 |
| 1e-04 | 1e+300 | 9.980e+02 | -4.000 |
| 1e-06 | 1e+03 | 4.772e-05 | -0.000 |
| 1e-06 | 1e+07 | 2.598e-04 | -0.000 |
| 1e-06 | 1e+30 | 4.774e-03 | -0.005 |
| 1e-06 | 1e+300 | 4.964e-01 | -0.458 |

Durée : 27.0 s
