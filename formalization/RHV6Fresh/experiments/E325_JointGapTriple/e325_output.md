# E325 — sortie

- T1 identité ΔR(écart) = Σ_{5000 zéros} Δc_j + queue, par écart et fenêtres 12/24/36 : PASS — fenêtre 1: rms résidu/rms ΔR = 5.466e-02; fenêtre 12: rms résidu/rms ΔR = 2.913e-02; fenêtre 24: rms résidu/rms ΔR = 1.760e-02; fenêtre 36: rms résidu/rms ΔR = 1.021e-02
- T2a fréquences lues par poursuite gloutonne depuis les premiers seuls vs 20 premières hauteurs publiées (comparaison seule) : MESURE — 20 fréquences, écart max au zéro publié le plus proche 4.855, médian 0.1227, zéros publiés distincts atteints: 18/20
- T2 β lu par l'enveloppe (exposant libre) : MESURE — médiane 0.4704, min -1.5832, max 0.7234, écart-type formel médian 0.0158
- T2 β lu par la rencontre (inversion θ_s, T lu) : MESURE — médiane 0.6450, min -0.2935, max 1.5834
- T2 β lu par la rencontre avec T publié (sensibilité au couplage T–phase) : MESURE — médiane 0.6276, min -0.1111, max 0.9682
- T2 T lu par ajustement 3 paramètres – T publié (comparaison) : MESURE — max |ΔT| = 5.2539, médiane |ΔT| = 0.0591
- T2 amélioration du résidu par β libre (≥ calage de ligne) : résidu pondéré 3 paramètres ≤ ligne : PASS — χ² ligne 1.0589e-04, 2p 1.0281e-04, 3p 9.8248e-05
- T2 exclusion de β < 1/2 lu par l'enveloppe : médiane |β_env − 1/2| < 0,02 et max < 0,1 : FAIL — médiane -0.0296, max |.| 2.0832
- T2 β enveloppe par moitiés de log x (modes 1–8, modes 9–20 lus soustraits) : MESURE — x_mid ≈ 31764; basse [0.452, -2.225, 0.522, 0.537, 0.533, 0.486, 0.514, 0.533]; haute [0.484, -1.583, 0.512, 0.52, 0.52, 0.505, 0.51, 0.513]
- T3 (F) la fréquence est aveugle à β : espacement des rencontres lit T seul ; lecture (F) = T lu : MESURE — |T_lu − T_pic| max 0.3987
- T3 accord (A) enveloppe vs (C) rencontre (T lu) : médiane |β_A − β_C| < 0,05 : FAIL — médiane 0.9619, max 1.1073; avec T publié médiane 0.2018
- T3 fréquences où (A) et (C) divergent de plus de 0,05 : MESURE — rangs [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
- T3 sensibilité θ_s à β et couplage T–phase : MESURE — |dθ_s/dβ| = 0.141 (j=1) … 0.024 (j=20) ; erreur de phase = δT·u (u≈12.7) : δT=1e-3 ⇒ 0.0127 rad ⇒ δβ ≈ 0.090 (j=1)
- T4 j=1 x≈10^3.5 (193 écarts) : MESURE — w=1: ligne-vs-publié 0.126, lu-vs-publié 0.024; w=12: ligne-vs-publié 0.130, lu-vs-publié 0.024; w=36: ligne-vs-publié 0.119, lu-vs-publié 0.023
- T4 j=1 x≈10^5 (4256 écarts) : MESURE — w=1: ligne-vs-publié 0.193, lu-vs-publié 0.077; w=12: ligne-vs-publié 0.193, lu-vs-publié 0.076; w=36: ligne-vs-publié 0.192, lu-vs-publié 0.076
- T4 j=2 x≈10^3.5 (193 écarts) : MESURE — w=1: ligne-vs-publié 1.445, lu-vs-publié 1.011; w=12: ligne-vs-publié 1.449, lu-vs-publié 1.011; w=36: ligne-vs-publié 1.374, lu-vs-publié 1.013
- T4 j=2 x≈10^5 (4256 écarts) : MESURE — w=1: ligne-vs-publié 0.110, lu-vs-publié 1.000; w=12: ligne-vs-publié 0.109, lu-vs-publié 1.000; w=36: ligne-vs-publié 0.109, lu-vs-publié 1.000
- T4 j=3 x≈10^3.5 (193 écarts) : MESURE — w=1: ligne-vs-publié 0.134, lu-vs-publié 0.030; w=12: ligne-vs-publié 0.135, lu-vs-publié 0.030; w=36: ligne-vs-publié 0.143, lu-vs-publié 0.031
- T4 j=3 x≈10^5 (4256 écarts) : MESURE — w=1: ligne-vs-publié 0.184, lu-vs-publié 0.059; w=12: ligne-vs-publié 0.183, lu-vs-publié 0.059; w=36: ligne-vs-publié 0.184, lu-vs-publié 0.059
- T4 j=4 x≈10^3.5 (193 écarts) : MESURE — w=1: ligne-vs-publié 0.059, lu-vs-publié 0.027; w=12: ligne-vs-publié 0.060, lu-vs-publié 0.027; w=36: ligne-vs-publié 0.059, lu-vs-publié 0.027
- T4 j=4 x≈10^5 (4256 écarts) : MESURE — w=1: ligne-vs-publié 0.088, lu-vs-publié 0.058; w=12: ligne-vs-publié 0.088, lu-vs-publié 0.058; w=36: ligne-vs-publié 0.088, lu-vs-publié 0.058
- T4 j=5 x≈10^3.5 (193 écarts) : MESURE — w=1: ligne-vs-publié 0.378, lu-vs-publié 0.064; w=12: ligne-vs-publié 0.369, lu-vs-publié 0.065; w=36: ligne-vs-publié 0.311, lu-vs-publié 0.059
- T4 j=5 x≈10^5 (4256 écarts) : MESURE — w=1: ligne-vs-publié 0.559, lu-vs-publié 0.134; w=12: ligne-vs-publié 0.558, lu-vs-publié 0.134; w=36: ligne-vs-publié 0.558, lu-vs-publié 0.134
- T4 j=6 x≈10^3.5 (193 écarts) : MESURE — w=1: ligne-vs-publié 0.510, lu-vs-publié 0.099; w=12: ligne-vs-publié 0.497, lu-vs-publié 0.098; w=36: ligne-vs-publié 0.540, lu-vs-publié 0.107
- T4 j=6 x≈10^5 (4256 écarts) : MESURE — w=1: ligne-vs-publié 0.747, lu-vs-publié 0.123; w=12: ligne-vs-publié 0.750, lu-vs-publié 0.123; w=36: ligne-vs-publié 0.749, lu-vs-publié 0.123
- T4 contribution de ligne (T lu) ≈ zéro publié par écart, j ≤ 3, erreur relative médiane < 0,3 (limitée par δT·u) : PASS — médiane 0.159
- T4 lecture conjointe (T, β, a lus) ≈ zéro publié par écart, j ≤ 3, erreur relative médiane < 0,3 : PASS — médiane 0.068

PASS 4 / FAIL 2 ; 437s

## Post-traitement (modes validés : |T_lu − T_pub| < 0,2 ; comparaison à la hauteur publiée seule)

| j | T lu | T publié | validé | β enveloppe ± σ | β rencontre (linéarisé) ± σ_T | écart A−C | |a| lu/ligne |
|---|---|---|---|---|---|---|---|
| 1 | 14.118 | 14.135 | oui | 0.476 ± 0.003 | 1.58 ± 0.31 | +1.10 | 1.24 |
| 2 | 20.477 | 21.022 | non | -1.583 ± 0.110 | 19.34 ± 86.61 | +20.92 | 355773.54 |
| 3 | 21.005 | 21.022 | oui | 0.516 ± 0.007 | 2.32 ± 1.13 | +1.80 | 0.87 |
| 4 | 25.018 | 25.011 | oui | 0.523 ± 0.007 | -0.29 ± 1.05 | -0.82 | 0.81 |
| 5 | 30.378 | 30.425 | oui | 0.522 ± 0.008 | 6.94 ± 1.60 | +6.42 | 0.79 |
| 6 | 32.999 | 32.935 | oui | 0.505 ± 0.009 | -9.82 ± 1.86 | -10.33 | 0.97 |
| 7 | 37.552 | 37.586 | oui | 0.510 ± 0.010 | 6.00 ± 2.27 | +5.49 | 0.93 |
| 8 | 40.945 | 40.919 | oui | 0.513 ± 0.012 | -4.68 ± 3.18 | -5.19 | 0.87 |
| 9 | 43.302 | 43.327 | oui | 0.479 ± 0.012 | 5.29 ± 3.54 | +4.81 | 1.20 |
| 10 | 48.041 | 48.005 | oui | 0.465 ± 0.016 | -8.41 ± 4.95 | -8.88 | 1.40 |
| 11 | 49.695 | 49.774 | oui | 0.464 ± 0.017 | 20.89 ± 5.42 | +20.42 | 1.43 |
| 12 | 53.059 | 52.970 | oui | 0.557 ± 0.015 | -20.83 ± 5.05 | -21.38 | 0.55 |
| 13 | 56.695 | 56.446 | non | 0.391 ± 0.017 | -65.19 ± 6.02 | -65.58 | 2.75 |
| 14 | 60.267 | 60.832 | non | 0.189 ± 0.015 | -45.51 ± 5.80 | -45.70 | 19.93 |
| 15 | 67.044 | 67.080 | oui | 0.723 ± 0.016 | 14.54 ± 6.84 | +13.81 | 0.11 |
| 16 | 69.746 | 69.546 | oui | 0.463 ± 0.022 | -68.58 ± 9.73 | -69.04 | 1.37 |
| 17 | 72.122 | 72.067 | oui | 0.448 ± 0.022 | -21.75 ± 10.24 | -22.20 | 1.66 |
| 18 | 76.224 | 75.705 | non | 0.227 ± 0.021 | 68.25 ± 10.45 | +68.03 | 15.74 |
| 19 | 79.092 | 77.145 | non | 0.225 ± 0.030 | 86.29 ± 15.69 | +86.06 | 12.80 |
| 20 | 82.399 | 77.145 | non | -0.408 ± 0.044 | -66.59 ± 25.81 | -66.18 | 1592.21 |

Modes validés : 14/20. β enveloppe : médiane 0.508, min 0.448, max 0.723. β rencontre linéarisé : médiane 0.641, σ_T médian 3.36. Accord A/C à 2σ (σ combinées) : 5/14 modes validés ; modes où la rencontre est informative (σ_T < 0,1) : [].
Enveloppe des modes validés j ≤ 12 : |β−1/2| max = 0.057.
