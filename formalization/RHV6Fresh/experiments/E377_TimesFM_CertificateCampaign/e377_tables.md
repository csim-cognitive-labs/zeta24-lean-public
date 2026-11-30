Modèle google/timesfm-3.0-pytorch (CPU), contexte 768, horizon 96, 5 origines chronologiques par série, 255 prévisions, 789 s de calcul TimesFM.

Grille u : 9211 points, du=0.001, x∈[10³,10⁷], 664579 premiers, 5000 zéros (T_max=5447.9, Nyquist T=3142). Contrôle formule explicite max|R_arith−R_spec5000|/√x = 1.23e-05 ; bruit de troncature max|R_spec5000−R_spec2000|/√x = 2.70e-05.


### X1 — Vue D : reste authentique R_arith/√x et contrefactuels OFF (un zéro remplacé par le quartet {β+iT, 1−β+iT})

| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/5 | ratio OFF/ON |
|---|---|---|---|---|---|---|---|
| `R_arith` | 5.295e-03 | 5.269e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 1 | 1.000 |
| `R_arith_OFF_n1_b0.45` | 7.378e-03 | 1.224e-02 | 9.452e-03 | 1.28× | 8.619e-03 | 2 | 1.393 |
| `R_arith_OFF_n1_b0.4` | 4.490e-03 | 2.229e-02 | 1.527e-02 | 3.40× | 1.537e-02 | 0 | 0.848 |
| `R_arith_OFF_n1_b0.3` | 3.807e-03 | 9.546e-02 | 6.129e-02 | 16.10× | 6.479e-02 | 0 | 0.719 |
| `R_arith_OFF_n1_b0.1` | 4.352e-02 | 1.933e+00 | 1.221e+00 | 28.05× | 1.305e+00 | 0 | 8.220 |
| `R_arith_OFF_n10_b0.45` | 4.947e-03 | 4.896e-03 | 6.325e-03 | 1.28× | 3.620e-03 | 1 | 0.934 |
| `R_arith_OFF_n10_b0.4` | 4.660e-03 | 5.386e-03 | 6.137e-03 | 1.32× | 3.706e-03 | 1 | 0.880 |
| `R_arith_OFF_n10_b0.3` | 5.123e-03 | 1.313e-02 | 9.038e-03 | 1.76× | 9.366e-03 | 1 | 0.968 |
| `R_arith_OFF_n10_b0.1` | 6.419e-03 | 2.905e-01 | 2.044e-01 | 31.84× | 2.134e-01 | 0 | 1.212 |
| `R_arith_OFF_n1000_b0.45` | 5.307e-03 | 5.269e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 1 | 1.002 |
| `R_arith_OFF_n1000_b0.4` | 5.320e-03 | 5.270e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 1 | 1.005 |
| `R_arith_OFF_n1000_b0.3` | 5.295e-03 | 5.275e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 0 | 1.000 |
| `R_arith_OFF_n1000_b0.1` | 5.087e-03 | 5.430e-03 | 6.474e-03 | 1.27× | 3.873e-03 | 0 | 0.961 |
| `CROSS_ON_ctx__R_arith_OFF_n1_b0.45` | 9.488e-03 | 8.922e-03 | 1.113e-02 | 1.17× | 8.619e-03 | 1 | 1.792 |
| `CROSS_ON_ctx__R_arith_OFF_n1_b0.4` | 1.737e-02 | 1.665e-02 | 1.928e-02 | 1.11× | 1.537e-02 | 1 | 3.281 |
| `CROSS_ON_ctx__R_arith_OFF_n1_b0.3` | 8.061e-02 | 7.972e-02 | 8.290e-02 | 1.03× | 6.479e-02 | 5 | 15.225 |
| `CROSS_ON_ctx__R_arith_OFF_n1_b0.1` | 1.635e+00 | 1.634e+00 | 1.637e+00 | 1.00× | 1.305e+00 | 5 | 308.732 |
| `CROSS_ON_ctx__R_arith_OFF_n10_b0.45` | 5.469e-03 | 5.061e-03 | 6.307e-03 | 1.15× | 3.620e-03 | 1 | 1.033 |
| `CROSS_ON_ctx__R_arith_OFF_n10_b0.4` | 5.742e-03 | 5.256e-03 | 6.094e-03 | 1.06× | 3.706e-03 | 0 | 1.084 |
| `CROSS_ON_ctx__R_arith_OFF_n10_b0.3` | 1.052e-02 | 1.007e-02 | 8.745e-03 | 0.83× | 9.366e-03 | 1 | 1.988 |
| `CROSS_ON_ctx__R_arith_OFF_n10_b0.1` | 2.027e-01 | 2.021e-01 | 2.015e-01 | 0.99× | 2.134e-01 | 5 | 38.281 |
| `CROSS_ON_ctx__R_arith_OFF_n1000_b0.45` | 5.295e-03 | 5.269e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 1 | 1.000 |
| `CROSS_ON_ctx__R_arith_OFF_n1000_b0.4` | 5.295e-03 | 5.269e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 1 | 1.000 |
| `CROSS_ON_ctx__R_arith_OFF_n1000_b0.3` | 5.295e-03 | 5.269e-03 | 6.471e-03 | 1.22× | 3.850e-03 | 1 | 1.000 |
| `CROSS_ON_ctx__R_arith_OFF_n1000_b0.1` | 5.307e-03 | 5.283e-03 | 6.474e-03 | 1.22× | 3.873e-03 | 1 | 1.002 |

Décalages maximaux |R_arith_OFF−R_arith|/√x sur la grille (métadonnées) : n1_b0.45: 1.66e-02, n1_b0.4: 4.12e-02, n1_b0.3: 2.34e-01, n1_b0.1: 5.92e+00, n10_b0.45: 1.36e-03, n10_b0.4: 3.39e-03, n10_b0.3: 1.94e-02, n10_b0.1: 5.03e-01, n1000_b0.45: 1.67e-06, n1000_b0.4: 4.18e-06, n1000_b0.3: 2.40e-05, n1000_b0.1: 6.24e-04

### X2 — Témoin 7 (troncature spectrale K), témoin 4 (fréquences déplacées γ+0,37), cible E/x^{3/2}

| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/5 |
|---|---|---|---|---|---|---|
| `R_spec_500` | 4.429e-03 | 5.255e-03 | 6.471e-03 | 1.46× | 3.850e-03 | 2 |
| `R_spec_1000` | 4.802e-03 | 5.269e-03 | 6.471e-03 | 1.35× | 3.850e-03 | 1 |
| `R_spec_2000` | 5.024e-03 | 5.270e-03 | 6.471e-03 | 1.29× | 3.850e-03 | 1 |
| `R_spec_5000` | 5.264e-03 | 5.270e-03 | 6.471e-03 | 1.23× | 3.850e-03 | 1 |
| `R_spec_shift` | 3.167e-03 | 4.612e-03 | 8.873e-03 | 2.80× | 2.888e-03 | 0 |
| `E_norm` | 5.270e-03 | 5.261e-03 | 6.467e-03 | 1.23× | 3.847e-03 | 1 |

### X3 — Vue C : cible R_arith/√x avec covariables grammaire (authentiques / permutées / bruit)

| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/5 | ratio OFF/ON |
|---|---|---|---|---|---|---|---|
| `R_arith|cov=auth` | 4.972e-03 | 5.269e-03 | 6.471e-03 | 1.30× | 3.850e-03 | 0 | 1.000 |
| `R_arith|cov=perm` | 4.795e-03 | 5.269e-03 | 6.471e-03 | 1.35× | 3.850e-03 | 0 | 0.964 |
| `R_arith|cov=noise` | 5.559e-03 | 5.269e-03 | 6.471e-03 | 1.16× | 3.850e-03 | 1 | 1.118 |

### X4 — Vue B : défauts demi-échelle D₄=E−4E(x/2) et E−½E(x/2) (normalisés x^{3/2}) et contrefactuels OFF

| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/5 |
|---|---|---|---|---|---|---|
| `D4_norm` | 1.179e-02 | 1.331e-02 | 1.531e-02 | 1.30× | 9.786e-03 | 1 |
| `Dhalf_norm` | 6.361e-03 | 5.996e-03 | 7.112e-03 | 1.12× | 4.539e-03 | 1 |
| `D4_OFF_n1_b0.45` | 1.314e-02 | 2.499e-02 | 2.543e-02 | 1.93× | 1.941e-02 | 1 |
| `Dhalf_OFF_n1_b0.45` | 7.767e-03 | 1.375e-02 | 1.103e-02 | 1.42× | 9.944e-03 | 1 |
| `D4_OFF_n1_b0.3` | 1.078e-02 | 1.706e-01 | 1.454e-01 | 13.48× | 1.272e-01 | 0 |
| `Dhalf_OFF_n1_b0.3` | 4.619e-03 | 1.049e-01 | 6.981e-02 | 15.11× | 7.256e-02 | 0 |
| `D4_OFF_n10_b0.45` | 1.177e-02 | 1.325e-02 | 1.536e-02 | 1.31× | 9.432e-03 | 0 |
| `Dhalf_OFF_n10_b0.45` | 5.800e-03 | 5.781e-03 | 6.951e-03 | 1.20× | 4.295e-03 | 0 |
| `D4_OFF_n10_b0.3` | 8.177e-03 | 3.338e-02 | 2.383e-02 | 2.91× | 2.337e-02 | 0 |
| `Dhalf_OFF_n10_b0.3` | 4.716e-03 | 1.563e-02 | 1.071e-02 | 2.27× | 1.109e-02 | 0 |

Signes sur la grille : E−½E(x/2) : min -5.776e-02, max 1.967e-02, fraction négative 0.703 ; D₄ : min -4.123e-02, max 8.518e-02, fraction négative 0.330.

### X5 — Vues A/E : temps-indice n (rang du zéro) : marge de contact log C⁺−log p_min (β=0,5 et 0,1), Δ_n, écarts de zéros, écarts log des premiers

| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/5 |
|---|---|---|---|---|---|---|
| `logCplus_minus_logpmin_b0.5` | 2.200e-04 | 2.691e-04 | 2.214e-04 | 1.01× | 2.755e-04 | 5 |
| `logCplus_minus_logpmin_b0.1` | 2.200e-04 | 2.691e-04 | 2.214e-04 | 1.01× | 2.755e-04 | 5 |
| `Delta` | 1.468e-04 | 1.692e-04 | 1.534e-04 | 1.05× | 2.077e-04 | 5 |
| `gapT` | 2.941e-01 | 3.579e-01 | 2.980e-01 | 1.01× | 3.703e-01 | 4 |
| `log_gap_prime` | 1.469e-04 | 1.660e-04 | 1.520e-04 | 1.03× | 2.078e-04 | 5 |

### X5 — Covariables premiers (authentiques / permutées) pour prévoir l écart de zéros gapT_n

| série | MAE TimesFM | MAE naïf | MAE linéaire | gain vs linéaire | σ(vérité) | AGREE/5 |
|---|---|---|---|---|---|---|
| `gapT|cov=primes_auth` | 2.857e-01 | 3.579e-01 | 2.980e-01 | 1.04× | 3.703e-01 | 4 |
| `gapT|cov=primes_perm` | 2.831e-01 | 3.579e-01 | 2.980e-01 | 1.05× | 3.703e-01 | 4 |

Taux de lecture C⁺<p_min par β : β=0.5: 0.4460, β=0.45: 0.4460, β=0.4: 0.4460, β=0.3: 0.4460, β=0.1: 0.4462 ; taux Δ_n≥0 : 0.0932.
