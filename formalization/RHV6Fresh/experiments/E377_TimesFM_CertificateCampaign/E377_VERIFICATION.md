# E377 — Vérification déterministe (patron internal-app) des conclusions TimesFM

Script : `e377_verify.py` (sans TimesFM ; moteur déterministe internal-app `_linear`/`_ewma`/direction porté verbatim, sans troncature à 0). 255 prévisions TimesFM (run 2, trajectoires sauvegardées) confrontées point par point.

## A. Comparaison internal-app (valeur en fin d'horizon, règle AGREE ≤ 10 % / REVIEW ≤ 25 % / DIVERGE > 25 %)

| AGREE | REVIEW | DIVERGE | vérité dans la bande 95 % déterministe | TimesFM dans la bande | MAE TimesFM < MAE linéaire | erreur finale TimesFM < déterministe | direction TimesFM = vérité | direction déterministe = vérité |
|---|---|---|---|---|---|---|---|---|
| 15 | 17 | 223 | 0.929 | 0.992 | 0.718 | 0.506 | 0.796 | 0.773 |

Lecture : la règle internal-app (écart relatif à la valeur prédite) est peu informative pour des séries signées oscillant autour de 0 (dénominateur ≈ 0 ⇒ DIVERGE mécanique) ; la bande résiduelle et les MAE sont les comparaisons pertinentes.

### Par expérience

| exp | n | AGREE | REVIEW | DIVERGE | vérité dans bande | MAE TF < lin |
|---|---|---|---|---|---|---|
| X1_offD | 125 | 0 | 2 | 123 | 0.86 | 0.70 |
| X2_truncation | 30 | 1 | 1 | 28 | 1.00 | 0.73 |
| X3_grammarCov | 15 | 0 | 0 | 15 | 1.00 | 0.53 |
| X4_halfscale | 50 | 3 | 0 | 47 | 1.00 | 0.82 |
| X5_rank | 25 | 6 | 9 | 10 | 1.00 | 0.68 |
| X5_rankCov | 10 | 5 | 5 | 0 | 1.00 | 0.70 |

## B. Conclusions du modèle recalculées par une méthode déterministe indépendante

| contrôle | statut | détail |
|---|---|---|
| A1 bande déterministe 95 % couvre la vérité (taux ≥ 0,8) | **PASS** | taux=0.929 |
| C1 reproductibilité run1/run2 (écart relatif max des MAE ≤ 1e-3) | **PASS** | 255 prévisions communes, écart max=0.00e+00 |
| V1a borne triangulaire déterministe ≥ décalage mesuré pour les 12 quartets | **PASS** | ok |
| V1b visibilité déterministe (décalage>σ) = visibilité TimesFM (|ratio−1|>0,15) sur ≥ 10/12 | **PASS** | accord 11/12, σ=8.56e-03 |
| V2 mode dominant : accord de rang des gains déterministe/TimesFM, gains >1 des deux côtés là où l OFF est visible (>σ), ≈1 ailleurs | **PASS** | R_arith_OFF_n1_b0.4*: det 2.4×, TF 3.4×; R_arith_OFF_n1_b0.3*: det 9.7×, TF 16.1×; R_arith_OFF_n10_b0.4: det 0.9×, TF 1.3×; R_arith_OFF_n10_b0.3*: det 1.3×, TF 1.8× (* = visible) |
| V3 grammaire authentique n apporte pas plus que la grammaire permutée (déterministe ET TimesFM, tolérance 3 %) | **PASS** | det {"none": 0.006471, "auth": 0.010206, "perm": 0.004075, "noise": 0.006471} ; TF {"auth": 0.004972, "perm": 0.004795, "noise": 0.005559, "none": 0.005295} |
| V4a E−½E(x/2) : recalcul direct = valeurs de grille (60 points, écart relatif ≤ 1e-6) | **PASS** | écart max 2.25e-07 |
| V4b E−½E(x/2) change de signe (recalcul direct aux extrêmes de la grille) | **PASS** | x=5.6027e+06: 2.6089e+08 ; x=1.0202e+03: -1.8822e+03 |
| V5 |k(β)−k(1/2)| ≤ 1 sur 5000 rangs (théorème compilé) et lecture C⁺<p_min stable | **PASS** | max|Δk|=1, rangs dont la lecture change (β=0,5→0,1) : 1, taux={"0.5": 0.446, "0.45": 0.446, "0.4": 0.446, "0.3": 0.446, "0.1": 0.4462} |
| V6 borne de queue déterministe ≥ écart de troncature mesuré | **PASS** | borne 4.31e-04 ≥ mesuré 2.70e-05 |

### V1 — visibilité OFF : enveloppe déterministe vs TimesFM

| n₀ | T | β | borne déterministe du décalage à x=10⁷ | décalage mesuré | visible (déterministe : > σ) | visible (TimesFM) | ratio OFF/ON |
|---|---|---|---|---|---|---|---|
| 1 | 14.1 | 0.45 | 3.67e-02 | 1.66e-02 | True | True | 1.393 |
| 1 | 14.1 | 0.4 | 6.17e-02 | 4.12e-02 | True | True | 0.848 |
| 1 | 14.1 | 0.3 | 2.60e-01 | 2.34e-01 | True | True | 0.719 |
| 1 | 14.1 | 0.1 | 6.26e+00 | 5.92e+00 | True | True | 8.220 |
| 10 | 49.8 | 0.45 | 2.97e-03 | 1.36e-03 | False | False | 0.934 |
| 10 | 49.8 | 0.4 | 5.01e-03 | 3.39e-03 | False | False | 0.880 |
| 10 | 49.8 | 0.3 | 2.11e-02 | 1.94e-02 | True | False | 0.968 |
| 10 | 49.8 | 0.1 | 5.10e-01 | 5.03e-01 | True | True | 1.212 |
| 1000 | 1419.4 | 0.45 | 3.66e-06 | 1.67e-06 | False | False | 1.002 |
| 1000 | 1419.4 | 0.4 | 6.17e-06 | 4.18e-06 | False | False | 1.005 |
| 1000 | 1419.4 | 0.3 | 2.60e-05 | 2.40e-05 | False | False | 1.000 |
| 1000 | 1419.4 | 0.1 | 6.27e-04 | 6.24e-04 | False | False | 0.961 |

### V2 — mode dominant

| série | MAE ajustement déterministe d'un mode | MAE TimesFM | MAE linéaire | gain déterministe | gain TimesFM |
|---|---|---|---|---|---|
| `R_arith_OFF_n1_b0.4` | 6.248e-03 | 4.490e-03 | 1.527e-02 | 2.4× | 3.4× |
| `R_arith_OFF_n1_b0.3` | 6.311e-03 | 3.807e-03 | 6.129e-02 | 9.7× | 16.1× |
| `R_arith_OFF_n10_b0.4` | 6.988e-03 | 4.660e-03 | 6.137e-03 | 0.9× | 1.3× |
| `R_arith_OFF_n10_b0.3` | 7.013e-03 | 5.123e-03 | 9.038e-03 | 1.3× | 1.8× |

### V3 — grammaire (MAE)

| covariables | régression déterministe | TimesFM |
|---|---|---|
| none | 6.471e-03 | 5.295e-03 |
| auth | 1.021e-02 | 4.972e-03 |
| perm | 4.075e-03 | 4.795e-03 |
| noise | 6.471e-03 | 5.559e-03 |

**Bilan : 10/10 contrôles PASS.**
