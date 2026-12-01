# E327 — Grammaire quantitative des premiers : prédiction causale et analyse structurelle de la compensation

Toutes les valeurs numériques de ce document sont des **observations numériques** (arrondies : 3 chiffres
significatifs, ou 4 décimales dans les JSON ; une lecture indéterminée à cette précision n'est pas un désaccord).
Aucun zéro de zêta n'est utilisé nulle part : ni lu, ni fabriqué, ni comme référence. Seuls les premiers (et les suites
synthétiques de comparaison étiquetées comme telles) interviennent. Aucun Lean modifié, aucun commit.

## 1. Objectif

Mesurer, sur les premiers seuls, (Route 1) quelle information strictement passée prédit la somme future de résidus
`R_{a,a+m}`, et (Route 2) quelles relations exactes entre événements réalisent la compensation des sommes cumulées.
Les deux routes sont séparées dans le code (`e327_route1.py`, `e327_route2.py`) et dans ce rapport.

## 2. Définitions (toutes issues de p_0=2, p_1=3, …)

`g_n = p_(n+1) − p_n` ; `Δ_n = log(p_(n+1)/p_n)` ; `r_n = g_n − log p_n` ; classe `c_n = g_n mod 6` (n ≥ 1 : 0, 2, 4 ; `g_0 = 1` à part) ;
`R_(a,b) = Σ_(a≤n<b) r_n` ; `E_m = R_(0,m) + 2 − log p_m = p_m − θ(p_m)`.
Plage atteinte : **primes ≤ 10^9** (50847534 premiers ; crible segmenté numpy 12 s ; route 1 ≈ 154 s ; route 2 ≈ 140 s ; la cible 1e9 tient dans le budget, on n'a pas replié sur 1e8).
Contrôles construits sur **≤ 1e+08** (5,76·10^6 premiers) et comparés aux décades 10^3…10^7 des vrais premiers.
Décade k = indices n tels que `p_n ∈ [10^k, 10^(k+1))`.

### Vérifications d'identités et de cohérence (PASS/FAIL)
| contrôle | résultat | détail |
|---|---|---|
| identité R_{0,m}=p_m-2-sum log p_n | PASS | {"1000": 2.69e-17, "10000": 8.19e-17, "100000": 7.05e-17, "1000000": 5.51e-17, "50847532": 1.28e-17} |
| E_m = p_m - theta(p_m) (R+2-log p_m) | PASS | max|diff|/sqrt(p)=1.20e-08 |
| énergie des modes S0²+S2²+S4²=T²/3+B²/6+O²/2 (cumulé) | PASS | {"1000": 0.0, "10000": 0.0, "100000": 1.5e-16, "1000000": 1.6e-16, "10000000": 3.8e-16, "50847532": 2.2e-16} |
| énergie des modes (incréments par bloc) | PASS | max=9.3e-16 |
| identité termes croisés (S²-Σr² = pos+neg) | PASS | max err rel=2.4e-08 |
| identité fenêtres consécutives R_ac²=R_ab²+R_bc²+2R_abR_bc | PASS | max err rel=6.8e-15 |
| cohérence Σ_ab K_ab(h)=C(h) | PASS | max=3.0e-17 |
| somme des fréquences de classes=1 | PASS | ok |
| identités croisés/consécutifs/modes sur reel_<=NCTRL | PASS | max=2.5e-09 |
| identités croisés/consécutifs/modes sur a_permutation_residus_classe_x_decade | PASS | max=2.0e-09 |
| identités croisés/consécutifs/modes sur b_glob_permutation_gaps_par_classe | PASS | max=4.2e-09 |
| identités croisés/consécutifs/modes sur b_loc_permutation_gaps_par_classe_tranches_1e6 | PASS | max=4.1e-09 |
| identités croisés/consécutifs/modes sur c_blocs_10 | PASS | max=3.8e-09 |
| identités croisés/consécutifs/modes sur c_blocs_1000 | PASS | max=2.5e-09 |
| identités croisés/consécutifs/modes sur c_blocs_100000 | PASS | max=2.7e-09 |
| identités croisés/consécutifs/modes sur d_cramer_litteral_1_sur_log | PASS | max=1.1e-08 |
| identités croisés/consécutifs/modes sur d_cramer | PASS | max=3.8e-09 |
| identités croisés/consécutifs/modes sur d_cramer_mod6 | PASS | max=3.5e-09 |
| cohérence réel≤NCTRL vs réel (décade 1e5, VR m=1000) | PASS | 0.266780 vs 0.266780 |
| cohérence réel≤NCTRL vs réel (décade 1e6, VR m=1000) | PASS | 0.374886 vs 0.374886 |

Bilan route 2 : 20 PASS, 0 FAIL. Seuil des identités : erreur relative < 1e-9 (1e-6 pour les identités par blocs sur préfixes cumulés en double précision).

## 3. ROUTE 1 — prédiction causale (aucune fuite)

**Protocole.** Prédire `R_(a,a+m)` avec les seules informations d'indices < a (les gaps `g_(a-1), g_(a-2), …` sont connus ; `g_a` est futur ; donner `g_a` serait tautologique et n'est jamais fait).
Ajustement : fenêtres de départ avec `p_a ∈ [2·10^5, 10^7[` ; test : fenêtres **non chevauchantes** avec `p_a ≥ 10^8` (échelles jamais vues, ≈ 3·10^5 fenêtres par m) ; la bande 10^7–10^8 est évaluée mais non utilisée.
Normalisation (explicite) : cible `y/log p_a` ; variables passées divisées par `log p_a` (résidus de fenêtre : par `log p_a·√w` ; `R_(0,a)` : par `√p_a`) ; **les erreurs sont rapportées en unités brutes**. Prédicteur naïf = moyenne d'ajustement de la cible.
Niveaux : **L1** moyennes conditionnelles du mot des K dernières classes (K=1,2,3) ; **L2** table des mots de longueur 6 (ordre des classes) + fréquences de classes et `#AB−#BA` sur les 36 derniers gaps (moindres carrés sur le résidu de la table) ;
**L3** L2 + 12 derniers gaps exacts (`g/log p − 1`), `log p_a`, sommes de résidus passés `R_(a-w,a)` pour w=12,36,100,1000,10000, `R_(0,a)/√p_a` ;
**L4** L3 + deux prédicteurs linéaires bâtis sur `C(h)` et `K_ab(h)` **estimés sur la fenêtre d'ajustement seulement** (lags 1..100 sur 200 ; version regroupée et version résolue par classe du passé ; les prévisions de lags simples sont combinées par moindres carrés, donc la combinaison compense leur recouvrement).
Un niveau n'est évalué que si le nombre de fenêtres d'ajustement indépendantes (≈ plage/m) ≥ 20 × nombre de paramètres ; sinon « – » (non faisable). **m = 10^6 : non faisable** (la plage d'ajustement < 10^7 ne contient que 6,5·10^5 premiers).
`m = 1` = erreur ponctuelle sur `r_a` (comparaison avec la ronde 8 seulement).

Tableau : rapport RMSE(niveau)/RMSE(naïf) sur les fenêtres de TEST (p_a ≥ 1e8) ; entre parenthèses, RMSE brut. Dernière colonne : RMSE du naïf et exposant de croissance (pente log RMSE contre log p_a sur les trois bandes de test).
| m | L1 K=1 | L1 K=2 | L1 K=3 | L2 | L3 | L4 | naïf : RMSE ; exposant test |
|---|---|---|---|---|---|---|---|
| 1 | 0.9998 (16.97) | 0.9997 (16.97) | 0.9997 (16.97) | 0.9998 (16.97) | 0.9993 (16.96) | 0.9995 (16.96) | 16.97 ; α=0.059 |
| 12 | 1.0000 (54.55) | 1.0000 (54.55) | 1.0000 (54.55) | 1.0000 (54.55) | 0.9992 (54.51) | 0.9995 (54.53) | 54.55 ; α=0.061 |
| 24 | 1.0000 (75.30) | 1.0000 (75.30) | 1.0000 (75.30) | 1.0001 (75.30) | 0.9995 (75.26) | 0.9998 (75.28) | 75.30 ; α=0.065 |
| 36 | 1.0000 (90.72) | 1.0000 (90.72) | 1.0000 (90.72) | 1.0002 (90.74) | 0.9998 (90.71) | 1.0000 (90.72) | 90.72 ; α=0.068 |
| 1000 | 1.0000 (416.52) | 1.0002 (416.60) | 1.0004 (416.70) | – | – | – | 416.52 ; α=0.091 |
| 10000 | 1.0011 (1149.93) | – | – | – | – | – | 1148.61 ; α=0.124 |
| 100000 | – | – | – | – | – | – | 2839.85 ; α=0.163 |
| 1000000 | non faisable | non faisable | non faisable | non faisable | non faisable | non faisable | – |

Exposants de croissance de l'erreur (pente de log RMSE en log p_a), par niveau, bandes de test (puis toutes bandes évaluées, entre crochets) :

| m | naïf | L1 K=1 | L1 K=2 | L1 K=3 | L2 | L3 | L4 |
|---|---|---|---|---|---|---|---|
| 1 | 0.059 [0.070] | 0.059 [0.071] | 0.059 [0.071] | 0.059 [0.071] | 0.059 [0.071] | 0.059 [0.071] | 0.059 [0.071] |
| 12 | 0.061 [0.078] | 0.061 [0.078] | 0.061 [0.078] | 0.061 [0.078] | 0.061 [0.078] | 0.061 [0.079] | 0.061 [0.079] |
| 24 | 0.065 [0.080] | 0.065 [0.080] | 0.065 [0.080] | 0.065 [0.080] | 0.065 [0.080] | 0.066 [0.082] | 0.066 [0.082] |
| 36 | 0.068 [0.084] | 0.068 [0.084] | 0.068 [0.084] | 0.068 [0.084] | 0.068 [0.084] | 0.069 [0.086] | 0.069 [0.086] |
| 1000 | 0.091 [0.128] | 0.091 [0.128] | 0.091 [0.128] | 0.091 [0.129] | – | – | – |
| 10000 | 0.124 [0.255] | 0.125 [0.233] | – | – | – | – | – |
| 100000 | 0.163 [0.222] | – | – | – | – | – | – |

Rapport au naïf par rôle d'échelle (pool des SSE ; fit = en échantillon, test = hors échelle), m=1,12,36 :

| m | rôle | L1 K=1 | L1 K=2 | L1 K=3 | L2 | L3 | L4 |
|---|---|---|---|---|---|---|---|
| 1 | fit | 0.9995 | 0.9993 | 0.9992 | 0.9991 | 0.9970 | 0.9968 |
| 1 | inter | 0.9997 | 0.9996 | 0.9996 | 0.9996 | 0.9987 | 0.9989 |
| 1 | test | 0.9998 | 0.9997 | 0.9997 | 0.9998 | 0.9993 | 0.9995 |
| 12 | fit | 0.9999 | 0.9999 | 0.9999 | 0.9997 | 0.9939 | 0.9934 |
| 12 | inter | 1.0000 | 1.0000 | 1.0000 | 1.0001 | 0.9975 | 0.9976 |
| 12 | test | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.9992 | 0.9995 |
| 36 | fit | 0.9999 | 0.9998 | 0.9998 | 0.9998 | 0.9905 | 0.9898 |
| 36 | inter | 1.0000 | 1.0000 | 1.0000 | 1.0001 | 0.9971 | 0.9972 |
| 36 | test | 1.0000 | 1.0000 | 1.0000 | 1.0002 | 0.9998 | 1.0000 |

Lecture (observation numérique) : l'erreur ponctuelle du naïf est 16.97 (≈ log p) ; aucun niveau ne la réduit de plus de 0.07 % ; sur `m=12` le meilleur ratio est 0.9992. Le gain éventuel de L3 est de l'ordre de 10^-3 et n'est pas stable d'un m à l'autre (L2, avec 733 paramètres, est parfois plus mauvais que le naïf hors échelle). Les exposants des niveaux coïncident avec celui du naïf à 10^-3 près.

## 4. ROUTE 2 — analyse structurelle exacte (rétrospective, tous les gaps observés)

### 4.1 Amplitude de r_n par décade (observation numérique)

| décade 10^k | n | moyenne r | écart-type r | écart-type r/log p | asymétrie | kurtosis | quantiles 1/5/50/95/99 % |
|---|---|---|---|---|---|---|---|
| 3 | 1061 | 0.055 | 6.100 | 0.722 | 1.450 | 5.306 | -7.1 / -6.8 / -1.9 / 12.8 / 21.1 |
| 4 | 8363 | 0.025 | 8.215 | 0.763 | 1.626 | 6.760 | -9.4 / -9.0 / -2.3 / 16.7 / 28.0 |
| 5 | 68906 | 0.017 | 10.501 | 0.804 | 1.746 | 7.582 | -11.7 / -11.2 / -2.8 / 20.6 / 36.3 |
| 6 | 586081 | 0.006 | 12.800 | 0.833 | 1.788 | 7.751 | -14.0 / -13.3 / -3.7 / 25.9 / 44.6 |
| 7 | 5096876 | 0.001 | 15.032 | 0.851 | 1.813 | 7.880 | -16.3 / -15.4 / -4.4 / 29.9 / 52.6 |
| 8 | 45086078 | 4.15e-04 | 17.302 | 0.866 | 1.842 | 8.072 | -18.6 / -17.5 / -5.1 / 34.3 / 61.3 |

Transport entre décades (distance de Kolmogorov–Smirnov de `r/log p`, normalisation par log p explicite, sous-échantillon 4·10^5) : 3->4: 0.126, 4->5: 0.127, 5->6: 0.119, 6->7: 0.108, 7->8: 0.100.

### 4.2 Décomposition exacte (Σr)² = Σr² + 2Σ_{i<j} r_i r_j sur des blocs consécutifs de taille m

`part croisée` = Σ_blocs(termes croisés)/Σ_blocs(S²) (négative = compensation) ; `VR` = Var(S_bloc)/(m·Var(r)) ; `fr>0` = fraction de blocs à terme croisé positif ; contributions positives et négatives rapportées séparément : moyenne par bloc de `2Σ_{i<j}(r_i r_j)^+` et `2Σ_{i<j}(r_i r_j)^−` (formule exacte par sommes de parties positives/négatives, sans matrice).

**m = 12**

| décade | blocs | VR | part croisée | fr>0 | contrib. positive/bloc | contrib. négative/bloc | croisé q1/5/50/95/99 % |
|---|---|---|---|---|---|---|---|
| 3 | 88 | 0.618 | -0.596 | 0.216 | 1336.0 | -1500.4 | -764 / -649 / -229 / 565 / 1056 |
| 4 | 696 | 0.659 | -0.516 | 0.243 | 2414.7 | -2690.4 | -1934 / -1267 / -372 / 1163 / 2279 |
| 5 | 5742 | 0.802 | -0.248 | 0.294 | 3957.9 | -4220.4 | -3048 / -2033 / -551 / 2493 / 4948 |
| 6 | 48840 | 0.809 | -0.236 | 0.304 | 5889.6 | -6265.5 | -4501 / -2973 / -799 / 3540 / 7184 |
| 7 | 424739 | 0.849 | -0.179 | 0.318 | 8095.1 | -8505.8 | -6211 / -4070 / -1052 / 5273 / 10442 |
| 8 | 3757173 | 0.867 | -0.153 | 0.323 | 10726.1 | -11203.4 | -8232 / -5361 / -1363 / 7190 / 14191 |

**m = 36**

| décade | blocs | VR | part croisée | fr>0 | contrib. positive/bloc | contrib. négative/bloc | croisé q1/5/50/95/99 % |
|---|---|---|---|---|---|---|---|
| 3 | 29 | 0.354 | -1.786 | 0.103 | 13252.8 | -14104.2 | -1625 / -1586 / -1185 / 784 / 1068 |
| 4 | 232 | 0.460 | -1.172 | 0.147 | 23640.6 | -24951.8 | -4285 / -3426 / -1641 / 1724 / 5403 |
| 5 | 1914 | 0.683 | -0.465 | 0.237 | 38464.3 | -39724.1 | -6771 / -5329 / -2307 / 6114 / 12891 |
| 6 | 16280 | 0.712 | -0.404 | 0.249 | 57238.4 | -58935.7 | -10185 / -7760 / -3313 / 9731 / 21087 |
| 7 | 141579 | 0.764 | -0.308 | 0.268 | 78338.4 | -80256.1 | -14014 / -10603 / -4418 / 14965 / 31314 |
| 8 | 1252391 | 0.797 | -0.254 | 0.278 | 1.04e+05 | -1.06e+05 | -18525 / -14020 / -5720 / 21205 / 43449 |

**m = 1000**

| décade | blocs | VR | part croisée | fr>0 | contrib. positive/bloc | contrib. négative/bloc | croisé q1/5/50/95/99 % |
|---|---|---|---|---|---|---|---|
| 4 | 8 | 0.058 | -14.793 | 0.000 | 1.91e+07 | -1.91e+07 | -75655 / -75465 / -64303 / -44853 / -40924 |
| 5 | 68 | 0.267 | -2.716 | 0.029 | 3.10e+07 | -3.11e+07 | -1.21e+05 / -1.19e+05 / -90608 / -17556 / 12178 |
| 6 | 586 | 0.375 | -1.666 | 0.099 | 4.61e+07 | -4.62e+07 | -1.91e+05 / -1.79e+05 / -1.30e+05 / 62409 / 1.91e+05 |
| 7 | 5096 | 0.516 | -0.936 | 0.159 | 6.29e+07 | -6.30e+07 | -2.60e+05 / -2.43e+05 / -1.70e+05 / 2.30e+05 / 5.74e+05 |
| 8 | 45086 | 0.578 | -0.731 | 0.189 | 8.31e+07 | -8.32e+07 | -3.41e+05 / -3.18e+05 / -2.17e+05 / 3.66e+05 / 8.61e+05 |

**m = 10000**

| décade | blocs | VR | part croisée | fr>0 | contrib. positive/bloc | contrib. négative/bloc | croisé q1/5/50/95/99 % |
|---|---|---|---|---|---|---|---|
| 5 | 6 | 0.021 | -36.184 | 0.000 | 3.05e+09 | -3.05e+09 | -1.21e+06 / -1.20e+06 / -1.07e+06 / -8.83e+05 / -8.56e+05 |
| 6 | 58 | 0.168 | -4.899 | 0.034 | 4.61e+09 | -4.61e+09 | -1.73e+06 / -1.67e+06 / -1.46e+06 / -7.73e+05 / 1.76e+05 |
| 7 | 509 | 0.305 | -2.281 | 0.077 | 6.30e+09 | -6.30e+09 | -2.46e+06 / -2.38e+06 / -1.89e+06 / 2.69e+05 / 2.31e+06 |
| 8 | 4508 | 0.429 | -1.330 | 0.129 | 8.32e+09 | -8.33e+09 | -3.24e+06 / -3.13e+06 / -2.39e+06 / 1.99e+06 / 5.57e+06 |

Mise à l'échelle avec x (pente de log|moyenne du terme croisé par bloc| contre log10 de la décade) :

| m | pente par décade (log10 |croisé moyen|) | support |
|---|---|---|
| 12 | 0.085 | décades 3,4,5,6,7,8 |
| 36 | 0.076 | décades 3,4,5,6,7,8 |
| 1000 | 0.074 | décades 4,5,6,7,8 |
| 10000 | 0.069 | décades 5,6,7,8 |

### 4.3 Fenêtres consécutives : R_(a,c)² = R_(a,b)² + R_(b,c)² + 2 R_(a,b)R_(b,c)

| décade | m | corrélation S_b,S_(b+1) | fr. produit > 0 | moyenne produit / moyenne S² |
|---|---|---|---|---|
| 3 | 12 | -0.221 | 0.471 | -0.222 |
| 3 | 36 | -0.454 | 0.250 | -0.463 |
| 4 | 12 | -0.154 | 0.427 | -0.154 |
| 4 | 36 | -0.133 | 0.506 | -0.132 |
| 4 | 1000 | -0.439 | 0.571 | -0.280 |
| 5 | 12 | -0.089 | 0.474 | -0.088 |
| 5 | 36 | -0.106 | 0.459 | -0.106 |
| 5 | 1000 | -0.360 | 0.373 | -0.348 |
| 5 | 10000 | -0.769 | 0.000 | -0.332 |
| 6 | 12 | -0.078 | 0.477 | -0.078 |
| 6 | 36 | -0.091 | 0.474 | -0.091 |
| 6 | 1000 | -0.208 | 0.438 | -0.207 |
| 6 | 10000 | -0.265 | 0.386 | -0.258 |
| 7 | 12 | -0.063 | 0.483 | -0.063 |
| 7 | 36 | -0.072 | 0.478 | -0.072 |
| 7 | 1000 | -0.098 | 0.463 | -0.098 |
| 7 | 10000 | -0.138 | 0.443 | -0.137 |
| 8 | 12 | -0.051 | 0.486 | -0.051 |
| 8 | 36 | -0.055 | 0.483 | -0.055 |
| 8 | 1000 | -0.080 | 0.472 | -0.080 |
| 8 | 10000 | -0.102 | 0.471 | -0.102 |

### 4.4 Sommes de classes S_d(m)=Σ_(n<m, c_n=d) r_n et modes T,B,O

`T=S0+S2+S4`, `B=2S0−S2−S4`, `O=S2−S4` ; identité `S0²+S2²+S4² = T²/3+B²/6+O²/2` vérifiée (PASS ci-dessus).

Valeurs cumulées (depuis n=1) :

| m | S0 | S2 | S4 | T | B | O | T²/3 part | B²/6 part | O²/2 part |
|---|---|---|---|---|---|---|---|---|---|
| 1000 | 549.1 | -513.8 | 77.1 | 112.4 | 1535.0 | -590.8 | 0.007 | 0.687 | 0.305 |
| 10000 | 5145.7 | -5224.7 | 427.5 | 348.5 | 15088.6 | -5652.2 | 7.50e-04 | 0.703 | 0.296 |
| 100000 | 58981.3 | -52760.2 | -4976.8 | 1244.3 | 1.76e+05 | -47783.5 | 8.21e-05 | 0.818 | 0.182 |
| 1000000 | 6.74e+05 | -5.57e+05 | -1.10e+05 | 6027.1 | 2.01e+06 | -4.47e+05 | 1.56e-05 | 0.871 | 0.129 |
| 10000000 | 7.02e+06 | -5.58e+06 | -1.44e+06 | 7438.9 | 2.11e+07 | -4.14e+06 | 2.23e-07 | 0.896 | 0.104 |
| 50847532 | 3.71e+07 | -2.89e+07 | -8.15e+06 | 30989.6 | 1.11e+08 | -2.07e+07 | 1.41e-07 | 0.906 | 0.094 |

Corrélations empiriques des incréments (blocs de M indices, par décade) — statistique seulement :

| décade | M | blocs | corr(ΔT,ΔB) | corr(ΔT,ΔO) | corr(ΔB,ΔO) | σ(ΔT) | σ(ΔB) | σ(ΔO) |
|---|---|---|---|---|---|---|---|---|
| 5 | 1000 | 68 | 0.075 | 0.043 | 0.212 | 171.5 | 446.1 | 251.2 |
| 6 | 1000 | 586 | 0.141 | 0.001 | 0.093 | 247.8 | 593.5 | 312.3 |
| 7 | 1000 | 5096 | 0.202 | 0.015 | -0.003 | 341.6 | 704.0 | 354.4 |
| 7 | 100000 | 50 | 0.130 | 0.156 | 0.243 | 1637.3 | 7184.4 | 3263.6 |
| 8 | 1000 | 45086 | 0.193 | 0.006 | -0.005 | 415.8 | 819.8 | 404.5 |
| 8 | 100000 | 450 | 0.092 | -0.062 | -0.083 | 2882.7 | 8306.9 | 3705.8 |

### 4.5 Autocorrélations C(h) (r centré par la moyenne de la décade) et K_ab(h)

`C(h)/C(0)` pour h=1,2,3,5,10, et `Σ_(h≤200) C(h)/C(0)` (échantillon : au plus 4·10^6 indices de la décade pour la somme du tableau ; au plus 2·10^7 pour le vecteur complet dans le JSON).

| décade | h=1 | h=2 | h=3 | h=5 | h=10 | Σ h≤200 |
|---|---|---|---|---|---|---|
| 3 | -0.1081 | -0.0338 | -0.0583 | -0.0734 | -0.0095 | -0.583 |
| 4 | -0.0886 | -0.0419 | -0.0112 | -0.0339 | -0.0245 | -0.472 |
| 5 | -0.0524 | -0.0220 | -0.0148 | -0.0129 | -0.0065 | -0.356 |
| 6 | -0.0451 | -0.0210 | -0.0165 | -0.0083 | -0.0067 | -0.272 |
| 7 | -0.0367 | -0.0183 | -0.0124 | -0.0071 | -0.0033 | -0.223 |
| 8 | -0.0334 | -0.0170 | -0.0120 | -0.0063 | -0.0036 | -0.206 |

`K_ab(h)` (classes 0,2,4 ; version centrée par la classe ; moyenne sur toutes les paires, donc Σ_ab K_ab = C) — h=1, décade 10^7 puis 10^8 :

décade 10^7

|  | c_(j+1)=0 | c_(j+1)=2 | c_(j+1)=4 |
|---|---|---|---|
| c_j=0 | -1.9138 | -0.6668 | -0.4932 |
| c_j=2 | -0.7573 | 0.0000 | -1.6317 |
| c_j=4 | -0.5234 | -1.6679 | 0.0000 |

(même décade, version NON centrée)

|  | c_(j+1)=0 | c_(j+1)=2 | c_(j+1)=4 |
|---|---|---|---|
| c_j=0 | -1.287 | -1.077 | -0.655 |
| c_j=2 | -1.162 | 0.000 | -1.594 |
| c_j=4 | -0.686 | -1.629 | 0.000 |

décade 10^8

|  | c_(j+1)=0 | c_(j+1)=2 | c_(j+1)=4 |
|---|---|---|---|
| c_j=0 | -2.1011 | -0.7539 | -0.5832 |
| c_j=2 | -0.7222 | 0.0000 | -1.7470 |
| c_j=4 | -0.5956 | -1.7117 | 0.0000 |

(même décade, version NON centrée)

|  | c_(j+1)=0 | c_(j+1)=2 | c_(j+1)=4 |
|---|---|---|---|
| c_j=0 | -1.447 | -1.181 | -0.756 |
| c_j=2 | -1.135 | 0.000 | -1.694 |
| c_j=4 | -0.770 | -1.660 | 0.000 |

Dérive de `K_ab(1)` (version centrée par la classe) par décade :

| décade | K_00(1) | K_02(1) | K_04(1) | K_20(1) | K_22(1) | K_24(1) | K_40(1) | K_42(1) | K_44(1) |
|---|---|---|---|---|---|---|---|---|---|
| 3 | -0.3208 | -0.1805 | -0.5418 | -0.2977 | 0.0000 | -0.7654 | -0.4077 | -0.7475 | 0.0000 |
| 4 | -0.6089 | -0.7785 | 0.1536 | -0.8217 | 0.0000 | -1.3015 | -0.3916 | -1.6733 | 0.0000 |
| 5 | -1.0833 | -0.5997 | -0.3234 | -0.4529 | 0.0000 | -1.3421 | -0.3173 | -1.1250 | 0.0000 |
| 6 | -1.6234 | -0.7457 | -0.4197 | -0.7035 | 0.0000 | -1.4597 | -0.4931 | -1.4383 | 0.0000 |
| 7 | -1.9138 | -0.6668 | -0.4932 | -0.7573 | 0.0000 | -1.6317 | -0.5234 | -1.6679 | 0.0000 |
| 8 | -2.1011 | -0.7539 | -0.5832 | -0.7222 | 0.0000 | -1.7470 | -0.5956 | -1.7117 | 0.0000 |

### 4.6 La fréquence comme variable explicite — trois notions distinctes, jamais converties

#### (F1) Fréquence d'occurrence (gaps / classes / mots)

| décade | P(classe 0) | P(classe 2) | P(classe 4) | gap moyen |
|---|---|---|---|---|
| 3 | 0.3940 | 0.3025 | 0.3035 | 8.48 |
| 4 | 0.4044 | 0.2979 | 0.2977 | 10.76 |
| 5 | 0.4204 | 0.2898 | 0.2898 | 13.06 |
| 6 | 0.4320 | 0.2840 | 0.2840 | 15.36 |
| 7 | 0.4400 | 0.2800 | 0.2800 | 17.66 |
| 8 | 0.4459 | 0.2770 | 0.2770 | 19.96 |

Mots de longueur 2 (classes 0,2,4 ; ordre lexicographique 00,02,04,20,22,24,40,42,44) :

| décade | 00 | 02 | 04 | 20 | 22 | 24 | 40 | 42 | 44 |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 0.1321 | 0.1292 | 0.1330 | 0.1330 | 0.0000 | 0.1698 | 0.1292 | 0.1736 | 0.0000 |
| 4 | 0.1479 | 0.1288 | 0.1276 | 0.1277 | 0.0000 | 0.1702 | 0.1288 | 0.1690 | 0.0000 |
| 5 | 0.1651 | 0.1277 | 0.1276 | 0.1276 | 0.0000 | 0.1622 | 0.1277 | 0.1621 | 0.0000 |
| 6 | 0.1764 | 0.1278 | 0.1278 | 0.1278 | 0.0000 | 0.1562 | 0.1278 | 0.1562 | 0.0000 |
| 7 | 0.1848 | 0.1276 | 0.1276 | 0.1276 | 0.0000 | 0.1524 | 0.1276 | 0.1524 | 0.0000 |
| 8 | 0.1913 | 0.1273 | 0.1273 | 0.1273 | 0.0000 | 0.1497 | 0.1273 | 0.1497 | 0.0000 |

Dérive d'une décade à la suivante (distance en variation totale) des distributions de classes et de mots de longueur 2, 3, 4 :

| décades | classes | mots 2 | mots 3 | mots 4 |
|---|---|---|---|---|
| 3→4 | 0.0104 | 0.0162 | 0.0365 | 0.0504 |
| 4→5 | 0.0160 | 0.0172 | 0.0263 | 0.0349 |
| 5→6 | 0.0116 | 0.0119 | 0.0153 | 0.0203 |
| 6→7 | 0.0080 | 0.0084 | 0.0118 | 0.0144 |
| 7→8 | 0.0059 | 0.0064 | 0.0086 | 0.0106 |

Mots effectivement présents dans la dernière décade : longueur 2 : 7/9, longueur 3 : 15/27, longueur 4 : 31/81 (observation numérique).

#### (F2) Fréquences spectrales de la fluctuation E(x)=x−θ(x) dans u=log x

`z(u)=E(e^u)/e^(u/2)`, θ calculé **exactement** sur une grille uniforme `du=0.002` (6908 points, u ∈ [6.91, 20.72]), fenêtre de Hann, remplissage nul ×2^17 ; résolution nominale 2π/largeur = 0.455. Pics (positions mesurées, en radians par unité de u) :

| rang | ω mesuré | part de la puissance |
|---|---|---|
| 1 | 14.141 | 0.994 % |
| 2 | 21.020 | 0.428 % |
| 3 | 24.999 | 0.315 % |
| 4 | 30.416 | 0.205 % |
| 5 | 32.933 | 0.175 % |
| 6 | 37.583 | 0.144 % |
| 7 | 40.914 | 0.114 % |
| 8 | 43.335 | 0.106 % |

Positions des 6 premiers pics par sous-plage (stabilité des positions) :

| plage x | ω1 | ω2 | ω3 | ω4 | ω5 | ω6 |
|---|---|---|---|---|---|---|
| 1e3-1e6 | 14.14 | 21.02 | 25.00 | 30.39 | 32.93 | 37.58 |
| 1e4-1e7 | 14.14 | 21.04 | 25.02 | 30.37 | 33.00 | 37.58 |
| 1e5-1e8 | 14.14 | 21.02 | 25.00 | 30.39 | 32.96 | 37.58 |

(Remarque neutre : les positions mesurées sont des nombres ; aucune identification n'est faite dans ce rapport.)

#### (F3) Phase en variable logarithmique des pics détectés

Ajustement conjoint `z ≈ c + Σ_j A_j cos(ω_j u − φ_j)` par décade (ω_j = pics ci-dessus séparés de > 2 ; phase absolue en u, non recalée) ; φ en radians ∈ ]−π,π], A = amplitude.

| décade | ω=14.14 (φ/A) | ω=21.02 (φ/A) | ω=25.00 (φ/A) | ω=30.42 (φ/A) | ω=32.93 (φ/A) | ω=37.58 (φ/A) |
|---|---|---|---|---|---|---|
| 10^3–10^4 | 1.64 / 0.140 | 1.52 / 0.096 | 1.23 / 0.072 | 1.51 / 0.055 | 1.62 / 0.067 | 1.81 / 0.063 |
| 10^4–10^5 | 1.59 / 0.146 | 1.55 / 0.083 | 1.41 / 0.083 | 1.34 / 0.062 | 1.62 / 0.056 | 1.47 / 0.067 |
| 10^5–10^6 | 1.58 / 0.145 | 1.55 / 0.097 | 1.32 / 0.079 | 1.37 / 0.064 | 1.66 / 0.063 | 1.34 / 0.045 |
| 10^6–10^7 | 1.68 / 0.139 | 1.55 / 0.097 | 1.43 / 0.077 | 1.56 / 0.067 | 1.30 / 0.057 | 1.26 / 0.050 |
| 10^7–10^8 | 1.64 / 0.143 | 1.42 / 0.096 | 1.27 / 0.082 | 1.30 / 0.064 | 1.58 / 0.064 | 1.73 / 0.053 |

Écart-type circulaire de la phase entre décades (10^4 et au-delà ; décade 10^3 exclue) : ω=14.14: 0.040 rad, ω=21.02: 0.055 rad, ω=25.00: 0.065 rad, ω=30.42: 0.100 rad, ω=32.93: 0.144 rad, ω=37.58: 0.178 rad ; coefficient de variation de l'amplitude : 0.018, 0.065, 0.028, 0.026, 0.061, 0.147.

### 4.7 Amplitude de E(x) (aux premiers) par décade

| décade | rms E | moyenne E/√x | |E|/√x médiane / q99 | max |E|/√x | q99 |E|/(√x log²x) | max |E|/(√x log²x) |
|---|---|---|---|---|---|---|
| 3 | 88.4 | 1.194 | 1.191 / 1.679 | 1.860 | 0.0281 | 0.0353 |
| 4 | 267.9 | 1.150 | 1.160 / 1.632 | 1.866 | 0.0168 | 0.0209 |
| 5 | 817.2 | 1.106 | 1.094 / 1.599 | 1.810 | 0.0104 | 0.0119 |
| 6 | 2520.4 | 1.075 | 1.081 / 1.542 | 1.732 | 0.0071 | 0.0090 |
| 7 | 8052.0 | 1.068 | 1.071 / 1.522 | 1.804 | 0.0052 | 0.0064 |
| 8 | 25154.7 | 1.049 | 1.033 / 1.544 | 1.711 | 0.0039 | 0.0046 |

Exposant de croissance de rms(E) en x sur les décades : **0.491** (observation numérique, plage finie). Amplitudes des sommes de fenêtre `|S|` (médiane / q95 / q99), m=36 et m=1000 :

| décade | m=36 | m=1000 |
|---|---|---|
| 3 | 12.3 / 40.9 / 50.0 |
| 4 | 21.8 / 64.1 / 89.6 | 52.2 / 105.9 / 108.6 |
| 5 | 35.0 / 100.9 / 131.9 | 119.5 / 321.7 / 362.6 |
| 6 | 43.8 / 126.3 / 168.6 | 170.3 / 471.8 / 577.6 |
| 7 | 52.9 / 153.9 / 206.4 | 225.5 / 678.8 / 892.9 |
| 8 | 62.3 / 180.8 / 242.2 | 278.7 / 817.4 / 1077.8 |

## 5. CONTRÔLES — « suites synthétiques de comparaison » (pas des suites de premiers alternatives)

Construites sur les primes ≤ 1e+08, mêmes fonctions d'analyse que pour les vrais premiers.
(a) permutation des résidus `r_n` au sein de chaque classe **et** de chaque décade (la décade est ajoutée pour ne pas mélanger les échelles) ; **positions non recalculées** (donc `E'_m = R'_(0,m)+2−log p_m` n'est plus `p_m−θ`) ;
(b) permutation des gaps par classe **globale** (mélange les échelles ; positions `p'_n = 2 + gaps cumulés` et `r'_n` recalculés) ; (b') variante locale ajoutée : au sein de tranches de 10^6 indices ;
(c) permutation de blocs de 10, 10^3, 10^5 gaps consécutifs au sein de tranches de ≈ 2·10^6 gaps (positions recalculées) ;
(d) Cramér : impairs >2 avec probabilité 2/log n (densité 1/log n). **L'énoncé littéral « 1/log n sur les impairs » donne une densité moitié (E ~ x/2, dégénéré) : conservé sous le nom `d_cramer_litteral` à titre de contrôle de ce piège** ; (d') Cramér contraint mod 6 : n ≡ ±1 (6), probabilité 3/log n, avec 2 et 3 présents.
Une décade n'est comparable que décade pour décade (même intervalle de `p_n` dans la suite concernée) ; les normalisations sont celles de la route 2 (aucune autre).

Variance-ratio `VR(m)` (VR=1 : aucune compensation ; <1 : compensation) aux décades 10^5 et 10^7 :

**décade 10^5**

| suite | VR m=12 | VR m=36 | VR m=1000 | VR m=10000 |
|---|---|---|---|---|
| reel_<=NCTRL | 0.802 | 0.683 | 0.267 | 0.021 |
| (référence : vrais premiers, route 2) | 0.802 | 0.683 | 0.267 | 0.021 |
| a_permutation_residus_classe_x_decade | 0.980 | 0.976 | 1.075 | 1.516 |
| b_glob_permutation_gaps_par_classe | 1.015 | 1.074 | 2.416 | 14.054 |
| b_loc_permutation_gaps_par_classe_tranches_1e6 | 1.043 | 1.064 | 2.743 | 13.876 |
| c_blocs_10 | 0.951 | 0.952 | 2.667 | 14.489 |
| c_blocs_1000 | 0.915 | 1.026 | 7.783 | 31.786 |
| c_blocs_100000 | 0.831 | 0.759 | 1.868 | 12.091 |
| d_cramer_litteral_1_sur_log | 1.081 | 1.115 | 1.377 | – |
| d_cramer | 1.028 | 1.023 | 1.033 | 0.617 |
| d_cramer_mod6 | 0.937 | 0.952 | 0.867 | 1.175 |


**décade 10^7**

| suite | VR m=12 | VR m=36 | VR m=1000 | VR m=10000 |
|---|---|---|---|---|
| reel_<=NCTRL | 0.849 | 0.764 | 0.516 | 0.305 |
| (référence : vrais premiers, route 2) | 0.849 | 0.764 | 0.516 | 0.305 |
| a_permutation_residus_classe_x_decade | 0.997 | 0.996 | 0.976 | 1.083 |
| b_glob_permutation_gaps_par_classe | 1.012 | 1.043 | 2.479 | 16.187 |
| b_loc_permutation_gaps_par_classe_tranches_1e6 | 0.999 | 1.009 | 1.263 | 3.424 |
| c_blocs_10 | 0.901 | 0.896 | 1.461 | 6.526 |
| c_blocs_1000 | 0.869 | 0.834 | 1.869 | 7.450 |
| c_blocs_100000 | 0.877 | 0.863 | 3.397 | 28.908 |
| d_cramer_litteral_1_sur_log | 1.008 | 1.013 | 1.284 | 3.744 |
| d_cramer | 0.999 | 1.002 | 1.027 | 0.965 |
| d_cramer_mod6 | 0.997 | 0.998 | 0.987 | 1.057 |

Autres mesures par suite, décade 10^7 (corrélation de fenêtres consécutives m=1000 ; Σ_(h≤200)C(h)/C(0) ; rms(E)/√x ; max|E|/(√x log²x) ; exposant de croissance de rms(E)) :

| suite | corr. fenêtres consécutives | Σ C(h)/C(0) | rms E/√x | max |E|/(√x log²x) | exposant rms E (décades 3..7) |
|---|---|---|---|---|---|
| reel_<=NCTRL | -0.098 | -0.223 | 1.094 | 0.0064 | 0.488 |
| (vrais premiers, route 2) | -0.098 | -0.223 | 1.094 | 0.0064 | 0.491 |
| a_permutation_residus_classe_x_decade | -0.021 | -0.003 | 1.895 | 0.0141 | 0.520 |
| b_glob_permutation_gaps_par_classe | 0.616 | 0.239 | 196.684 | 1.5614 | 0.688 |
| b_loc_permutation_gaps_par_classe_tranches_1e6 | 0.208 | 0.075 | 7.020 | 0.2720 | 0.367 |
| c_blocs_10 | 0.378 | 0.088 | 35.383 | 0.8383 | 0.522 |
| c_blocs_1000 | 0.499 | 0.288 | 34.974 | 0.8256 | 0.516 |
| c_blocs_100000 | 0.827 | 0.538 | 50.066 | 0.9357 | 0.556 |
| d_cramer_litteral_1_sur_log | 0.197 | 0.061 | 4087.816 | 14.7461 | 0.994 |
| d_cramer | -0.004 | 0.001 | 3.320 | 0.0232 | 0.584 |
| d_cramer_mod6 | 0.019 | 0.003 | 2.905 | 0.0213 | 0.564 |

Part croisée Σcroisé/ΣS² (m=1000) par suite, décade 10^7 : reel_<=NCTRL: -0.936; a_permutation_residus_classe_x_decade: -0.025; b_glob_permutation_gaps_par_classe: 0.660; b_loc_permutation_gaps_par_classe_tranches_1e6: 0.217; c_blocs_10: 0.366; c_blocs_1000: 0.495; c_blocs_100000: 0.718; d_cramer_litteral_1_sur_log: 0.995; d_cramer: 0.026; d_cramer_mod6: -0.013.

## 6. Ce qui porte la compensation (observé)

Critère de séparation (convention de ce rapport, observation) : rapport `VR_contrôle/VR_réel` hors de [0,8 ; 1,25], décade 10^7.

| suite synthétique | m=12 | m=1000 | m=10000 |
|---|---|---|---|
| a_permutation_residus_classe_x_decade | 1.17 (non séparé) | 1.89 (séparé) | 3.56 (séparé) |
| b_glob_permutation_gaps_par_classe | 1.19 (non séparé) | 4.80 (séparé) | 53.13 (séparé) |
| b_loc_permutation_gaps_par_classe_tranches_1e6 | 1.18 (non séparé) | 2.45 (séparé) | 11.24 (séparé) |
| c_blocs_10 | 1.06 (non séparé) | 2.83 (séparé) | 21.42 (séparé) |
| c_blocs_1000 | 1.02 (non séparé) | 3.62 (séparé) | 24.46 (séparé) |
| c_blocs_100000 | 1.03 (non séparé) | 6.58 (séparé) | 94.89 (séparé) |
| d_cramer_litteral_1_sur_log | 1.19 (non séparé) | 2.49 (séparé) | 12.29 (séparé) |
| d_cramer | 1.18 (non séparé) | 1.99 (séparé) | 3.17 (séparé) |
| d_cramer_mod6 | 1.18 (non séparé) | 1.91 (séparé) | 3.47 (séparé) |

**Route 1 (information passée).** Aucun des niveaux L1 à L4 ne sépare du prédicteur naïf sur les sommes futures : le meilleur rapport RMSE/naïf sur les fenêtres de test (m ≤ 36) est 0.9992 (m ≥ 1000, niveaux évaluables : rapports entre 1.0002 et 1.0011). La grammaire mod 6, l'ordre des classes, les gaps exacts passés, les résidus cumulés passés et les statistiques de corrélation estimées à petite échelle ne prédisent pas la somme future ; l'erreur du naïf croît avec le même exposant que celui des niveaux. En ce sens (observation numérique, plage finie) **aucun niveau d'information passée n'est observé comme porteur de la compensation des sommes cumulées**.

**Route 2 (structure exacte).** La compensation est observée (VR < 1, parts croisées négatives, fenêtres consécutives anticorrélées, Σ_(h≤200) C(h)/C(0) < 0, décade après décade, avec VR(m=1000) croissant de 0.267 (10^5) à 0.578 (10^8)) et chaque suite synthétique la détruit ou la déforme. Ordre d'après le tableau : la suite (a), qui conserve les positions, les classes et la suite des classes mais échange les valeurs des résidus au sein d'une classe, ramène déjà VR à ≈ 1 : la compensation n'est pas portée par la grammaire des classes, ni par les amplitudes marginales de r (conservées en (a)), mais par la relation exacte entre résidus voisins, c'est-à-dire entre gaps consécutifs et positions (r_n = g_n − log p_n avec p_n somme exacte des gaps, Σ r = p_m − θ(p_m) + …). Les permutations de gaps avec positions recalculées (b), (b'), (c) donnent VR > 1 (sur-dispersion) : l'ordre des gaps compte et les échelles se mélangent. Le Cramér contraint mod 6 a VR(m=1000) = 0.987 (décade 10^7 ; 0.867 en 10^5) tandis que les vrais premiers ont 0.516 (10^7) : la contrainte mod 6 seule (grammaire des classes) ne produit pas la compensation observée. Aux petites fenêtres (m ≤ 36) aucune suite ne franchit le critère de séparation (rapports 1,0–1,2) : la séparation sur les sommes cumulées apparaît à partir de m ≈ 10^3 et croît avec m. (Lecture interprétative, non démontrée.)

**Limites explicites.** (i) Plage finie, primes ≤ 10^9 ; la route 2 ne mesure rien au-delà et les contrôles sont limités à ≤ 10^8. (ii) Les modèles de Cramér satisfont eux aussi la borne critique en √x (à facteurs logarithmiques près) sur la plage mesurée : l'exposant de rms(E) et max|E|/(√x log²x) n'y sont pas des séparateurs ; ce qui sépare est VR / la corrélation de fenêtres, pas l'exposant. (iii) Aucune mesure ne démontre une borne uniforme ; les exposants affichés sont des pentes sur ≤ 6 décades, le facteur logarithmique n'est pas séparable d'un exposant à cette plage. (iv) Les statistiques C(h) et K_ab sont estimées sur ≤ 4·10^6 (ou 2·10^7) indices de chaque décade ; les petites décades (10^3, 10^4) ont peu de blocs de grande taille. (v) Ajustements L1–L4 : linéaires/par moyennes conditionnelles, avec l'optimisme possible des statistiques L4 calculées sur la même plage d'ajustement ; l'absence de gain n'exclut pas un prédicteur non linéaire plus riche. (vi) Le spectre de E(x) est mesuré par pics de périodogramme à résolution ≈ 0.45 ; ses positions sont des nombres mesurés, sans interprétation. (vii) Rien ici n'est une démonstration de quoi que ce soit : tout est observation numérique.

## 7. Fichiers

`e327_common.py` (crible segmenté, définitions) ; `e327_route1.py` (route 1) ; `e327_route2.py` (route 2, contrôles, spectre) ; `e327_controls.py` (suites synthétiques) ; `e327_report.py` (ce rapport) ;
`results_route1.json`, `results_route2.json`, `results.json` (fusion) ; `route2.log` ; aucune figure (matplotlib absent de l'environnement ; les figures sont facultatives).
Commandes : `venv/bin/python e327_route1.py 1e9` ; `venv/bin/python e327_route2.py 1e9 1e8` ; `venv/bin/python e327_report.py`.
