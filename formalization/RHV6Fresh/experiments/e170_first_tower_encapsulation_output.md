# E170 : la Tour du premier zéro encapsule-t-elle les suivantes ? (sortie du script `e170_first_tower_encapsulation.py`)

Grille : 500001 points uniformes en u = log x, x de 2 à 1e13 (pas du = 5.848e-05) ; période de la plus rapide Tour (T = 5447.9) = 1.153e-03 en u, soit 19.7 points par période. 5000 zéros (T_1 = 14.1347 … T_5000 = 5447.86).
Tout est divisé par sqrt(x). Lissée = coefficient 1/(rho(rho+1)) ; brute = 1/rho ; noyau = brute × exp(-(T·σ)²/2), σ = 0,003 (lissage gaussien en u, largeur 0,003).

## A. Individuel : amplitude de chaque Tour
- lissée 2/|rho(rho+1)| : strictement décroissante en n sur les 5000 zéros : **True**.
- brute 2/|rho| : strictement décroissante en n sur les 5000 zéros : **True**.

| n | T_n | A_n lissée | A_n/A_1 lissée | A_n brute | A_n/A_1 brute |
|---|---|---|---|---|---|
| 1 | 14.135 | 9.9484e-03 | 1.0000 | 1.4141e-01 | 1.0000 |
| 2 | 21.022 | 4.5129e-03 | 0.4536 | 9.5111e-02 | 0.6726 |
| 3 | 25.011 | 3.1909e-03 | 0.3207 | 7.9949e-02 | 0.5654 |
| 5 | 32.935 | 1.8417e-03 | 0.1851 | 6.0719e-02 | 0.4294 |
| 10 | 49.774 | 8.0688e-04 | 0.0811 | 4.0180e-02 | 0.2841 |
| 20 | 77.145 | 3.3599e-04 | 0.0338 | 2.5925e-02 | 0.1833 |
| 50 | 143.112 | 9.7646e-05 | 0.0098 | 1.3975e-02 | 0.0988 |
| 100 | 236.524 | 3.5749e-05 | 0.0036 | 8.4558e-03 | 0.0598 |
| 300 | 541.847 | 6.8120e-06 | 0.0007 | 3.6911e-03 | 0.0261 |
| 1000 | 1419.422 | 9.9267e-07 | 0.0001 | 1.4090e-03 | 0.0100 |
| 5000 | 5447.862 | 6.7387e-08 | 0.0000 | 3.6712e-04 | 0.0026 |

## B. Collectif contre la première Tour (lissée, absolument convergente)
A_1 = 2/|rho_1(rho_1+1)| = 0.00995.

| quantité | valeur |
|---|---|
| sup grille |S_>=2| | 0.01703 (= 1.712 A_1) |
| quantile 50 % de |S_>=2| | 0.00345 (0.347 A_1) |
| quantile 90 % de |S_>=2| | 0.00794 (0.798 A_1) |
| quantile 99 % de |S_>=2| | 0.01204 (1.210 A_1) |
| quantile 99.9 % de |S_>=2| | 0.01507 (1.514 A_1) |
| fraction de la grille où |S_>=2| > A_1 | 0.03228 |
| fraction où |S_>=2| > |a_1(x)| (instantané) | 0.27201 |
| RMS(S_>=2) | 0.00489 ; A_1/sqrt2 = 0.00703 ; ratio = 0.6949 |
| RMS(a_1) sur la grille (contrôle) | 0.00703 |
| RMS incohérent prédit sqrt(Σ_(n=2..5000) A_n²/2) | 0.00491 |
| budget d'amplitude Σ_(n=2..5000) A_n | 0.03572 (3.590 A_1) |
| queue estimée n>5000 (densité (1/2π)log(T/2π), A≈2/T²) | 4.537e-04 |
| budget estimé total Σ_(n>=2) A_n | 0.03617 (3.636 A_1) |

Lecture du budget : si le budget d'amplitude dépasse A_1, l'encapsulation par amplitude seule n'est pas garantie ; l'observé dépend des phases (sup sur grille).

## C. Emboîtement en cascade : la Tour N encapsule-t-elle la somme de toutes les suivantes ?
(budget : pour la lissée, queue estimée n>5000 incluse ; pour brute et noyau, budget tronqué à 5000, sans estimation.)

### C. lissée

| N | A_N | sup|S_>N|/A_N | RMS(S_>N)/(A_N/√2) | frac |S_>N|>A_N | budget Σ_(n>N)A_n / A_N | frac |S_>N|>|a_N| (N=1,2) |
|---|---|---|---|---|---|---|
| 1 | 9.9484e-03 | 1.712 | 0.695 | 0.03228 | 3.64 | 0.27201 |
| 2 | 4.5129e-03 | 2.986 | 1.165 | 0.23309 | 7.01 | 0.48195 |
| 3 | 3.1909e-03 | 3.235 | 1.312 | 0.28988 | 8.92 |  |
| 5 | 1.8417e-03 | 4.011 | 1.679 | 0.39835 | 13.28 |  |
| 10 | 8.0688e-04 | 6.088 | 2.372 | 0.55310 | 23.70 |  |
| 20 | 3.3599e-04 | 9.271 | 3.270 | 0.65367 | 42.48 |  |
| 50 | 9.7646e-05 | 16.347 | 4.940 | 0.75240 | 93.27 |  |
| 100 | 3.5749e-05 | 26.611 | 6.868 | 0.81075 | 174.04 |  |
| 300 | 6.8120e-06 | 57.079 | 11.344 | 0.86333 | 469.62 |  |
| 1000 | 9.9267e-07 | 121.777 | 19.765 | 0.90857 | 1449.81 |  |

Lissée : plus petit N de la liste avec un dépassement (|S_>N| > A_N) observé sur la grille : 1 ; liste des N sans dépassement : [].

## D. Version brute (1/rho) et version à noyau court
**ATTENTION** : la somme brute tronquée à 5000 zéros n'est pas la somme (série conditionnellement convergente ; Σ 1/|rho| diverge) ; près des puissances de premiers elle présente un phénomène de Gibbs (dépassement ~ 9 % du saut de ψ). Les résultats D-brute décrivent la somme partielle, pas la fonction.

### D-B. brute tronquée 5000 : première Tour contre S_>=2

| quantité | valeur |
|---|---|
| A_1 = 2/|rho_1| | 0.14141 |
| sup grille |S_>=2| | 0.7229 (5.11 A_1) |
| quantile 50 % | 0.1291 (0.91 A_1) |
| quantile 90 % | 0.3073 (2.17 A_1) |
| quantile 99 % | 0.4662 (3.30 A_1) |
| quantile 99.9 % | 0.5738 (4.06 A_1) |
| fraction |S_>=2| > A_1 | 0.45991 |
| fraction |S_>=2| > |a_1(x)| | 0.64480 |
| RMS(S_>=2) / (A_1/√2) | 1.867 |
| budget tronqué Σ_(n=2..5000) A_n | 7.108 (50.3 A_1), divergent en log |

### D-C. brute tronquée, cascade

| N | A_N | sup|S_>N|/A_N | RMS(S_>N)/(A_N/√2) | frac |S_>N|>A_N | budget Σ_(n>N)A_n / A_N | frac |S_>N|>|a_N| (N=1,2) |
|---|---|---|---|---|---|---|
| 1 | 1.4141e-01 | 5.113 | 1.867 | 0.45991 | 50.27 | 0.64480 |
| 2 | 9.5111e-02 | 7.013 | 2.594 | 0.59222 | 73.74 | 0.73128 |
| 3 | 7.9949e-02 | 7.620 | 2.920 | 0.62246 | 86.72 |  |
| 5 | 6.0719e-02 | 9.714 | 3.554 | 0.67246 | 112.10 |  |
| 10 | 4.0180e-02 | 15.405 | 4.722 | 0.74978 | 163.68 |  |
| 20 | 2.5925e-02 | 19.655 | 6.271 | 0.79986 | 241.76 |  |
| 50 | 1.3975e-02 | 34.410 | 9.160 | 0.84717 | 409.25 |  |
| 100 | 8.4558e-03 | 48.042 | 12.334 | 0.87053 | 613.48 |  |
| 300 | 3.6911e-03 | 99.001 | 19.389 | 0.89667 | 1115.87 |  |
| 1000 | 1.4090e-03 | 189.076 | 30.192 | 0.92346 | 1850.72 |  |


### D-K. noyau court (σ = 0,003 en u) : première Tour contre S_>=2

| quantité | valeur |
|---|---|
| A_1 (pondérée) | 0.14128 |
| sup grille |S_>=2| | 0.6092 (4.31 A_1) |
| quantile 50 % | 0.1181 (0.84 A_1) |
| quantile 90 % | 0.2800 (1.98 A_1) |
| quantile 99 % | 0.4144 (2.93 A_1) |
| quantile 99.9 % | 0.5218 (3.69 A_1) |
| fraction |S_>=2| > A_1 | 0.42008 |
| fraction |S_>=2| > |a_1(x)| | 0.62036 |
| RMS(S_>=2) / (A_1/√2) | 1.701 |
| poids du noyau à T_5000 | 9.94e-59 (troncature négligeable pour la somme à noyau) |

### D-K. noyau court, cascade

| N | A_N | sup|S_>N|/A_N | RMS(S_>N)/(A_N/√2) | frac |S_>N|>A_N | budget Σ_(n>N)A_n / A_N | frac |S_>N|>|a_N| (N=1,2) |
|---|---|---|---|---|---|---|
| 1 | 1.4128e-01 | 4.312 | 1.701 | 0.42008 | 17.51 | 0.62036 |
| 2 | 9.4922e-02 | 5.957 | 2.332 | 0.55381 | 25.06 | 0.70462 |
| 3 | 7.9725e-02 | 6.351 | 2.591 | 0.57850 | 28.83 |  |
| 5 | 6.0423e-02 | 7.520 | 3.086 | 0.62762 | 35.96 |  |
| 10 | 3.9734e-02 | 11.253 | 3.930 | 0.70551 | 48.95 |  |
| 20 | 2.5240e-02 | 13.289 | 4.879 | 0.75158 | 65.04 |  |
| 50 | 1.2745e-02 | 19.168 | 6.137 | 0.79619 | 88.10 |  |
| 100 | 6.5739e-03 | 21.455 | 6.914 | 0.81457 | 101.96 |  |
| 300 | 9.8484e-04 | 19.776 | 6.885 | 0.80957 | 97.45 |  |
| 1000 | 1.6271e-07 | 14.389 | 5.355 | 0.78416 | 61.28 |  |

## E. Monde hypothétique : zéro 2 remplacé par une paire 1/2 ± d à la hauteur T_2
**Ce spectre modifié n'est pas celui d'une fonction ayant l'identité arithmétique de zêta** (ni équation fonctionnelle sous forme de quatre zéros, ni poids premiers Λ(n) ; chaque membre est ici simplement un terme -2Re(x^(β+iT)/(ρ(ρ+1)))/√x ajouté à la main). Version lissée seulement.

| scénario | 1er x avec fenêtre-sup > A_1 | x à partir duquel TOUTES les fenêtres (largeur 1 en u) ont sup > A_1 | fraction grille |S|>A_1 | sup|S|/A_1 sur x>1e10 | horizon prédit amplitude membre haut = A_1 | horizon prédit membre haut = budget (n>=3, queue incluse) |
|---|---|---|---|---|---|---|
| zêta (aucune modif) | 2.0 | jamais | 0.03228 | 1.712 | - | - |
| paire d = 0.05 | 2.000e+00 | 2.000e+00 | 0.38145 | 2.951 | 7.378e+06 | 8.359e+16 |
| paire d = 0.1 | 2.000e+00 | 2.000e+00 | 0.61641 | 9.337 | 2.723e+03 | 2.898e+08 |
| paire d = 0.3 | 2.000e+00 | 2.000e+00 | 0.87613 | 3543.835 | 1.401e+01 | 6.642e+02 |

Fraction de la grille où |somme des suivants| > A_1, par décade de x (décade k = x dans [10^k, 10^(k+1)[ ; la décade 0 commence à x = 2 ; la décade 12 va jusqu'à 1e13) :

| scénario | 1e0 | 1e1 | 1e2 | 1e3 | 1e4 | 1e5 | 1e6 | 1e7 | 1e8 | 1e9 | 1e10 | 1e11 | 1e12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| zêta | 0.030 | 0.023 | 0.020 | 0.043 | 0.049 | 0.037 | 0.019 | 0.043 | 0.064 | 0.029 | 0.000 | 0.039 | 0.022 |
| d=0.05 | 0.172 | 0.172 | 0.278 | 0.184 | 0.322 | 0.232 | 0.408 | 0.318 | 0.454 | 0.488 | 0.586 | 0.624 | 0.657 |
| d=0.1 | 0.176 | 0.197 | 0.359 | 0.335 | 0.492 | 0.553 | 0.678 | 0.754 | 0.795 | 0.846 | 0.875 | 0.898 | 0.921 |
| d=0.3 | 0.229 | 0.483 | 0.744 | 0.865 | 0.938 | 0.968 | 0.983 | 0.992 | 0.996 | 0.998 | 0.999 | 0.999 | 1.000 |

Budget Σ_(n>=3) A_n (queue incluse) = 0.03166 ; A_1 = 0.00995 ; A_2 = 0.00451. Horizon prédit = x tel que 2e^(d·u)/|rho'(rho'+1)| (rho' = 1/2+d+iT_2) = A_1, resp. = budget.

## F. Où se produisent les plus grands |S_>=2| (lissée et brute tronquée)
### F. lissée : 10 plus grands pics de |S_>=2| (séparés d'au moins 0,3 en u)

| rang | x | u | |S_>=2| | /A_1 | puissance de premier la plus proche (x ≤ 1e7) | écart en u | espacement moyen local des puissances de premiers (≈ log x / x) |
|---|---|---|---|---|---|---|---|
| 1 | 1.0601e+11 | 25.3868 | 0.0170 | 1.712 | hors crible | - | - |
| 2 | 2711.3 | 7.9052 | 0.0155 | 1.561 | 2711 | 1.17e-04 | 2.92e-03 |
| 3 | 3.4181e+07 | 17.3472 | 0.0147 | 1.482 | hors crible | - | - |
| 4 | 5.0002 | 1.6095 | 0.0139 | 1.398 | 5 | 4.68e-05 | 3.22e-01 |
| 5 | 23 | 3.1355 | 0.0139 | 1.393 | 23 | 8.45e-06 | 1.36e-01 |
| 6 | 13 | 2.5649 | 0.0132 | 1.329 | 13 | 3.43e-06 | 1.97e-01 |
| 7 | 7.8972e+08 | 20.4872 | 0.0132 | 1.327 | hors crible | - | - |
| 8 | 5.0457e+08 | 20.0392 | 0.0130 | 1.310 | hors crible | - | - |
| 9 | 3.194e+05 | 12.6742 | 0.0130 | 1.309 | 319399 | 5.04e-06 | 3.97e-05 |
| 10 | 6.9997 | 1.9459 | 0.0130 | 1.302 | 7 | 4.32e-05 | 2.78e-01 |

### F. brute tronquée 5000 : 10 plus grands pics de |S_>=2| (séparés d'au moins 0,3 en u)

| rang | x | u | |S_>=2| | /A_1 | puissance de premier la plus proche (x ≤ 1e7) | écart en u | espacement moyen local des puissances de premiers (≈ log x / x) |
|---|---|---|---|---|---|---|---|
| 1 | 2655.6 | 7.8844 | 0.7229 | 5.113 | 2657 | 5.24e-04 | 2.97e-03 |
| 2 | 1.0262e+11 | 25.3543 | 0.6599 | 4.666 | hors crible | - | - |
| 3 | 3.9691e+07 | 17.4966 | 0.6377 | 4.509 | hors crible | - | - |
| 4 | 1.1011e+08 | 18.5170 | 0.6374 | 4.507 | hors crible | - | - |
| 5 | 4.4511e+05 | 13.0061 | 0.6332 | 4.478 | 445103 | 9.56e-06 | 2.92e-05 |
| 6 | 1327.7 | 7.1912 | 0.6299 | 4.454 | 1327 | 5.20e-04 | 5.42e-03 |
| 7 | 7.6669e+08 | 20.4576 | 0.6155 | 4.353 | hors crible | - | - |
| 8 | 7.1475e+10 | 24.9926 | 0.6136 | 4.339 | hors crible | - | - |
| 9 | 3.5938e+06 | 15.0947 | 0.6116 | 4.325 | 3593791 | 1.65e-06 | 4.20e-06 |
| 10 | 88755 | 11.3936 | 0.6105 | 4.317 | 88747 | 8.98e-05 | 1.28e-04 |

Part de chaque décade de x dans les points du top 0,1 % de |S_>=2| (lissée), rapportée à la part de grille (1 = uniforme) : 1e0: 0.00, 1e1: 0.00, 1e2: 0.00, 1e3: 4.14, 1e4: 0.00, 1e5: 0.00, 1e6: 0.00, 1e7: 0.00, 1e8: 0.00, 1e9: 0.00, 1e10: 0.00, 1e11: 8.56, 1e12: 0.00
Part de chaque décade de x dans les points du top 0,1 % de |S_>=2| (brute tronquée), rapportée à la part de grille (1 = uniforme) : 1e0: 0.00, 1e1: 0.00, 1e2: 0.13, 1e3: 4.22, 1e4: 0.81, 1e5: 0.94, 1e6: 1.04, 1e7: 1.02, 1e8: 0.97, 1e9: 0.00, 1e10: 0.53, 1e11: 3.05, 1e12: 0.00

Valeurs de |S_>=2| exactement en x = puissance de premier (x ≤ 2·10⁴, 2328 points) contre la grille sur x ∈ [2, 2·10⁴] :

| version | médiane aux p^k | q99 aux p^k | max aux p^k | médiane grille | q99 grille | max grille |
|---|---|---|---|---|---|---|
| smooth | 0.0034 | 0.0123 | 0.0155 | 0.0035 | 0.0121 | 0.0155 |
| raw | 0.1299 | 0.4883 | 0.6795 | 0.1252 | 0.4538 | 0.7229 |

## LIMITES
- Grille finie (500001 points, 29,2 unités de u) : tous les « sup » sont des maxima observés sur la grille, pas des bornes ; un pic plus fin que le pas peut échapper (pas ≈ 1/10 de la période la plus rapide, donc erreur de sup de l'ordre de quelques % de l'amplitude de chaque composante rapide, non mesurée).
- Troncature à 5000 zéros : la lissée omet une queue d'amplitude estimée à peine 4.54e-04 (estimation par la densité moyenne, pas calculée sur les zéros) ; la brute et le noyau ne s'y comparent pas : la brute tronquée n'est pas la somme (Gibbs, divergence en log), et les phénomènes à x grand (> ~1e13, ou fines structures) ne sont pas représentés.
- Les quantiles et fractions décrivent la mesure uniforme en u = log x, pas la densité naturelle en x.
- La notion « durablement » en E est définie par des fenêtres de largeur 1 en u ; un autre choix donne une autre date. L'horizon d'amplitude prédit compare deux amplitudes, ce n'est pas un franchissement certifié.
- E n'est pas un monde arithmétique cohérent (voir plus haut) ; ses résultats ne disent rien sur l'existence d'un tel zéro dans zêta.
- Distance aux puissances de premiers en F : au-delà de x ≈ 1e3 l'espacement des puissances de premiers (≈ log x / x) est plus petit que le pas de la grille, la proximité n'y est pas discriminante.
- Cette mesure ne dit rien de RH ; elle teste uniquement la phrase d'encapsulation sur 5000 zéros publiés.

Durée : grille 112 s ; total 113 s.
