# E169 — raffinement marginal par zéro (sortie en français)

## 0. Vérification du fond exact (reste lissé)
3001 points x in [1e2,1e7], zeta'/zeta(-1) = 1.985053724.
- RMS de A/sqrt(x) = 0.00862 ; RMS de A/sqrt(x) - somme des 5000 zéros = 2.10e-06, max |.| = 1.04e-05
- idem avec 300 zéros seulement : RMS 0.00006

Grille principale : 40000 points uniformes en log x, x de 1e2 à 1e7. Toutes les grandeurs sont celles de R/sqrt(x) (P : R log x / sqrt(x)).

## 1-3. reste brut R0
Variance totale mesurée V0 = 4.6279e-02 (RMS 0.2151). Somme prédite sum_n<=300 pred = 4.2992e-02 ; sum_n<=5000 pred = 4.5738e-02.

| N | RMS résiduel | variance résiduelle | part de V0 expliquée |
|---|---|---|---|
| 0 | 0.21513 | 4.6279e-02 | 0.00 % |
| 1 | 0.19153 | 3.6682e-02 | 20.74 % |
| 2 | 0.17841 | 3.1829e-02 | 31.22 % |
| 3 | 0.16922 | 2.8635e-02 | 38.12 % |
| 5 | 0.15657 | 2.4515e-02 | 47.03 % |
| 10 | 0.13885 | 1.9279e-02 | 58.34 % |
| 20 | 0.12019 | 1.4445e-02 | 68.79 % |
| 50 | 0.09580 | 9.1778e-03 | 80.17 % |
| 100 | 0.07923 | 6.2776e-03 | 86.44 % |
| 200 | 0.06439 | 4.1459e-03 | 91.04 % |
| 300 | 0.05664 | 3.2077e-03 | 93.07 % |

Réductions marginales (zéros ajoutés dans l'ordre) et zéro seul, 15 premiers :

| n | T_n | marginale mesurée | prédite (2/|.|²) | mesurée/prédite | zéro seul | rang marginale parmi 300 |
|---|---|---|---|---|---|---|
| 1 | 14.135 | 9.597e-03 | 9.998e-03 | 0.960 | 9.597e-03 | 1 |
| 2 | 21.022 | 4.853e-03 | 4.523e-03 | 1.073 | 4.594e-03 | 2 |
| 3 | 25.011 | 3.193e-03 | 3.196e-03 | 0.999 | 3.342e-03 | 3 |
| 4 | 30.425 | 2.317e-03 | 2.160e-03 | 1.073 | 2.271e-03 | 4 |
| 5 | 32.935 | 1.803e-03 | 1.843e-03 | 0.978 | 2.191e-03 | 5 |
| 6 | 37.586 | 1.305e-03 | 1.415e-03 | 0.922 | 1.205e-03 | 7 |
| 7 | 40.919 | 1.335e-03 | 1.194e-03 | 1.117 | 1.347e-03 | 6 |
| 8 | 43.327 | 1.041e-03 | 1.065e-03 | 0.977 | 1.093e-03 | 8 |
| 9 | 48.005 | 7.201e-04 | 8.678e-04 | 0.830 | 7.201e-04 | 11 |
| 10 | 49.774 | 8.355e-04 | 8.072e-04 | 1.035 | 7.058e-04 | 9 |
| 11 | 52.970 | 7.597e-04 | 7.127e-04 | 1.066 | 7.226e-04 | 10 |
| 12 | 56.446 | 6.478e-04 | 6.277e-04 | 1.032 | 5.985e-04 | 12 |
| 13 | 59.347 | 4.455e-04 | 5.678e-04 | 0.785 | 4.321e-04 | 16 |
| 14 | 60.832 | 5.289e-04 | 5.404e-04 | 0.979 | 4.016e-04 | 13 |
| 15 | 65.113 | 4.498e-04 | 4.717e-04 | 0.953 | 3.824e-04 | 15 |

- Zéro 1 : plus grande marginale ? OUI ; marginale 1 = 9.5968e-03, 2e = 4.8533e-03.
- Suite des marginales strictement décroissante sur 300 ? NON ; nombre d'inversions (marg[n+1] > marg[n], n=1..299) = 138 ; marginales négatives : 0.
- Rangs n des inversions (zéro n+1 raffine plus que n) : [6, 9, 13, 15, 22, 24, 26, 28, 31, 32, 33, 36, 39, 41, 43, 48, 51, 52, 53, 55, 56, 59, 60, 62, 65, 68, 71, 73, 77, 79, 81, 86, 89, 91, 96, 98, 99, 103, 105, 107, 108, 112, 113, 116, 117, 118, 120, 122, 124, 125, 127, 129, 131, 133, 135, 138, 140, 142, 144, 146, 147, 149, 150, 154, 155, 157, 159, 161, 162, 163, 166, 168, 170, 171, 173, 175, 176, 179, 180, 183, 186, 188, 190, 191, 195, 198, 200, 202, 204, 208, 209, 212, 214, 216, 217, 219, 222, 224, 225, 229, 231, 233, 234, 235, 237, 242, 243, 245, 246, 248, 250, 252, 253, 254, 256, 259, 261, 265, 266, 267, 269, 271, 272, 274, 276, 278, 281, 283, 284, 286, 287, 289, 290, 294, 295, 297, 298, 299]
- Marginale mesurée / prédite : médiane 1.004, min 0.627, max 1.563 ; corrélation de Spearman (rang n, marginale) = 0.9833.
- Zéro seul : le plus grand est le zéro 1 (9.5968e-03) ; cinq plus grands rangs : [1, 2, 3, 4, 5] ; Spearman(rang n, réduction seule) = 0.9688 ; réduction seule n=1 : 9.5968e-03, prédite 9.9980e-03 ; inversions de la suite 'zéro seul' : 138.
- Part de V0 expliquée : 1 zéro(s) : 20.74 %, 2 zéro(s) : 31.22 %, 5 zéro(s) : 47.03 %, 10 zéro(s) : 58.34 %, 100 zéro(s) : 86.44 %

4. Sensibilité aux hauteurs (n = 2..300 ; écart = (mesurée - prédite)/prédite ; écarts normalisés par l'espacement moyen 2π/log(T/2π)) :

| écart testé | gap avant | gap après | min des deux |
|---|---|---|---|
| marginale : Pearson | +0.070 | -0.192 | -0.173 |
| marginale : Spearman | +0.034 | -0.198 | -0.171 |
| zéro seul : Pearson | -0.093 | -0.049 | -0.186 |

Terme croisé normalisé entre zéros consécutifs G[n,n+1]/sqrt(G[n,n]G[n+1,n+1]) : moyenne +0.0066, RMS 0.0651, max |.| 0.1753 (zéro n=53) ; Pearson(|croisé|, 1/gap après) = +0.465, Spearman(|croisé|, gap après) = -0.442. Dix premiers : -0.019, +0.029, -0.010, +0.043, -0.018, -0.018, +0.067, -0.009, -0.058, +0.004
Bruit de référence 1/sqrt(M_eff) : la grille couvre L = log(1e5) = 11.51 en u ; croisé attendu pour deux fréquences d'écart Δ ~ sinc(ΔL/2), soit |.| ≲ 2/(ΔL) = 0.174 pour Δ = 1.

## 1-3. reste lissé A
Variance totale mesurée V0 = 7.4248e-05 (RMS 0.0086). Somme prédite sum_n<=300 pred = 7.3629e-05 ; sum_n<=5000 pred = 7.3632e-05.

| N | RMS résiduel | variance résiduelle | part de V0 expliquée |
|---|---|---|---|
| 0 | 0.00862 | 7.4248e-05 | 0.00 % |
| 1 | 0.00500 | 2.5015e-05 | 66.31 % |
| 2 | 0.00376 | 1.4127e-05 | 80.97 % |
| 3 | 0.00299 | 8.9590e-06 | 87.93 % |
| 5 | 0.00219 | 4.8058e-06 | 93.53 % |
| 10 | 0.00137 | 1.8652e-06 | 97.49 % |
| 20 | 0.00079 | 6.2722e-07 | 99.16 % |
| 50 | 0.00035 | 1.2294e-07 | 99.83 % |
| 100 | 0.00018 | 3.1985e-08 | 99.96 % |
| 200 | 0.00009 | 7.6643e-09 | 99.99 % |
| 300 | 0.00006 | 3.1952e-09 | 100.00 % |

Réductions marginales (zéros ajoutés dans l'ordre) et zéro seul, 15 premiers :

| n | T_n | marginale mesurée | prédite (2/|.|²) | mesurée/prédite | zéro seul | rang marginale parmi 300 |
|---|---|---|---|---|---|---|
| 1 | 14.135 | 4.923e-05 | 4.949e-05 | 0.995 | 4.923e-05 | 1 |
| 2 | 21.022 | 1.089e-05 | 1.018e-05 | 1.069 | 1.048e-05 | 2 |
| 3 | 25.011 | 5.168e-06 | 5.091e-06 | 1.015 | 5.662e-06 | 3 |
| 4 | 30.425 | 2.497e-06 | 2.328e-06 | 1.073 | 2.615e-06 | 4 |
| 5 | 32.935 | 1.656e-06 | 1.696e-06 | 0.976 | 2.121e-06 | 5 |
| 6 | 37.586 | 9.297e-07 | 1.000e-06 | 0.929 | 8.458e-07 | 6 |
| 7 | 40.919 | 7.933e-07 | 7.124e-07 | 1.114 | 7.949e-07 | 7 |
| 8 | 43.327 | 5.610e-07 | 5.668e-07 | 0.990 | 5.464e-07 | 8 |
| 9 | 48.005 | 3.204e-07 | 3.762e-07 | 0.852 | 3.684e-07 | 10 |
| 10 | 49.774 | 3.363e-07 | 3.255e-07 | 1.033 | 2.754e-07 | 9 |
| 11 | 52.970 | 2.695e-07 | 2.538e-07 | 1.062 | 2.215e-07 | 11 |
| 12 | 56.446 | 1.997e-07 | 1.969e-07 | 1.015 | 1.930e-07 | 12 |
| 13 | 59.347 | 1.282e-07 | 1.611e-07 | 0.796 | 1.337e-07 | 14 |
| 14 | 60.832 | 1.435e-07 | 1.460e-07 | 0.983 | 1.007e-07 | 13 |
| 15 | 65.113 | 1.081e-07 | 1.112e-07 | 0.972 | 7.587e-08 | 16 |

- Zéro 1 : plus grande marginale ? OUI ; marginale 1 = 4.9234e-05, 2e = 1.0888e-05.
- Suite des marginales strictement décroissante sur 300 ? NON ; nombre d'inversions (marg[n+1] > marg[n], n=1..299) = 123 ; marginales négatives : 0.
- Rangs n des inversions (zéro n+1 raffine plus que n) : [9, 13, 15, 22, 24, 26, 28, 31, 32, 33, 36, 39, 41, 43, 48, 51, 52, 55, 56, 59, 62, 65, 68, 71, 73, 77, 79, 81, 84, 86, 89, 91, 93, 96, 98, 99, 103, 105, 107, 108, 112, 113, 116, 117, 118, 120, 122, 124, 129, 131, 133, 135, 138, 140, 142, 144, 146, 147, 149, 150, 154, 155, 157, 159, 161, 162, 166, 170, 171, 173, 175, 176, 179, 180, 183, 186, 188, 190, 191, 195, 198, 200, 202, 204, 208, 209, 212, 214, 216, 217, 219, 222, 224, 226, 229, 231, 233, 234, 235, 237, 242, 245, 248, 250, 252, 254, 256, 259, 261, 265, 269, 271, 272, 274, 276, 278, 280, 283, 284, 286, 290, 295, 298]
- Marginale mesurée / prédite : médiane 1.006, min 0.667, max 1.574 ; corrélation de Spearman (rang n, marginale) = 0.9956.
- Zéro seul : le plus grand est le zéro 1 (4.9234e-05) ; cinq plus grands rangs : [1, 2, 3, 4, 5] ; Spearman(rang n, réduction seule) = 0.9182 ; réduction seule n=1 : 4.9234e-05, prédite 4.9485e-05 ; inversions de la suite 'zéro seul' : 142.
- Part de V0 expliquée : 1 zéro(s) : 66.31 %, 2 zéro(s) : 80.97 %, 5 zéro(s) : 93.53 %, 10 zéro(s) : 97.49 %, 100 zéro(s) : 99.96 %

4. Sensibilité aux hauteurs (n = 2..300 ; écart = (mesurée - prédite)/prédite ; écarts normalisés par l'espacement moyen 2π/log(T/2π)) :

| écart testé | gap avant | gap après | min des deux |
|---|---|---|---|
| marginale : Pearson | +0.069 | -0.180 | -0.166 |
| marginale : Spearman | +0.038 | -0.194 | -0.171 |
| zéro seul : Pearson | -0.058 | -0.004 | -0.088 |

Terme croisé normalisé entre zéros consécutifs G[n,n+1]/sqrt(G[n,n]G[n+1,n+1]) : moyenne +0.0067, RMS 0.0651, max |.| 0.1759 (zéro n=53) ; Pearson(|croisé|, 1/gap après) = +0.464, Spearman(|croisé|, gap après) = -0.440. Dix premiers : -0.009, +0.035, -0.004, +0.042, -0.018, -0.016, +0.070, -0.007, -0.058, +0.002
Bruit de référence 1/sqrt(M_eff) : la grille couvre L = log(1e5) = 11.51 en u ; croisé attendu pour deux fréquences d'écart Δ ~ sinc(ΔL/2), soit |.| ≲ 2/(ΔL) = 0.174 pour Δ = 1.

## 1-3. pi corrigé des puissances (pi + log 2 - sum mu(n)/n li(x^(1/n)), approx.)
Variance totale mesurée V0 = 6.5276e-02 (RMS 0.2555). Somme prédite sum_n<=300 pred = 4.2992e-02 ; sum_n<=5000 pred = 4.5738e-02.

| N | RMS résiduel | variance résiduelle | part de V0 expliquée |
|---|---|---|---|
| 0 | 0.25549 | 6.5276e-02 | 0.00 % |
| 1 | 0.23403 | 5.4770e-02 | 16.09 % |
| 2 | 0.22213 | 4.9344e-02 | 24.41 % |
| 3 | 0.21477 | 4.6124e-02 | 29.34 % |
| 5 | 0.20538 | 4.2182e-02 | 35.38 % |
| 10 | 0.19164 | 3.6724e-02 | 43.74 % |
| 20 | 0.17825 | 3.1774e-02 | 51.32 % |
| 50 | 0.16314 | 2.6615e-02 | 59.23 % |
| 100 | 0.15397 | 2.3706e-02 | 63.68 % |
| 200 | 0.14704 | 2.1620e-02 | 66.88 % |
| 300 | 0.14383 | 2.0686e-02 | 68.31 % |

Réductions marginales (zéros ajoutés dans l'ordre) et zéro seul, 15 premiers :

| n | T_n | marginale mesurée | prédite (2/|.|²) | mesurée/prédite | zéro seul | rang marginale parmi 300 |
|---|---|---|---|---|---|---|
| 1 | 14.135 | 1.051e-02 | 9.998e-03 | 1.051 | 1.051e-02 | 1 |
| 2 | 21.022 | 5.427e-03 | 4.523e-03 | 1.200 | 5.168e-03 | 2 |
| 3 | 25.011 | 3.219e-03 | 3.196e-03 | 1.007 | 3.368e-03 | 3 |
| 4 | 30.425 | 2.119e-03 | 2.160e-03 | 0.981 | 2.073e-03 | 4 |
| 5 | 32.935 | 1.823e-03 | 1.843e-03 | 0.989 | 2.212e-03 | 5 |
| 6 | 37.586 | 1.538e-03 | 1.415e-03 | 1.086 | 1.438e-03 | 6 |
| 7 | 40.919 | 1.240e-03 | 1.194e-03 | 1.038 | 1.253e-03 | 7 |
| 8 | 43.327 | 1.072e-03 | 1.065e-03 | 1.007 | 1.124e-03 | 8 |
| 9 | 48.005 | 6.716e-04 | 8.678e-04 | 0.774 | 6.716e-04 | 12 |
| 10 | 49.774 | 9.358e-04 | 8.072e-04 | 1.159 | 8.061e-04 | 9 |
| 11 | 52.970 | 7.331e-04 | 7.127e-04 | 1.029 | 6.960e-04 | 10 |
| 12 | 56.446 | 6.867e-04 | 6.277e-04 | 1.094 | 6.374e-04 | 11 |
| 13 | 59.347 | 4.279e-04 | 5.678e-04 | 0.754 | 4.144e-04 | 16 |
| 14 | 60.832 | 5.376e-04 | 5.404e-04 | 0.995 | 4.103e-04 | 13 |
| 15 | 65.113 | 5.018e-04 | 4.717e-04 | 1.064 | 4.344e-04 | 15 |

- Zéro 1 : plus grande marginale ? OUI ; marginale 1 = 1.0506e-02, 2e = 5.4268e-03.
- Suite des marginales strictement décroissante sur 300 ? NON ; nombre d'inversions (marg[n+1] > marg[n], n=1..299) = 138 ; marginales négatives : 0.
- Rangs n des inversions (zéro n+1 raffine plus que n) : [9, 13, 15, 22, 24, 26, 28, 31, 33, 36, 39, 41, 43, 47, 48, 51, 52, 53, 55, 56, 59, 60, 62, 65, 66, 69, 72, 73, 74, 77, 79, 81, 84, 86, 88, 89, 91, 92, 95, 96, 98, 99, 103, 105, 107, 108, 109, 112, 113, 115, 116, 117, 120, 121, 122, 125, 127, 129, 131, 133, 135, 138, 140, 142, 144, 146, 147, 149, 150, 153, 155, 157, 159, 161, 163, 166, 168, 170, 171, 173, 175, 176, 178, 179, 180, 183, 185, 188, 191, 195, 197, 198, 200, 202, 204, 209, 212, 214, 216, 217, 219, 222, 225, 229, 232, 234, 237, 240, 242, 243, 245, 250, 252, 253, 256, 259, 261, 265, 266, 268, 269, 271, 272, 274, 276, 278, 281, 283, 284, 286, 287, 290, 292, 294, 295, 297, 298, 299]
- Marginale mesurée / prédite : médiane 0.998, min 0.520, max 1.614 ; corrélation de Spearman (rang n, marginale) = 0.9812.
- Zéro seul : le plus grand est le zéro 1 (1.0506e-02) ; cinq plus grands rangs : [1, 2, 3, 5, 4] ; Spearman(rang n, réduction seule) = 0.9675 ; réduction seule n=1 : 1.0506e-02, prédite 9.9980e-03 ; inversions de la suite 'zéro seul' : 132.
- Part de V0 expliquée : 1 zéro(s) : 16.09 %, 2 zéro(s) : 24.41 %, 5 zéro(s) : 35.38 %, 10 zéro(s) : 43.74 %, 100 zéro(s) : 63.68 %

4. Sensibilité aux hauteurs (n = 2..300 ; écart = (mesurée - prédite)/prédite ; écarts normalisés par l'espacement moyen 2π/log(T/2π)) :

| écart testé | gap avant | gap après | min des deux |
|---|---|---|---|
| marginale : Pearson | +0.138 | -0.215 | -0.105 |
| marginale : Spearman | +0.108 | -0.218 | -0.116 |
| zéro seul : Pearson | -0.033 | -0.085 | -0.147 |

Terme croisé normalisé entre zéros consécutifs G[n,n+1]/sqrt(G[n,n]G[n+1,n+1]) : moyenne +0.0066, RMS 0.0651, max |.| 0.1753 (zéro n=53) ; Pearson(|croisé|, 1/gap après) = +0.465, Spearman(|croisé|, gap après) = -0.442. Dix premiers : -0.019, +0.029, -0.010, +0.043, -0.018, -0.018, +0.067, -0.009, -0.058, +0.004
Bruit de référence 1/sqrt(M_eff) : la grille couvre L = log(1e5) = 11.51 en u ; croisé attendu pour deux fréquences d'écart Δ ~ sinc(ΔL/2), soit |.| ≲ 2/(ΔL) = 0.174 pour Δ = 1.

## 5. Contrôle par fenêtres (5 fenêtres décadiques, 8000 points uniformes en log x chacune)

### reste brut R0

| fenêtre | V0 | zéro 1 max marginale ? | rang de la marginale du zéro 1 | zéro seul maximal | inversions /299 | part 1 zéro | 5 | 10 | 100 | marginale1/prédite |
|---|---|---|---|---|---|---|---|---|---|---|
| 1e2..1e3 | 4.423e-02 | oui | 1 | 1 | 141 | 20.1 % | 48.6 % | 59.3 % | 85.1 % | 0.89 |
| 1e3..1e4 | 4.820e-02 | oui | 1 | 1 | 146 | 22.6 % | 44.0 % | 54.4 % | 86.7 % | 1.09 |
| 1e4..1e5 | 4.739e-02 | oui | 1 | 1 | 140 | 19.3 % | 48.6 % | 63.1 % | 87.9 % | 0.92 |
| 1e5..1e6 | 4.517e-02 | oui | 1 | 1 | 151 | 24.0 % | 47.2 % | 57.7 % | 85.0 % | 1.08 |
| 1e6..1e7 | 4.627e-02 | oui | 1 | 1 | 145 | 17.5 % | 46.6 % | 57.2 % | 87.4 % | 0.81 |

### reste lissé A

| fenêtre | V0 | zéro 1 max marginale ? | rang de la marginale du zéro 1 | zéro seul maximal | inversions /299 | part 1 zéro | 5 | 10 | 100 | marginale1/prédite |
|---|---|---|---|---|---|---|---|---|---|---|
| 1e2..1e3 | 7.537e-05 | oui | 1 | 1 | 143 | 65.2 % | 94.4 % | 97.9 % | 100.0 % | 0.99 |
| 1e3..1e4 | 7.405e-05 | oui | 1 | 1 | 146 | 70.9 % | 92.9 % | 96.9 % | 100.0 % | 1.06 |
| 1e4..1e5 | 7.374e-05 | oui | 1 | 1 | 138 | 61.3 % | 92.8 % | 97.9 % | 100.0 % | 0.91 |
| 1e5..1e6 | 7.683e-05 | oui | 1 | 1 | 149 | 72.6 % | 94.0 % | 97.5 % | 100.0 % | 1.13 |
| 1e6..1e7 | 7.124e-05 | oui | 1 | 1 | 144 | 61.1 % | 93.5 % | 97.3 % | 100.0 % | 0.88 |

### pi corrigé des puissances (pi + log 2 - sum mu(n)/n li(x^(1/n)), approx.)

| fenêtre | V0 | zéro 1 max marginale ? | rang de la marginale du zéro 1 | zéro seul maximal | inversions /299 | part 1 zéro | 5 | 10 | 100 | marginale1/prédite |
|---|---|---|---|---|---|---|---|---|---|---|
| 1e2..1e3 | 1.185e-01 | oui | 1 | 1 | 144 | 9.5 % | 22.6 % | 26.8 % | 36.6 % | 1.13 |
| 1e3..1e4 | 6.571e-02 | oui | 1 | 1 | 146 | 18.8 % | 34.0 % | 43.0 % | 66.3 % | 1.24 |
| 1e4..1e5 | 5.012e-02 | oui | 1 | 1 | 143 | 20.3 % | 46.6 % | 60.5 % | 83.9 % | 1.02 |
| 1e5..1e6 | 4.519e-02 | oui | 1 | 1 | 154 | 23.3 % | 46.8 % | 56.8 % | 84.0 % | 1.05 |
| 1e6..1e7 | 4.667e-02 | oui | 1 | 1 | 145 | 17.3 % | 46.5 % | 57.1 % | 87.3 % | 0.81 |

## LIMITES
- Grille finie (40000 points en log x ; 8000 par fenêtre) : les 'variances' sont des moyennes sur cette grille, uniformes en log x (pas en x) ; les orthogonalités entre zéros ne valent qu'approximativement car L = log(1e5) ≈ 11,5 est fini, donc les croisés ne sont pas nuls (résolution en fréquence 2π/L ≈ 0,55, supérieure à bien des écarts entre zéros consécutifs). Dans une fenêtre décadique (L = 2,3) la résolution est 2,7 : les zéros voisins sont indiscernables.
- Troncature : les 'résidus après N zéros' contiennent tous les zéros au-delà de N (jusqu'à l'infini), donc la variance finale V300 n'est pas du bruit mais les 4700+ zéros restants ; c'est ce qui rend les marginales mesurées différentes de 2/|ρ|² (termes croisés avec la queue). Données : 5000 zéros seulement, utilisés seulement dans la vérification du fond.
- Reste brut : psi est une fonction à sauts ; la formule explicite converge lentement (en 1/T) autour des sauts, ses sommes partielles à 300 zéros sont donc mal résolues près de chaque entier de la grille ; la grille générique évite les entiers mais le bruit de saut contribue à V0.
- Reste lissé : le fond exact (x/2 - log 2π + ζ'/ζ(-1)/x - somme triviale à 5 termes) est vérifié numériquement (section 0) ; son erreur résiduelle est donnée là, pas supposée nulle.
- π : version APPROCHÉE. Cible = π(x) + log 2 - Σ_{n<=40} μ(n)/n li(x^(1/n)) (Riemann sans les zéros), comparée à -Σ_ρ li(x^ρ) approché par -2Re(x^ρ/(ρ log x)) (termes en 1/(ρ log x)² omis) ; les termes de zéros des puissances n>=2 (ordre x^(1/4)) et l'intégrale -∫ dt/(t(t²-1)log t) ne sont pas soustraits. Normalisation √x/log x. Un premier essai avec le seul terme -li(√x)/2 (sans les n>=3) donnait V0 = 0,197 (≈ 4 fois la prédiction) : l'écart venait des puissances omises ; la version finale les inclut.
- Les corrélations de la partie 4 portent sur 299 points sur la grille donnée, sans test de signification autre que l'ordre de grandeur 1/sqrt(299) ≈ 0,058 ; l'écart relatif utilisé dépend du bruit des termes croisés avec la queue, non séparé ici.
- Rien ici n'est une borne ni une preuve ; ce sont des mesures sur x ≤ 1e7 pour 300 zéros.
Durée d'exécution : 5.8 s.
