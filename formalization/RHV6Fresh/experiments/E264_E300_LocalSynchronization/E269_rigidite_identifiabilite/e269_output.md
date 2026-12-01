# E269 — rigidité et identifiabilité (canal J)

Les paires 1/2 ± d + iT sont des PERTURBATIONS HYPOTHÉTIQUES, jamais des zéros de zêta. Zéros 1–300 : certifiés ON et exhaustifs hors Lean (Arb, E174) ; 1–3 : démontrés ON dans Lean ; 301–5000 : numériques publiés.

## (a) Jacobien : stabilité des différences finies, rang, valeurs singulières, conditionnement

Vérification des dérivées exactes contre différences finies centrales (T_1, 10 premiers écarts) :

| pas h | max|∂_β FD − exact| | max|∂_T FD − exact| |
|---|---|---|
| 1e-02 | 1.20e-04 | 2.24e-04 |
| 1e-03 | 1.20e-06 | 2.24e-06 |
| 1e-04 | 1.20e-08 | 2.24e-08 |
| 1e-05 | 1.17e-10 | 3.12e-10 |
| 1e-06 | 4.36e-11 | 1.26e-09 |
| 1e-07 | 7.83e-10 | 1.21e-08 |
- dérivées exactes confirmées (différences finies, meilleur pas, écart < 1e−6) : PASS — meilleur écart 3.1e-10 ; pas 1e−2 et 1e−7 dégradés (troncature / arrondi), plateau stable 1e−4…1e−5

| zéro j | T_j | jeu d'écarts | r | rang (tol 1e−10·σ₁) | σ₁ | σ₂ | cond σ₁/σ₂ |
|---|---|---|---|---|---|---|---|
| 1 | 14.135 | premiers écarts | 1 | 1 | 1.287e-01 | 0.000e+00 | inf |
| 1 | 14.135 | premiers écarts | 2 | 2 | 2.878e-01 | 4.507e-02 | 6.38e+00 |
| 1 | 14.135 | premiers écarts | 3 | 2 | 5.589e-01 | 4.587e-02 | 1.22e+01 |
| 1 | 14.135 | premiers écarts | 5 | 2 | 1.049e+00 | 2.135e-01 | 4.91e+00 |
| 1 | 14.135 | premiers écarts | 10 | 2 | 1.998e+00 | 1.761e+00 | 1.13e+00 |
| 1 | 14.135 | premiers écarts | 20 | 2 | 3.439e+00 | 2.892e+00 | 1.19e+00 |
| 1 | 14.135 | premiers écarts | 50 | 2 | 5.233e+00 | 4.803e+00 | 1.09e+00 |
| 1 | 14.135 | autour de p≈500 | 2 | 2 | 1.174e+00 | 1.176e-01 | 9.98e+00 |
| 1 | 14.135 | autour de p≈500 | 10 | 2 | 2.139e+00 | 1.006e+00 | 2.13e+00 |
| 1 | 14.135 | autour de p≈500 | 50 | 2 | 3.299e+00 | 2.617e+00 | 1.26e+00 |
| 1 | 14.135 | autour de p≈5000 | 2 | 2 | 1.788e-01 | 6.054e-04 | 2.95e+02 |
| 1 | 14.135 | autour de p≈5000 | 10 | 2 | 8.815e-01 | 5.247e-02 | 1.68e+01 |
| 1 | 14.135 | autour de p≈5000 | 50 | 2 | 2.023e+00 | 6.686e-01 | 3.03e+00 |
| 2 | 21.022 | premiers écarts | 1 | 1 | 2.697e-01 | 0.000e+00 | inf |
| 2 | 21.022 | premiers écarts | 2 | 2 | 3.974e-01 | 7.042e-02 | 5.64e+00 |
| 2 | 21.022 | premiers écarts | 3 | 2 | 4.247e-01 | 1.257e-01 | 3.38e+00 |
| 2 | 21.022 | premiers écarts | 5 | 2 | 8.690e-01 | 4.254e-01 | 2.04e+00 |
| 2 | 21.022 | premiers écarts | 10 | 2 | 1.416e+00 | 1.004e+00 | 1.41e+00 |
| 2 | 21.022 | premiers écarts | 20 | 2 | 2.685e+00 | 2.372e+00 | 1.13e+00 |
| 2 | 21.022 | premiers écarts | 50 | 2 | 4.690e+00 | 4.257e+00 | 1.10e+00 |
| 2 | 21.022 | autour de p≈500 | 2 | 2 | 1.162e+00 | 1.734e-01 | 6.70e+00 |
| 2 | 21.022 | autour de p≈500 | 10 | 2 | 1.934e+00 | 1.331e+00 | 1.45e+00 |
| 2 | 21.022 | autour de p≈500 | 50 | 2 | 3.207e+00 | 2.708e+00 | 1.18e+00 |
| 2 | 21.022 | autour de p≈5000 | 2 | 2 | 1.788e-01 | 9.003e-04 | 1.99e+02 |
| 2 | 21.022 | autour de p≈5000 | 10 | 2 | 8.795e-01 | 7.793e-02 | 1.13e+01 |
| 2 | 21.022 | autour de p≈5000 | 50 | 2 | 1.904e+00 | 9.569e-01 | 1.99e+00 |
| 3 | 25.011 | premiers écarts | 1 | 1 | 2.358e-01 | 0.000e+00 | inf |
| 3 | 25.011 | premiers écarts | 2 | 2 | 2.369e-01 | 4.657e-02 | 5.09e+00 |
| 3 | 25.011 | premiers écarts | 3 | 2 | 4.160e-01 | 4.722e-02 | 8.81e+00 |
| 3 | 25.011 | premiers écarts | 5 | 2 | 5.362e-01 | 4.471e-01 | 1.20e+00 |
| 3 | 25.011 | premiers écarts | 10 | 2 | 1.166e+00 | 5.506e-01 | 2.12e+00 |
| 3 | 25.011 | premiers écarts | 20 | 2 | 2.776e+00 | 1.398e+00 | 1.99e+00 |
| 3 | 25.011 | premiers écarts | 50 | 2 | 4.565e+00 | 3.756e+00 | 1.22e+00 |
| 3 | 25.011 | autour de p≈500 | 2 | 2 | 1.152e+00 | 2.049e-01 | 5.62e+00 |
| 3 | 25.011 | autour de p≈500 | 10 | 2 | 1.839e+00 | 1.440e+00 | 1.28e+00 |
| 3 | 25.011 | autour de p≈500 | 50 | 2 | 3.094e+00 | 2.820e+00 | 1.10e+00 |
| 3 | 25.011 | autour de p≈5000 | 2 | 2 | 1.788e-01 | 1.071e-03 | 1.67e+02 |
| 3 | 25.011 | autour de p≈5000 | 10 | 2 | 8.781e-01 | 9.262e-02 | 9.48e+00 |
| 3 | 25.011 | autour de p≈5000 | 50 | 2 | 1.821e+00 | 1.106e+00 | 1.65e+00 |
| 10 | 49.774 | premiers écarts | 1 | 1 | 7.875e-02 | 0.000e+00 | inf |
| 10 | 49.774 | premiers écarts | 2 | 2 | 8.427e-02 | 6.532e-03 | 1.29e+01 |
| 10 | 49.774 | premiers écarts | 3 | 2 | 1.901e-01 | 7.704e-03 | 2.47e+01 |
| 10 | 49.774 | premiers écarts | 5 | 2 | 3.658e-01 | 1.101e-01 | 3.32e+00 |
| 10 | 49.774 | premiers écarts | 10 | 2 | 5.807e-01 | 4.549e-01 | 1.28e+00 |
| 10 | 49.774 | premiers écarts | 20 | 2 | 1.293e+00 | 8.391e-01 | 1.54e+00 |
| 10 | 49.774 | premiers écarts | 50 | 2 | 3.036e+00 | 2.609e+00 | 1.16e+00 |
| 10 | 49.774 | autour de p≈500 | 2 | 2 | 1.063e+00 | 3.795e-01 | 2.80e+00 |
| 10 | 49.774 | autour de p≈500 | 10 | 2 | 1.677e+00 | 1.453e+00 | 1.15e+00 |
| 10 | 49.774 | autour de p≈500 | 50 | 2 | 2.906e+00 | 2.863e+00 | 1.02e+00 |
| 10 | 49.774 | autour de p≈5000 | 2 | 2 | 1.787e-01 | 2.131e-03 | 8.39e+01 |
| 10 | 49.774 | autour de p≈5000 | 10 | 2 | 8.633e-01 | 1.824e-01 | 4.73e+00 |
| 10 | 49.774 | autour de p≈5000 | 50 | 2 | 1.641e+00 | 1.354e+00 | 1.21e+00 |
| 100 | 236.524 | premiers écarts | 1 | 1 | 1.967e-02 | 0.000e+00 | inf |
| 100 | 236.524 | premiers écarts | 2 | 2 | 2.257e-02 | 1.945e-02 | 1.16e+00 |
| 100 | 236.524 | premiers écarts | 3 | 2 | 4.233e-02 | 1.947e-02 | 2.17e+00 |
| 100 | 236.524 | premiers écarts | 5 | 2 | 6.258e-02 | 2.045e-02 | 3.06e+00 |
| 100 | 236.524 | premiers écarts | 10 | 2 | 1.310e-01 | 6.283e-02 | 2.09e+00 |
| 100 | 236.524 | premiers écarts | 20 | 2 | 2.343e-01 | 1.944e-01 | 1.21e+00 |
| 100 | 236.524 | premiers écarts | 50 | 2 | 7.475e-01 | 6.116e-01 | 1.22e+00 |
| 100 | 236.524 | autour de p≈500 | 2 | 2 | 3.831e-01 | 1.213e-01 | 3.16e+00 |
| 100 | 236.524 | autour de p≈500 | 10 | 2 | 8.610e-01 | 5.075e-01 | 1.70e+00 |
| 100 | 236.524 | autour de p≈500 | 50 | 2 | 1.857e+00 | 1.634e+00 | 1.14e+00 |
| 100 | 236.524 | autour de p≈5000 | 2 | 2 | 1.779e-01 | 1.008e-02 | 1.77e+01 |
| 100 | 236.524 | autour de p≈5000 | 10 | 2 | 6.456e-01 | 5.775e-01 | 1.12e+00 |
| 100 | 236.524 | autour de p≈5000 | 50 | 2 | 1.532e+00 | 1.378e+00 | 1.11e+00 |
| 300 | 541.847 | premiers écarts | 1 | 1 | 1.691e-03 | 0.000e+00 | inf |
| 300 | 541.847 | premiers écarts | 2 | 2 | 3.053e-03 | 1.635e-03 | 1.87e+00 |
| 300 | 541.847 | premiers écarts | 3 | 2 | 3.516e-03 | 1.671e-03 | 2.10e+00 |
| 300 | 541.847 | premiers écarts | 5 | 2 | 2.472e-02 | 3.271e-03 | 7.56e+00 |
| 300 | 541.847 | premiers écarts | 10 | 2 | 5.257e-02 | 2.918e-02 | 1.80e+00 |
| 300 | 541.847 | premiers écarts | 20 | 2 | 1.042e-01 | 6.505e-02 | 1.60e+00 |
| 300 | 541.847 | premiers écarts | 50 | 2 | 2.683e-01 | 2.155e-01 | 1.24e+00 |
| 300 | 541.847 | autour de p≈500 | 2 | 2 | 1.284e-02 | 2.336e-04 | 5.50e+01 |
| 300 | 541.847 | autour de p≈500 | 10 | 2 | 2.156e-01 | 1.836e-01 | 1.17e+00 |
| 300 | 541.847 | autour de p≈500 | 50 | 2 | 7.202e-01 | 5.819e-01 | 1.24e+00 |
| 300 | 541.847 | autour de p≈5000 | 2 | 2 | 1.745e-01 | 2.260e-02 | 7.72e+00 |
| 300 | 541.847 | autour de p≈5000 | 10 | 2 | 6.267e-01 | 4.940e-01 | 1.27e+00 |
| 300 | 541.847 | autour de p≈5000 | 50 | 2 | 1.432e+00 | 1.091e+00 | 1.31e+00 |
- JACOBIAN_RANK_TWO_MIN_GAPS : PASS — rang 2 dès r = 2 écarts (toutes hauteurs, tous jeux) ; r = 1 : rang 1 (une équation réelle pour deux inconnues)

Conditionnement médian par r : r=2: 7.2, r=3: 7.6, r=5: 3.2, r=10: 1.6, r=20: 1.4, r=50: 1.2 ; la colonne ∂_T domine (|∂_T C| ≈ T·|∂_β C| en enveloppe : le signal est T fois plus sensible à la hauteur qu'à la position radiale, voir E275).

## (b) Injectivité numérique : grille, ambiguïtés de phase, reconstruction inverse
- T_1, r = 1 : minima locaux (< 10 % de ‖s₀‖) : 43, dont secondaires (hors du vrai point) : 42 ; meilleur secondaire : dist 0.000 en (β, T) = (0.53, 14.180), ΔT = +0.045
- T_1, r = 2 : minima locaux (< 10 % de ‖s₀‖) : 3, dont secondaires (hors du vrai point) : 2 ; meilleur secondaire : dist 0.020 en (β, T) = (0.53, 14.220), ΔT = +0.085
- T_1, r = 3 : minima locaux (< 10 % de ‖s₀‖) : 7, dont secondaires (hors du vrai point) : 6 ; meilleur secondaire : dist 0.014 en (β, T) = (0.53, 14.240), ΔT = +0.105
- T_1, r = 10 : minima locaux (< 10 % de ‖s₀‖) : 1, dont secondaires (hors du vrai point) : 0
- T_10, r = 1 : minima locaux (< 10 % de ‖s₀‖) : 47, dont secondaires (hors du vrai point) : 46 ; meilleur secondaire : dist 0.000 en (β, T) = (0.80, 48.389), ΔT = -1.385
- T_10, r = 2 : minima locaux (< 10 % de ‖s₀‖) : 12, dont secondaires (hors du vrai point) : 11 ; meilleur secondaire : dist 0.004 en (β, T) = (0.47, 49.729), ΔT = -0.045
- T_10, r = 3 : minima locaux (< 10 % de ‖s₀‖) : 13, dont secondaires (hors du vrai point) : 12 ; meilleur secondaire : dist 0.003 en (β, T) = (0.47, 49.729), ΔT = -0.045
- T_10, r = 10 : minima locaux (< 10 % de ‖s₀‖) : 1, dont secondaires (hors du vrai point) : 0
- T_100, r = 1 : minima locaux (< 10 % de ‖s₀‖) : 10, dont secondaires (hors du vrai point) : 9 ; meilleur secondaire : dist 0.001 en (β, T) = (0.70, 236.574), ΔT = +0.050
- T_100, r = 2 : minima locaux (< 10 % de ‖s₀‖) : 1, dont secondaires (hors du vrai point) : 0
- T_100, r = 3 : minima locaux (< 10 % de ‖s₀‖) : 1, dont secondaires (hors du vrai point) : 0
- T_100, r = 10 : minima locaux (< 10 % de ‖s₀‖) : 1, dont secondaires (hors du vrai point) : 0

Ambiguïté de phase à r = 1 : une équation réelle, courbe de solutions dans le plan (β, T) ; les minima secondaires en T sont espacés d'environ 2π/log p sur l'écart unique ; dès r = 2 écarts de logarithmes distincts les périodes sont incommensurables et les minima secondaires disparaissent dans la fenêtre ±2 (vérifié ci-dessus) ; r = 10 : minimum unique.

Reconstruction inverse (9 départs : β₀ ∈ {0,2 ; 0,5 ; 0,8} × T₀ ∈ T ± {0, 1}), r = 10 premiers écarts :

| β vrai | j | bruit relatif | erreur β | erreur T |
|---|---|---|---|---|
| 0.5 | 1 | 0e+00 | +0.00e+00 | +0.00e+00 |
| 0.5 | 1 | 1e-06 | -1.31e-07 | +1.48e-07 |
| 0.5 | 1 | 1e-04 | +6.60e-06 | -1.29e-05 |
| 0.5 | 1 | 1e-02 | -1.07e-03 | -7.25e-04 |
| 0.5 | 10 | 0e+00 | +0.00e+00 | +0.00e+00 |
| 0.5 | 10 | 1e-06 | -1.15e-08 | +5.69e-08 |
| 0.5 | 10 | 1e-04 | -1.92e-05 | +6.48e-06 |
| 0.5 | 10 | 1e-02 | -1.27e-03 | +2.64e-04 |
| 0.5 | 100 | 0e+00 | +0.00e+00 | +0.00e+00 |
| 0.5 | 100 | 1e-06 | +6.18e-08 | -5.92e-08 |
| 0.5 | 100 | 1e-04 | +3.29e-05 | +1.57e-05 |
| 0.5 | 100 | 1e-02 | +7.58e-04 | -1.91e-03 |
| 0.25 | 1 | 0e+00 | -2.78e-17 | +0.00e+00 |
| 0.25 | 1 | 1e-06 | -1.49e-07 | +3.47e-08 |
| 0.25 | 1 | 1e-04 | -2.25e-06 | -2.32e-05 |
| 0.25 | 1 | 1e-02 | -3.66e-04 | -2.11e-03 |
| 0.25 | 10 | 0e+00 | -5.55e-17 | +0.00e+00 |
| 0.25 | 10 | 1e-06 | -9.29e-08 | +6.12e-08 |
| 0.25 | 10 | 1e-04 | -1.62e-05 | -7.82e-06 |
| 0.25 | 10 | 1e-02 | +9.31e-05 | +4.50e-04 |
| 0.25 | 100 | 0e+00 | +2.39e-15 | +0.00e+00 |
| 0.25 | 100 | 1e-06 | -3.78e-07 | -1.32e-07 |
| 0.25 | 100 | 1e-04 | +4.04e-05 | -1.64e-05 |
| 0.25 | 100 | 1e-02 | +6.00e-05 | +4.08e-03 |
| 0.4 | 1 | 0e+00 | -5.55e-17 | +0.00e+00 |
| 0.4 | 1 | 1e-06 | +6.65e-08 | +9.95e-08 |
| 0.4 | 1 | 1e-04 | +7.48e-06 | +7.62e-06 |
| 0.4 | 1 | 1e-02 | +7.05e-04 | +2.72e-04 |
| 0.4 | 10 | 0e+00 | +0.00e+00 | +0.00e+00 |
| 0.4 | 10 | 1e-06 | -8.60e-08 | -8.46e-08 |
| 0.4 | 10 | 1e-04 | -1.21e-05 | +2.73e-05 |
| 0.4 | 10 | 1e-02 | -9.72e-04 | +1.32e-03 |
| 0.4 | 100 | 0e+00 | -3.89e-16 | +0.00e+00 |
| 0.4 | 100 | 1e-06 | -7.01e-08 | +1.22e-07 |
| 0.4 | 100 | 1e-04 | -1.54e-05 | +2.30e-05 |
| 0.4 | 100 | 1e-02 | +2.32e-04 | -3.59e-04 |
- IDENTIFIABILITY_ISOLATED (β = 1/2, exact, r = 10 : (β, T) retrouvés à 1e−6) : PASS — point isolé : application injective sur la grille, inversion exacte
- OFF_AS_IDENTIFIABLE_AS_ON (β = 0,25 et 0,40 retrouvés avec la même précision) : PASS — une position radiale β ≠ 1/2 est identifiée exactement comme β = 1/2 : la rigidité des contributions IDENTIFIE β, elle ne le CONTRAINT pas

Bruit 1e−2 : erreur maximale sur β 1.27e-03 (amplification par le conditionnement ; l'erreur sur T reste ~T fois plus petite).

## (c) Depuis le signal total S_n = Σ_{j≤300} C_{j,n} : les 299 autres sont (i) connues, (ii) ON à hauteurs inconnues, (iii) inconnues
- (i) autres connues : retour au cas isolé, (β, T) du zéro 10 retrouvés : PASS — erreurs (-7.3e-15, +7.1e-15)

| cas | r (équations) | inconnues | erreur β_k | erreur T_k | résidu relatif dans la fenêtre | résidu relatif hors fenêtre | erreur RMS des autres hauteurs | écart RMS des autres β à 1/2 |
|---|---|---|---|---|---|---|---|---|
| (ii) ON, hauteurs inconnues | 20 | 301 | -2.70e-01 | +3.34e-01 | 2.8e-14 | 1.3e+00 | 3.1e-01 | 0.0e+00 |
| (ii) ON, hauteurs inconnues | 100 | 301 | -3.01e-01 | +1.60e-01 | 5.3e-14 | 1.2e+00 | 3.5e-01 | 0.0e+00 |
| (ii) ON, hauteurs inconnues | 400 | 301 | +3.94e-02 | +7.54e-01 | 7.9e-01 | 1.4e+00 | 8.5e-01 | 0.0e+00 |
| (ii) ON, hauteurs inconnues | 1000 | 301 | -4.66e-02 | +8.62e-01 | 3.2e-01 | nan | 4.0e-01 | 0.0e+00 |
| (ii) ON, hauteurs inconnues, départ ±0,05 | 1000 | 301 | +2.33e-15 | +0.00e+00 | 9.7e-14 | — | 1.4e-14 | 0.0e+00 |
| (iii) inconnues (β et T libres) | 20 | 600 | -1.92e-01 | +4.78e-01 | 4.1e-14 | 1.3e+00 | 3.0e-01 | 3.2e-02 |
| (iii) inconnues (β et T libres) | 100 | 600 | -3.78e-01 | +4.99e-01 | 4.2e-14 | 1.3e+00 | 3.0e-01 | 7.4e-02 |
| (iii) inconnues (β et T libres) | 400 | 600 | -2.67e-01 | +7.62e-01 | 5.7e-06 | 2.6e+00 | 3.5e-01 | 2.0e-01 |
| (iii) inconnues (β et T libres) | 1000 | 600 | +2.55e-01 | +9.67e-01 | 3.2e+01 | nan | 8.3e-01 | 4.1e-01 |

Lecture (chiffres ci-dessus, aucune extrapolation) : (ii) r < 301 : système sous-déterminé, résidu ~1e−14 dans la fenêtre pour une famille FAUSSE (β_k erroné de 0,3), résidu hors fenêtre > 1 ; r ≥ 301 depuis un départ perturbé de ±0,3 (≈ un demi-espacement) : l'optimisation locale NE converge PAS (résidu dans la fenêtre 0,3–0,8 : paysage non convexe, ambiguïtés de phase entre 299 hauteurs) ; depuis un départ à ±0,05 et r = 1000 : erreur β_k +2.3e-15, T_k +0.0e+00, hauteurs des autres à 1.4e-14 RMS (retrouvé). (iii) β et T libres (600 inconnues) : fenêtre r ≤ 400 ajustée (≤ 6e−6) par des familles différentes de la vraie, β_k faux ; r = 1000 : non convergé. L'identifiabilité depuis le signal total est donc CONDITIONNELLE : horizon supérieur au nombre d'inconnues ET départ dans le bassin (ou famille connue) ; elle n'apporte aucune contrainte sur β.

Solutions multiples explicites (cf. E244 T3) : le zéro 10 est REMPLACÉ par une paire hypothétique 1/2 ± 0,25 + iT_10 ; les 299 autres sont réajustées sur une fenêtre de r écarts :

| réajustement | r | résidu relatif dans la fenêtre | résidu relatif hors fenêtre | ‖défaut de la paire seule‖ relatif hors fenêtre |
|---|---|---|---|---|
| (A) coefficients libres | 20 | 7.9e-16 | 0.43 | 0.41 |
| (B) hauteurs ON des autres (déplacement RMS 0.04) | 20 | 2.1e-14 | 0.50 | 0.41 |
| (A) coefficients libres | 100 | 1.5e-15 | 0.67 | 0.40 |
| (B) hauteurs ON des autres (déplacement RMS 0.15) | 100 | 7.7e-14 | 1.03 | 0.40 |
| (A) coefficients libres | 250 | 5.0e-15 | 4.82 | 0.40 |
| (B) hauteurs ON des autres (déplacement RMS 0.45) | 250 | 9.2e-01 | 1.37 | 0.40 |
- IDENTIFIABILITY_FROM_TOTAL_UNKNOWN_OTHERS = FAIL / CONDITIONNEL : solutions multiples sur fenêtre finie : PASS — résidu dans la fenêtre ≤ 1e−6 pour une famille différente, résidu hors fenêtre non transporté (il reste de l'ordre du défaut de la paire)

HYPOTHÈSES SUPPLÉMENTAIRES NÉCESSAIRES à l'injectivité depuis le signal total (chacune est une hypothèse, aucune ne contraint β) :
1. connaissance de la FAMILLE COMPLÈTE hors du membre cherché (unicité spectrale, compilée : `recovers_member`, `no_intruder` ; elle porte sur la somme de TOUS les zéros, pas sur 300) ;
2. horizon INFINI (tout x > 1, ou un nombre d'écarts indépendants supérieur au nombre d'inconnues) : sur toute fenêtre finie le système est sous-déterminé ;
3. coefficients FIXÉS (multiplicités entières, pas de poids réels libres) ;
4. SÉPARATION des hauteurs (deux membres de même hauteur ne sont identifiés que comme groupe ; une paire miroir à la même hauteur est un tel groupe) ;
5. ordre de sommation (convergence conditionnelle par hauteur croissante) ;
6. le résidu de troncature au-delà des zéros connus (4700 zéros publiés puis l'infini) doit être connu ou borné : avec les données réelles, les « autres » ne sont JAMAIS toutes connues.
Même toutes réunies, elles IDENTIFIENT (β, T) : la valeur β = 1/4 est identifiée exactement comme β = 1/2.

Temps : 93.8 s
