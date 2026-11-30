# E270 — contacts et contributions (zéros 1–20, canal J)

Les paires 1/2 ± d + iT sont des PERTURBATIONS HYPOTHÉTIQUES, jamais des zéros de zêta. Zéros 1–300 : certifiés ON et exhaustifs hors Lean (Arb, E174) ; 1–3 : démontrés ON dans Lean ; 301–5000 : numériques publiés.

## 0. Formule exacte de l'auteur : C(a,b) = −2 ∫_a^b t^{β−1} cos(T log t)/log t dt
Densité locale D(x) = −2 x^{β−1} cos(T log x)/log x ; dC/dx = D(x) ; signe de D = −signe de cos(T log x) ; zéros de la densité x_k = exp((π/2 + kπ)/T), INDÉPENDANTS de β. Aucune oscillation harmonique à amplitude fixe n'est substituée : la densité porte l'enveloppe x^{β−1}/log x.
- EXACT_INTEGRAL_EQUALS_EI : −2∫_a^b t^{β−1}cos(T log t)/log t dt = −2Re[Ei(ρ log b) − Ei(ρ log a)] sur 22 cellules (β ∈ {0,1…0,9}, T_1…T_300) : PASS — écart max 6.70e-14
- DENSITY_SIGN_CHANGES_BETA_INDEPENDENT : racines de D(x) pour β = 0,25 / 0,5 / 0,75 = exp((π/2+kπ)/T) (T_1, k = 5…39) : PASS — écart log max 2.0e-15
| j | T_j | contacts dans [2, 7927] | écarts avec ≥1 contact | écarts avec ≥2 | signe = −cos(T log m) (tous) | (résolus T·g/p<0,5) | err. rel. médiane point milieu (résolus) | variante 1/ρ | max |C|√p log p/g | max |C|/enveloppe | zéros X_k de b | médiane log(X_k/C_k) | π/(2T) | arctan(1/(2T))/T |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.13 | 37 | 33 | 4 | 0.998 | 1 | 3.551e-05 | 0.9988 | 1.999 | 1 | 37 | 0.1122 | 0.1111 | 0.002502 |
| 2 | 21.02 | 55 | 46 | 6 | 0.996 | 1 | 7.684e-05 | 1.005 | 1.999 | 1 | 56 | 0.07519 | 0.07472 | 0.001131 |
| 3 | 25.01 | 65 | 51 | 8 | 0.996 | 1 | 0.0001019 | 1 | 2 | 1 | 66 | 0.06314 | 0.0628 | 0.0007992 |
| 4 | 30.42 | 80 | 62 | 9 | 0.996 | 1 | 0.0001444 | 1.003 | 1.999 | 1 | 80 | 0.05185 | 0.05163 | 0.0005401 |
| 5 | 32.94 | 87 | 66 | 10 | 0.997 | 1 | 0.000168 | 1.002 | 2 | 1 | 87 | 0.04788 | 0.04769 | 0.0004609 |
| 6 | 37.59 | 99 | 74 | 10 | 0.994 | 0.9989 | 0.0002098 | 1.001 | 2 | 1 | 99 | 0.04194 | 0.04179 | 0.0003539 |
| 7 | 40.92 | 108 | 79 | 11 | 0.994 | 1 | 0.000239 | 1.002 | 2 | 1 | 107 | 0.03851 | 0.03839 | 0.0002986 |
| 8 | 43.33 | 114 | 83 | 12 | 0.991 | 1 | 0.0002698 | 1.003 | 2 | 1 | 114 | 0.03636 | 0.03625 | 0.0002663 |
| 9 | 48.01 | 126 | 89 | 14 | 0.993 | 1 | 0.0003052 | 1.002 | 2 | 1 | 127 | 0.03281 | 0.03272 | 0.000217 |
| 10 | 49.77 | 131 | 91 | 15 | 0.993 | 1 | 0.0003379 | 1 | 2 | 0.9999 | 132 | 0.03164 | 0.03156 | 0.0002018 |
| 11 | 52.97 | 139 | 94 | 17 | 0.993 | 1 | 0.0003649 | 1.001 | 1.999 | 0.9998 | 140 | 0.02973 | 0.02965 | 0.0001782 |
| 12 | 56.45 | 149 | 100 | 17 | 0.993 | 1 | 0.000394 | 1.002 | 2 | 1 | 149 | 0.02789 | 0.02783 | 0.0001569 |
| 13 | 59.35 | 157 | 103 | 19 | 0.991 | 1 | 0.0004364 | 1.001 | 2 | 0.9999 | 156 | 0.02653 | 0.02647 | 0.000142 |
| 14 | 60.83 | 161 | 106 | 19 | 0.991 | 1 | 0.0004478 | 1.002 | 2 | 0.9999 | 160 | 0.02588 | 0.02582 | 0.0001351 |
| 15 | 65.11 | 172 | 112 | 19 | 0.99 | 1 | 0.0004997 | 1.001 | 2 | 0.9999 | 172 | 0.02417 | 0.02412 | 0.0001179 |
| 16 | 67.08 | 177 | 116 | 19 | 0.991 | 1 | 0.0005156 | 1.001 | 2 | 1 | 177 | 0.02346 | 0.02342 | 0.0001111 |
| 17 | 69.55 | 184 | 119 | 20 | 0.989 | 1 | 0.0005707 | 1.002 | 2 | 0.9999 | 183 | 0.02263 | 0.02259 | 0.0001034 |
| 18 | 72.07 | 190 | 119 | 23 | 0.988 | 1 | 0.0005812 | 1.002 | 2 | 0.9999 | 190 | 0.02184 | 0.0218 | 9.627e-05 |
| 19 | 75.7 | 199 | 124 | 25 | 0.989 | 1 | 0.0006377 | 1 | 2 | 0.9999 | 200 | 0.02079 | 0.02075 | 8.724e-05 |
| 20 | 77.14 | 203 | 126 | 23 | 0.99 | 1 | 0.0006613 | 1 | 2 | 0.9999 | 203 | 0.0204 | 0.02036 | 8.401e-05 |

### Trois familles de points distinctes (par zéro) : x_k zéros de la densité (β-indépendants), C_k contacts de phase, X_k croisements de li

| j | #x_k | #C_k | #X_k | log(C_k/x_k) identité −arctan(β/T)/T : écart max | valeur −arctan(1/(2T))/T | log(X_k/x_k) médiane | σ | séparation log min x_k–C_k | x_k–X_k | C_k–X_k |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 37 | 37 | 37 | 1.1e-15 | -2.502e-03 | +0.1097 | 1.1e-03 | 2.50e-03 | 1.08e-01 | 1.06e-01 |
| 2 | 55 | 55 | 56 | 2.6e-15 | -1.131e-03 | +0.0740 | 5.0e-04 | 1.13e-03 | 7.29e-02 | 7.17e-02 |
| 3 | 65 | 65 | 66 | 2.6e-15 | -7.992e-04 | +0.0623 | 3.6e-04 | 7.99e-04 | 6.15e-02 | 6.07e-02 |
| 4 | 80 | 80 | 80 | 2.7e-15 | -5.401e-04 | +0.0513 | 2.5e-04 | 5.40e-04 | 5.07e-02 | 5.01e-02 |
| 5 | 87 | 87 | 87 | 2.1e-15 | -4.609e-04 | +0.0474 | 2.3e-04 | 4.61e-04 | 4.70e-02 | 4.65e-02 |
| 6 | 99 | 99 | 99 | 3.1e-15 | -3.539e-04 | +0.0416 | 1.8e-04 | 3.54e-04 | 4.12e-02 | 4.09e-02 |
| 7 | 108 | 108 | 107 | 1.1e-15 | -2.986e-04 | +0.0382 | 1.5e-04 | 2.99e-04 | 3.79e-02 | 3.76e-02 |
| 8 | 114 | 114 | 114 | 1.6e-15 | -2.663e-04 | +0.0361 | 1.3e-04 | 2.66e-04 | 3.58e-02 | 3.55e-02 |
| 9 | 126 | 126 | 127 | 1.6e-15 | -2.170e-04 | +0.0326 | 1.0e-04 | 2.17e-04 | 3.23e-02 | 3.21e-02 |
| 10 | 131 | 131 | 132 | 1.8e-15 | -2.018e-04 | +0.0314 | 9.9e-05 | 2.02e-04 | 3.12e-02 | 3.10e-02 |
| 11 | 139 | 139 | 140 | 2.2e-15 | -1.782e-04 | +0.0295 | 8.6e-05 | 1.78e-04 | 2.93e-02 | 2.92e-02 |
| 12 | 149 | 149 | 149 | 2.6e-15 | -1.569e-04 | +0.0277 | 8.0e-05 | 1.57e-04 | 2.76e-02 | 2.74e-02 |
| 13 | 157 | 157 | 156 | 1.1e-15 | -1.420e-04 | +0.0264 | 7.1e-05 | 1.42e-04 | 2.62e-02 | 2.61e-02 |
| 14 | 161 | 161 | 160 | 1.2e-15 | -1.351e-04 | +0.0257 | 6.9e-05 | 1.35e-04 | 2.56e-02 | 2.54e-02 |
| 15 | 172 | 172 | 172 | 3.2e-15 | -1.179e-04 | +0.0241 | 6.0e-05 | 1.18e-04 | 2.39e-02 | 2.38e-02 |
| 16 | 177 | 177 | 177 | 2.5e-15 | -1.111e-04 | +0.0234 | 5.5e-05 | 1.11e-04 | 2.32e-02 | 2.31e-02 |
| 17 | 184 | 184 | 183 | 1.2e-15 | -1.034e-04 | +0.0225 | 5.2e-05 | 1.03e-04 | 2.24e-02 | 2.23e-02 |
| 18 | 190 | 190 | 190 | 1.4e-15 | -9.627e-05 | +0.0217 | 4.8e-05 | 9.63e-05 | 2.16e-02 | 2.15e-02 |
| 19 | 199 | 199 | 200 | 2.1e-15 | -8.724e-05 | +0.0207 | 4.3e-05 | 8.72e-05 | 2.06e-02 | 2.05e-02 |
| 20 | 203 | 203 | 203 | 2.5e-15 | -8.401e-05 | +0.0203 | 4.2e-05 | 8.40e-05 | 2.02e-02 | 2.01e-02 |
- identité log(C_k/x_k) = (arctan(T/β) − π/2)/T = −arctan(β/T)/T (vérifiée, β = 1/2) : PASS — écart max 3.2e-15
- THREE_POINT_FAMILIES_DISTINCT : x_k, C_k, X_k deux à deux disjoints (séparation log > 0 pour les 20 zéros) : PASS — séparation minimale x_k–C_k 8.4e-05 (= arctan(β/T)/T), x_k–X_k 2.0e-02, C_k–X_k 2.0e-02 ; X_k ≈ x_k (log(X_k/x_k) médian 3.0e-02, à O(1/(T log x)) : le croisement de li est proche du zéro de densité, pas du contact)
- (i) relation de signe : sign C_{j,n} = sign(−cos(T_j log m_n)) sur les écarts résolus (≥ 99 %) : PASS — min 0.9989 ; la phase correcte est T log m SANS arg ρ (l'intégrande du canal J est −2e^{t/2}cos(Tt)/t) ; avec arg ρ : 0.479
- (ii) approximation du point milieu −2 g m^{−1/2} cos(T log m)/log m : erreur relative médiane < 5 % (écarts résolus) : PASS — max des médianes 0.001 ; variante avec 1/ρ (énoncé de mission) : 1.00–1.01 (fausse : le facteur 1/ρ appartient au canal ψ brut, pas au canal J)
- enveloppe exacte |C_{j,n}| ≤ 2∫_a^b e^{t/2}/t dt (identité démontrable) et |C|√p log p/g ≤ 2 : PASS — max |C|/enveloppe 0.999995 ; max |C|√p log p/g 1.9998 ; la normalisation avec |ρ| de l'énoncé atteint 154.3 (non bornée par 2 : mauvais canal)
- CONTACT_NE_LI_CROSSING : log(X_k/C_k) ≠ 0 ; ≈ π/(2T) (ordre dominant), ≠ arctan(1/(2T))/T (décalage des extrema) : PASS — |médiane − π/(2T)|/(π/(2T)) max 0.009 ; médiane/décalage-extremum min 44.8 ; dispersion σ max 1.14e-03

Conclusion : IDENTITÉS EXACTES (démontrables) : enveloppe |C_{j,n}| ≤ 2∫ e^{βt}/t dt (égalité impossible : cos non constant) ; au contact C_k, x^ρ/ρ est réel (définition) ; extremum de b en D_k avec log(D_k/C_k) = arctan(β/T)/T (Lean `extremum_contact_offset`). APPROCHÉES : relation de signe au milieu (ordre 1 en T·g/p, exacte seulement si la phase ne traverse pas π/2 + kπ dans l'écart, soit hors des écarts contenant un extremum D_k) ; point milieu à O((T g/p)²) ; zéros X_k de b décalés de ≈ π/(2T) des contacts avec corrections O(1/(T log x)). Relation EXACTE à retenir : dC/dx = D(x) = −2x^{β−1}cos(T log x)/log x, signe de D = −signe cos(T log x), zéros de la densité x_k = exp((π/2+kπ)/T) indépendants de β ; les contacts de phase C_k en sont décalés de −arctan(β/T)/T (la Tour x^ρ/ρ est réelle en C_k ; la densité s'annule en x_k) ; les croisements X_k de li sont proches de x_k, distincts des deux.

Temps : 3.1 s
