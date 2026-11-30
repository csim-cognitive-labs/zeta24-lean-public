# E189 — cellules d'étage, attendu du canal J pour le membre suivant, intervalles admissibles

Script : `e189_stage_cells_expected_next.py`, durée 39.1 s. Zéros d'Odlyzko (5000 premiers, tous supposés ON, β = 1/2), `mpmath` + `scipy` (`exp1`). Aucun fichier Lean.

Objets : rang n, φ_n = arctan(T_n/β), u_n = (φ_n + nπ)/T_n (étage k = n), W_n = π/T_n, C_n^- = e^{u_n}, C_n^+ = e^{u_n+W_n}, L_n = li(C^+) − li(C^-), a_n = 1/√(T_n²+1/4). Dans les rapports « L/a » et « L/a² », a désigne a_n (amplitude) ; les bornes de classe utilisent a = u_n, b = u_n + W_n. b_ρ(x) = −2 Re Ei(ρ log x) (convention E188), J = li + Σ_paires b + K, K = −log 2 + ∫_x^∞ dt/(t(t²−1) log t). J évaluée avec la convention du milieu aux sauts.

## Contrôles : 26 PASS, 0 FAIL (sur 26)

- PASS — 1 L_n : Gauss-Legendre sur e^u/u vs différence mpmath li (300 membres) — err rel max 3.2e-16
- PASS — 1 Delta b_n : quadrature de -2 e^{u/2} cos(Tu)/u vs b(C+)-b(C-) (Ei scipy) — err max (échelle max(|.|,1e-3*2C^-1/2 L)) 3.0e-14
- PASS — 1 Delta b_n (15 premiers) vs mpmath.quad — err rel max 2.4e-15
- PASS — 1 L >= e*W universel — min L/(eW) = 1.000042
- PASS — 1 après (u>=1) : W e^a/a <= L <= W e^b/b (265 cellules) — 
- PASS — 1 avant (u+W<=1) : W e^b/b <= L <= W e^a/a (32 cellules) — 
- PASS — 1 croisement : eW <= L <= W max(e^a/a, e^b/b) (3 cellules) — 3 cellules
- PASS — 1 D_n = exp((pi/2+n pi)/T) dans (C-, C+) strictement (5000 membres) — min marge relative 2.92e-05 W
- PASS — 1 log(D/C-) = arctan(beta/T)/T (5000 membres) — err abs max 8.5e-16
- PASS — 1 |Delta b_n| <= 2 (C-)^{beta-1} L_n — max rapport 0.6357
- PASS — 3 formule explicite J = li + sum_paires b + K (5000 zéros), x <= 500 : résidu max — |résidu| max 2.258e-03 ; x = [7.5, 13.3, 23.5, 50.5, 123.4] ; (x=2000.5, 10000.5 : -1.11e-01, +7.50e-02, limités par la résolution, mesures)
- PASS — 3 signe : le signe opposé (J = li - sum b + K) donne un résidu plus grand — x<=500 : 1.025e+00 contre 2.258e-03
- PASS — 3 le résidu diminue de N=2500 à N=5000 (somme des |résidus|, x <= 500) — x<=500 : 1.834e-02 -> 5.599e-03
- PASS — 3 [cell] identité de décomposition : Q - b_n - après = ΔJ - Δ(formule complète 5000) (cohérence arithmétique) — 300 intervalles, ΔJ≠0 sur 12
- PASS — 3 [12] identité de décomposition : Q - b_n - après = ΔJ - Δ(formule complète 5000) (cohérence arithmétique) — 289 intervalles, ΔJ≠0 sur 289
- PASS — 3 [24] identité de décomposition : Q - b_n - après = ΔJ - Δ(formule complète 5000) (cohérence arithmétique) — 289 intervalles, ΔJ≠0 sur 289
- PASS — 3 [36] identité de décomposition : Q - b_n - après = ΔJ - Δ(formule complète 5000) (cohérence arithmétique) — 289 intervalles, ΔJ≠0 sur 289
- PASS — 4 S_up(T) = 4 int_T^inf N_up t^-3 : interpolation (trapèze 0,005 + queue quad) vs quad direct — err rel max 1.9e-08 ; S_up(14,13)=7.0547e-02, S_up(100)=1.8394e-02, S_up(400)=6.6629e-03
- PASS — 4 identité Y = F(1/2,T_n) + Q_mesuré + résidu : |résidu| <= S_up(T_5000)·x (borne démontrée de la queue au-delà de 5000), 299 rangs × 42 points — max |résidu|/(S_up(T_5000)·x) = 0.027 ; max |résidu| = 2.98e-04 ; max relatif à |Y| = 2.86e+02 (tolérance = borne démontrée, non ajustée)
- PASS — 4 τ_cert(T_n,x) = S_up(T_n)·x domine |Q_mesuré(x)| à tous les points (299 rangs) — max |Q_mesuré|/τ_cert = 1.017e-01
- PASS — 4 budget mesuré 2Σ_{n<j<=5000} 1/|ρ(ρ+1)| <= S_up(T_n) — max rapport = 0.645
- PASS — 4 inversion tangentielle des paires admissibles : T = π/log(C+/C-), β = T cot(T log C- − nπ) restituent (β,T) (précision 50 chiffres, 60 pires paires en double précision) — err mpmath max 1.1e-43 ; en double précision (toutes paires, K0..K3) err max 1.3e-08 (perte de conditionnement : T·log C- ≈ nπ ≈ 10^3 et β = T/tan θ avec θ proche de π/2 pour β petit ; erreur d'arrondi, pas d'identité)
- PASS — 4 phase θ mod π ∈ ]arctan T, π/2[ pour toutes les paires admissibles (β<1) — 
- PASS — 4 emboîtement : K3 ⊂ K2 ⊂ K1 ⊂ K0 (nombres de paires admissibles décroissants) — 
- PASS — 4 critère conjoint par filtres de différences : exclut-il une paire de plus que le critère ponctuel ? — paires exclues en plus : 0 (inégalité triangulaire : attendu 0)
- PASS — 4 couverture du vrai (1/2,T_n) à K3 (point de grille le plus proche) — 299/299 (exact T_n : 299/299) ; T_n−T_(n−1) > 10 : 0

## Mesures

### Tâche 1 : cellules d'étage k = n

| N | avant / croisement / après | L/W min, méd, max (↑,↓) | L/a_n min, méd, max (↑,↓) | L/a_n² min, méd, max (↑,↓) | min L/(eW) | max \|Δb_n\|/(2 C^{-1/2} L) |
|---|---|---|---|---|---|---|
| 15 | 15 / 0 / 0 | 2.802, 2.945, 3.57 (1↑, 13↓) | 8.802, 9.253, 11.22 (1↑, 13↓) | 158.7, 400.9, 573.6 (14↑, 0↓) | 1.0307 | 0.6289 |
| 100 | 32 / 3 / 65 | 2.718, 2.773, 3.57 (56↑, 43↓) | 8.54, 8.711, 11.22 (56↑, 43↓) | 158.7, 1243, 2119 (99↑, 0↓) | 1.0000 | 0.6345 |
| 300 | 32 / 3 / 265 | 2.718, 2.993, 3.57 (215↑, 84↓) | 8.54, 9.404, 11.22 (215↑, 84↓) | 158.7, 2991, 5586 (299↑, 0↓) | 1.0000 | 0.6357 |

(↑, ↓ = nombre d'accroissements, de décroissements entre rangs successifs dans l'échelle ; aucune monotonie supposée.)

Modulation propre Δb_n sur sa cellule d'étage : min, médiane de |.|, max de |.| par échelle : N=15: -8.023e-01, 1.961e-01, 8.023e-01 ; N=100: -8.023e-01, 4.327e-02, 8.023e-01 ; N=300: -8.023e-01, 1.768e-02, 8.023e-01. Détail par rang : `data/e189_cells.csv`.

### Tâche 2 : groupes de Tours consécutives

Cellules d'étage de n..n+g−1 (g−1 écarts) : ordonnées et disjointes en u si u_{j+1} ≥ u_j + W_j. Écart (u_{j+1} − u_j − W_j)/W_j.

| g | N | groupes | ordonnés/disjoints | avec chevauchement | écart/W min, méd, max |
|---|---|---|---|---|---|
| 3 | 15 | 13 | 0 | 13 | -1.019, -0.660, -0.354 |
| 3 | 100 | 98 | 0 | 98 | -1.322, -0.682, -0.268 |
| 3 | 300 | 298 | 0 | 298 | -1.550, -0.716, -0.224 |
| 4 | 15 | 12 | 0 | 12 | -1.019, -0.660, -0.354 |
| 4 | 100 | 97 | 0 | 97 | -1.322, -0.681, -0.268 |
| 4 | 300 | 297 | 0 | 297 | -1.550, -0.716, -0.224 |

Mesure (non contrôle) : u_(n+1) > u_n sur 242/299 paires successives (u_(n+1) < u_n sur 57) ; u_n n'est pas monotone en n pour n ≤ 300.


Fenêtres globales non chevauchantes de m événements premiers (p > 3, p ≤ 1e5), aucune identification avec une fenêtre de hauteurs. Somme sur le groupe de Δb ; RMS sur fenêtres et groupes ; médiane de \|ΣΔb\|/Δli :

| m | g | N | fenêtres | RMS Δli | RMS ΣΔb | méd \|ΣΔb\|/Δli |
|---|---|---|---|---|---|---|
| 12 | 3 | 15 | 799 | 12.2383 | 0.2100 | 8.776e-03 |
| 12 | 3 | 100 | 799 | 12.2383 | 0.1694 | 7.826e-03 |
| 12 | 3 | 300 | 799 | 12.2383 | 0.1373 | 6.771e-03 |
| 12 | 4 | 15 | 799 | 12.2383 | 0.2416 | 1.086e-02 |
| 12 | 4 | 100 | 799 | 12.2383 | 0.1956 | 9.262e-03 |
| 12 | 4 | 300 | 799 | 12.2383 | 0.1583 | 7.872e-03 |
| 24 | 3 | 15 | 399 | 24.2510 | 0.3660 | 8.507e-03 |
| 24 | 3 | 100 | 399 | 24.2510 | 0.2859 | 6.935e-03 |
| 24 | 3 | 300 | 399 | 24.2510 | 0.2189 | 5.187e-03 |
| 24 | 4 | 15 | 399 | 24.2510 | 0.4233 | 1.053e-02 |
| 24 | 4 | 100 | 399 | 24.2510 | 0.3300 | 8.209e-03 |
| 24 | 4 | 300 | 399 | 24.2510 | 0.2525 | 5.895e-03 |
| 36 | 3 | 15 | 266 | 36.2607 | 0.4982 | 8.278e-03 |
| 36 | 3 | 100 | 266 | 36.2607 | 0.3771 | 6.147e-03 |
| 36 | 3 | 300 | 266 | 36.2607 | 0.2759 | 3.960e-03 |
| 36 | 4 | 15 | 266 | 36.2607 | 0.5752 | 1.022e-02 |
| 36 | 4 | 100 | 266 | 36.2607 | 0.4362 | 7.247e-03 |
| 36 | 4 | 300 | 266 | 36.2607 | 0.3190 | 4.459e-03 |

Fenêtres ancrées en p = plus grand premier ≤ C_n^- (C_n^- ≥ 2 seulement), groupe n..n+g−1 :

| fenêtre | g | N | n valides | RMS ΣΔb | RMS Δli | méd \|ΣΔb\|/\|Δli\| |
|---|---|---|---|---|---|---|
| 12 | 3 | 15 | 2 | 0.0580 | 15.0646 | 3.743e-03 |
| 12 | 3 | 100 | 87 | 0.0407 | 14.7321 | 1.907e-03 |
| 12 | 3 | 300 | 287 | 0.0248 | 14.4338 | 7.486e-04 |
| 12 | 4 | 15 | 1 | 0.0182 | 15.0646 | 1.209e-03 |
| 12 | 4 | 100 | 86 | 0.0422 | 14.7350 | 2.105e-03 |
| 12 | 4 | 300 | 286 | 0.0261 | 14.4351 | 8.658e-04 |
| 24 | 3 | 15 | 2 | 0.1986 | 28.4274 | 6.984e-03 |
| 24 | 3 | 100 | 87 | 0.0561 | 28.2852 | 1.160e-03 |
| 24 | 3 | 300 | 287 | 0.0336 | 27.9048 | 4.813e-04 |
| 24 | 4 | 15 | 1 | 0.1746 | 28.4274 | 6.144e-03 |
| 24 | 4 | 100 | 86 | 0.0564 | 28.2864 | 1.414e-03 |
| 24 | 4 | 300 | 286 | 0.0344 | 27.9074 | 5.109e-04 |
| 36 | 3 | 15 | 2 | 0.0455 | 40.8478 | 1.087e-03 |
| 36 | 3 | 100 | 87 | 0.0469 | 40.8845 | 7.092e-04 |
| 36 | 3 | 300 | 287 | 0.0298 | 40.6985 | 3.618e-04 |
| 36 | 4 | 15 | 1 | 0.0658 | 40.8478 | 1.610e-03 |
| 36 | 4 | 100 | 86 | 0.0543 | 40.8842 | 8.570e-04 |
| 36 | 4 | 300 | 286 | 0.0343 | 40.7002 | 3.751e-04 |

### Tâche 3 : attendu ΔQ = ΔJ − Δli − ΔH − ΔK pour le membre suivant

Vérification du signe de la formule (5000 zéros) : x=5.69953007737797: résidu -4.38e-04; x=5.7078341305261135: résidu -3.49e-04; x=5.716138183674257: résidu -1.07e-03; x=5.7244422368224: résidu -1.48e-03; x=5.732746289970543: résidu -2.26e-03; x=5.0: résidu -9.14e-03; x=7.0: résidu -1.11e-01; x=11.0: résidu +7.50e-02. Avec N = 2500 : max |résidu| 7.11e-02 ; avec le signe opposé : 3.12e+00. Contrôle restreint à x ≤ 500 (les cellules de cette expérience ont C ≤ 18) : pour x = 2000,5 et 10000,5 la résolution 2πx/T_5000 dépasse l'espacement des sauts de J, le résidu y est une mesure (non un contrôle). Tolérance 0,05 inchangée.

Cellule propre [C_n^-, C_n^+] : ΔJ ≠ 0 seulement si une puissance de premier tombe dans la cellule (largeur en x : C·W, très petite) ; J est constante (nulle) sur x < 2. ΔH = Σ_{j<n} Δb_j (historique ON), après = Σ_{n<j≤5000} Δb_j, queue 2500/5000 = Σ_{2500<j≤5000} Δb_j. résidu = ΔQ − Δb_n − après = ΔJ − (formule complète à 5000 zéros) = queue au-delà de 5000 (non calculée).

| intervalle | N | intervalles | ΔJ≠0 | RMS ΔQ | RMS Δb_n | RMS (ΔQ − Δb_n) | RMS après | RMS queue 2500→5000 | RMS résidu | RMS Δli | RMS ΔH | méd \|ΔQ−Δb_n\|/\|après\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| cell | 15 | 15 | 2 | 3.1839e-01 | 3.2427e-01 | 3.1536e-01 | 3.1178e-01 | 7.64e-03 | 7.27e-03 | 3.2963e-01 | 4.1255e-01 | 0.991 |
| 12 | 15 | 4 | 4 | 1.5867e-01 | 4.4014e-02 | 1.6284e-01 | 1.6019e-01 | 8.38e-03 | 2.71e-03 | 1.5065e+01 | 4.6407e-01 | 1.017 |
| 24 | 15 | 4 | 4 | 1.1802e-01 | 8.1945e-02 | 1.5358e-01 | 1.5524e-01 | 2.62e-04 | 2.05e-03 | 2.8427e+01 | 8.3941e-01 | 0.990 |
| 36 | 15 | 4 | 4 | 4.6804e-02 | 4.1751e-02 | 5.2993e-02 | 5.5774e-02 | 4.79e-03 | 3.07e-03 | 4.0848e+01 | 1.7067e-01 | 0.936 |
| cell | 100 | 100 | 5 | 1.5304e-01 | 1.3408e-01 | 1.5011e-01 | 1.4848e-01 | 6.50e-03 | 3.53e-03 | 1.4151e-01 | 2.2719e-01 | 0.997 |
| 12 | 100 | 89 | 89 | 5.6297e-02 | 3.1196e-02 | 5.5433e-02 | 5.4967e-02 | 5.67e-03 | 1.91e-03 | 1.4727e+01 | 2.6336e-01 | 1.021 |
| 24 | 100 | 89 | 89 | 1.0293e-01 | 3.4077e-02 | 1.0249e-01 | 1.0415e-01 | 4.78e-03 | 2.81e-03 | 2.8283e+01 | 7.3360e-01 | 0.981 |
| 36 | 100 | 89 | 89 | 8.7446e-02 | 3.1870e-02 | 8.7038e-02 | 8.8141e-02 | 1.06e-02 | 3.39e-03 | 4.0885e+01 | 3.3852e-01 | 0.983 |
| cell | 300 | 300 | 12 | 1.1375e-01 | 7.8438e-02 | 1.1268e-01 | 1.0677e-01 | 1.46e-02 | 2.64e-02 | 8.4441e-02 | 1.7415e-01 | 1.001 |
| 12 | 300 | 289 | 289 | 3.4363e-02 | 1.8967e-02 | 3.3913e-02 | 3.3738e-02 | 3.46e-03 | 1.39e-03 | 1.4431e+01 | 1.8476e-01 | 1.017 |
| 24 | 300 | 289 | 289 | 6.4416e-02 | 2.0767e-02 | 6.4154e-02 | 6.4701e-02 | 5.15e-03 | 2.70e-03 | 2.7900e+01 | 5.4555e-01 | 0.989 |
| 36 | 300 | 289 | 289 | 5.5291e-02 | 1.9942e-02 | 5.4986e-02 | 5.5600e-02 | 1.10e-02 | 3.32e-03 | 4.0695e+01 | 3.1219e-01 | 0.974 |

Cellules entièrement sous 2 (J constante, ΔJ = 0 exactement) : 9/300 ; rangs avec C_n^- ≥ 2 (fenêtres ancrées possibles) : 289/300 ; rangs ≤ 15 / ≤ 100 avec C^- ≥ 2 : 4 / 89. Détail : `data/e189_expected_next.csv`.

### Tâche 4 : prédicteur lié avec seuil démontré (remplace l'ancien balayage à β = 1/2 fixé)

Cadre. Membre engagé = rang n−1, ON, historique j ≤ n−1 tout ON ; inconnue = la fibre suivante (rang n), candidat (β, T, m = 1) avec T ∈ ]T_{n−1}, T_{n−1}+10] (pas 0,01 ; l'historique ne donne AUCUNE borne supérieure sur T_n, 10 est une plage de travail), β ∈ {0,05, 0,075, …, 0,475} ∪ {0,5} (19 valeurs ; m = 1 seulement). Canal lissé (seul canal à représentation démontrée en Lean, `smoothedRemainder_eq_tsum_residueTerm`), reste NON normalisé R(x) = S(x) − fond(x). Contribution d'une fibre c̃(ρ;x) = −2 Re(x^ρ/(ρ(ρ+1))) ; fibre hors ligne F(β,T;x) = c̃(β+iT) + c̃(1−β+iT) (miroir inclus), fibre ON F = c̃(1/2+iT). Attendu depuis l'historique seul Y(x) = R(x) − Σ_{j≤n−1} c̃(1/2+iT_j ; x) = F(x) + Q_T(x) (identité démontrée `expected_next_fiber`), Q_T = tous les membres au-dessus de la hauteur du candidat.

Seuil DÉMONTRÉ (historique seul). `followingSum_norm_le_budget_linear` : |Q_T(x)| ≤ budget(T)·x, budget(T) = Σ_{γ>T} 2m/|ρ(ρ+1)| ≤ 2Σ γ⁻² ≤ S_up(T) := 4∫_T^∞ N_up(t) t⁻³ dt, avec N_up la majoration de Rosser (1941, certificat EXTERNE, non compilé, comme en E174) N_up(t) = (t/2π)log(t/2πe) + 7/8 + 0,137 log t + 0,443 log log t + 1,588. Seuil τ_cert(T,x) = S_up(T)·x : il dépend de la hauteur du candidat, jamais d'un zéro futur. Les zéros futurs (jusqu'à 5000) ne servent qu'à la VALIDATION après construction (Q_mesuré, budget mesuré, couverture). Critère : un couple lié (β,T) est admissible sur un ensemble de points si |Y(x) − F(β,T;x)| ≤ τ_cert(T,x) en CHAQUE point.

Fenêtres communes tirées de l'historique : W0 = cellule d'étage k = n−1 du membre engagé, x ∈ [C⁻, C⁺] (5 points : extrémités + 3 intérieurs) ; W12, W24, W36 = les premiers p₀, …, p₀+m-ième premier (m = 12, 24, 36 événements ; m+1 points) avec p₀ = plus grand premier ≤ C⁻_{n−1} si C⁻_{n−1} ≥ 2, sinon p₀ = 2 (cas des rangs n pour lesquels C⁻_{n−1} < 2 : 11/299). Configurations emboîtées K0 = {W0} (5 points), K1 = K0 ∪ W12 (18), K2 = K1 ∪ W24 (30), K3 = K2 ∪ W36 (42). Les trois fenêtres de premiers partagent leur ancre, elles sont emboîtées en points.

Domaine de l'inversion tangentielle (correction de rédaction). Pour un couple lié, C⁻(β,T) = exp((arctan(T/β) + nπ)/T), C⁺ = C⁻ e^{π/T}, et en sens inverse T = π/log(C⁺/C⁻), β = T·cot θ = T/tan θ avec θ = T log C⁻ − nπ. Cette formule est singulière aux ZÉROS de tan (θ ≡ 0 mod π, sin θ = 0) ; aux PÔLES de tan (cos θ = 0, θ ≡ π/2) elle donne β = 0, exclu puisque β > 0. Domaine : T > 0, 0 < β < 1, C⁺ > C⁻ ; pour 0 < β < 1 la phase θ mod π est dans ]arctan T, π/2[ (contrôle ci-dessus sur toutes les paires admissibles). Aucune « boîte » (rectangle de combinaisons indépendantes de C⁻, C⁺) n'est utilisée : les intervalles de contacts sont dérivés des seules paires liées admissibles, avec leurs composantes.

Plage : 0 rang(s) avec T_n − T_(n−1) > 10 sur 299.

#### Couverture et tailles de l'ensemble lié admissible (β non fixé)

Couverture = (1/2, point de grille le plus proche de T_n) admissible ; « exacte » = critère évalué en (1/2, T_n) exact. Largeur T : médiane (min, max) de max T − min T sur les T admissibles ; mesure = nombre de T distincts × 0,01 ; largeur β = max β − min β admissibles ; largeur log C⁻ = max u − min u sur les paires admissibles ; réduction = rapport des nombres de paires admissibles à la configuration précédente ; troncature = max_x |Q_mesuré|/τ_cert(T_n,x) ; nécessaire/τ = max_x |Y − F(1/2,T_n)|/τ_cert(T_n,x).

| N | config | rangs | paires admissibles méd. (sur 19000) | couverture grille | couverture exacte | largeur T méd. (min, max) | mesure T méd. | largeur β méd. | largeur log C⁻ méd. | réduction méd. | troncature méd. | nécessaire/τ méd. | τ/nécessaire méd. |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 15 | K0 | 14 | 19000 | 14/14 | 14/14 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 1.287e-01 | nan | 3.247e-02 | 3.246e-02 | 30.8 |
| 15 | K1 | 14 | 19000 | 14/14 | 14/14 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 1.287e-01 | 1.0000 | 8.172e-02 | 8.244e-02 | 12.1 |
| 15 | K2 | 14 | 19000 | 14/14 | 14/14 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 1.287e-01 | 1.0000 | 8.172e-02 | 8.244e-02 | 12.1 |
| 15 | K3 | 14 | 19000 | 14/14 | 14/14 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 1.287e-01 | 1.0000 | 8.172e-02 | 8.244e-02 | 12.1 |
| 100 | K0 | 99 | 19000 | 99/99 | 99/99 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 7.378e-02 | nan | 5.533e-03 | 5.526e-03 | 181.0 |
| 100 | K1 | 99 | 19000 | 99/99 | 99/99 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 7.378e-02 | 1.0000 | 5.496e-02 | 5.632e-02 | 17.8 |
| 100 | K2 | 99 | 19000 | 99/99 | 99/99 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 7.378e-02 | 1.0000 | 5.496e-02 | 5.632e-02 | 17.8 |
| 100 | K3 | 99 | 19000 | 99/99 | 99/99 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 7.378e-02 | 1.0000 | 5.496e-02 | 5.632e-02 | 17.8 |
| 300 | K0 | 299 | 19000 | 299/299 | 299/299 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 4.535e-02 | nan | 2.311e-03 | 2.317e-03 | 431.6 |
| 300 | K1 | 299 | 19000 | 299/299 | 299/299 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 4.535e-02 | 1.0000 | 4.332e-02 | 4.595e-02 | 21.8 |
| 300 | K2 | 299 | 19000 | 299/299 | 299/299 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 4.535e-02 | 1.0000 | 4.332e-02 | 4.595e-02 | 21.8 |
| 300 | K3 | 299 | 19000 | 299/299 | 299/299 | 9.99 (9.99, 9.99) | 10.00 | 0.450 | 4.535e-02 | 1.0000 | 4.332e-02 | 4.595e-02 | 21.8 |

Intervalles de contacts de la fibre suivante, dérivés des paires admissibles seules (K3 ; médianes sur les rangs de l'échelle ; C⁻ et C⁺ en valeur de x) :

| N | C⁻ min méd. | C⁻ max méd. | C⁺ min méd. | C⁺ max méd. | β min méd. | β max méd. | T min − T_(n−1) méd. | T max − T_(n−1) méd. |
|---|---|---|---|---|---|---|---|---|
| 15 | 1.719 | 1.954 | 1.826 | 2.131 | 0.050 | 0.500 | 0.01 | 10.00 |
| 100 | 2.877 | 3.094 | 2.936 | 3.162 | 0.050 | 0.500 | 0.01 | 10.00 |
| 300 | 4.249 | 4.445 | 4.29 | 4.488 | 0.050 | 0.500 | 0.01 | 10.00 |

#### Contrôle ON séparé (β = 1/2 fixé, mêmes critères et mêmes fenêtres)

| N | config | couverture (grille) | mesure T médiane (min, max) | T min − T_(n−1) méd. | T max − T_(n−1) méd. |
|---|---|---|---|---|---|
| 15 | K0 | 14/14 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 15 | K1 | 14/14 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 15 | K2 | 14/14 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 15 | K3 | 14/14 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 100 | K0 | 99/99 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 100 | K1 | 99/99 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 100 | K2 | 99/99 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 100 | K3 | 99/99 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 300 | K0 | 299/299 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 300 | K1 | 299/299 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 300 | K2 | 299/299 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |
| 300 | K3 | 299/299 | 10.00 (10.00, 10.00) | 0.01 | 10.00 |

Écarts entre borne certifiée et réalité. Budget mesuré (5000 zéros) / S_up(T_n) : médiane 0.562, min 0.521, max 0.645. Facteur τ_cert / seuil nécessaire max_x|Y − F(1/2,T_n)|/(S_up x) sur K3 : médiane 21.8. Fraction de la borne utilisée par la queue mesurée max_x |Q_mesuré|/τ_cert : médiane 4.332e-02. La queue au-delà de 5000 (résidu) atteint au plus 0.027 de sa propre borne démontrée S_up(T_5000)·x ; |résidu| max 2.98e-04.

Résultat : τ_cert est très supérieur à l'amplitude de la fibre (de l'ordre de 2x^{1/2}/T²), donc l'ensemble admissible est large (voir largeurs ci-dessus) et les fenêtres supplémentaires le réduisent peu. La borne démontrée d'exposant 1 ne localise pas la fibre suivante.

Critère conjoint par filtres de différences λ = (−1 en x_a, +1 en x_b), consécutifs sur K3 trié et extrémités de fenêtres, avec M_triv = x_a + x_b (`tail_joint_functional_bound` : |Σλ(Y−F)| ≤ budget·M) : paires (β,T) admissibles ponctuellement mais exclues par un filtre conjoint = 0 (l'inégalité triangulaire l'implique : avec M_triv le critère conjoint n'exclut rien de plus que le ponctuel). Mesure (PAS un certificat) de M_sup = sup |Σλ x^σ|, σ = s + it, s ∈ {0, ¼, ½, ¾, 1}, t ∈ [T_(n−1), T_(n−1)+2000] pas 0,05 (échantillonné, non un sup sur un domaine infini) :

| n | filtre | x_a | x_b | M_sup échantillonné | M_triv | M_sup/M_triv |
|---|---|---|---|---|---|---|
| 10 | W0 extrémités | 1.862 | 1.988 | 3.849 | 3.849 | 1.0000 |
| 10 | W12 extrémités | 2 | 41 | 43 | 43 | 1.0000 |
| 10 | W36 extrémités | 2 | 157 | 159 | 159 | 1.0000 |
| 10 | W0 pas consécutifs | 1.862 | 1.893 | 3.755 | 3.755 | 1.0000 |
| 50 | W0 extrémités | 3.01 | 3.078 | 6.088 | 6.088 | 1.0000 |
| 50 | W12 extrémités | 3 | 43 | 46 | 46 | 1.0000 |
| 50 | W36 extrémités | 3 | 163 | 166 | 166 | 1.0000 |
| 50 | W0 pas consécutifs | 3.01 | 3.027 | 6.037 | 6.037 | 1.0000 |
| 150 | W0 extrémités | 4.385 | 4.428 | 8.813 | 8.813 | 1.0000 |
| 150 | W12 extrémités | 3 | 43 | 46 | 46 | 1.0000 |
| 150 | W36 extrémités | 3 | 163 | 166 | 166 | 1.0000 |
| 150 | W0 pas consécutifs | 4.385 | 4.396 | 8.781 | 8.781 | 1.0000 |
| 300 | W0 extrémités | 5.7 | 5.733 | 11.43 | 11.43 | 1.0000 |
| 300 | W12 extrémités | 5 | 47 | 52 | 52 | 1.0000 |
| 300 | W36 extrémités | 5 | 167 | 172 | 172 | 1.0000 |
| 300 | W0 pas consécutifs | 5.7 | 5.708 | 11.41 | 11.41 | 1.0000 |

Avec une borne d'exposant 1 et sans contrôle des hauteurs de la queue, le filtre conjoint ne gagne rien sur le ponctuel : seule une borne sur les hauteurs de la queue ou un exposant inférieur à 1 pourrait changer ce constat.

#### Canal J : mesure, aucun seuil démontré

La formule explicite de J n'est pas en Lean et aucune borne de queue démontrée n'existe dans ce canal : AUCUN prédicteur certifié, aucun balayage d'admissibilité avec seuils mesurés. Sur les fenêtres W0/W12/W24/W36 du membre engagé (rang n−1, mêmes ancrages que la Tâche 3), incréments entre extrémités : Y_r = ΔJ − Δli − ΔK − ΔH_r (ΔH_r = historique j ≤ n−1), ΔF_r = Δb_n (fibre ON en T_n), ΔQ_après,r = Σ_{n<j≤5000} Δb_j, résidu = Y_r − ΔF_r − ΔQ_après,r (queue au-delà de 5000 et résolution de J). Toutes les valeurs : mesure, aucun seuil démontré.

| N | fenêtre | rangs | RMS Y_r | RMS ΔF_r | RMS ΔQ_après | méd. \|ΔQ_après\|/\|ΔF_r\| | max | RMS résidu |
|---|---|---|---|---|---|---|---|---|
| 15 | cell | 14 | 3.239e-01 | 1.572e-01 | 2.324e-01 | 1.322 | 8.4 | 7.53e-03 |
| 15 | 12 | 3 | 1.649e-01 | 4.877e-02 | 1.736e-01 | 3.414 | 4.22 | 2.71e-03 |
| 15 | 24 | 3 | 1.356e-01 | 9.333e-02 | 1.793e-01 | 1.658 | 9.62 | 2.05e-03 |
| 15 | 36 | 3 | 5.343e-02 | 4.470e-02 | 6.333e-02 | 1.314 | 4.76 | 3.07e-03 |
| 100 | cell | 99 | 1.509e-01 | 6.580e-02 | 1.231e-01 | 1.389 | 205 | 3.54e-03 |
| 100 | 12 | 88 | 5.570e-02 | 3.128e-02 | 5.471e-02 | 1.590 | 33.1 | 1.91e-03 |
| 100 | 24 | 88 | 1.029e-01 | 3.420e-02 | 1.043e-01 | 4.907 | 2.07e+03 | 2.80e-03 |
| 100 | 36 | 88 | 8.728e-02 | 3.160e-02 | 8.715e-02 | 2.722 | 602 | 3.39e-03 |
| 300 | cell | 299 | 1.129e-01 | 3.875e-02 | 9.441e-02 | 2.024 | 559 | 2.65e-02 |
| 300 | 12 | 288 | 3.396e-02 | 1.895e-02 | 3.351e-02 | 1.794 | 322 | 1.39e-03 |
| 300 | 24 | 288 | 6.425e-02 | 2.079e-02 | 6.458e-02 | 4.214 | 2.07e+03 | 2.70e-03 |
| 300 | 36 | 288 | 5.506e-02 | 1.976e-02 | 5.497e-02 | 3.022 | 602 | 3.32e-03 |

Détail : `data/e189_j_channel_next.csv` ; prédicteur lié : `data/e189_linked_predictor.csv`.

## Portée

Observations sur un nombre fini (≤ 5000) de zéros publiés d'Odlyzko, supposés ON ; ce ne sont pas des dérivations et rien n'en est déduit sur RH. Les identités et bornes de cellule (Tâche 1) sont des vérifications numériques d'énoncés démontrés. Le seuil de la Tâche 4 est la borne d'exposant 1 de Lean (`followingSum_norm_le_budget_linear`) combinée à la majoration de comptage de Rosser (externe, non compilée) ; il ne lit aucun zéro futur, qui n'interviennent que pour la validation. L'inégalité exacte manquante est une borne démontrée de la queue plus fine que budget·x (exposant inférieur à 1, ou contrôle des hauteurs de la queue). Note de portée : `followingBudget → 0` est une limite dans la hauteur de coupure ; pour une coupure fixée au zéro suivant, budget·x reste d'exposant 1 en x et n'est pas une borne en √x. La formule explicite de J n'est pas formalisée ; les nombres du canal J sont des mesures. Le candidat est restreint à m = 1 et à T ∈ ]T_(n−1), T_(n−1)+10]. Aucun fichier Lean n'est modifié.
