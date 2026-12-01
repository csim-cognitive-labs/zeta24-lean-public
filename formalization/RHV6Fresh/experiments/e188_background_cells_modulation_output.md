# E188 — fond li, cellules de Tour brute, modulation du canal de comptage

Script : `e188_background_cells_modulation.py`, durée 33.7 s. Zéros d'Odlyzko (300 premiers), `mpmath` + `scipy`. Aucun fichier Lean.

Calculé : contacts bruts `C_k = exp((φ+kπ)/T)`, `φ = arctan(T/β)` ; `b_ρ(x) = −2 Re Ei(ρ log x)` (branche principale, Im(ρ u) > 0, convention de e180) ; cellules `[C_k, C_{k+1}]` ; incréments entre événements premiers ; fenêtres 12/24/36 ; retrait signé du premier zéro ; monde témoin β = 1/2 ± δ (contributions seules).

## Contrôles : 37 PASS, 0 FAIL (sur 37)

- PASS — scipy -Re E1(-z) = Re Ei(z) (branche principale) vs mpmath — err rel max 3.3e-13
- PASS — 1a b'_rho = -2 x^{beta-1} cos(T log x)/log x (dérivée numérique, 15 zéros x 5 x) — err rel max 1.1e-21 (échelle max(|valeur|, 1e-3 amp))
- PASS — 1b b'_rho / li' = -2 x^{beta-1} cos(T log x) — err rel max 1.1e-21
- PASS — 1c b'/li' = dérivée de c(x) = -2 Re(x^rho/rho) (canal brut psi) — err rel max 9.0e-22
- PASS — 1d D_k annule b' (|b'_num|/amp) — max 9.3e-22 (k=0..20, 15 zéros, beta=1/2, 0.75, 0.3)
- PASS — 1d b' change de signe en D_k — 945/945
- PASS — 1d log(D_k/C_k) = arctan(beta/T)/T — err abs max 7.1e-41
- PASS — 1d ON : log(D_k/C_k) = arctan(1/(2T))/T — err abs max 6.9e-41
- PASS — 1e C_k : x^rho/rho réel (|Im|/|.|) — max 1.5e-39
- PASS — 2 borne compilée |Δb_k| <= 2 C_k^{beta-1} Δli_k (X=1e6, 300 zéros) — max rapport = 0.635697
- PASS — 2 borne compilée (X=1e8, 15 zéros) — max rapport = 0.628954
- PASS — 2 Δb (quadrature) = b(C_{k+1}) - b(C_k) via Ei (scipy), 300 zéros, X=1e6 — err rel max 3.1e-13
- PASS — 2 Δli (quadrature) = li(C_{k+1}) - li(C_k) — err rel max 4.1e-13
- PASS — 2 Δb (quadrature) = différence mpmath Ei (30 chiffres), 15 zéros, X=1e6 — err rel max 3.3e-14
- PASS — 2 pentes ON : fond -1/2, échelle ON 0 (médiane sur 300 zéros, tolérance 0,02) — fond -0.5000, ON 0.0000
- PASS — 6 delta=0.1 : beta=1/2+d, pente fond = d-1/2 (ne sépare pas : < 0) — mesuré -0.4000, attendu -0.4000
- PASS — 6 delta=0.1 : beta=1/2+d, pente échelle ON = +d (sépare) — mesuré 0.1000, attendu 0.1000
- PASS — 6 delta=0.1 : beta=1/2-d, pente échelle ON = -d (membre bas : décroît) — mesuré -0.1000, attendu -0.1000
- PASS — 6 delta=0.1 : borne compilée 2 C^{beta-1} Δli tenue (beta=1/2±d, 300 zéros) — max 0.635882
- PASS — 6 delta=0.25 : beta=1/2+d, pente fond = d-1/2 (ne sépare pas : < 0) — mesuré -0.2500, attendu -0.2500
- PASS — 6 delta=0.25 : beta=1/2+d, pente échelle ON = +d (sépare) — mesuré 0.2500, attendu 0.2500
- PASS — 6 delta=0.25 : beta=1/2-d, pente échelle ON = -d (membre bas : décroît) — mesuré -0.2500, attendu -0.2500
- PASS — 6 delta=0.25 : borne compilée 2 C^{beta-1} Δli tenue (beta=1/2±d, 300 zéros) — max 0.636159
- PASS — ∫_x^∞ dt/(t(t²-1)log t) : cumul des écarts depuis la queue = quad direct en p=2 — diff 5.6e-17
- PASS — 3 ΔR_J = ΔJ - Δli + ∫g (décomposition en incréments) — max 7.1e-15
- PASS — 3 ΔJ = 1 + puissances de premiers intercalées (>= 1) — min ΔJ = 1.000
- PASS — 3 résidu RMS décroît avec N (1 > 15 > 100 > 300) sur p <= 1e5 — N=1: 0.7525 ; N=15: 0.7496 ; N=100: 0.7367 ; N=300: 0.7142
- PASS — 4 verrou de canal : |#AB - #BA| <= 1 sur chaque fenêtre (p<=1e6, 12/24/36) — max [1, 1, 1]
- PASS — 4 identité de fenêtre : demande = premier + suivants + résidu (par construction, RMS résidu fini) — calculé
- PASS — 5 S = R - b_1 est dans l'intervalle SIGNÉ [-B-b_1, B-b_1], B = C√x (C = max|R|/√x sur la grille) — C = 0.1707
- PASS — 5 explicite : RMS((R - S_300)/√x) < RMS(R/√x) sur la grille — 0.0087 < 0.0386
- PASS — 5 la forme B-|b_1| est FAUSSE : violée par S en au moins un point (donc non admissible) — 14/4000 points de grille violent |S| <= B-|b_1|
- PASS — 6/5 enveloppe |b| : pente ON-scale = beta-1/2 (W0.1 beta=0.6) — mesuré 0.100, attendu 0.100
- PASS — 6/5 enveloppe |b| : pente fond = beta-1 < 0 (W0.1 beta=0.6) — mesuré -0.399, attendu -0.400
- PASS — 6/5 enveloppe |b| : pente ON-scale = beta-1/2 (W0.25 beta=0.75) — mesuré 0.250, attendu 0.250
- PASS — 6/5 enveloppe |b| : pente fond = beta-1 < 0 (W0.25 beta=0.75) — mesuré -0.250, attendu -0.250
- PASS — 5 enveloppe |b_1| ON : pente fond -1/2, pente ON 0 — fond -0.499, ON -0.000

## Mesures

### Tâche 2 : cellules ζ (β = 1/2), X = 1e6

| N zéros | cellules | max |Δb|/(2C^{β−1}Δli) | médiane |Δb/Δli| | pente fond (log C) | pente échelle ON |
|---|---|---|---|---|---|
| 15 | 2790 | 0.6290 | 4.025e-02 | -0.5000 [-0.5000, -0.5000] | 0.0000 [0.0000, 0.0000] |
| 100 | 61345 | 0.6345 | 4.026e-02 | -0.5000 [-0.5000, -0.5000] | 0.0000 [0.0000, 0.0000] |
| 300 | 408647 | 0.6357 | 4.026e-02 | -0.5000 [-0.5000, -0.5000] | 0.0000 [0.0000, 0.0000] |
| 15 (X=1e8) | 3725 | 0.6290 | 1.273e-02 | -0.5000 | 0.0000 |

Pentes : régression de log|ratio| sur log C_k, cellules avec C_k ≥ 10 ; médiane sur les zéros, [min, max] entre crochets. Médiane de |Δb/(Δli C^{-1/2})| (échelle ON) : N=15: 1.250e+00, N=100: 1.266e+00, N=300: 1.270e+00.

### Tâche 3 : résidu du canal de comptage aux événements premiers (ΔR_J − Σ_{n≤N} Δb_n), RMS

| p ≤ | événements | RMS ΔR_J | N=1 | N=15 | N=100 | N=300 |
|---|---|---|---|---|---|---|
| 1e+05 | 9591 | 0.7526 | 0.7525 | 0.7496 | 0.7367 | 0.7142 |
| 1e+06 | 78497 | 0.7969 | 0.7968 | 0.7963 | 0.7941 | 0.7901 |

Par décade (RMS du résidu) : voir `data/e188_prime_residuals_decades.csv`.

- [2e+00, 1e+02] : 24 événements, RMS ΔR 0.3408 ; résidu N=1 0.2920, 15 0.1319, 100 0.0421, 300 0.0200
- [1e+02, 1e+03] : 142 événements, RMS ΔR 0.5498 ; résidu N=1 0.5336, 15 0.4550, 100 0.2687, 300 0.1394
- [1e+03, 1e+04] : 1060 événements, RMS ΔR 0.7112 ; résidu N=1 0.7114, 15 0.7024, 100 0.6405, 300 0.5464
- [1e+04, 1e+05] : 8362 événements, RMS ΔR 0.7610 ; résidu N=1 0.7611, 15 0.7599, 100 0.7542, 300 0.7394
- [1e+05, 1e+06] : 68905 événements, RMS ΔR 0.8029 ; résidu N=1 0.8028, 15 0.8025, 100 0.8018, 300 0.8001

### Tâche 4 : fenêtres de m événements consécutifs (non chevauchantes, premiers > 3), p ≤ 1e6

| m | N suivants | fenêtres | RMS demande | RMS premier | RMS suivants | RMS résidu | frac |premier|>|demande| | frac masquage | AB moy | BA moy |
|---|---|---|---|---|---|---|---|---|---|---|
| 12 | 15 | 6541 | 2.4600 | 0.0569 | 0.1828 | 2.4523 | 0.014 | 0.005 | 3.49 | 3.49 |
| 12 | 100 | 6541 | 2.4600 | 0.0569 | 0.4120 | 2.4259 | 0.014 | 0.003 | 3.49 | 3.49 |
| 12 | 300 | 6541 | 2.4600 | 0.0569 | 0.6643 | 2.3668 | 0.014 | 0.003 | 3.49 | 3.49 |
| 24 | 15 | 3270 | 3.2842 | 0.1025 | 0.3370 | 3.2656 | 0.019 | 0.006 | 6.98 | 6.98 |
| 24 | 100 | 3270 | 3.2842 | 0.1025 | 0.7450 | 3.2010 | 0.019 | 0.005 | 6.98 | 6.98 |
| 24 | 300 | 3270 | 3.2842 | 0.1025 | 1.1945 | 3.0547 | 0.019 | 0.004 | 6.98 | 6.98 |
| 36 | 15 | 2180 | 3.8506 | 0.1486 | 0.4739 | 3.8139 | 0.022 | 0.005 | 10.47 | 10.47 |
| 36 | 100 | 2180 | 3.8506 | 0.1486 | 1.0474 | 3.7056 | 0.022 | 0.004 | 10.47 | 10.47 |
| 36 | 300 | 2180 | 3.8506 | 0.1486 | 1.6664 | 3.4951 | 0.022 | 0.007 | 10.47 | 10.47 |

Masquage : |premier| > |demande|, signe(premier) ≠ signe(suivants), |premier + suivants| < |premier|. p ≤ 1e5 : voir `data/e188_windows.csv`.

### Tâche 5 : retrait signé du premier zéro (grille log, 4000 points, x ∈ [10, 1e6])

- C = max|R|/√x = 0.1707 ; S/√x occupe [-0.1571, 0.1614] ; RMS(R/√x) = 0.0386, RMS((R−S_300)/√x) = 0.0087.
- Intervalle signé `[−B−b_1, B−b_1]` : contient S en tout point. Forme fausse `|S| ≤ B−|b_1|` : violée en 14/4000 points. Elle n'est jamais l'intervalle admissible ; échantillon : `data/e188_signed_removal.csv`.

### Tâche 6/7 : ζ contre monde témoin W_δ, pentes en log C_k (N = 300, X = 1e6)

| membre | β | pente fond Δb/Δli | pente échelle ON | attendu fond | attendu ON |
|---|---|---|---|---|---|
| ζ | 0,5 | -0.5000 | 0.0000 | −0,5 | 0 |
| W_0.1 | 0.60 | -0.4000 | 0.1000 | -0.40 | +0.10 |
| W_0.1 | 0.40 | -0.6000 | -0.1000 | -0.60 | -0.10 |
| W_0.25 | 0.75 | -0.2500 | 0.2500 | -0.25 | +0.25 |
| W_0.25 | 0.25 | -0.7500 | -0.2500 | -0.75 | -0.25 |

Tous N (15/100/300) : `data/e188_witness_slopes.csv`. Enveloppes de |b| sur la grille (premier zéro, x ∈ [1e2, 1e6]) : `data/e188_envelope_slopes.csv` — zeta ON beta=1/2: fond -0.499, ON -0.000 ; W0.1 beta=0.6: fond -0.399, ON 0.100 ; W0.1 beta=0.4: fond -0.599, ON -0.100 ; W0.25 beta=0.75: fond -0.250, ON 0.250 ; W0.25 beta=0.25: fond -0.749, ON -0.250.

Lecture : la normalisation par le fond (Δb/Δli) tend vers 0 aussi pour β = 1/2 + δ < 1, ζ et W_δ ne sont donc PAS séparés par elle ; la normalisation à l'échelle ON croît comme C_k^{+δ} pour β = 1/2 + δ, reste plate pour ζ, et décroît pour le membre bas β = 1/2 − δ. Le monde témoin sépare seulement par l'échelle ON, c'est-à-dire par la taille exacte du poids.

## Portée

Observations sur un nombre fini de zéros (15, 100, 300) et à x fini (≤ 1e6, ≤ 1e8 pour 15 zéros). Les identités (1a–1e, bornes compilées de cellule) sont des vérifications numériques de formules démontrées, pas des preuves. Aucune borne uniforme à l'infini n'est dérivée ; la troncature au-delà du 300e zéro n'est pas contrôlée (le résidu de la tâche 3 mesure cette troncature, il n'est pas une borne). Les pentes sont des ajustements sur des cellules finies. La borne signée de la tâche 5 utilise C = max sur la grille, un maximum échantillonné et non un supremum. Aucun changement Lean, aucune conclusion sur RH.
