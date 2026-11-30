# E187 — Exploitation conjointe d'E181–E186 : identités ON, contacts, interaction invariante, grammaire entière, chaînes avec complément, fenêtres et battements, hauteur commune

Auteur, 2026-10-08, point 4. Zéros publiés (300), β = 1/2, m = 1 : configuration entièrement ON ; paires à hauteur commune HYPOTHÉTIQUES. Support des 1229 premiers ≤ 10000. Observations, aucune dérivation. Durée 19.0 s.

## Contrôles

- PASS : identités ON : W = π/T, A = 2/√(1/4+T²), W_{n+1}/W_n = T_n/T_{n+1}, f_{n+1}/f_n = T_{n+1}/T_n, A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)) sur 299 passages (onLine_coupling_ratios) — exactes à 1e-12
- PASS : progression de hauteur ⟹ fréquence accrue, pas rétréci, enveloppe atténuée : 299/299 passages (toute progression T_n < T_{n+1} les implique ; aucune monotonie des RAPPORTS successifs n'est requise ni affirmée) — min ΔT = 0.418
- PASS : contacts authentiques C_k = exp((φ + kπ)/T), φ = arctan(T/β) : la contribution brute y vaut ±A (|cos| = 1) sur 300 membres, k = 3 — exact
- PASS : interaction complète I_n = Σ_{n<j≤50}⟨c_j,c_n⟩ + ⟨r_50,c_n⟩ égale à sa valeur à N = 300 pour tout n < 50 (interaction_tail_decomposition_truncation_invariant) — écart max 6.66e-16
- PASS : interaction complète I_n = Σ_{n<j≤100}⟨c_j,c_n⟩ + ⟨r_100,c_n⟩ égale à sa valeur à N = 300 pour tout n < 100 (interaction_tail_decomposition_truncation_invariant) — écart max 4.44e-16
- PASS : interaction complète I_n = Σ_{n<j≤200}⟨c_j,c_n⟩ + ⟨r_200,c_n⟩ égale à sa valeur à N = 300 pour tout n < 200 (interaction_tail_decomposition_truncation_invariant) — écart max 3.33e-16
- PASS : interaction complète I_n = Σ_{n<j≤300}⟨c_j,c_n⟩ + ⟨r_300,c_n⟩ égale à sa valeur à N = 300 pour tout n < 300 (interaction_tail_decomposition_truncation_invariant) — écart max 0.00e+00
- PASS : décomposition exacte D_n = E_n + 2 I_n sur le support des 1229 premiers — exacte
- PASS : grammaire : g_r = 6 M_r + a_r, a_r ∈ {0, 2, 4} ; classe ⟺ transition (AA/BB ⟺ a = 0, AB ⟺ a = 2, BA ⟺ a = 4) sur tous les événements p > 3 (primeGap_eq_magnitude_class, gapClass6_eq_*_iff) — transitions {'AA': 238, 'AB': 378, 'BA': 377, 'BB': 233}
- PASS : alternance des changements d'état : AB et BA alternent strictement (eventClass_alternates) ; verrou |#AB − #BA| ≤ 1 (window_channel_lock) — 755 changements
- PASS : planchers cumulés : p_{n+m} − p_n ≥ 3m (m pair) sur toutes les fenêtres de 12/24/36 événements (primeAtRank_even_window_ge) — toutes les fenêtres
- PASS : deux cosinus pondérés : ⟨c_n, c_j⟩ = Σ_i (A_nA_j/2)[cos((T_n−T_j)u_i − Δφ) + cos((T_n+T_j)u_i − Σφ)] sur 50 paires (normalizedPairContribution_mul) — exact
- PASS : chaînes : interaction interne + externe + résidu = Σ I_n sur chaque chaîne (interaction_eq_chain_add_external_add_residual) — 170 chaînes
- PASS : hauteur commune T_n = T_j : c_n c_j = (A_nA_j/2)[cos(Δφ) + cos(2T u − Σφ)] ; le terme de différence est CONSTANT (battement nul), son annulation par fenêtre vaut 1 quelle que soit la fenêtre ; un double ON (d = 0) a Δφ = 0 : terme constant maximal (normalizedPairContribution_mul_sameHeight) — 20 configurations

## Mesures

- mesure : rapports successifs de fréquence T_{n+2}/T_{n+1} contre T_{n+1}/T_n : croissants sur une part seulement (E182) — cela ne réfute pas les trois propriétés précédentes : 149/298 croissants
- mesure : la contribution LISSÉE a sa propre phase φ_s = arg(ρ(ρ+1)) ≠ φ ; au contact brut C_3, |cos(T log C_3 − φ_s)| médian, min (les contacts bruts ne sont pas les contacts du lissé ; residueTerm_im_at_own_contact_ne_zero) : |φ_s − φ| médian 1.5661 rad ; |cos| médian 0.005, min 0.003
- mesure : écart ORDINAIRE g_r contre écart LOGARITHMIQUE L_r = log(1 + g_r/p_r) (primeGapLogRatio_eq_log_one_add) — médianes, et rapport L_r/(g_r/p_r) ∈ (0,1] : les deux lectures ne sont pas interchangeables : g médian 6, L médian 0.00168, L/(g/p) min 0.791 max 1.000 ; magnitudes M : 0 (0.33), 1 (0.42), ≥ 2 (0.25)
- mesure : chaînes de 3 Tours avec complément complet — parts médianes |interne|/|externe|/|résidu| de Σ|·| ; compensation interne |Σc|/Σ|c| (méd) ; annulation médiane du terme de DIFFÉRENCE par fenêtres de 12/24/36 événements, puis par plages de battement de 1/2/4 demi-tours ; terme de SOMME par plage de 1 demi-tour (fenêtres d'au moins deux points seulement ; une paire de zéros consécutifs ne couvre souvent qu'une plage de 1 demi-tour sur ce support) : 0.45 ; 0.34 ; 0.14 ; 0.549 ; 1.000/1.000/1.000 ; 0.856/0.481/0.436 (paires couvertes 1.00/0.95/0.69) ; 0.615 — une fenêtre de 12 événements couvre souvent moins d'un demi-tour du battement de différence (annulation ≈ 1 : peu de compensation OBSERVÉE) ; sur les plages adaptées au battement l'annulation tombe ; aucune borne uniforme n'en découle
- mesure : chaînes de 4 Tours avec complément complet — parts médianes |interne|/|externe|/|résidu| de Σ|·| ; compensation interne |Σc|/Σ|c| (méd) ; annulation médiane du terme de DIFFÉRENCE par fenêtres de 12/24/36 événements, puis par plages de battement de 1/2/4 demi-tours ; terme de SOMME par plage de 1 demi-tour (fenêtres d'au moins deux points seulement ; une paire de zéros consécutifs ne couvre souvent qu'une plage de 1 demi-tour sur ce support) : 0.43 ; 0.34 ; 0.15 ; 0.478 ; 1.000/1.000/1.000 ; 0.773/0.358/0.316 (paires couvertes 1.00/0.98/0.79) ; 0.618 — une fenêtre de 12 événements couvre souvent moins d'un demi-tour du battement de différence (annulation ≈ 1 : peu de compensation OBSERVÉE) ; sur les plages adaptées au battement l'annulation tombe ; aucune borne uniforme n'en découle
- mesure : chaînes de 10 Tours avec complément complet — parts médianes |interne|/|externe|/|résidu| de Σ|·| ; compensation interne |Σc|/Σ|c| (méd) ; annulation médiane du terme de DIFFÉRENCE par fenêtres de 12/24/36 événements, puis par plages de battement de 1/2/4 demi-tours ; terme de SOMME par plage de 1 demi-tour (fenêtres d'au moins deux points seulement ; une paire de zéros consécutifs ne couvre souvent qu'une plage de 1 demi-tour sur ce support) : 0.47 ; 0.30 ; 0.13 ; 0.290 ; 1.000/1.000/1.000 ; 0.725/0.164/0.144 (paires couvertes 1.00/0.99/0.92) ; 0.622 — une fenêtre de 12 événements couvre souvent moins d'un demi-tour du battement de différence (annulation ≈ 1 : peu de compensation OBSERVÉE) ; sur les plages adaptées au battement l'annulation tombe ; aucune borne uniforme n'en découle
- mesure : chaînes de 12 Tours avec complément complet — parts médianes |interne|/|externe|/|résidu| de Σ|·| ; compensation interne |Σc|/Σ|c| (méd) ; annulation médiane du terme de DIFFÉRENCE par fenêtres de 12/24/36 événements, puis par plages de battement de 1/2/4 demi-tours ; terme de SOMME par plage de 1 demi-tour (fenêtres d'au moins deux points seulement ; une paire de zéros consécutifs ne couvre souvent qu'une plage de 1 demi-tour sur ce support) : 0.52 ; 0.23 ; 0.15 ; 0.265 ; 1.000/1.000/1.000 ; 0.707/0.147/0.132 (paires couvertes 1.00/0.99/0.93) ; 0.622 — une fenêtre de 12 événements couvre souvent moins d'un demi-tour du battement de différence (annulation ≈ 1 : peu de compensation OBSERVÉE) ; sur les plages adaptées au battement l'annulation tombe ; aucune borne uniforme n'en découle
- mesure : hauteur commune — cos(Δφ) pour d = 0/0,05/0,1/0,2 (rang 2, 10, 50, 100, 200 : méd) ; annulation médiane du terme de SOMME par fenêtres de 12/24/36 et par plage d'un demi-tour du battement de somme 2T : d=0.0: cosΔφ 1.000000 ; d=0.05: cosΔφ 1.000000 ; d=0.1: cosΔφ 0.999999 ; d=0.2: cosΔφ 0.999996 ; somme : 0.222/0.146/0.107 ; 0.609 — à hauteur commune seul le battement de somme compense ; le terme de différence s'accumule linéairement avec le nombre de points (aucune fenêtre ne l'annule)

## Chaînes avec complément complet (≈ 40 chaînes par longueur, support des 1229 premiers)

| L | début | interne | externe | résidu | Σ I_n | compensation interne | annul. diff. 12/24/36 | annul. diff. battement 1/2/4 (nan : plage non couverte) | annul. somme battement 1 |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 1 | -0.1283 | -0.1361 | -0.0012 | -0.2656 | 0.538 | 1.000/1.000/1.000 | 0.936/0.152/0.084 | 0.572 |
| 3 | 29 | -0.0769 | -0.0476 | +0.0073 | -0.1172 | 0.444 | 1.000/1.000/1.000 | 0.248/0.351/0.436 | 0.615 |
| 3 | 57 | +0.0006 | -0.0289 | -0.0054 | -0.0337 | 0.552 | 1.000/1.000/1.000 | 0.606/0.481/0.293 | 0.650 |
| 3 | 85 | +0.0150 | -0.0112 | +0.0026 | +0.0064 | 0.601 | 1.000/1.000/1.000 | 0.720/0.488/0.541 | 0.599 |
| 3 | 113 | +0.0089 | -0.0115 | +0.0085 | +0.0059 | 0.609 | 1.000/1.000/1.000 | 0.847/0.710/0.515 | 0.618 |
| 3 | 141 | +0.0234 | -0.0116 | -0.0017 | +0.0100 | 0.706 | 1.000/1.000/1.000 | 0.871/0.661/0.583 | 0.616 |
| 3 | 169 | -0.0076 | -0.0138 | +0.0008 | -0.0207 | 0.480 | 1.000/1.000/1.000 | 0.827/0.638/0.417 | 0.666 |
| 3 | 197 | -0.0038 | +0.0184 | -0.0029 | +0.0118 | 0.485 | 1.000/1.000/1.000 | 0.709/0.474/0.344 | 0.630 |
| 3 | 225 | +0.0103 | -0.0167 | -0.0090 | -0.0154 | 0.653 | 1.000/1.000/1.000 | 0.398/0.449/0.279 | 0.594 |
| 3 | 253 | -0.0090 | +0.0103 | -0.0023 | -0.0010 | 0.350 | 1.000/1.000/1.000 | 0.929/0.693/0.441 | 0.564 |
| 3 | 281 | +0.0094 | -0.0071 | +0.0036 | +0.0059 | 0.699 | 1.000/1.000/1.000 | 0.610/0.425/0.444 | 0.588 |
| 4 | 8 | -0.5763 | +0.0420 | -0.0057 | -0.5400 | 0.375 | 1.000/1.000/1.000 | 0.542/0.135/0.184 | 0.651 |
| 4 | 36 | -0.1711 | +0.0333 | -0.0043 | -0.1421 | 0.293 | 1.000/1.000/1.000 | 0.699/0.271/0.338 | 0.660 |
| 4 | 64 | +0.0315 | +0.0177 | -0.0114 | +0.0379 | 0.528 | 1.000/1.000/1.000 | 0.691/0.204/0.173 | 0.598 |
| 4 | 92 | -0.0278 | -0.0075 | -0.0057 | -0.0410 | 0.359 | 1.000/1.000/1.000 | 0.757/0.269/0.222 | 0.618 |
| 4 | 120 | +0.0370 | +0.0437 | -0.0054 | +0.0752 | 0.576 | 1.000/1.000/1.000 | 0.826/0.358/0.371 | 0.648 |
| 4 | 148 | -0.0005 | -0.0080 | +0.0049 | -0.0036 | 0.449 | 1.000/1.000/1.000 | 0.684/0.303/0.230 | 0.629 |
| 4 | 176 | +0.0291 | +0.0295 | -0.0067 | +0.0519 | 0.611 | 1.000/1.000/1.000 | 0.759/0.306/0.247 | 0.657 |
| 4 | 204 | +0.0065 | +0.0042 | -0.0044 | +0.0064 | 0.523 | 1.000/1.000/1.000 | 0.561/0.428/0.299 | 0.642 |
| 4 | 232 | -0.0053 | -0.0052 | -0.0019 | -0.0124 | 0.392 | 1.000/1.000/1.000 | 0.664/0.267/0.423 | 0.611 |
| 4 | 260 | -0.0056 | +0.0022 | -0.0031 | -0.0065 | 0.390 | 1.000/1.000/1.000 | 0.878/0.433/0.284 | 0.633 |
| 4 | 288 | -0.0023 | -0.0112 | +0.0047 | -0.0089 | 0.406 | 1.000/1.000/1.000 | 0.808/0.338/0.260 | 0.609 |
| 10 | 15 | -0.0419 | +0.0702 | -0.0197 | +0.0086 | 0.289 | 1.000/1.000/1.000 | 0.660/0.127/0.112 | 0.644 |
| 10 | 43 | +0.2481 | +0.1091 | -0.0077 | +0.3495 | 0.328 | 1.000/1.000/1.000 | 0.643/0.136/0.119 | 0.639 |
| 10 | 71 | -0.0184 | -0.0376 | -0.0114 | -0.0673 | 0.272 | 1.000/1.000/1.000 | 0.629/0.128/0.141 | 0.614 |
| 10 | 99 | -0.0374 | +0.0344 | -0.0024 | -0.0054 | 0.259 | 1.000/1.000/1.000 | 0.740/0.164/0.140 | 0.611 |
| 10 | 127 | +0.0308 | -0.0416 | +0.0164 | +0.0056 | 0.317 | 1.000/1.000/1.000 | 0.729/0.175/0.121 | 0.628 |
| 10 | 155 | +0.0260 | -0.0021 | -0.0121 | +0.0118 | 0.315 | 1.000/1.000/1.000 | 0.748/0.188/0.146 | 0.612 |
| 10 | 183 | +0.0269 | -0.0127 | -0.0215 | -0.0073 | 0.341 | 1.000/1.000/1.000 | 0.729/0.163/0.175 | 0.622 |
| 10 | 211 | +0.0248 | -0.0127 | -0.0096 | +0.0025 | 0.297 | 1.000/1.000/1.000 | 0.739/0.193/0.144 | 0.612 |
| 10 | 239 | +0.0043 | -0.0005 | -0.0171 | -0.0132 | 0.309 | 1.000/1.000/1.000 | 0.829/0.199/0.161 | 0.619 |
| 10 | 267 | -0.0019 | +0.0058 | -0.0039 | +0.0001 | 0.289 | 1.000/1.000/1.000 | 0.668/0.153/0.149 | 0.610 |
| 12 | 1 | -2.7577 | +0.5372 | -0.0284 | -2.2490 | 0.262 | 1.000/1.000/1.000 | 0.583/0.105/0.107 | 0.666 |
| 12 | 29 | -0.2764 | -0.0188 | -0.0095 | -0.3047 | 0.216 | 1.000/1.000/1.000 | 0.716/0.137/0.115 | 0.638 |
| 12 | 57 | +0.0767 | +0.0213 | -0.0155 | +0.0825 | 0.277 | 1.000/1.000/1.000 | 0.726/0.143/0.118 | 0.627 |
| 12 | 85 | +0.0006 | -0.0285 | -0.0108 | -0.0387 | 0.258 | 1.000/1.000/1.000 | 0.702/0.137/0.137 | 0.629 |
| 12 | 113 | +0.0689 | +0.0142 | -0.0115 | +0.0715 | 0.283 | 1.000/1.000/1.000 | 0.703/0.140/0.124 | 0.628 |
| 12 | 141 | +0.0162 | -0.0303 | +0.0047 | -0.0094 | 0.275 | 1.000/1.000/1.000 | 0.749/0.146/0.146 | 0.616 |
| 12 | 169 | +0.0075 | -0.0029 | -0.0043 | +0.0004 | 0.285 | 1.000/1.000/1.000 | 0.769/0.156/0.130 | 0.625 |
| 12 | 197 | +0.0207 | +0.0138 | -0.0119 | +0.0225 | 0.294 | 1.000/1.000/1.000 | 0.679/0.160/0.119 | 0.631 |
| 12 | 225 | -0.0177 | -0.0070 | -0.0100 | -0.0348 | 0.215 | 1.000/1.000/1.000 | 0.664/0.154/0.152 | 0.621 |
| 12 | 253 | -0.0161 | +0.0005 | -0.0122 | -0.0278 | 0.227 | 1.000/1.000/1.000 | 0.711/0.152/0.133 | 0.618 |
| 12 | 281 | -0.0024 | -0.0077 | -0.0005 | -0.0105 | 0.253 | 1.000/1.000/1.000 | 0.682/0.145/0.141 | 0.620 |

## Hauteur commune (paire hypothétique β = 1/2 ± d à la hauteur T_n ; d = 0 : double ON)

| rang | d | cos Δφ | annul. diff. (12) | annul. somme 12/24/36 | annul. somme battement 2T |
|---|---|---|---|---|---|
| 2 | 0.0 | 1.000000 | 1.000 | 1.000/0.810/0.603 | 0.554 |
| 2 | 0.05 | 0.999989 | 1.000 | 1.000/0.810/0.603 | 0.554 |
| 2 | 0.1 | 0.999955 | 1.000 | 1.000/0.810/0.603 | 0.554 |
| 2 | 0.2 | 0.999819 | 1.000 | 1.000/0.810/0.603 | 0.554 |
| 10 | 0.0 | 1.000000 | 1.000 | 0.650/0.306/0.193 | 0.602 |
| 10 | 0.05 | 0.999998 | 1.000 | 0.650/0.306/0.193 | 0.602 |
| 10 | 0.1 | 0.999992 | 1.000 | 0.650/0.306/0.193 | 0.602 |
| 10 | 0.2 | 0.999968 | 1.000 | 0.650/0.306/0.193 | 0.602 |
| 50 | 0.0 | 1.000000 | 1.000 | 0.222/0.132/0.091 | 0.609 |
| 50 | 0.05 | 1.000000 | 1.000 | 0.222/0.132/0.091 | 0.609 |
| 50 | 0.1 | 0.999999 | 1.000 | 0.222/0.132/0.091 | 0.609 |
| 50 | 0.2 | 0.999996 | 1.000 | 0.222/0.132/0.091 | 0.609 |
| 100 | 0.0 | 1.000000 | 1.000 | 0.200/0.114/0.107 | 0.657 |
| 100 | 0.05 | 1.000000 | 1.000 | 0.200/0.114/0.107 | 0.657 |
| 100 | 0.1 | 1.000000 | 1.000 | 0.200/0.114/0.107 | 0.657 |
| 100 | 0.2 | 0.999999 | 1.000 | 0.200/0.114/0.107 | 0.657 |
| 200 | 0.0 | 1.000000 | 1.000 | 0.211/0.146/0.086 | 0.669 |
| 200 | 0.05 | 1.000000 | 1.000 | 0.211/0.146/0.086 | 0.669 |
| 200 | 0.1 | 1.000000 | 1.000 | 0.211/0.146/0.086 | 0.669 |
| 200 | 0.2 | 0.999999 | 1.000 | 0.211/0.146/0.086 | 0.669 |

## Bilan

Conservé et vérifié : les identités ON de couplage (fréquence accrue, pas rétréci, enveloppe atténuée dès que la hauteur progresse ; l'absence de monotonie des rapports successifs ne les
réfute pas) ; les contacts authentiques C_k = exp((φ + kπ)/T) ; la phase propre des contributions lissées (les contacts bruts ne sont pas les leurs) ; l'interaction complète D_n = E_n + 2I_n,
I_n = Σ_{n<j≤N}⟨c_j,c_n⟩ + ⟨r_N,c_n⟩, invariante par troncature ; la grammaire entière (classes a ∈ {0,2,4}, quatre transitions, magnitudes, alternance stricte des changements, planchers
cumulés, écart ordinaire ≠ logarithmique). Mesuré : sur les chaînes de 3/4/10/12 avec complément complet, l'annulation du terme de différence tombe sur les plages adaptées au battement
(T_n − T_j)L_r et reste proche de 1 sur une fenêtre de 12 événements (peu de compensation observée, aucune impossibilité) ; à hauteur commune le battement de différence est nul : le terme
cos(Δφ) est constant et s'accumule, seul le battement de somme (T_n + T_j)L_r compense. Aucune borne uniforme des sommes oscillantes n'en découle ; rien ici ne fixe la position radiale d'un membre.
