# E264–E267 — Synchronisation locale des 300 zéros sur les écarts premiers (2026-10-14)

Campagne numérique, hors Lean (aucun fichier Lean touché). Scripts : `e264_e267_common.py` (noyau), `e264_matrice.py`,
`e265_reconstruction.py`, `e266_par_zero.py`, `e267_conjoint.py`, `e267bis_partial_contributions.py` (complément demandé par
l'auteur : contributions partielles, densité, annulations), `e264_figures_AC.py`, `make_metrics.py`. Métriques : `e264_e267_metrics.json`.
Durées : E264 70 s (dont ≈ 53 s pour la référence 5000 zéros × 5000 écarts), E265 5 s,
E266 2 s, E267 2 s, E267bis 46 s, figures ≈ 6 s ; total ≈ 2,5 min.

**Vocabulaire tenu partout** : *contribution individuelle* `C_{j,n}` d'un zéro à un écart ; *reconstruction partielle* `S_n^(N)`
(fond + correctif analytique + N zéros) ; *reconstruction complète* = limite N → ∞ (formule explicite, non formalisée dans le dépôt) ;
*reste de troncature* `E_n^(N) = ΔJ0_n − S_n^(N)` (zéros omis, jamais une « contradiction ») ; *correctif analytique* `R_n` (zéros triviaux).
Observation ≠ preuve. Aucun énoncé de ce rapport n'est un théorème.

## Statut des zéros (métadonnées, `E264_matrice/e264_metadata.json`)
- `experiments/data/odlyzko_zeros1_first5000.txt` (Odlyzko, ≈ 9 décimales), ρ_j = 1/2 + iT_j, multiplicité 1.
- j = 1..3 : ON démontrés dans Lean (coupures 15 / 22 / 28). j = 1..300 : ON et exhaustifs, certifiés **hors Lean** (Arb, E174).
  j = 301..5000 : numériques publiés, utilisés seulement comme référence de troncature.

## Conventions communes (reprises de E220 / E204 et de la définition Lean `smoothedRemainder`)
- **Canal J (formule exacte, écriture de l'auteur)** : contribution du zéro j à une portion [a, b] :
  `C_j(a, b) = −2 ∫_a^b t^(β_j − 1) cos(T_j log t) / log t dt`
  `= −2 Re ∫_a^b x^(ρ_j − 1)/log x dx = −2 Re[Ei(ρ_j log b) − Ei(ρ_j log a)]`, Ei principal `Ei(z) = −E1(−z) + iπ sgn(Im z)`,
  conjugué regroupé (sommation symétrique ±T). Aucune oscillation harmonique à amplitude fixe n'est utilisée comme substitut.
- Cible `ΔJ0_n = 1 + Σ 1/k` sur les `q^k ∈ ]p_n, p_(n+1)[`, k ≥ 2 (milieu des sauts : demi-saut 1/2 à chaque borne) ;
  fond `Δli_n = li(p_(n+1)) − li(p_n)` ; correctif `R_n = −∫ dt/(t(t² − 1) log t)` ; `S_n^(N) = Δli_n + Σ_(j ≤ N) C_(j,n) + R_n`.
  Ordre de sommation : hauteurs croissantes.
- **Canal ψ lissé** (loi par écart DÉMONTRÉE dans Lean, `prime_gap_synchronization`) : `Cψ_(j,n) = 2 Re[−(1/(ρ+1)) (q^ρ − p^ρ)/ρ]`,
  cible `Rψ(q) − Rψ(p)`, `Rψ(x) = Σ_(n<x) Λ(n)(1 − n/x) − [x/2 − log 2π + (ζ'/ζ)(−1)/x − Σ x^(−2k)/(2k(2k−1))]`.
  Le fond est celui de `smoothedZeroBackground` (rhv3_lean) ; il contient le terme `(ζ'/ζ)(−1)/x ≈ 1,985/x`, **omis dans E244**
  (sans lui, l'erreur du premier écart [2, 3] serait ≈ 0,33 au lieu de 2e−5). Deux canaux, deux matrices, deux cibles, jamais mélangés.
- Précision : scipy contre mpmath 30 décimales sur 220 cellules réparties : J max 8.1e-14 (médiane 8.5e-15),
  ψ max 1.2e-14 ; équivalence Ei ↔ intégrale (20 cellules, deux formes, quadrature mpmath) max 7.2e-14 ;
  quadrature 4 contre 16 sous-intervalles : différence nulle à 30 décimales ; `R_n` scipy contre mpmath 5.2e-26.
  Aucune anomalie de branche d'Ei (vérifié à T = 5000, log x = 10,8 contre `mp.ei`).

---

## E264 — Matrice des contributions locales (`E264_matrice/`, `data/e264_matrix.npz`)

**Hypothèse** : la matrice `C = (C_(j,n))`, 300 zéros × 5000 écarts (p_1 = 2 … p_5001 = 48 619), lue cellule par cellule, suffit à décrire la
synchronisation locale. **Formule** : ci-dessus. **Protocole** : Ei vectorisé (scipy `exp1`), contacts ON `C_k = exp((arctan 2T + kπ)/T)`
(formule `authentic_contacts`), phases `T log p` mod 2π, enveloppe au premier ordre `(2/log p)·|q^ρ − p^ρ|/|ρ|` (le `1/log x` gelé en p,
de sorte que `C/env ≈ cos(phase)` ; deux régimes : `T g/p ≪ 1` → `2 g p^(−1/2)/log p`, indépendant de T ; `T g/p ≫ 1` → `∝ 1/T`).
**Données** : `e264_cells.csv.gz` (300 × 1000 cellules : j, T_j, β, p_n, p_(n+1), g_n, Δli, C_J signée, |C_J|, C_ψ, phases, contacts et
positions relatives, enveloppe), `e264_targets_per_gap.csv` (5000 écarts : cibles, S et E pour N = 300 et 5000, deux canaux), npz complet.
**Résultat** : 298 922 contacts ON dans les 300 × 5000 cellules (10,2 % des cellules en contiennent au moins un) ; |C/env| ≤ 1 partout
(0,00 % de dépassement) ; saturation de la carte au 98e centile ±0.071.
**Interprétation** : la carte signée (fig. C) montre des bandes verticales (écarts) plus que des bandes horizontales (zéros) : à N fixé, c'est
l'écart qui organise les signes ; la carte normalisée est un cosinus de phase pur. **Limites** : la convention ON (β = 1/2) est imposée par les
données ; rien n'est lu sur β. **Conséquence Lean** : aucune ; les identités utilisées (`gapTerm`, contacts) sont déjà compilées.

![](figures/E264_A1_zeros_1_3_tours_individuelles.png)
![](figures/E264_A2_zeros_4_8_tours_individuelles.png)
![](figures/E264_A3_zeros_50_100_200_300_tours_individuelles.png)
Figures A : fond li(x) sur l'axe droit, contributions ponctuelles `−2 Re li(x^ρ)` sur l'axe gauche (deux axes, aucune autre transformation) ;
ronds blancs = contacts ON ; traits verticaux = premiers ; bandes = écarts.

![](figures/E264_C_cartes_thermiques.png)

## E265 — Reconstruction écart par écart (`E265_reconstruction/`)

**Hypothèse** : la reconstruction partielle converge vers ΔJ0 écart par écart. **Formule** : `S_n^(N)`, `E_n^(N)`. **Protocole** : N ∈ {1, 2, 3, 5, 10, 20,
50, 100, 200, 300} et 5000 (référence), chaque écart enregistré (`e265_errors_per_gap.csv`, 5000 lignes × 24 colonnes, deux canaux).
**Résultat** (table complète `e265_convergence_table.csv`, extrait) :

| N | plage | J médiane | J p95 | J max | ψ médiane | ψ p95 | ψ max |
|---|---|---|---|---|---|---|---|
| 1 | 1-50 (p ≤ 233) | 2.96e-01 | 9.31e-01 | 1.04e+00 | 2.06e-02 | 9.82e-02 | 1.59e-01 |
| 1 | 1-1000 (p ≤ 7927) | 4.42e-01 | 1.36e+00 | 3.31e+00 | 1.35e-02 | 7.46e-02 | 2.03e-01 |
| 2 | 1-50 (p ≤ 233) | 2.69e-01 | 7.84e-01 | 1.17e+00 | 1.60e-02 | 7.43e-02 | 1.29e-01 |
| 2 | 1-1000 (p ≤ 7927) | 4.31e-01 | 1.31e+00 | 3.11e+00 | 1.20e-02 | 6.23e-02 | 2.59e-01 |
| 3 | 1-50 (p ≤ 233) | 2.82e-01 | 8.52e-01 | 1.09e+00 | 1.53e-02 | 8.29e-02 | 1.49e-01 |
| 3 | 1-1000 (p ≤ 7927) | 4.26e-01 | 1.36e+00 | 3.23e+00 | 1.16e-02 | 5.93e-02 | 1.92e-01 |
| 5 | 1-50 (p ≤ 233) | 2.34e-01 | 6.29e-01 | 1.36e+00 | 1.18e-02 | 4.13e-02 | 7.85e-02 |
| 5 | 1-1000 (p ≤ 7927) | 4.30e-01 | 1.36e+00 | 3.03e+00 | 1.07e-02 | 5.42e-02 | 1.27e-01 |
| 10 | 1-50 (p ≤ 233) | 8.67e-02 | 6.72e-01 | 9.09e-01 | 6.75e-03 | 2.69e-02 | 4.82e-02 |
| 10 | 1-1000 (p ≤ 7927) | 4.12e-01 | 1.29e+00 | 2.87e+00 | 9.06e-03 | 4.58e-02 | 1.49e-01 |
| 20 | 1-50 (p ≤ 233) | 1.62e-01 | 4.51e-01 | 5.39e-01 | 4.20e-03 | 1.54e-02 | 2.35e-02 |
| 20 | 1-1000 (p ≤ 7927) | 4.17e-01 | 1.27e+00 | 2.98e+00 | 6.76e-03 | 3.65e-02 | 8.11e-02 |
| 50 | 1-50 (p ≤ 233) | 6.58e-02 | 2.59e-01 | 3.49e-01 | 1.06e-03 | 4.71e-03 | 6.09e-03 |
| 50 | 1-1000 (p ≤ 7927) | 3.95e-01 | 1.26e+00 | 3.25e+00 | 4.98e-03 | 2.39e-02 | 6.11e-02 |
| 100 | 1-50 (p ≤ 233) | 5.66e-02 | 1.77e-01 | 1.95e-01 | 4.95e-04 | 1.95e-03 | 3.89e-03 |
| 100 | 1-1000 (p ≤ 7927) | 3.62e-01 | 1.14e+00 | 2.92e+00 | 3.17e-03 | 1.56e-02 | 4.53e-02 |
| 200 | 1-50 (p ≤ 233) | 2.97e-02 | 1.48e-01 | 2.73e-01 | 2.05e-04 | 9.04e-04 | 1.06e-03 |
| 200 | 1-1000 (p ≤ 7927) | 3.14e-01 | 9.92e-01 | 2.41e+00 | 1.98e-03 | 9.35e-03 | 2.00e-02 |
| 300 | 1-50 (p ≤ 233) | 2.00e-02 | 8.92e-02 | 1.36e-01 | 1.14e-04 | 4.34e-04 | 5.12e-04 |
| 300 | 1-1000 (p ≤ 7927) | 2.80e-01 | 9.16e-01 | 1.94e+00 | 1.34e-03 | 5.95e-03 | 1.13e-02 |
| 5000 | 1-50 (p ≤ 233) | 2.70e-03 | 8.70e-03 | 1.18e-02 | 3.75e-06 | 2.19e-05 | 2.99e-05 |
| 5000 | 1-1000 (p ≤ 7927) | 4.47e-02 | 2.15e-01 | 3.45e-01 | 3.45e-05 | 2.09e-04 | 4.58e-04 |

- Référence 5000 zéros, canal J : médiane |E| = 2.70e-03 (50 écarts, p ≤ 233), 1.27e-02 (300),
  4.47e-02 (1000), 1.86e-01 (5000). La médiane glissante passe 1e−2 à l'écart 220 (p ≈ 1373).
  Lecture : la résolution de la somme tronquée est `π/T_N` en log x (5,8e−3 à N = 300, 5,8e−4 à N = 5000) ; 90 % des 1000 premiers écarts ont une
  largeur logarithmique > π/T_5000 mais le reste de troncature au bord (phénomène de Gibbs de la formule explicite) reste de l'ordre de 0,05–0,3 par écart.
  Le rapport somme 5000 / (ΔJ0 − Δli − R) a pour médiane 0.9985 et la corrélation vaut 0.9908 sur 1000 écarts.
- Canal ψ : médiane |E^(5000)| = 3.4e-05 (1000 écarts), max 1.7e-03 sur 5000 : la loi démontrée est reproduite
  à la troncature près (termes en 1/|ρ|² : convergence absolue).
- Signes (N = 300, 1000 écarts) : 50,9 % de contributions positives ; 49,2 % de changements de signe entre deux zéros consécutifs dans une même cellule ;
  **aucun écart dominé par une Tour** (part > 50 % : 0/1000 ; part dominante médiane 0.005, max 0.089) ;
  compensation interne (|Σ| < max_j |C|) sur 8.6 % des écarts ; annulation |Σ|/Σ|C| médiane 0.051 (p5 0,004, p95 0,142).
  Le zéro 1 est la plus grande contribution sur 5,5 % des écarts, les zéros 1–3 sur 15,6 %.
- Convention des sauts : les **différences** ΔJ0 par écart sont identiques pour les trois conventions (bornes premières, puissances intérieures ;
  écart max 7e-15) ; les **valeurs ponctuelles** `F(p) + Σ_5000 b_j(p)` aux 50 premiers nombres premiers s'écartent de J0(p) de
  1.5e-03 (médiane) pour la convention milieu contre 0.500 (gauche) et 0.500 (droite) : seule la convention
  milieu est cohérente avec la formule explicite ; pour les différences par écart elle est sans effet.

**Interprétation** : la convergence est monotone en médiane mais lente (conditionnelle) ; le p95 sur 1000 écarts reste ≈ 0,2 à N = 5000.
**Limites** : la référence est tronquée à 5000 zéros ; aucune borne de queue n'est démontrée ici. **Conséquence Lean** : aucune nouvelle identité ;
la loi par écart du canal J (formule explicite de Riemann) n'est pas formalisée dans le dépôt (seul le canal ψ l'est).

![](figures/E265_D_reconstruction_progressive.png)
![](figures/E265_F_zooms_synchronisation.png)

## E266 — Un zéro sur tous les écarts (`E266_par_zero/`)

**Hypothèse** : la suite `C_(j,1..1000)` d'un zéro porte une signature oscillatoire de période `2π/T_j` en log p et une enveloppe `∝ p^(−1/2)` (β = 1/2).
**Protocole** : alternances de signe ; période mesurée sur les changements de signe (brute, puis **résolue** : seulement les paires d'écarts de largeur
< π/(2T), sans aliasing) ; pente log-log de |C| en p, brute et normalisée par `g_n/log p_n` ; corrélation des 300 lignes (`e266_row_correlation.npz`).

| j | T_j | alternances | attendues T·Δlog p/π | période résolue (log p) | 2π/T | pente |C| | pente normalisée | frac. T g/p < 1 |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 32 | 37 | 0.4477 | 0.4445 | -0.474 | -0.423 | 0.98 |
| 2 | 21.022 | 45 | 55 | 0.3051 | 0.2989 | -0.469 | -0.417 | 0.97 |
| 3 | 25.011 | 49 | 66 | 0.2532 | 0.2512 | -0.469 | -0.417 | 0.97 |
| 5 | 32.935 | 65 | 87 | 0.1912 | 0.1908 | -0.431 | -0.380 | 0.96 |
| 10 | 49.774 | 89 | 131 | 0.1272 | 0.1262 | -0.419 | -0.367 | 0.94 |
| 50 | 143.112 | 189 | 377 | 0.0436 | 0.0439 | -0.215 | -0.163 | 0.82 |
| 100 | 236.524 | 266 | 624 | 0.0265 | 0.0266 | -0.103 | -0.052 | 0.71 |
| 200 | 396.382 | 361 | 1045 | 0.0160 | 0.0159 | 0.073 | 0.125 | 0.56 |
| 300 | 541.847 | 432 | 1429 | 0.0117 | 0.0116 | 0.206 | 0.258 | 0.45 |

- Période résolue / (2π/T_j) : médiane 0.998 sur les 300 zéros (la mesure brute donne 2,58 : biais d'aliasing, les écarts étant plus larges
  que la demi-période dès T g/p ≳ 1). Les alternances mesurées valent 0,38 fois le compte `T·Δlog p/π` (médiane) pour la même raison.
- Pente normalisée : -0.339 sur les 21 zéros dont plus de 90 % des écarts vérifient T g/p < 1 (référence −1/2 ; l'écart résiduel vient du
  cosinus de phase, non modélisé) ; elle croît avec T jusqu'à +0,26 (zéro 300) parce que l'enveloppe change de régime (`∝ 1/T` au lieu de `∝ g`).
- Largeurs : corrélation de |C|·√p·log p avec g_n : médiane 0,70 (zéro 1 : 0,77) ; |C| moyen grands écarts (g ≥ 10) ≈ 2,1–2,7 × petits (g ≤ 4).
- Corrélations entre lignes (1000 écarts) : médiane 0.0004, |corr| médian 0.020, 52 paires sur 44 850 avec |corr| > 0,5, toutes
  entre zéros voisins en hauteur (|corr| médian 0,46 pour ΔT < 1, 0,22 pour ΔT ∈ [1, 3[, 0,02 au-delà de 10) ; cinq premières valeurs propres 3,3 … 2,9
  (5,2 % de la trace) : pas de groupes au-delà des voisins en hauteur. Aucune hypothèse de même signe, même amplitude ou mêmes contacts n'a été posée.

**Interprétation** : la signature individuelle est entièrement décrite par (T_j, β = 1/2) et la grille des écarts ; les corrélations ne lisent que la
proximité des hauteurs. **Limites** : 1000 écarts ; aliasing au-delà. **Conséquence Lean** : identités déjà compilées (`gapTerm_sinh`, `pointCurve_*`).

![](figures/E266_suites_par_zero.png)
![](figures/E266_pentes_alternances_correlations.png)

## E267 — Conjoint et identités locales exactes (`E267_conjoint/`)

**Protocole** : vecteur `C_n ∈ R^300` par écart (`e267_per_gap_vectors.csv`), somme, sommes partielles (N = 10, 50, 100), dominantes, annulation,
autocorrélations, corrélation des vecteurs successifs, identités testées en mpmath.
- Rang auquel la somme partielle atteint 90 % de l'énergie Σ_j C² : médiane 266 sur 300 (énergie répartie) ; part d'énergie du zéro 1 : 0.013,
  zéros 1–10 : 0.096, zéros 1–100 : 0,52.
- Dépendance entre écarts successifs : autocorrélation (décalage 1) de la somme totale 0.128, de E^(300) -0.456, de E^(5000) -0.634
  (anticorrélation : le reste de troncature d'un écart est compensé au suivant ; c'est l'empreinte de Gibbs, pas un transfert de résidu, voir E267bis) ;
  corrélation des vecteurs C_n et C_(n+1) : médiane 0.732 (structures répétitives : deux écarts voisins voient les mêmes phases).
- Identités : (i) télescopage `Σ_(n∈fenêtre) C_(j,n) = −2 Re[Ei(ρ log p_fin) − Ei(ρ log p_début)]` : écart max 1.1e-16 (20 fenêtres × 300 zéros) ;
  (ii) linéarité (`gap_sum_linear`) : 1.3e-28 ; (iii) rapport somme 5000 / cible : médiane 0,999, p5 0,56, p95 1,40 (1000 écarts, |cible − fond| > 0,05) ;
  (iv) **facteur hyperbolique** `C_(ρ−) + C_(ρ+) − 2 C_(ρ0) = −2 Re ∫ 2(cosh(d t) − 1) e^(ρ0 t)/t dt` : d = 0,05 → 5.4e-17, d = 0,25 → 5.7e-31
  (T = T_1, 10 écarts) ; même identité sans le 1/t pour `gapTerm` (canal ψ) : 1.4e-16. Vérification numérique du théorème `countingGapTerm_mirror_pair` en préparation.

Aucune conclusion d'« indépendance » ni de « compensation impossible » n'est tirée.

![](figures/E267_B_contributions_locales.png)

## E267bis — Complément (correction de l'auteur) : contributions partielles, densité, annulations (`E267_conjoint/e267bis_*`)

- `EXACT_INTEGRAL_EQUALS_EI` : la formule de l'auteur `−2 ∫ t^(β−1) cos(T log t)/log t dt` coïncide avec `−2 Re[Ei(ρ log b) − Ei(ρ log a)]` sur 22 portions
  (écart max 2.1e-29, mpmath 30 déc.).
- Contributions partielles `C_j(p_n, x)` : 300 zéros × 200 écarts (les 50 écarts p < 233 + 150 échantillonnés jusqu'à p_5001) × 10 positions (9 intérieures
  équiréparties + la borne), avec la densité `D_j(x) = −2 x^(β−1) cos(T log x)/log x`, le fond `L(p_n, x)`, `J0(x) − J0(p_n)` (demi-saut 1/2 en p_n),
  la somme des 300 et le correctif R : `e267bis_partial_contributions.csv.gz` (600 000 lignes). Rapport |C_j(p_n, x)|/|L(p_n, x)| : médiane 0.0100,
  p95 0.088, max 1.25 (une contribution individuelle ne dépasse le fond de la portion que dans {<} 1 % des cas, aux plus petits p).
- `SIGN_CHANGE_POINTS_NE_CONTACTS` : annulations de la densité `x_(j,k) = exp((π/2 + kπ)/T_j)` dans les 200 écarts : 145485 points
  (contacts de phase : 145479) ; le décalage `log x_(j,k) − log C_k` (même indice k) vaut `arctan(1/(2T))/T` à 3e-15 près
  (identité compilée `extremum_contact_offset`), jamais nul (min 1.7e-06, max 2.5e-03) ; décalage au zéro le plus proche de la
  contribution ponctuelle `−2 Re li(x^ρ)` : médiane 4.0e-03, aucune coïncidence à 1e−6 : les trois familles de points sont distinctes
  (`e267bis_density_sign_changes.csv.gz`).
- Sommation symétrique (paires ±T regroupées par 2 Re, ordre croissant), demi-sauts explicités, **aucun résidu transféré d'un écart à l'autre** :
  `E^(300)(fenêtre) − Σ_n E_n^(300)` = 1e-14 sur 5 fenêtres (la reconstruction télescope exactement).
- Figures G (6 écarts : [2,3], [7,11], [23,29], [113,127], [997,1009], [6997,7001]) : fond L(p_n, x) ; contributions cumulées depuis p_n des zéros 1, 2, 3, 10, 100
  avec les `x_(j,k)` marqués ; `F_N(p_n, x) = L + Σ_(j≤N) C_j` pour N = 3, 10, 50, 300 contre `J0(x) − J0(p_n)` (escalier à demi-sauts).

![](figures/E267bis_G1_local_partial_reconstruction.png)
![](figures/E267bis_G2_local_partial_reconstruction.png)

---

## Tableau des verdicts

| Clé | Verdict | Valeur |
|---|---|---|
| PER_GAP_J_LAW | PASS sur les 220 premiers écarts (p ≤ 1373) ; au-delà reste de troncature > 1e−2 | médiane abs E^(5000) : 2.7e-03 (50), 1.3e-02 (300), 4.5e-02 (1000) |
| PER_GAP_PSI_LAW | PASS | médiane abs E^(5000) : 3.4e-05 (1000), max 1.7e-03 (5000) |
| INTEGRAL_EI_EQUIVALENCE | PASS | 7.2e-14 (seuil 1e−10) |
| EXACT_INTEGRAL_EQUALS_EI | PASS | 2.1e-29 (22 portions) |
| TELESCOPING_IDENTITY | PASS | 1.1e-16 (seuil 1e−12) ; aucun transfert 1e-14 |
| HYPERBOLIC_FACTOR_IDENTITY | PASS | d = 0,05 : 5.4e-17 ; d = 0,25 : 5.7e-31 |
| DOMINANT_TOWER_FRACTION | mesure | 0.000 (part > 50 %) ; part dominante médiane 0.005 |
| INTERNAL_CANCELLATION_FRACTION | mesure | 0.086 ; annulation médiane 0.051 |
| CONVERGENCE_TABLE | voir `E265_reconstruction/e265_convergence_table.csv` | médiane J (1000 écarts) : 0,44 (N=1) → 0,28 (N=300) → 0,045 (N=5000) |
| PARTIAL_CONTRIBUTIONS_DONE | PASS | 300 × 200 × 10 |
| SIGN_CHANGE_POINTS_NE_CONTACTS | PASS (distincts) | décalage = arctan(1/(2T))/T, min 1.7e-06 |

RH_FOUND = FALSE (aucune évaluation de RH n'est faite ici ; observations numériques, aucune borne démontrée).
