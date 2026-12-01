# E271–E288 — campagne

Les paires 1/2 ± d + iT sont des PERTURBATIONS HYPOTHÉTIQUES, jamais des zéros de zêta. Zéros 1–300 : certifiés ON et exhaustifs hors Lean (Arb, E174) ; 1–3 : démontrés ON dans Lean ; 301–5000 : numériques publiés.


## E271 — convergence en nombre de zéros, |E_n^{(N)}| par bande d'abscisse
| N | med|E| p∈[2,100) | med|E| p∈[100,1000) | med|E| p∈[1000,8000) | med|E| (tous) |
|---|---|---|---|---|
| 1 | 0.1490 | 0.3924 | 0.4684 | 0.4420 |
| 3 | 0.1728 | 0.3730 | 0.4604 | 0.4256 |
| 10 | 0.0599 | 0.3398 | 0.4535 | 0.4119 |
| 30 | 0.0360 | 0.2552 | 0.4532 | 0.4061 |
| 100 | 0.0126 | 0.1632 | 0.4410 | 0.3618 |
| 300 | 0.0082 | 0.0763 | 0.3680 | 0.2803 |
| 1000 | 0.0042 | 0.0331 | 0.1839 | 0.1459 |
| 3000 | 0.0009 | 0.0139 | 0.0927 | 0.0733 |
| 5000 | 0.0008 | 0.0090 | 0.0607 | 0.0447 |
- décroissance monotone de la médiane |E| avec N (toutes bandes) ; pente log-log (N ≥ 30) : PASS — pente -0.44 ; bande basse p<100 converge ~10× plus vite (filtre sinc : les hauts zéros n'y contribuent presque plus)

## E272 — précision : scipy (double) contre mpmath 30 et 50 décimales, 500 cellules
- scipy = mpmath 30 déc. à 1e−11 près (abs) ; mpmath 30 = 50 à 1e−25 : PASS — max |scipy − mp30| 3.8e-14, médiane 3.6e-15 ; max |mp30 − mp50| 0.0e+00 ; aucune quadrature : différences de Ei

## E273 — bornes premières, demi-sauts, puissances de premiers
Pour un écart entre deux premiers CONSÉCUTIFS, les conventions milieu (½ + ½), gauche (p_n compté, p_{n+1} non) et droite donnent le même incrément ΔJ0_n = 1 + Σ puissances intérieures : aucune puissance de premier ne tombe sur une borne. La convention ne joue que sur la VALEUR de J0 aux bornes, pas sur l'incrément d'un écart premier (elle jouerait pour une portion [a, b] à bornes arbitraires).
- écarts contenant ≥ 1 puissance de premier : 45 / 1000 (49 puissances) ; sans les puissances, résidu médian sur ces écarts 0.386 contre 0.097 avec
- les puissances de premiers (poids 1/k) sont nécessaires à la loi locale (résidu 300 zéros plus petit avec elles sur les écarts concernés) : PASS — 

## E274 — sensibilité à β : ∂_β C_J = −2Re[(q^ρ − p^ρ)/ρ] (= canal ψ brut), croissance en p ; séparation amplitude / fréquence
- ∂_β C et ∂_T C exacts (différences finies, 300 zéros × 1000 écarts) : PASS — écarts max 1.5e-09, 4.6e-09
- séparation exacte amplitude/fréquence de la densité : ∂_β D = log x · D (zéros x_k inchangés) ; ∂_T D = 2x^{β−1} sin(T log x) (déplace x_k : dx_k/dT = −x_k log x_k/T) : PASS — écarts max 7.3e-11, 1.9e-10 ; β agit sur l'enveloppe x^{β−1} seule, T sur la position des zéros de densité
- |∂_β C|/|C| médian par écart ≈ log m_n (écart relatif médian à log m : 0.000) ; enveloppe de |∂_β C| : 2 g p^{−1/2} (pente résiduelle de la médiane normalisée +0.411) ; norme globale ‖∂_β C‖/‖C‖ = 7.55

## E274bis — sensibilité radiale : forme fermée de ∂C/∂β, annulations oscillatoires, inversion de β à deux points depuis la densité
(1) ∂C_{β,T}(a,b)/∂β = −2 ∫_a^b x^{β−1} cos(T log x) dx = −2 Re[(b^{β+iT} − a^{β+iT})/(β+iT)] (forme fermée de l'auteur).
- différence finie centrale, pas 1e-05 : écart max absolu 1.47e-09 ; écart relatif max hors annulations (|∂C/∂β| ≥ 1e−3·max du zéro) 2.93e-08
- différence finie centrale, pas 1e-06 : écart max absolu 9.70e-10 ; écart relatif max hors annulations (|∂C/∂β| ≥ 1e−3·max du zéro) 3.01e-07
- RADIAL_DERIVATIVE_CLOSED_FORM : forme fermée = différence finie (300 zéros × 1000 écarts, β = 1/2, écart absolu < 1e−6) : PASS — 
- contrôle de la forme intégrale −2∫ x^{β−1} cos(T log x) dx par quadrature mpmath (6 cellules) : écart max 2.5e-13
- annulations oscillatoires (|∂C/∂β| < 1e−3·max du zéro, le cosinus change de signe dans l'écart) : 1209 cellules / 300000 = 0.0040 ; par zéro : min 0, médiane 4, max 13 écarts
- |∂C/∂β| / |C| médian 8.185 (≈ log m_n, médiane de log m sur les 1000 écarts 8.183) ; |∂C/∂β| médian par zéro : 1.166e-01, max 1.954e+00
- tabulation complète : e274bis_dC_dbeta_300x1000.csv ; par zéro (max, médiane) et par écart (max sur les zéros) : e274bis_resume.csv

(2) Inversion à deux points : β = 1 + log|(D(b) log b / cos(T log b)) / (D(a) log a / cos(T log a))| / log(b/a), T connu, cos ≠ 0.

| β vrai | max |β̂ − β| exact (20 zéros, 5 couples) | bruit 1e−6 : médiane |erreur| (log(b/a) = 0,1 / 1 / 4) | 1e−4 | 1e−2 |
|---|---|---|---|---|
| 0.5 | 2.0e-15 (100 inversions) | 8.8e-06 / 9.3e-07 / 2.6e-07 | 9.9e-04 / 9.5e-05 / 2.1e-05 | 9.9e-02 / 1.0e-02 / 2.7e-03 |
| 0.25 | 2.2e-15 (100 inversions) | 8.6e-06 / 1.1e-06 / 2.3e-07 | 1.0e-03 / 1.0e-04 / 2.4e-05 | 9.4e-02 / 8.1e-03 / 2.3e-03 |
| 0.4 | 3.6e-15 (100 inversions) | 8.5e-06 / 1.1e-06 / 2.5e-07 | 1.0e-03 / 8.4e-05 / 2.4e-05 | 8.4e-02 / 9.3e-03 / 2.2e-03 |
- TWO_POINT_BETA_INVERSION : β retrouvé à 1e−12 pour β = 1/2, 0,25 et 0,4 (20 zéros ; points β ≠ 1/2 HYPOTHÉTIQUES) : PASS — erreur sous bruit relatif ε : ≈ ε·√2/log(b/a) (loin des x_k) ; la formule retrouve β QUELLE QUE SOIT sa valeur : identifier n'est pas contraindre

(3) Objets INDÉPENDANTS de β : les seuls points de changement de signe de la densité, x_k = exp((π/2 + kπ)/T) (et donc le signe de D entre deux x_k). Objets DÉPENDANTS de β : la valeur de la densité (facteur x^{β−1}), la contribution intégrée C(a,b), l'enveloppe 2∫x^{β−1}/log x, les contacts de phase C_k (décalés de −arctan(β/T)/T), les croisements X_k de li (à l'ordre suivant), la sensibilité ∂C/∂β elle-même.
- ONLY_SIGN_CHANGES_BETA_INDEPENDENT : PASS — vérifié en E270 §0 (racines de D pour β = 0,25 / 0,5 / 0,75 : 2e−15) et E268 §2bis (2058 racines communes ρ−, ρ+, ρ0)

## E275 — sensibilité à T et comparaison des deux directions
- ‖∂_T C‖/‖∂_β C‖ par zéro : médiane 1.004, min 0.925, max 1.066 ; ∂_T C = 2Im[(q^ρ−p^ρ)/ρ] a la même enveloppe que ∂_β C (phase décalée de π/2 : rapport ≈ 1 sur 1000 écarts, non ≈ T)
- angle entre les colonnes (∂_β C, ∂_T C) sur 1000 écarts : médiane 90.0°, min 86.0°, max 94.1° (quasi orthogonales : jacobien bien conditionné sur 1000 écarts ; sur r petit, E269)

## E276 — paire miroir à hauteur égale : (C− + C+)/(2·C_ON) contre cosh(d log m) (PERTURBATIONS HYPOTHÉTIQUES)
| d | j | n écarts (résolus, |C| > 5 % enveloppe) | écart relatif médian à cosh(d log m) | p90 |
|---|---|---|---|---|
| 0.05 | 1 | 951 | 8.87e-08 | 2.36e-06 |
| 0.05 | 10 | 863 | 2.70e-07 | 4.25e-06 |
| 0.05 | 100 | 481 | 3.94e-07 | 2.93e-06 |
| 0.1 | 1 | 951 | 3.06e-07 | 8.41e-06 |
| 0.1 | 10 | 863 | 9.28e-07 | 1.49e-05 |
| 0.1 | 100 | 481 | 1.36e-06 | 1.03e-05 |
| 0.25 | 1 | 951 | 1.09e-06 | 3.34e-05 |
| 0.25 | 10 | 863 | 3.29e-06 | 5.69e-05 |
| 0.25 | 100 | 481 | 4.73e-06 | 3.80e-05 |
| 0.4 | 1 | 951 | 1.80e-06 | 5.71e-05 |
| 0.4 | 10 | 863 | 5.46e-06 | 9.54e-05 |
| 0.4 | 100 | 481 | 7.80e-06 | 6.32e-05 |
- facteur cosh(d log m) : écart relatif médian < 2 % sur les écarts résolus : PASS — exact pour la densité (D−+D+ = 2cosh(d log x)D0), approché pour l'intégrale car cosh varie sur l'écart (O(d g/p)) et le dénominateur s'annule près des x_k

## E277 — Tours ON de hauteurs consécutives (j, j+1), 299 couples
- corrélation C_j · C_{j+1} : médiane +0.009, |corr| max 0.934 ; ‖C_j − C_{j+1}‖/‖C_j‖ médian 1.40 (Tours quasi indépendantes écart par écart)
- rapport d'enveloppe RMS : canal J 1.004 (attendu 1 : enveloppe 2g p^{−1/2}/log p indépendante de |ρ|, dégradée par le filtre sinc aux grands T) ; canal ψ brut : rapport/(|ρ_{j+1}|/|ρ_j|) médian 0.994 ; canal ψ lissé : rapport/(|ρ_{j+1}(ρ_{j+1}+1)|/|ρ_j(ρ_j+1)|) médian 0.993
- hiérarchie d'enveloppe |ρ_j|/|ρ_{j+1}| : propre aux canaux ψ (brut ≈ 1/|ρ|, lissé ≈ 1/|ρ(ρ+1)|), absente du canal J : PASS — 

## E278 — changements de signe de C_{j,n} le long des écarts ; densité ≈ T/π par unité de log
- suite brute des 1000 écarts : densité mesurée/prédite médiane 0.657 (zéros 1–20), 0.382 (1–300) : sous-échantillonnage, un écart non résolu (T g/p ≥ 0,5) contient plusieurs zéros de densité et n'en montre qu'un changement de signe au plus (448 max)
- sur les écarts résolus : densité mesurée/prédite médiane 1.000 (zéros 1–20), 0.977 (1–300, 0 zéros sans écart résolu)
- densité de changements de signe ≈ T/π par unité de log sur les écarts résolus (zéros 1–20, à 15 %) : PASS — un changement de signe par zéro de densité x_k = exp((π/2+kπ)/T)

## E279 — compensation entre DEUX Tours dans un même écart
| N | fraction des couples à signes opposés qui se compensent (|somme| < min) | |Σ|/Σ|C| médian | p10 | p90 |
|---|---|---|---|---|
| 3 | 0.489 | 0.338 | 0.106 | 1.000 |
| 10 | 0.583 | 0.185 | 0.025 | 0.522 |
| 30 | 0.575 | 0.152 | 0.027 | 0.366 |
| 100 | 0.568 | 0.078 | 0.013 | 0.212 |
| 300 | 0.545 | 0.051 | 0.010 | 0.124 |
Référence hasard : deux amplitudes indépendantes de même enveloppe et phases uniformes : P(signes opposés) = 1/2, P(rapport < 2 | opposés) ≈ 0,5–0,6 selon la loi d'amplitude (|cos| : 0,59).

## E280 — compensation entre plusieurs Tours : |Σ_{j≤N} C_j| / Σ_{j≤N} |C_j| (ci-dessus) ; Σ|C| croît comme N, |Σ| reste borné par la cible
- Σ_{j≤N}|C_j| médian : N=3: 0.06, N=10: 0.20, N=30: 0.59, N=100: 1.98, N=300: 5.51 ; |Σ_{j≤300} C_j| médian 0.230 ; cible médiane 0.450
- compensation collective : |Σ|/Σ|C| médian décroît avec N et vaut < 0,15 à N = 300 : PASS — 0.051

## E288 — stabilité des statistiques d'E279/E280 sur cinq fenêtres de premiers
| fenêtre | n écarts | N=10 : fraction compensante | |Σ|/Σ|C| | N=300 : fraction compensante | |Σ|/Σ|C| |
|---|---|---|---|---|---|
| [2, 53) | 15 | 0.397 | 0.150 | 0.313 | 0.032 |
| [53, 149) | 19 | 0.575 | 0.313 | 0.303 | 0.078 |
| [149, 233) | 16 | 0.588 | 0.302 | 0.338 | 0.070 |
| [1000, 1500) | 71 | 0.597 | 0.349 | 0.541 | 0.069 |
| [5000, 7000) | 231 | 0.608 | 0.130 | 0.582 | 0.047 |
- fraction compensante stable entre fenêtres à N = 10 (fenêtres ≥ 53, écart max à la médiane < 0,1) : PASS — N=10 : 0.575, 0.588, 0.597, 0.608 (≈ 0,59, valeur du hasard à phases uniformes)
- OBSERVATION : à N = 300 la fraction compensante dérive avec p (0.313, 0.303, 0.338, 0.541, 0.582) : aux petits p la plupart des 300 Tours ne sont pas résolues (T g/p ≥ 0,5), leurs contributions sont filtrées (sinc) et de petite amplitude, la statistique des couples est alors dominée par des couples très inégaux (rapport > 2) ; aux grands p plus de Tours sont résolues et la fraction revient vers 0,59. |Σ|/Σ|C| (N=300) : 0.032, 0.078, 0.070, 0.069, 0.047.

## E281 — rang effectif de la matrice 300 × 1000 (valeurs singulières), colinéarité des lignes
- canal J : σ₁ 1.808e+00, σ₃₀₀ 6.090e-02, conditionnement 2.97e+01, rang à 1e−3 : 300, à 1e−6 : 300 ; |cos| max entre deux lignes 0.934 (zéros [298, 299])
- canal ψ lissé : σ₁ 7.141e-01, σ₃₀₀ 7.349e-04, conditionnement 9.72e+02, rang à 1e−3 : 300, à 1e−6 : 300 ; |cos| max entre deux lignes 0.918 (zéros [298, 299])
- rang plein 300 dans les deux canaux (signatures linéairement indépendantes sur 1000 écarts) : PASS — |cos| max entre lignes pour les zéros 1–100 : 0.720 ; pour les zéros hauts consécutifs (298, 299 : ΔT = 0.418) |cos| = 0.934 : lignes presque colinéaires car seuls les petits p (non résolus, filtrés) portent leur contribution ; indépendance linéaire conservée, conditionnement 30

## E282 — reconstruction inverse (β, T) pour les zéros 1–20, r = 10 premiers écarts, bruit 0 et 1e−4
| j | erreur β (exact) | erreur T (exact) | erreur β (bruit 1e−4) | erreur T (bruit 1e−4) |
|---|---|---|---|---|
| 1 | +0.0e+00 | +0.0e+00 | -6.4e-06 | -7.6e-06 |
| 2 | +0.0e+00 | +0.0e+00 | -7.9e-06 | +1.5e-06 |
| 3 | +0.0e+00 | +0.0e+00 | -1.9e-05 | -5.7e-05 |
| 4 | +0.0e+00 | +0.0e+00 | +8.1e-06 | +4.9e-05 |
| 5 | +0.0e+00 | +0.0e+00 | +2.6e-06 | +2.2e-06 |
| 6 | +0.0e+00 | +0.0e+00 | +2.3e-05 | +1.8e-05 |
| 7 | +0.0e+00 | +0.0e+00 | -1.2e-05 | -5.5e-06 |
| 8 | +0.0e+00 | +0.0e+00 | -2.2e-05 | +4.0e-05 |
| 9 | +0.0e+00 | +0.0e+00 | +1.7e-06 | -1.5e-06 |
| 10 | +0.0e+00 | +0.0e+00 | +1.2e-05 | +2.4e-06 |
| 11 | +0.0e+00 | +0.0e+00 | +6.4e-06 | +9.0e-06 |
| 12 | +0.0e+00 | +0.0e+00 | +7.6e-06 | +1.5e-06 |
| 13 | +0.0e+00 | +0.0e+00 | +1.7e-05 | -4.9e-06 |
| 14 | +0.0e+00 | +0.0e+00 | -5.9e-06 | +2.9e-05 |
| 15 | +0.0e+00 | +0.0e+00 | -2.5e-05 | +7.7e-06 |
| 16 | +0.0e+00 | +0.0e+00 | +1.2e-05 | -4.4e-06 |
| 17 | +0.0e+00 | +0.0e+00 | -9.4e-06 | +3.8e-05 |
| 18 | +0.0e+00 | +0.0e+00 | -1.2e-05 | -7.7e-06 |
| 19 | +0.0e+00 | +0.0e+00 | -8.9e-06 | -1.6e-05 |
| 20 | +0.0e+00 | +0.0e+00 | -1.8e-06 | -1.3e-05 |
- 20/20 zéros retrouvés exactement (< 1e−8) sans bruit ; erreur < 1e−2 à bruit 1e−4 : PASS — max exact 0.0e+00, max bruité 5.7e-05

## E283 — classifieur « OFF si |contribution locale| > enveloppe ON exacte 2∫e^{t/2}/t dt » : 300 vrais ON, paires hypothétiques
- FALSE_POSITIVE_RATE_ON = 0 sur les 300 zéros ON (|C| ≤ enveloppe est une identité : jamais de faux positif) : PASS — max |C|/enveloppe 0.999995

| d | horizon p_max | taux de détection (T_1, T_2, T_3, T_10, T_100, T_300) | premier p détecté (T_1) |
|---|---|---|---|
| 0.01 | 100 | 0.00 (000000) | None |
| 0.01 | 1000 | 0.67 (111100) | 977.0 |
| 0.01 | 7000 | 1.00 (111111) | 977.0 |
| 0.05 | 100 | 0.00 (000000) | None |
| 0.05 | 1000 | 0.67 (111100) | 107.0 |
| 0.05 | 7000 | 1.00 (111111) | 107.0 |
| 0.1 | 100 | 0.50 (111000) | 67.0 |
| 0.1 | 1000 | 1.00 (111111) | 67.0 |
| 0.1 | 7000 | 1.00 (111111) | 67.0 |
| 0.2 | 100 | 0.67 (111100) | 17.0 |
| 0.2 | 1000 | 1.00 (111111) | 17.0 |
| 0.2 | 7000 | 1.00 (111111) | 17.0 |
| 0.25 | 100 | 0.67 (111100) | 17.0 |
| 0.25 | 1000 | 1.00 (111111) | 17.0 |
| 0.25 | 7000 | 1.00 (111111) | 17.0 |
| 0.4 | 100 | 0.67 (111100) | 11.0 |
| 0.4 | 1000 | 1.00 (111111) | 11.0 |
| 0.4 | 7000 | 1.00 (111111) | 11.0 |
Lecture : la paire est comparée au DOUBLE ON de même comptage (enveloppe 2·ENV) ; un membre haut seul dépasse l'enveloppe simple dès p^d > 1, un membre bas jamais. Détection ⟺ il existe un écart où |cos| est assez proche de 1 avec cosh(d log m) > 1/|cos| : garantie pour d log p ≳ 0,1–0,3 selon la phase.
BLIND_ZONE : non détectées : d=0.01|pmax=100, d=0.05|pmax=100 ; détection partielle : d=0.01|pmax=1000, d=0.05|pmax=1000, d=0.1|pmax=100, d=0.2|pmax=100, d=0.25|pmax=100, d=0.4|pmax=100

## E284 — contre-modèles : (i) monde témoin W_δ = ζ(s−δ)ζ(s+δ), canal ψ LISSÉ ; (ii) remplacement d'un zéro par 1/4 + iT
- ζ (contrôle) : N = 300 : erreur relative médiane brute 0.0914, Cesàro 0.2010 (cible médiane 0.014)
- ζ (contrôle) : N = 5000 : erreur relative médiane brute 0.0025, Cesàro 0.0205 (cible médiane 0.014)
- W_δ, δ = 0.1 : N = 300 : erreur relative médiane brute 0.0918, Cesàro 0.2017 (cible médiane 0.037)
- W_δ, δ = 0.1 : N = 5000 : erreur relative médiane brute 0.0025, Cesàro 0.0205 (cible médiane 0.037)
- W_δ, δ = 0.25 : N = 300 : erreur relative médiane brute 0.0918, Cesàro 0.2070 (cible médiane 0.099)
- W_δ, δ = 0.25 : N = 5000 : erreur relative médiane brute 0.0026, Cesàro 0.0203 (cible médiane 0.099)
- WITNESS_WORLD_LOCAL_LAW_HOLDS : la loi locale par écart (canal ψ lissé) tient dans W_δ avec SES poids Λ(n)(n^δ+n^{−δ}) et son fond à pôles 1 ± δ, tous zéros hors ligne : PASS — même convergence que pour ζ : la loi locale est aveugle à la position radiale dès que les poids sont ceux du monde
- remplacement du zéro 10 par 1/4 + iT_10 (hypothétique) : λ = 1.000101 ∈ [1, e^{1/(2T²)}) : True ; même nombre de contacts True ; contacts = ligne × λ (écart max 2.0e-15) ; pas π/T inchangé ; défaut de reconstruction ‖C(1/4) − C(1/2)‖/‖résidu 300‖ = 0.07, max |défaut|/enveloppe 0.89
- COUNTERMODEL (ii) : contrats géométriques (fenêtre de phase, contacts translatés, pas) satisfaits ; défaut de reconstruction NON NUL si les autres sont inchangées : PASS — le défaut (7 % de la norme du résidu de troncature à 300 zéros, jusqu'à 0,89 enveloppe par écart) n'est PAS discernable du résidu de troncature à 300 zéros : il ne l'est que contre la famille complète (unicité spectrale), cf. E244 T4

## E285 — positivité et comptage
- ΔJ0_n ≥ 1 sur les 1000 écarts (= 1 sur 955 écarts, > 1 sur 45) : PASS — 
- Σ_{j≤300} C_j : 638 écarts > 0, 362 < 0 ; cible ΔJ0 − Δli − R : 611 > 0, 389 < 0 ; corrélation S_300 · cible 0.725
- relation avec N(T) : N(T) est une fonction de la hauteur, la somme locale une fonction de l'écart ; corrélation de S_300(n) avec l'indice n : +0.002 ; aucune lecture de N(T) dans Σ_j C_{j,n} (la hauteur n'y entre que par les phases T_j log p)

## E286 — les 20 écarts relativement les plus larges (g/p) : domination, compensation
| p | q | g/p | ΔJ0 | cible | S_300 | Tour dominante | part du dominant Σ|C| | |Σ|/Σ|C| |
|---|---|---|---|---|---|---|---|---|
| 3 | 5 | 0.667 | 1.50 | +0.059 | +0.057 | 2 | 0.054 | 0.014 |
| 7 | 11 | 0.571 | 1.83 | +0.002 | +0.001 | 6 | 0.034 | 0.000 |
| 2 | 3 | 0.500 | 1.00 | -0.018 | -0.023 | 2 | 0.062 | 0.005 |
| 5 | 7 | 0.400 | 1.00 | -0.117 | -0.121 | 1 | 0.071 | 0.032 |
| 13 | 17 | 0.308 | 1.25 | -0.229 | -0.237 | 1 | 0.088 | 0.061 |
| 23 | 29 | 0.261 | 1.83 | -0.010 | -0.019 | 1 | 0.044 | 0.005 |
| 19 | 23 | 0.211 | 1.00 | -0.315 | -0.307 | 1 | 0.059 | 0.082 |
| 31 | 37 | 0.194 | 1.20 | -0.502 | -0.496 | 1 | 0.089 | 0.111 |
| 11 | 13 | 0.182 | 1.00 | +0.195 | +0.204 | 1 | 0.082 | 0.053 |
| 47 | 53 | 0.128 | 1.50 | -0.034 | -0.027 | 2 | 0.055 | 0.005 |
| 113 | 127 | 0.124 | 1.83 | -1.091 | -1.113 | 2 | 0.066 | 0.181 |
| 17 | 19 | 0.118 | 1.00 | +0.308 | +0.309 | 1 | 0.070 | 0.073 |
| 53 | 59 | 0.113 | 1.00 | -0.491 | -0.460 | 1 | 0.065 | 0.088 |
| 37 | 41 | 0.108 | 1.00 | -0.092 | -0.097 | 3 | 0.054 | 0.023 |
| 61 | 67 | 0.098 | 1.17 | -0.276 | -0.271 | 3 | 0.052 | 0.052 |
| 43 | 47 | 0.093 | 1.00 | -0.051 | -0.042 | 1 | 0.060 | 0.009 |
| 89 | 97 | 0.090 | 1.00 | -0.765 | -0.739 | 3 | 0.053 | 0.136 |
| 73 | 79 | 0.082 | 1.00 | -0.386 | -0.414 | 2 | 0.053 | 0.078 |
| 83 | 89 | 0.072 | 1.00 | -0.347 | -0.365 | 1 | 0.047 | 0.062 |
| 139 | 149 | 0.072 | 1.00 | -1.012 | -0.996 | 4 | 0.040 | 0.155 |
- part médiane du dominant 0.057 (aucune Tour ne domine : la compensation est collective) ; dominant = zéro 1 sur 10/20

## E287 — un contact de phase tombe-t-il sur un premier ? (zéros 1–300, contacts dans [2, 7927])
- 245226 contacts ; fraction à moins de 0,5 d'un premier : 0.2632 contre hasard (uniforme en log) 0.2640 ; distance médiane 1.10 contre 1.10 ; distance relative médiane (d/x) 8.62e-03 contre 8.62e-03
- les contacts de phase ne sont pas liés aux premiers (fraction à < 0,5 d'un premier = hasard à 20 % près) : PASS — 

Temps : 17.1 s
