# E373 – canaux grammaticaux pondérés (seed 20261025, ~10 s avec zeros300.json en cache, ~45 s sans)

Exécution : `python3 e373_weighted_channels.py`. Sorties : `e373_results.json`, `e373_per_zero.csv` (O_j, B_j, W1−W5, borne d'Abel, pentes, 300 zéros × X=1e5,1e6), `e373_displacement.csv`, `e373_double_reference.csv`, `e373_insertion.csv`, `zeros300.json` (mpmath.zetazero, ON certifiés hors Lean, rangs 1–3 Lean).

## Poids (canal brut ψ)
w_n(ρ) = −2 Re[(p_{n+1}^ρ − p_n^ρ)/ρ]. C'est le terme `zeroTerm` (`ExplicitFormulaLink.lean` : q^ρ/ρ) de la paire (ρ, ρ̄) pris en différence aux deux bornes de l'écart (`FixedGapRaccords.lean`). Canal brut, PAS le lissé (`gapTerm`, `countingGapTerm` non utilisés). Transitions : p_n ≥ 5, p_n ≤ X, (a,b) = classes mod 6. O = G15 − G51, B = G11 − G55.

## Identités (vérifiées, 300 zéros, X = 1e5 et 1e6)
- B = (W1 − W5) − O : écart relatif max 2.3e−14. W1 − W5 = Σ χ(p_n) w_n : vérifié < 1e−9.
- O = Σ ((σ_n − σ_{n+1})/2) w_n = ½[σ_0 w_0 − σ_N w_{N−1} + Σ σ_n (w_n − w_{n−1})] : égalité à 3.2e−13 ; borne |O| ≤ (|w_0|+|w_{N−1}|+Σ|Δw|)/2 : max |O_j|/borne = 0.056.
- Grammaire brute inchangée : N11=16394, N15=22837, N51=22838, N55=16427 (78496 transitions ≤ 1e6), identiques dans toutes les configurations (mêmes transitions ; trivial par construction).
- Paire − double : pair et pair(−δ) sont le même ensemble {1/2±δ} ; écart de parité 0 (identité, non un test). Pente log–log de ‖paire − double‖₂ en δ (δ = 0.005…0.04) = 2.006 pour j=1,10,100 : ordre δ² (cohérent `radialCurvature_ge_sq`).

## Observations (mesures finies, aucune loi)
- Pente de croissance (maximum courant de |canal| cumulé, X = 1e4…1e6) ON, médiane 300 zéros : O 0.113, B 0.143, W1−W5 0.126 (marche cumulée oscillante, pas d'exposant propre). Paire déplacée (contrôle) − ON : dslope_O/B/W pour d=0.05 : 0.01–0.04 ; d=0.1 : 0.04–0.13 ; d=0.25 : 0.12–0.29 ; la pente rms par événement donne 0.026 / 0.081 / 0.248 (≈ d, indépendante de j). Les canaux cumulés O, B, W lisent Δβ de façon bruitée et non identique (B parfois ~0 à j=1, d≤0.1) ; l'estimateur par événement est le seul net.
- Paire / double, rapport L2 par famille (bloc 1e5–1e6, j quelconque) : d=0.05 : 0.21 ; d=0.1 : 0.93 ; d=0.25 : 11.3–11.4, contre cosh(d log x)−1 moyen 0.221 / 0.982 / 12.2 (rms 12.3). Les quatre familles (11,15,51,55) ont le même rapport à 1 % près (max/min ≤ 1.011) : l'asymétrie est répartie proportionnellement à la masse ON de chaque famille ; rapport L1 ~ 0.2156 / 0.956 / 11.7. (Écart de 4–8 % au cosh prédit, non expliqué ici.)
- Défauts signés par canal paire − double : dans `e373_double_reference.csv` (defect_O/B/W, 1e5 et 1e6) ; collectif ci-dessous.
- Collectif (direct = saut exact du reste ψ−x, demi-sauts aux bornes, puissances de premiers, terme −½log(1−x⁻²)) : Σ300 contre direct, résidu de troncature : événement rms 0.96–0.99 du direct ; canal à 1e6 : O direct −36670 vs Σ300 −22 ; B −2092 vs −84 ; W1−W5 −38762 vs −106. La troncature à 300 zéros ne reconstruit pas le direct (conditionnellement convergent, queue dominante).
- Contacts C_{j,k}, 361308 contacts : fraction dont la transition change sous déplacement d = 0.05/0.1/0.25 : 0.00458 / 0.00874 / 0.01964 ; prédiction Poisson sur la densité des premiers : 0.00459 / 0.00852 / 0.01867. Fraction des PREMIERS changeant de cellule k (E149) pour j=1,10,100 : rapport mesuré/|D|/π de 0.87–1.4 (ex. j=1,d=0.1 : 0.00213 vs 0.00225 ; j=100,d=0.25 : 0.00047 vs 0.00034).

## Contrôles (zéros FABRIQUÉS, aucun énoncé sur zêta)
- Déplacement j=1,10,100 × d∈{0.05,0.1,0.25} ; insertion à mi-hauteur de (10,11) et (100,101), d=0.1.
- Absorption à poids libres (moindres carrés, 299 autres zéros, sur transitions ≤ 1e5, colonnes normalisées) – « compensation à poids libres = contrôle, jamais de vrais zéros » : vs ON simple, résidu relatif 0.90–0.985 (dans) ; 1.0–1.2 (transport 1e5→1e6). Vs défaut paire − double : 0.89–0.985 dans, 1.006–1.15 en transport. Pas d'absorption même à l'intérieur (9588 équations, 299 inconnues) ; résidu de canal à 1e6 (O) 0.9–1.3 du défaut. Insertion : résidu 0.47–0.97 dans, 1.04–1.14 en transport.
- Dans cette étude T_{n+1} > T_n n'est invoqué nulle part. Aucune conclusion sur β = 1/2.

## Addendum Astra — 25 octobre 2026 : support des puissances corrigé

Le script historique omettait les puissances de 2 et 3 dans `Lam`, car P était déjà filtré à p≥5. Le script utilise désormais `all_primes` pour cette correction. Les sorties historiques restent conservées mais leurs valeurs du résidu `direct` et de `collective_truncation` ne sont plus validées comme exactes. Aucun recalcul numérique réalisé dans cet audit. Les références mpmath du cache sont numériques, sans certificat indépendant fourni ici. Voir `../ASTRA_D1012_BUILD_CAUSAL_CHALLENGE_20261025.md` pour la portée, la formule intégrale exacte du cosh et le plan de correction.
