# E204 — trois Tours dans le champ de comptage autour de li(x)

Durée 155 s ; grille 5000 points en log x sur [2, 1e5] ; 5000 zéros d'Odlyzko.

## Contrôles

- Ei vectorisé = mpmath.ei (branche principale) : PASS — écart 2.8e-17 en u = 1,7, T_1
- formule explicite (canal J) : RMS(R_J - S_N) décroît de N = 3 à 5000 (observation) : PASS — RMS(R_J - S_3) = 1.561, RMS(R_J - S_5000) = 0.199 sur x in [2, 1e5]
- zéro 1 : T restitué par deux extrema consécutifs = T (identité, sans beta) : PASS — écart max 1.8e-13, 48 étages
- zéro 1 : beta restitué par l'inversion au contact de Tour = 1/2 (identité) : PASS — écart max 1.9e-13
- zéro 1 : contacts avec l'axe li trouvés entre extrema consécutifs : PASS — 48 contacts X_k sur 48 étages
- zéro 1 : beta = 1/2 est racine de Re Ei((beta+iT) log X_k) = 0 : PASS — 48/48
- zéro 1 : un contact X_k détermine beta (racine unique dans ]0,1[) (observation) : PASS — racine unique sur 48/48
- zéro 1 : C_k < D_k < C_(k+1) (Lean modulationExtremum_mem_cell) : PASS — 48/48
- zéro 1 : |Delta b_k| <= 2 C_k^(beta-1) L_k (Lean stageModulation_abs_le) : PASS — 48/48
- zéro 1 : X_k est dans l'étage k-1 (entre D_(k-1) et D_k, cellule de Tour lue) : PASS — décalage de cellule X_k vs k : [-1]
- zéro 2 : T restitué par deux extrema consécutifs = T (identité, sans beta) : PASS — écart max 1.6e-13, 71 étages
- zéro 2 : beta restitué par l'inversion au contact de Tour = 1/2 (identité) : PASS — écart max 7.9e-13
- zéro 2 : contacts avec l'axe li trouvés entre extrema consécutifs : PASS — 71 contacts X_k sur 71 étages
- zéro 2 : beta = 1/2 est racine de Re Ei((beta+iT) log X_k) = 0 : PASS — 71/71
- zéro 2 : un contact X_k détermine beta (racine unique dans ]0,1[) (observation) : PASS — racine unique sur 71/71
- zéro 2 : C_k < D_k < C_(k+1) (Lean modulationExtremum_mem_cell) : PASS — 71/71
- zéro 2 : |Delta b_k| <= 2 C_k^(beta-1) L_k (Lean stageModulation_abs_le) : PASS — 71/71
- zéro 2 : X_k est dans l'étage k-1 (entre D_(k-1) et D_k, cellule de Tour lue) : PASS — décalage de cellule X_k vs k : [-1]
- zéro 3 : T restitué par deux extrema consécutifs = T (identité, sans beta) : PASS — écart max 4.4e-13, 85 étages
- zéro 3 : beta restitué par l'inversion au contact de Tour = 1/2 (identité) : PASS — écart max 7.3e-13
- zéro 3 : contacts avec l'axe li trouvés entre extrema consécutifs : PASS — 85 contacts X_k sur 85 étages
- zéro 3 : beta = 1/2 est racine de Re Ei((beta+iT) log X_k) = 0 : PASS — 85/85
- zéro 3 : un contact X_k détermine beta (racine unique dans ]0,1[) (observation) : PASS — racine unique sur 85/85
- zéro 3 : C_k < D_k < C_(k+1) (Lean modulationExtremum_mem_cell) : PASS — 85/85
- zéro 3 : |Delta b_k| <= 2 C_k^(beta-1) L_k (Lean stageModulation_abs_le) : PASS — 85/85
- zéro 3 : X_k est dans l'étage k-1 (entre D_(k-1) et D_k, cellule de Tour lue) : PASS — décalage de cellule X_k vs k : [-1]
- zéro 1 : signe du reste propagé r_(n-1)(D_k) = signe de b_n(D_k) (observation) : FAIL — exact (escalier) 38/48 ; reconstruit 5000 zéros 38/48 ; corr 0.629 / 0.624 ; part médiane |b_n|/(|b_n|+|complément|) 0.553
- zéro 2 : signe du reste propagé r_(n-1)(D_k) = signe de b_n(D_k) (observation) : FAIL — exact (escalier) 48/71 ; reconstruit 5000 zéros 47/71 ; corr 0.477 / 0.341 ; part médiane |b_n|/(|b_n|+|complément|) 0.456
- zéro 3 : signe du reste propagé r_(n-1)(D_k) = signe de b_n(D_k) (observation) : FAIL — exact (escalier) 63/85 ; reconstruit 5000 zéros 66/85 ; corr 0.231 / 0.352 ; part médiane |b_n|/(|b_n|+|complément|) 0.420
- zéro 1 : le reste propagé r_0 (premiers + zéros < 1) restitue T_1 (observation) : PASS — T ajusté 14.136 (publié 14.134725), beta ajusté 0.50, part expliquée 0.226
- zéro 2 : le reste propagé r_1 (premiers + zéros < 2) restitue T_2 (observation) : PASS — T ajusté 21.024 (publié 21.022040), beta ajusté 0.50, part expliquée 0.131
- zéro 3 : le reste propagé r_2 (premiers + zéros < 3) restitue T_3 (observation) : PASS — T ajusté 25.010 (publié 25.010858), beta ajusté 0.50, part expliquée 0.114
- enveloppes ordonnées 2 sqrt(x)/(|rho_n| log x) : n = 1 > 2 > 3 en tout x (|rho| croît avec T) : PASS — rapports 1/|rho| : 0.07070, 0.04756, 0.03997
- b_2 et b_3 sous l'enveloppe du premier (observation, x > 2,5) : PASS — fraction 1.000 et 1.000
- énergie (moyenne de b_n^2 sur la grille en log x) décroissante (observation) : PASS — 0.897, 0.393, 0.284

## Contacts par zéro (extrait : 6 premiers étages ; table complète e204_contacts.csv)

| zéro | k | C_k (Tour) | X_k (axe li) | D_k (extremum) | li(D_k) | b(D_k) | enveloppe | L_k | T restitué | β (C_k) | β (X_k) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 3 | 2.171483 | 1.957163 | 2.176922 | 1.28577 | +0.26557 | 0.26820 | 0.61002 | 14.134725142 | 0.500000000 | 0.500000000000 |
| 1 | 4 | 2.711959 | 2.440129 | 2.718751 | 1.89559 | -0.23188 | 0.23312 | 0.60855 | 14.134725142 | 0.500000000 | 0.500000000000 |
| 1 | 5 | 3.386957 | 3.044228 | 3.395440 | 2.50428 | +0.21249 | 0.21315 | 0.63285 | 14.134725142 | 0.500000000 | 0.500000000000 |
| 1 | 6 | 4.229959 | 3.799176 | 4.240554 | 3.13752 | -0.20118 | 0.20156 | 0.67715 | 14.134725142 | 0.500000000 | 0.500000000000 |
| 1 | 7 | 5.282783 | 4.742297 | 5.296015 | 3.81527 | +0.19499 | 0.19522 | 0.73978 | 14.134725142 | 0.500000000 | 0.500000000000 |
| 1 | 8 | 6.597651 | 5.920300 | 6.614176 | 4.55586 | -0.19235 | 0.19250 | 0.82111 | 14.134725142 | 0.500000000 | 0.500000000000 |
| 2 | 5 | 2.272327 | 2.115023 | 2.274899 | 1.40826 | +0.17382 | 0.17453 | 0.40910 | 21.022039639 | 0.500000000 | 0.500000000000 |
| 2 | 6 | 2.638596 | 2.454748 | 2.641583 | 1.81731 | -0.15871 | 0.15914 | 0.40697 | 21.022039639 | 0.500000000 | 0.500000000000 |
| 2 | 7 | 3.063904 | 2.849423 | 3.067372 | 2.22430 | +0.14835 | 0.14862 | 0.41337 | 21.022039639 | 0.500000000 | 0.500000000000 |
| 2 | 8 | 3.557765 | 3.307837 | 3.561792 | 2.63775 | -0.14113 | 0.14131 | 0.42658 | 21.022039639 | 0.500000000 | 0.500000000000 |
| 2 | 9 | 4.131231 | 3.840222 | 4.135907 | 3.06445 | +0.13612 | 0.13624 | 0.44574 | 21.022039639 | 0.500000000 | 0.500000000000 |
| 2 | 10 | 4.797132 | 4.458475 | 4.802562 | 3.51036 | -0.13274 | 0.13283 | 0.47049 | 21.022039639 | 0.500000000 | 0.500000000000 |
| 3 | 6 | 2.260668 | 2.127514 | 2.262475 | 1.39309 | -0.14685 | 0.14729 | 0.34450 | 25.010857580 | 0.500000000 | 0.500000000000 |
| 3 | 7 | 2.563233 | 2.411549 | 2.565283 | 1.73755 | +0.13565 | 0.13593 | 0.34167 | 25.010857580 | 0.500000000 | 0.500000000000 |
| 3 | 8 | 2.906294 | 2.733700 | 2.908617 | 2.07922 | -0.12752 | 0.12771 | 0.34428 | 25.010857580 | 0.500000000 | 0.500000000000 |
| 3 | 9 | 3.295269 | 3.099037 | 3.297903 | 2.42353 | +0.12154 | 0.12167 | 0.35127 | 25.010857580 | 0.500000000 | 0.500000000000 |
| 3 | 10 | 3.736304 | 3.513318 | 3.739291 | 2.77485 | -0.11712 | 0.11722 | 0.36203 | 25.010857580 | 0.500000000 | 0.500000000000 |
| 3 | 11 | 4.236367 | 3.983081 | 4.239754 | 3.13696 | +0.11389 | 0.11396 | 0.37625 | 25.010857580 | 0.500000000 | 0.500000000000 |

## Restes propagés aux extrema

| zéro | extrema | signe exact | signe reconstruit | corr exact | corr reconstruit | part médiane |
|---|---|---|---|---|---|---|
| 1 | 48 | 38/48 | 38/48 | 0.629 | 0.624 | 0.553 |
| 2 | 71 | 48/71 | 47/71 | 0.477 | 0.341 | 0.456 |
| 3 | 85 | 63/85 | 66/85 | 0.231 | 0.352 | 0.420 |

## Restitution (β, T) depuis le reste propagé

| zéro | T ajusté | T publié | β ajusté | part expliquée |
|---|---|---|---|---|
| 1 | 14.136 | 14.134725 | 0.50 | 0.226 |
| 2 | 21.024 | 21.022040 | 0.50 | 0.131 |
| 3 | 25.010 | 25.010858 | 0.50 | 0.114 |

## Inventaire des relations compilées (Lean, axiomes standard) et des manques

### Contacts de Tour ↔ fond `li` (canal de comptage)
- `contactMinusAt_eq_exp` : `C_k = exp((arctan(T/β) + kπ)/T)` ; `contact_eq_line_mul_radial` : `C_k = C_k^{ligne}(T)·λ` ; `radialFactor_eq_one_iff` : `λ = 1 ⟺ β = 1/2`.
- `counting_contribution_hasDerivAt` (JointParameterReading) : `d/dy F(ρ log y) = ρ·x^ρ/ρ/(y log y)` pour toute primitive locale `F` de `e^w/w` (Ei absente de Mathlib).
- `counting_pair_hasDerivAt` (BackgroundModulation) : `b_ρ'(x) = −2x^{β−1}cos(T log x)/log x` ; `countingModulation_over_background` : `b_ρ'/li' = −2x^{β−1}cos(T log x)` ; `counting_modulation_eq_raw_derivative` : rapportée au fond, la modulation est la dérivée de la contribution brute `−2Re(x^ρ/ρ)`.
- `backgroundRelativeModulation_abs_le(_onLine)`, `background_envelope_tendsto_zero` (aveugle au régime), `onScale_envelope_flat_iff` (échelle ON, caractérisation).
- `modulationExtremum` `D_k = exp((π/2 + kπ)/T)`, `backgroundRelativeModulation_extremum`, `extremum_contact_offset(_onLine)` : `log D_k − log C_k = arctan(β/T)/T`.
- `cellBackground` `Δli = ∫ dt/log t`, `cellModulation_abs_le(_onLine, _at_contacts)` : `|Δb_{ρ,k}| ≤ 2C_k^{β−1}Δli_k`.
- StageCell : `stageLogStart` (`log C_k`), `stagePitch` (`π/T`), `stageBackground` (`L_k = li(C_{k+1}) − li(C_k)`), `stageBackground_eq_cellBackground`, `stageBackground_ge` (`L_k ≥ eW`), `_before/_crossing/_after`, `modulationExtremum_mem_cell` (`C_k < D_k < C_{k+1}`), `stageModulation_abs_le`, rapports `L/W`, `L/a`, `L/a²`, `canonical_stage` (`k = n`).
- NOUVEAU CountingFieldContacts : `modulationExtremum_log_step`, `height_of_consecutive_extrema`, `modulationExtremum_eq_of_height`, `radial_of_extremum_offset`, `log_radialFactor_eq_offset`, `radialFactor_eq_one_iff_offset`, `offset_lt_line_of_low`, `counting_field_reading`.
- AmplitudePhase : `logIntegral_increment_bounds` (`(b−a)/log b ≤ Δli ≤ (b−a)/log a`), `pair_amplitude_phase`, `increment_split`, `normalization_correction`.

### Grammaire ↔ restes de `li`
- `primeCounting_primeAtRank`, `primeCounting_step` (π saute de 1 à chaque premier), `psi_jump_at_prime(_power)`.
- `offsetLogIntegral` (`li₂ = ∫_2^x`), `offsetLogIntegral_sub`, `countingDeficit` (`R = π − li₂`), `countingDeficit_step` : `R(p_{n+1}) − R(p_n) = 1 − ∫_{p_n}^{p_{n+1}} dt/log t`.
- `logIntegral_prime_step_bounds` : `g_n/log p_{n+1} ≤ Δli_n ≤ g_n/log p_n` ; avec `primeGap_eq_magnitude_class` (`g = 6a + r`), `classFloor`, `primeGap_ge_classFloor`, `eventClass_alternates` : l'incrément du déficit par événement est fixé par l'écart (magnitude et classe).
- TransitionRigidity : `event_gap_eq` (écart = magnitude + classe de la transition), `event_raccord`, `passage_event_raccord`.

### Manques (caps) connus
- Aucune formule explicite de `J` (Riemann, `J = li − Σ_ρ li(x^ρ) − log 2 + ∫`) ni `Ei` dans Lean/Mathlib : les contacts `X_k` avec l'axe `li` (racines de `b_ρ`) ne sont pas formalisés ; le transport vers le canal `J` reste une obligation explicite (StageCell).
- Aucun théorème ne lie `countingDeficit` (`π − li₂`) à `smoothedRemainder` (canal `ψ` lissé), seule représentation démontrée.
- Aucune borne de `π − li` d'exposant `< 1` ; exposant 1 seul acquis (`smoothedRemainder_linear_growth`).
- Les lectures (extrema, décalage, cellules) caractérisent `λ` ; aucune ne le fixe.

## Analyse du graphique
- Le champ (A1–A2) : les trois corrections oscillent autour du fond et le coupent en des contacts `X_k` réguliers en `log x` (pas `π/T_n`) ; l'escalier `J₀` est suivi en moyenne, les sauts restent (Gibbs, D).
- (C) : enveloppes `2√x/(|ρ_n| log x)` ordonnées ; `b_2`, `b_3` sous l'enveloppe du premier en tout point de la grille : domination du premier et signaux suivants emprisonnés (enveloppe, pas valeur ponctuelle de la somme).
- (D) : le complément des trois premiers dépasse l'enveloppe du premier au-delà de `x ≈ 10⁴` (somme de nombreux zéros) ; l'erreur de troncature à 5000 zéros reste petite (RMS 0,20).
- (E) : aux extrema du zéro `n`, le reste propagé porte son signe en majorité (79 %, 68 %, 74 %) avec un complément du même ordre ; ce n'est pas une reproduction exacte.
- (F) : `|b_n(D_k)|` croît comme l'enveloppe ; `|Δb_k|/L_k` décroît selon une même courbe pour les trois zéros, sous la borne `2C_k^{−1/2}` (vérifiée 204/204).
