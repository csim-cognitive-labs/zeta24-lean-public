# E268 — première arrivée OFF (canaux J et ψ lissé)

Les paires 1/2 ± d + iT sont des PERTURBATIONS HYPOTHÉTIQUES, jamais des zéros de zêta. Zéros 1–300 : certifiés ON et exhaustifs hors Lean (Arb, E174) ; 1–3 : démontrés ON dans Lean ; 301–5000 : numériques publiés.

## 1. Identité hyperbolique e^{ρ−t} + e^{ρ+t} − 2e^{ρ0 t} = 2(cosh(dt) − 1)e^{ρ0 t} (canal J, densités)
- HYPERBOLIC_FACTOR_IDENTITY (canal J, Ei contre quadrature mpmath, 20 cellules) : PASS — écart max 6.25e-14
- canal ψ lissé : identité hyperbolique NUE (coefficient −1/(ρ0+1) commun) est FAUSSE : PASS — erreur relative max 2.46e-01 ; avec les coefficients propres −1/(ρ±+1) : écart 2.8e-14

Lecture : l'identité hyperbolique vaut pour les DENSITÉS (intégrandes e^{ρt}), donc exactement pour le canal J ; dans le canal lissé ψ le coefficient −1/(ρ+1) diffère entre ρ− et ρ+ ; la différence paire − 2·ON y est encore d'ordre d² mais n'est pas 2(cosh−1)·ON.

## 2. Grille d × T, 1000 écarts : ΔC_n, croissance, rapport, défauts de remplacement / insertion
Pente attendue : enveloppe |ΔC_n| ≲ 2(p^d + p^{−d} − 2) p^{−1/2} g_n/log p_n ; à grand p ~ p^{d−1/2} g/log p ; on ajuste log(médiane par bande de |ΔC_n| log p_n / g_n) contre log p_n sur p > 500 et on compare à d − 1/2.

| d | j | T | pente mesurée (p>500, T·g/p<0,5) | d−1/2 | pente enveloppe exacte | med |ΔC|/|C0| (p<100) | med |ΔC|/|C0| (p>1000) | ‖défaut remplacement double→paire‖/‖résidu 300‖ | ‖défaut simple→paire‖/‖résidu 300‖ | ‖défaut insertion‖/‖résidu 300‖ | λ(ρ−) | λ(ρ+) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.01 | 1 | 14.135 | -0.286 (905 écarts) | -0.49 | -0.237 | 1.40e-03 | 6.99e-03 | 0.000 | 0.114 | 0.229 | 1.00005 | 0.99995 |
| 0.01 | 2 | 21.022 | -0.242 (903 écarts) | -0.49 | -0.237 | 1.46e-03 | 6.99e-03 | 0.000 | 0.109 | 0.218 | 1.00002 | 0.99998 |
| 0.01 | 3 | 25.011 | -0.242 (901 écarts) | -0.49 | -0.237 | 1.43e-03 | 6.99e-03 | 0.000 | 0.108 | 0.215 | 1.00002 | 0.99998 |
| 0.01 | 10 | 49.774 | -0.099 (862 écarts) | -0.49 | -0.239 | 1.54e-03 | 6.99e-03 | 0.000 | 0.087 | 0.174 | 1.00000 | 1.00000 |
| 0.01 | 100 | 236.524 | -0.175 (486 écarts) | -0.49 | -0.249 | 1.51e-03 | 6.99e-03 | 0.000 | 0.059 | 0.119 | 1.00000 | 1.00000 |
| 0.01 | 300 | 541.847 | -0.413 (200 écarts) | -0.49 | -0.263 | 1.66e-03 | 6.99e-03 | 0.000 | 0.041 | 0.081 | 1.00000 | 1.00000 |
| 0.05 | 1 | 14.135 | -0.283 (905 écarts) | -0.45 | -0.234 | 3.51e-02 | 1.77e-01 | 0.011 | 0.124 | 0.238 | 1.00025 | 0.99975 |
| 0.05 | 2 | 21.022 | -0.238 (903 écarts) | -0.45 | -0.234 | 3.65e-02 | 1.77e-01 | 0.011 | 0.119 | 0.228 | 1.00011 | 0.99989 |
| 0.05 | 3 | 25.011 | -0.238 (901 écarts) | -0.45 | -0.234 | 3.59e-02 | 1.77e-01 | 0.011 | 0.118 | 0.225 | 1.00008 | 0.99992 |
| 0.05 | 10 | 49.774 | -0.097 (862 écarts) | -0.45 | -0.235 | 3.85e-02 | 1.77e-01 | 0.011 | 0.097 | 0.184 | 1.00002 | 0.99998 |
| 0.05 | 100 | 236.524 | -0.171 (486 écarts) | -0.45 | -0.246 | 3.79e-02 | 1.77e-01 | 0.009 | 0.068 | 0.127 | 1.00000 | 1.00000 |
| 0.05 | 300 | 541.847 | -0.409 (200 écarts) | -0.45 | -0.259 | 4.16e-02 | 1.77e-01 | 0.007 | 0.047 | 0.088 | 1.00000 | 1.00000 |
| 0.1 | 1 | 14.135 | -0.273 (905 écarts) | -0.40 | -0.224 | 1.41e-01 | 7.40e-01 | 0.047 | 0.156 | 0.269 | 1.00050 | 0.99950 |
| 0.1 | 2 | 21.022 | -0.226 (903 écarts) | -0.40 | -0.224 | 1.47e-01 | 7.40e-01 | 0.047 | 0.152 | 0.260 | 1.00023 | 0.99977 |
| 0.1 | 3 | 25.011 | -0.228 (901 écarts) | -0.40 | -0.224 | 1.45e-01 | 7.40e-01 | 0.047 | 0.150 | 0.257 | 1.00016 | 0.99984 |
| 0.1 | 10 | 49.774 | -0.086 (862 écarts) | -0.40 | -0.226 | 1.54e-01 | 7.40e-01 | 0.046 | 0.130 | 0.216 | 1.00004 | 0.99996 |
| 0.1 | 100 | 236.524 | -0.159 (486 écarts) | -0.40 | -0.236 | 1.53e-01 | 7.40e-01 | 0.038 | 0.097 | 0.156 | 1.00000 | 1.00000 |
| 0.1 | 300 | 541.847 | -0.397 (200 écarts) | -0.40 | -0.249 | 1.68e-01 | 7.40e-01 | 0.029 | 0.069 | 0.109 | 1.00000 | 1.00000 |
| 0.2 | 1 | 14.135 | -0.232 (905 écarts) | -0.30 | -0.188 | 5.86e-01 | 3.51e+00 | 0.217 | 0.317 | 0.424 | 1.00100 | 0.99900 |
| 0.2 | 2 | 21.022 | -0.186 (903 écarts) | -0.30 | -0.188 | 6.11e-01 | 3.51e+00 | 0.218 | 0.316 | 0.419 | 1.00045 | 0.99955 |
| 0.2 | 3 | 25.011 | -0.192 (901 écarts) | -0.30 | -0.188 | 6.00e-01 | 3.51e+00 | 0.218 | 0.314 | 0.416 | 1.00032 | 0.99968 |
| 0.2 | 10 | 49.774 | -0.050 (862 écarts) | -0.30 | -0.189 | 6.23e-01 | 3.51e+00 | 0.212 | 0.293 | 0.377 | 1.00008 | 0.99992 |
| 0.2 | 100 | 236.524 | -0.119 (486 écarts) | -0.30 | -0.198 | 6.35e-01 | 3.51e+00 | 0.179 | 0.237 | 0.295 | 1.00000 | 1.00000 |
| 0.2 | 300 | 541.847 | -0.357 (200 écarts) | -0.30 | -0.209 | 7.01e-01 | 3.51e+00 | 0.135 | 0.175 | 0.215 | 1.00000 | 1.00000 |
| 0.25 | 1 | 14.135 | -0.203 (905 écarts) | -0.25 | -0.162 | 9.39e-01 | 6.20e+00 | 0.377 | 0.473 | 0.576 | 1.00125 | 0.99875 |
| 0.25 | 2 | 21.022 | -0.161 (903 écarts) | -0.25 | -0.162 | 9.80e-01 | 6.20e+00 | 0.378 | 0.473 | 0.572 | 1.00057 | 0.99943 |
| 0.25 | 3 | 25.011 | -0.164 (901 écarts) | -0.25 | -0.162 | 9.62e-01 | 6.20e+00 | 0.378 | 0.471 | 0.570 | 1.00040 | 0.99960 |
| 0.25 | 10 | 49.774 | -0.022 (862 écarts) | -0.25 | -0.163 | 9.81e-01 | 6.20e+00 | 0.369 | 0.449 | 0.531 | 1.00010 | 0.99990 |
| 0.25 | 100 | 236.524 | -0.094 (486 écarts) | -0.25 | -0.171 | 1.02e+00 | 6.20e+00 | 0.315 | 0.372 | 0.430 | 1.00000 | 1.00000 |
| 0.25 | 300 | 541.847 | -0.333 (200 écarts) | -0.25 | -0.181 | 1.13e+00 | 6.20e+00 | 0.239 | 0.278 | 0.318 | 1.00000 | 1.00000 |
| 0.4 | 1 | 14.135 | -0.096 (905 écarts) | -0.10 | -0.059 | 2.69e+00 | 2.63e+01 | 1.507 | 1.593 | 1.683 | 1.00200 | 0.99800 |
| 0.4 | 2 | 21.022 | -0.057 (903 écarts) | -0.10 | -0.059 | 2.81e+00 | 2.63e+01 | 1.506 | 1.592 | 1.681 | 1.00091 | 0.99910 |
| 0.4 | 3 | 25.011 | -0.057 (901 écarts) | -0.10 | -0.059 | 2.76e+00 | 2.63e+01 | 1.507 | 1.592 | 1.680 | 1.00064 | 0.99936 |
| 0.4 | 10 | 49.774 | 0.093 (862 écarts) | -0.10 | -0.060 | 2.67e+00 | 2.63e+01 | 1.494 | 1.569 | 1.646 | 1.00016 | 0.99984 |
| 0.4 | 100 | 236.524 | 0.001 (486 écarts) | -0.10 | -0.065 | 2.95e+00 | 2.63e+01 | 1.309 | 1.365 | 1.421 | 1.00001 | 0.99999 |
| 0.4 | 300 | 541.847 | -0.239 (200 écarts) | -0.10 | -0.072 | 3.21e+00 | 2.63e+01 | 1.014 | 1.053 | 1.093 | 1.00000 | 1.00000 |
- OFF_LOCAL_MODIFICATION_NONZERO (ΔC_n ≠ 0 sur > 99 % des écarts pour tout d ≠ 0) : PASS — fraction minimale d'écarts modifiés 1.0000
- pente log-log de |ΔC_n| log p/g en régime résolu = pente de l'enveloppe exacte 2(p^d+p^{−d}−2)p^{−1/2} (à 0,1 près, médiane) : PASS — |pente − pente enveloppe| médian 0.058, max 0.167 ; écart à la valeur asymptotique d − 1/2 : médian 0.161 (plateau p^{d−1/2} non atteint sous p = 8000 pour d ≤ 0,2 : (p^d+p^{−d}−2) ≈ (d log p)² y croît encore) ; régime non résolu (T·g/p ≥ 0,5, filtre sinc, cf. E243) exclu : il ne reste que 200 écarts à T_300
- OFF_REPLACEMENT_BREAKS_RECONSTRUCTION (défaut de remplacement non nul si les 299 autres contributions sont INCHANGÉES) : PASS — ‖défaut double→paire‖/‖résidu de troncature 300‖ : min 2.69e-04 (d=0,01), max 1.51 (d=0,40)

Formule exacte de l'auteur, citée telle quelle : « la contribution d'un point ρ = β + iT à une portion [a,b] d'un écart est C(a,b) = −2 ∫_a^b t^{β−1} cos(T log t)/log t dt » (= −2 Re[Ei(ρ log b) − Ei(ρ log a)], égalité vérifiée en E270 §0 sur 22 cellules, écart ≤ 1e−13).

OFF_MATHEMATICAL_CONTRADICTION : AUCUNE. Le défaut ci-dessus est un défaut de REMPLACEMENT ou d'INSERTION hypothétique (Lean : `replacement_not_reconstruct`, `insertTwo_not_reconstruct`) ; une famille authentique de zéros de zêta reconstruit par théorème quelles que soient ses positions (`authentic_family_reconstructs_any_radial`). Trois niveaux à distinguer : (a) modification locale non nulle — vraie dès d ≠ 0 ; (b) violation de la reconstruction — seulement sous l'hypothèse « autres contributions inchangées » ; (c) contradiction mathématique — jamais obtenue.

## 2bis. Contributions partielles C(p_n, x) = −2∫_{p_n}^x t^{β−1}cos(T log t)/log t dt et densité D(x) = −2x^{β−1}cos(T log x)/log x
Six écarts (2–3, 7–11, 23–29, 113–127, p≈1000, p≈7000), 9 positions par écart, pour ρ−, ρ+, paire, ON ; zéros de la densité x_k = exp((π/2+kπ)/T) communs à ρ−, ρ+, ρ0 (même T) ; le facteur (cosh(d log x) − 1) module l'amplitude seule.
- zéros de la densité x_k identiques pour ρ−, ρ+, ρ0 (même T), toutes (d, T), 6 écarts : PASS — 2058 racines, écart log max 1.2e-14
- D− + D+ = 2cosh(d log x)·D0 exactement (modulation d'amplitude seule) : PASS — écart max 1.3e-15

Temps : 5.4 s
