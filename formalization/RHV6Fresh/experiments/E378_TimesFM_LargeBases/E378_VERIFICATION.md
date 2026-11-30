# E378 — Vérification déterministe (patron internal-app) : grandes bases (premiers ≤ 10⁹, 2 001 052 zéros)

116 prévisions TimesFM confrontées au moteur déterministe internal-app (`_linear` + bande 95 %, EWMA, direction) et aux références théoriques de chaque canal.

## A. Comparaison internal-app

| AGREE | REVIEW | DIVERGE | vérité dans la bande 95 % | MAE TimesFM < MAE linéaire |
|---|---|---|---|---|
| 40 | 22 | 54 | 0.845 | 0.853 |

### Par série (MAE moyennes sur les origines)

| exp | série | TimesFM | naïf | linéaire | AR(8) | médiane ctx | référence théorique | moyenne ctx |
|---|---|---|---|---|---|---|---|---|
| Z_zeros_rank | `spacing` | 3.2593e-01 | 3.9501e-01 | 3.3035e-01 | 3.3181e-01 | 3.3079e-01 | 3.3034e-01 | 3.3035e-01 |
| Z_zeros_rank | `S_fluct` | 1.9699e-01 | 2.8400e-01 | 2.6296e-01 | 2.6328e-01 | 2.6282e-01 | 5.1974e-01 | 2.6279e-01 |
| Z_zeros_rank | `gapT` | 1.9975e-01 | 2.5246e-01 | 2.0319e-01 | 2.0425e-01 | 2.0342e-01 | 2.0318e-01 | 2.0322e-01 |
| Z_zeros_rank | `spacing_gue` | 3.3654e-01 | 5.5090e-01 | 3.3966e-01 | 3.3736e-01 | 3.3626e-01 | 3.3558e-01 | 3.3656e-01 |
| Z_zeros_rank | `spacing_poisson` | 6.8391e-01 | 1.0905e+00 | 7.2132e-01 | 7.2779e-01 | 6.8356e-01 | 7.3153e-01 | 7.2784e-01 |
| Z_zeros_rank | `spacing_perm` | 3.4302e-01 | 4.7653e-01 | 3.4250e-01 | 3.4503e-01 | 3.4403e-01 | 3.4429e-01 | 3.4426e-01 |
| P_primes_rank | `gap` | 1.0164e+01 | 1.2188e+01 | 1.0598e+01 | 1.0682e+01 | 1.0167e+01 | 1.0672e+01 | 1.0664e+01 |
| P_primes_rank | `r_centered` | 1.0164e+01 | 1.2187e+01 | 1.0598e+01 | 1.0684e+01 | 1.0168e+01 | 1.0672e+01 | 1.0666e+01 |
| P_primes_rank | `r_cramer` | 1.1274e+01 | 1.5684e+01 | 1.1996e+01 | 1.1998e+01 | 1.1213e+01 | 1.2091e+01 | 1.1996e+01 |
| P_primes_rank | `gap_perm` | 1.2525e+01 | 1.3639e+01 | 1.2877e+01 | 1.2949e+01 | 1.2528e+01 | 1.2901e+01 | 1.2983e+01 |
| P_primes_rank | `chi_cum_over_sqrtp` | 2.2608e-03 | 2.3979e-03 | 2.1151e-03 | 1.9060e-03 | 3.0276e-03 | — | 3.0701e-03 |
| P_primes_rank | `walk_cum_over_sqrtp` | 3.6072e-03 | 3.5808e-03 | 7.6787e-03 | 3.2499e-03 | 6.0161e-03 | — | 5.9699e-03 |
| B_e2m_blocks | `edges_per_block` | 3.9015e+00 | 3.9896e+00 | 4.0647e+00 | 4.1824e+00 | 4.4757e+00 | — | 4.5991e+00 |
| B_e2m_blocks | `signed_15_51` | 5.0686e-01 | 1.0035e+00 | 5.0560e-01 | 5.0867e-01 | 5.0347e-01 | — | 5.0347e-01 |
| B_e2m_blocks | `n15` | 1.7132e+00 | 1.9444e+00 | 1.6895e+00 | 1.9456e+00 | 1.8472e+00 | — | 1.9771e+00 |
| U_remainder_1e9 | `R_arith` | 4.8710e-03 | 6.7772e-03 | 1.0273e-02 | 5.7418e-03 | 9.4225e-03 | — | 8.8467e-03 |
| U_remainder_1e9 | `R_arith_OFF_n10_b0.45` | 5.1514e-03 | 6.1815e-03 | 1.0169e-02 | 5.9969e-03 | 9.6171e-03 | — | 8.9373e-03 |
| U_remainder_1e9 | `R_arith_OFF_n10_b0.3` | 5.1000e-03 | 3.2897e-02 | 3.0208e-02 | 9.8744e-03 | 3.0265e-02 | — | 3.0218e-02 |
| U_remainder_1e9 | `R_arith_OFF_n1000_b0.45` | 4.8716e-03 | 6.7777e-03 | 1.0273e-02 | 5.7555e-03 | 9.4225e-03 | — | 8.8467e-03 |
| U_remainder_1e9 | `R_arith_OFF_n1000_b0.3` | 5.1262e-03 | 6.7897e-03 | 1.0273e-02 | 5.8008e-03 | 9.4191e-03 | — | 8.8466e-03 |
| U_remainder_1e9 | `R_arith_OFF_n100000_b0.45` | 4.8710e-03 | 6.7772e-03 | 1.0273e-02 | 5.7418e-03 | 9.4225e-03 | — | 8.8467e-03 |
| U_remainder_1e9 | `R_arith_OFF_n100000_b0.3` | 4.8710e-03 | 6.7772e-03 | 1.0273e-02 | 5.7418e-03 | 9.4225e-03 | — | 8.8467e-03 |

## B. Contrôles déterministes

| contrôle | statut | détail |
|---|---|---|
| A1 bande déterministe 95 % couvre la vérité (≥ 0,8) | **PASS** | 0.845 |
| W1a spacing normalisé : moyenne = 1 à 1e-4 près (2M zéros), variance entre GUE (0,178) et 0 (répulsion) | **PASS** | moyenne 0.999999, variance 0.1661 (GUE 0.1781, Poisson 1) |
| W1b TimesFM sur spacings réels : gain contre la moyenne théorique ≤ 1,15× ET pas meilleur que sur le témoin GUE (ratio réel/GUE ≥ 0,9) | **PASS** | réel TF 0.3259 vs théorie 0.3303 ; GUE TF 0.3365 vs théorie 0.3356 ; Poisson TF 0.6839 vs 0.7315 ; permuté TF 0.3430 |
| W2 fluctuation S : max|S| < 2 sur 2M zéros ; S est autocorrélée : TimesFM ≈ AR(8) déterministe (ratio dans [0,7 ; 1,3]), tous deux < référence 0 | **PASS** | max|S|=1.799, TF 0.1970, AR(8) 0.2633, linéaire 0.2630, réf 0 : 0.5197 |
| W3a écarts de premiers : moyenne de r=g−log p ≈ 0 (|·| < 0,01) sur 50,8 M (Cramér/Mertens) | **PASS** | moyenne r = 0.00061 |
| W3b écarts de premiers : le gain de TimesFM sur la moyenne log p est expliqué par la médiane (MAE-optimale) — TF ≈ médiane du contexte à 5 % — et n est pas plus grand sur les premiers réels que sur le témoin de Cramér (réponse à E327 (v)) | **PASS** | réel : TF 10.1636, médiane ctx 10.1667, AR(8) 10.6824, log p 10.6719 (gain 1.050) ; Cramér : TF 11.2736, médiane 11.2126, réf 12.0912 (gain 1.073) ; permuté TF 12.5255 |
| W4 canal χ₃ : biais de Chebyshev (Σχ<0 sur > 99,9 % des premiers ≤ 10⁹) ; TimesFM dans [0,5 ; 2]× de la meilleure référence déterministe (naïf/linéaire) sur χ_cum/√p comme sur la marche ±1 | **PASS** | frac négative 1.000000, Σχ final -2106 ; χ : TF 0.0023 naïf 0.0024 lin 0.0021 ; marche : TF 0.0036 naïf 0.0036 lin 0.0077 |
| W5 chemins E2M : comptes 11/15/51/55 = valeurs ChatGPT (18415, 25572, 25571, 18497) et |Σ(N15−N51)| ≤ 1 partout | **PASS** | [18415, 25572, 25571, 18497], max|cum| = 1 |
| W6a formule explicite à 10⁹ : max|R_arith−R_spec(100k)|/√x ≤ 1e-6 ; borne triangulaire ≥ décalage OFF mesuré | **PASS** | 1.76e-07 |
| W6b visibilité OFF déterministe (décalage>σ) = TimesFM sur ≥ 5/6 quartets à 10⁹ | **PASS** | n10_b0.45: det False TF False (ratio 1.058); n10_b0.3: det True TF False (ratio 1.047); n1000_b0.45: det False TF False (ratio 1.000); n1000_b0.3: det False TF False (ratio 1.052); n100000_b0.45: det False TF False (ratio 1.000); n100000_b0.3: det False TF False (ratio 1.000) |
| W6c raccord E377/E378 : R_arith(10⁷)/√x recalculé indépendamment = valeur E377 à 1e-9 | **PASS** | E377 0.0068139971 vs recalcul 0.0068139972 (grille E378 au point voisin : écart 1.53e-04, dû au décalage de grille) |

### W6 — visibilité OFF à x ≤ 10⁹

| quartet | T | β | borne déterministe | décalage mesuré | visible (det) | visible (TimesFM) | ratio |
|---|---|---|---|---|---|---|---|
| n10_b0.45 | 49.8 | 0.45 | 3.37e-03 | 1.75e-03 | False | False | 1.058 |
| n10_b0.3 | 49.8 | 0.3 | 5.17e-02 | 4.99e-02 | True | False | 1.047 |
| n1000_b0.45 | 1419.4 | 0.45 | 4.14e-06 | 2.15e-06 | False | False | 1.000 |
| n1000_b0.3 | 1419.4 | 0.3 | 6.36e-05 | 6.14e-05 | False | False | 1.052 |
| n100000_b0.45 | 74920.8 | 0.45 | 1.49e-09 | 7.72e-10 | False | False | 1.000 |
| n100000_b0.3 | 74920.8 | 0.3 | 2.28e-08 | 2.20e-08 | False | False | 1.000 |

**Bilan : 11/11 contrôles PASS.**
