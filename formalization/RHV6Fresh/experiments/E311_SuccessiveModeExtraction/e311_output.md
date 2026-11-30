# E311 — extraction successive des modes depuis les seuls premiers (exposant libre)

X = 1e+08, K = 12, 283 s.

| k | T̂ | b ± σ | β (nls) | T publié (rang) | ΔT | d_excl | RMS après |
|---|---|---|---|---|---|---|---|
| 1 | 14.1348 | 0.5000 ± 0.0001 | 0.5003 | 14.1347 (1) | +0.0001 | 0.0004 | 0.0049 |
| 2 | 21.0225 | 0.5006 ± 0.0020 | 0.4889 | 21.0220 (2) | +0.0004 | 0.0053 | 0.0038 |
| 3 | 25.0116 | 0.5001 ± 0.0005 | 0.4962 | 25.0109 (3) | +0.0007 | 0.0014 | 0.0030 |
| 4 | 30.4138 | 0.4892 ± 0.0112 | 0.5004 | 30.4249 (4) | -0.0110 | 0.0445 | 0.0026 |
| 5 | 32.9352 | 0.4996 ± 0.0013 | 0.5030 | 32.9351 (5) | +0.0001 | 0.0044 | 0.0022 |
| 6 | 37.5902 | 0.5020 ± 0.0037 | 0.4923 | 37.5862 (6) | +0.0040 | 0.0093 | 0.0020 |
| 7 | 40.9228 | 0.4999 ± 0.0119 | 0.4944 | 40.9187 (7) | +0.0041 | 0.0359 | 0.0018 |
| 8 | 43.3280 | 0.5008 ± 0.0011 | 0.4899 | 43.3271 (8) | +0.0009 | 0.0026 | 0.0016 |
| 9 | 47.9769 | 0.4645 ± 0.0309 | 0.5330 | 48.0052 (9) | -0.0283 | 0.1281 | 0.0015 |
| 10 | 49.7724 | 0.4883 ± 0.0095 | 0.5139 | 49.7738 (10) | -0.0014 | 0.0403 | 0.0014 |
| 11 | 52.9703 | 0.5005 ± 0.0043 | 0.4903 | 52.9703 (11) | -0.0000 | 0.0124 | 0.0013 |
| 12 | 56.4423 | 0.5004 ± 0.0017 | 0.5079 | 56.4462 (12) | -0.0039 | 0.0048 | 0.0013 |

## Contrôles et mesures

- P2/P5 : les douze fréquences extraites successivement depuis les seuls premiers sont des hauteurs de zéros de zêta (écart < 0,05 à la plus proche, rangs distincts) : PASS — rangs 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 ; |ΔT| max 0.0283
- P2/P5 : exposant libre de chaque mode, lu sur son résidu, égal à 1/2 à 3σ (jackknife par décade) : PASS — k=1: 0.5000±0.0001 ; k=2: 0.5006±0.0020 ; k=3: 0.5001±0.0005 ; k=4: 0.4892±0.0112 ; k=5: 0.4996±0.0013 ; k=6: 0.5020±0.0037 ; k=7: 0.4999±0.0119 ; k=8: 0.5008±0.0011 ; k=9: 0.4645±0.0309 ; k=10: 0.4883±0.0095 ; k=11: 0.5005±0.0043 ; k=12: 0.5004±0.0017
- exposants raffinés par moindres carrés non linéaires (T, β, c libres) : MESURE — k=1: β=0.5003, T=14.1297 ; k=2: β=0.4889, T=21.0184 ; k=3: β=0.4962, T=25.0024 ; k=4: β=0.5004, T=30.4248 ; k=5: β=0.5030, T=32.9489 ; k=6: β=0.4923, T=37.5860 ; k=7: β=0.4944, T=40.9118 ; k=8: β=0.4899, T=43.3296 ; k=9: β=0.5330, T=48.0143 ; k=10: β=0.5139, T=49.7788 ; k=11: β=0.4903, T=52.9776 ; k=12: β=0.5079, T=56.4430
- seuils d'exclusion numérique par mode, d_excl,k = 1/2 − (b_k − 3σ_k) : MESURE — k=1: 0.0004 ; k=2: 0.0053 ; k=3: 0.0014 ; k=4: 0.0445 ; k=5: 0.0044 ; k=6: 0.0093 ; k=7: 0.0359 ; k=8: 0.0026 ; k=9: 0.1281 ; k=10: 0.0403 ; k=11: 0.0124 ; k=12: 0.0048
- norme résiduelle RMS(R_k e^{−u/2}) strictement décroissante à chaque retrait : PASS — 0.0086 → 0.0049 → 0.0038 → 0.0030 → 0.0026 → 0.0022 → 0.0020 → 0.0018 → 0.0016 → 0.0015 → 0.0014 → 0.0013 → 0.0013
- P3 fenêtre : exposants des six premiers modes pour L = 3, 4, 5 : MESURE — k=1: L3 0.5000, L4 0.5000, L5 0.5000 ; k=2: L3 0.4997, L4 0.5006, L5 0.4998 ; k=3: L3 0.5000, L4 0.5001, L5 0.5001 ; k=4: L3 0.4990, L4 0.4892, L5 0.4985 ; k=5: L3 0.4985, L4 0.4996, L5 0.5000 ; k=6: L3 0.5010, L4 0.5020, L5 0.5002
- P3 fenêtre : dispersion des exposants entre L = 3, 4, 5 ≤ 0,01 sur les six premiers modes : PASS — voir ligne précédente
- P3 horizon : (T̂, b) des six premiers modes pour X = 1e6, 1e7, 1e8 : MESURE — k=1: 1e6 (14.135, 0.500), 1e7 (14.135, 0.500), 1e8 (14.135, 0.500) ; k=2: 1e6 (21.026, 0.506), 1e7 (21.021, 0.501), 1e8 (21.022, 0.501) ; k=3: 1e6 (25.012, 0.500), 1e7 (25.012, 0.500), 1e8 (25.012, 0.500) ; k=4: 1e6 (30.414, 0.453), 1e7 (30.411, 0.480), 1e8 (30.414, 0.489) ; k=5: 1e6 (32.934, 0.496), 1e7 (32.939, 0.499), 1e8 (32.935, 0.500) ; k=6: 1e6 (37.574, 0.497), 1e7 (37.583, 0.501), 1e8 (37.590, 0.502)
- P3 horizon : les six fréquences sont stables à 0,05 et les exposants à 0,02 de 1e6 à 1e8 : FAIL — voir ligne précédente
- P3 somme : résidu réel après douze retraits contre la somme synthétique des zéros publiés de rang 13 à 300 : MESURE — corrélation 0.957, écart relatif RMS 0.312 (contient la queue > 300 et les erreurs d'estimation)
- P4a synthétique (300 zéros publiés, exposant 1/2 exact) : les douze modes retrouvés, |ΔT| < 0,05, |b − 1/2| ≤ 0,01 : FAIL — erreur intrinsèque : |ΔT| max 0.0283, |b − 1/2| max 0.0355
- P4b monde témoin ζ(s−δ)ζ(s+δ), δ = 0,1 : les six premiers exposants lus sont > 1/2 + δ/2 (famille hors ligne lue comme telle, aucun faux 1/2) : PASS — T̂=14.135: b=0.5853 ; T̂=21.023: b=0.5861 ; T̂=25.012: b=0.5853 ; T̂=30.410: b=0.5738 ; T̂=32.936: b=0.5852 ; T̂=37.593: b=0.5877

- lecture après coup (ajoutée après exécution, non déclarée) : écart mode à mode entre ζ (seuls premiers) et le signal synthétique à exposant 1/2 exact, même pipeline : |b_ζ − b_syn| max 0.0001 (k=10), |T̂_ζ − T̂_syn| max 0.0001 ; les écarts à 1/2 des modes 4, 9, 10 sont reproduits par le synthétique (voisins à moins de 2,5 en T, résolution de la fenêtre L = 4 ≈ 1,6) : erreur de méthode, pas du signal.
