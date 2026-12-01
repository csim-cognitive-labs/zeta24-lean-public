# E171 : raffinement de li(x) par les zéros, première Tour, mondes témoins

Sortie générée par `e171_li_refinement_and_witness_worlds.py` (voir LIMITES en fin de document).

## 0. Validation de l'évaluation de li(x^rho)
mpmath 1.3.0 disponible : 11 couples (zéro, y) comparés, y de 2 à 1e7, profondeur de fraction continue choisie comme dans le calcul ; écart maximal (relatif, ou absolu/sqrt(y) si la valeur est ~0) = 5.71e-12.

## Partie 1. pi(x) et la formule de Riemann (x de 1e2 à 1e7, 6000 points log-uniformes, 5000 zéros)
Contrôle du crible : pi(x) = sum_k mu(k)/k Pi(x^(1/k)) exact, écart maximal sur la grille = 2.33e-10. Reste normalisé r(x) = (Pi - li + log 2 - I)/(sqrt(x)/log x) ; RMS à N=0 : 0.2153 ; après 5000 zéros : 0.0205.

### 1a. RMS du résidu normalisé après N zéros
| N | RMS résidu (global) | décade 1e2 | décade 1e3 | décade 1e4 | décade 1e5 | décade 1e6 |
|---|---|---|---|---|---|---|
| 0 | 0.2153 | 0.2100 | 0.2204 | 0.2181 | 0.2126 | 0.2154 |
| 1 | 0.1917 | 0.1877 | 0.1941 | 0.1955 | 0.1850 | 0.1958 |
| 2 | 0.1785 | 0.1712 | 0.1863 | 0.1794 | 0.1766 | 0.1789 |
| 3 | 0.1693 | 0.1621 | 0.1769 | 0.1698 | 0.1678 | 0.1697 |
| 5 | 0.1567 | 0.1503 | 0.1655 | 0.1559 | 0.1543 | 0.1571 |
| 10 | 0.1388 | 0.1341 | 0.1497 | 0.1315 | 0.1381 | 0.1401 |
| 20 | 0.1202 | 0.1186 | 0.1250 | 0.1177 | 0.1167 | 0.1229 |
| 50 | 0.0962 | 0.0965 | 0.0996 | 0.0914 | 0.0962 | 0.0970 |
| 100 | 0.0796 | 0.0811 | 0.0817 | 0.0745 | 0.0826 | 0.0778 |
| 200 | 0.0647 | 0.0655 | 0.0651 | 0.0625 | 0.0660 | 0.0643 |
| 500 | 0.0481 | 0.0468 | 0.0488 | 0.0468 | 0.0482 | 0.0499 |
| 1000 | 0.0380 | 0.0351 | 0.0388 | 0.0375 | 0.0380 | 0.0404 |
| 2000 | 0.0291 | 0.0266 | 0.0295 | 0.0294 | 0.0295 | 0.0305 |
| 5000 | 0.0205 | 0.0181 | 0.0202 | 0.0211 | 0.0214 | 0.0217 |

Réduction marginale par zéro (réduction de l'énergie moyenne r², et de la RMS), zéros 1 à 12, et comparaison à l'énergie propre du zéro
(E[t_n²] normalisée ; pour un zéro isolé orthogonal au reste la réduction serait exactement E[t_n²]).

| zéro n | T_n | réduction de r² | réduction de RMS | E[t_n²] propre | réduction/propre | RMS_propre·|ρ_n|/√2 |
|---|---|---|---|---|---|---|
| 1 | 14.135 | 0.00963 | 0.02365 | 0.00998 | 0.965 | 0.999 |
| 2 | 21.022 | 0.00487 | 0.01314 | 0.00452 | 1.076 | 1.000 |
| 3 | 25.011 | 0.00321 | 0.00922 | 0.00319 | 1.006 | 0.999 |
| 4 | 30.425 | 0.00235 | 0.00709 | 0.00216 | 1.090 | 0.999 |
| 5 | 32.935 | 0.00177 | 0.00555 | 0.00185 | 0.959 | 1.001 |
| 6 | 37.586 | 0.00131 | 0.00425 | 0.00142 | 0.927 | 1.001 |
| 7 | 40.919 | 0.00135 | 0.00450 | 0.00119 | 1.132 | 1.000 |
| 8 | 43.327 | 0.00101 | 0.00346 | 0.00106 | 0.952 | 1.000 |
| 9 | 48.005 | 0.00074 | 0.00260 | 0.00087 | 0.857 | 1.000 |
| 10 | 49.774 | 0.00085 | 0.00303 | 0.00081 | 1.056 | 1.000 |
| 11 | 52.970 | 0.00075 | 0.00273 | 0.00071 | 1.054 | 1.000 |
| 12 | 56.446 | 0.00066 | 0.00245 | 0.00063 | 1.052 | 1.000 |

- Zéro de plus forte réduction de variance : rang 1 parmi les 200 premiers, rang 1 parmi les 5000.
- Réductions négatives (le zéro AUGMENTE la RMS globale) : 0 sur 200, 984 sur 5000.
- Décroissance de la réduction marginale (globale) : 89 inversions sur 199 couples consécutifs (n ≤ 200), 2463 sur 4999 ; premiers couples invertis (rang n+1 réduit plus que n) : [7, 10, 14, 23, 27, 29, 33, 34, 37, 39, 40, 42].
- Énergie propre E[t_n²] : 0 inversions (n ≤ 200), 334 (5000).

Par décade de x (zéros ≤ 200) :

| décade | zéro de plus forte réduction | inversions (n ≤ 200) | rangs 1..5 : réduction de r² | réductions négatives (n ≤ 200) |
|---|---|---|---|---|
| 1e2 | 1 | 92 | 0.0089, 0.0059, 0.0030, 0.0019, 0.0018 | 23 |
| 1e3 | 1 | 95 | 0.0109, 0.0030, 0.0034, 0.0025, 0.0014 | 18 |
| 1e4 | 1 | 91 | 0.0093, 0.0060, 0.0034, 0.0025, 0.0021 | 39 |
| 1e5 | 1 | 102 | 0.0110, 0.0030, 0.0030, 0.0020, 0.0023 | 24 |
| 1e6 | 1 | 94 | 0.0081, 0.0063, 0.0032, 0.0029, 0.0013 | 25 |

### 1b. Erreur maximale (sup sur la grille) après N zéros
Erreur de Pi(x) (somme sur k=1 seule) et de pi(x) = sum_k mu(k)/k Pi(x^(1/k)) reconstruite (les termes k avec x^(1/k) < 6 sont pris exacts, erreur 0), en unités de premiers.

| N | sup |Pi - Pi_N| | sup |pi - pi_N| |
|---|---|---|
| 0 | 90.413 | 89.057 |
| 1 | 88.643 | 90.191 |
| 2 | 74.448 | 75.121 |
| 5 | 72.368 | 72.790 |
| 10 | 62.289 | 62.253 |
| 20 | 60.482 | 61.169 |
| 50 | 42.428 | 42.617 |
| 100 | 43.965 | 44.216 |
| 200 | 31.605 | 31.938 |
| 500 | 33.512 | 33.798 |
| 1000 | 20.931 | 21.168 |
| 2000 | 14.885 | 15.042 |
| 5000 | 9.240 | 9.266 |

- Monotonie du sup global : Pi : 83 hausses sur 200 pas, 2385 sur 5000 ; pi : 85 sur 200, 2398 sur 5000.

Plus petit N tel que le sup sur la décade passe sous un seuil (« >5000 » si jamais) ; ce N est le premier passage, le sup peut remonter ensuite.

| décade | quantité | N pour sup < 1 (premier / définitif) | sup < 2 | sup < 5 |
|---|---|---|---|---|
| 1e2..1e3 | pi | 76 / 124 | 0 / 2 | 0 / 0 |
| 1e2..1e3 | Pi | 75 / 123 | 2 / 2 | 0 / 0 |
| 1e3..1e4 | pi | 831 / 2173 | 151 / 151 | 1 / 6 |
| 1e3..1e4 | Pi | 825 / 2172 | 149 / 218 | 1 / 6 |
| 1e4..1e5 | pi | >5000 / >5000 | 2839 / 2950 | 143 / 191 |
| 1e4..1e5 | Pi | >5000 / >5000 | 2839 / 3030 | 143 / 148 |
| 1e5..1e6 | pi | >5000 / >5000 | >5000 / >5000 | 2425 / 3359 |
| 1e5..1e6 | Pi | >5000 / >5000 | >5000 / >5000 | 2424 / 3318 |
| 1e6..1e7 | pi | >5000 / >5000 | >5000 / >5000 | >5000 / >5000 |
| 1e6..1e7 | Pi | >5000 / >5000 | >5000 / >5000 | >5000 / >5000 |

### 1c. Résolution : localisation d'un saut de Pi par la reconstruction à N zéros
Dérivée de la reconstruction : Pi_N'(u) = [e^u - 2 e^(u/2) sum_{n<=N} cos(T_n u) - 1/(e^(2u)-1)]/u, u = log x (identique à la dérivée de la formule de Riemann tronquée). Sauts de Pi : puissances de premiers p^m (hauteur 1/m). Primes isolés p dans [20, 3000] : aucun autre saut à moins de 3π/T_N en u. Pour chaque prime : position u* du maximum de la dérivée reconstruite dans ±2π/T_N, erreur |u*−log p|, et largeur à mi-hauteur de ce pic (au-dessus du fond −e^u/u de la tendance lisse ; contiguë).

| N | T_N | π/T_N | primes isolés utilisés | médiane |u*−log p| /(π/T_N) | max | médiane FWHM/(π/T_N) | 10e–90e centile FWHM/(π/T_N) |
|---|---|---|---|---|---|---|---|
| 10 | 49.8 | 0.06312 | 0 | n/a (trop peu d'isolés) | | | |
| 20 | 77.1 | 0.04072 | 0 | n/a (trop peu d'isolés) | | | |
| 50 | 143.1 | 0.02195 | 5 | 0.125 | 0.250 | 1.175 | 1.100–1.215 |
| 100 | 236.5 | 0.01328 | 11 | 0.050 | 0.175 | 1.200 | 1.125–1.375 |
| 200 | 396.4 | 0.00793 | 21 | 0.025 | 0.125 | 1.200 | 1.150–1.275 |
| 500 | 811.2 | 0.00387 | 40 | 0.025 | 0.225 | 1.200 | 1.100–1.350 |
| 1000 | 1419.4 | 0.00221 | 40 | 0.050 | 0.350 | 1.200 | 1.125–1.350 |
| 2000 | 2515.3 | 0.00125 | 40 | 0.025 | 0.375 | 1.212 | 1.147–1.325 |

## Partie 2. Mondes témoins (contributions lissées a_n, x de 1e1 à 1e13, 1500 premiers zéros, 5000 points par décade)
Étiquette de décade « 1e k » = x ∈ [10^k, 10^(k+1)[. « Variance » = énergie moyenne E[·²] sur la fenêtre (uniforme en log x), non centrée. Une Tour = le(s) membre(s) à la hauteur T_n (dans W1 et pour le zéro remplacé de W2 : la paire 1/2 ± δ à cette hauteur, sommée). part1 = E[a_1²]/E[S²], S = somme de toutes les Tours ; Σ = part de E[a_1²] dans Σ_n E[a_n²] ; rang = rang de la Tour d'énergie maximale ; inv = nombre de couples consécutifs (n,n+1) où E[a_{n+1}²] > E[a_n²].

### W0 zêta

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 68.38 | 66.87 | 1 | 1.000 | 0 | 0 | [] |
| 1e2 | 67.37 | 67.56 | 1 | 1.000 | 0 | 0 | [] |
| 1e3 | 66.21 | 67.13 | 1 | 1.000 | 0 | 0 | [] |
| 1e4 | 66.14 | 66.87 | 1 | 1.000 | 0 | 0 | [] |
| 1e5 | 66.18 | 67.78 | 1 | 1.000 | 0 | 1 | [1497] |
| 1e6 | 68.03 | 66.77 | 1 | 1.000 | 0 | 0 | [] |
| 1e7 | 67.47 | 67.08 | 1 | 1.000 | 0 | 0 | [] |
| 1e8 | 68.56 | 67.86 | 1 | 1.000 | 0 | 0 | [] |
| 1e9 | 64.70 | 66.40 | 1 | 1.000 | 0 | 0 | [] |
| 1e10 | 75.06 | 67.60 | 1 | 1.000 | 0 | 1 | [997] |
| 1e11 | 61.34 | 67.50 | 1 | 1.000 | 0 | 0 | [] |
| 1e12 | 72.26 | 66.43 | 1 | 1.000 | 0 | 0 | [] |

→ Première décade où la Tour 1 cesse d'être la plus forte : jamais sur 1e1..1e13 (1500 zéros) ; inversions cumulées sur les 12 décades : 0 (n ≤ 200), 2 (n ≤ 1500).

### W1 δ=0.1

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 68.62 | 66.85 | 1 | 1.000 | 0 | 0 | [] |
| 1e2 | 68.13 | 67.54 | 1 | 1.000 | 0 | 0 | [] |
| 1e3 | 66.79 | 67.13 | 1 | 1.000 | 0 | 0 | [] |
| 1e4 | 66.73 | 66.81 | 1 | 1.000 | 0 | 0 | [] |
| 1e5 | 66.12 | 67.78 | 1 | 1.000 | 0 | 1 | [1497] |
| 1e6 | 68.13 | 66.76 | 1 | 1.000 | 0 | 0 | [] |
| 1e7 | 67.70 | 67.00 | 1 | 1.000 | 0 | 0 | [] |
| 1e8 | 69.08 | 67.87 | 1 | 1.000 | 0 | 0 | [] |
| 1e9 | 65.08 | 66.37 | 1 | 1.000 | 0 | 0 | [] |
| 1e10 | 76.76 | 67.52 | 1 | 1.000 | 0 | 1 | [997] |
| 1e11 | 62.69 | 67.53 | 1 | 1.000 | 0 | 0 | [] |
| 1e12 | 73.47 | 66.37 | 1 | 1.000 | 0 | 0 | [] |

→ Première décade où la Tour 1 cesse d'être la plus forte : jamais sur 1e1..1e13 (1500 zéros) ; inversions cumulées sur les 12 décades : 0 (n ≤ 200), 2 (n ≤ 1500).

### W1 δ=0.25

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 69.66 | 66.73 | 1 | 1.000 | 0 | 0 | [] |
| 1e2 | 70.73 | 67.50 | 1 | 1.000 | 0 | 0 | [] |
| 1e3 | 68.25 | 67.11 | 1 | 1.000 | 0 | 0 | [] |
| 1e4 | 68.13 | 66.67 | 1 | 1.000 | 0 | 0 | [] |
| 1e5 | 66.02 | 67.81 | 1 | 1.000 | 0 | 1 | [1497] |
| 1e6 | 68.43 | 66.70 | 1 | 1.000 | 0 | 1 | [1497] |
| 1e7 | 68.15 | 66.86 | 1 | 1.000 | 0 | 0 | [] |
| 1e8 | 69.93 | 67.93 | 1 | 1.000 | 0 | 0 | [] |
| 1e9 | 65.50 | 66.24 | 1 | 1.000 | 0 | 0 | [] |
| 1e10 | 79.97 | 67.44 | 1 | 1.000 | 0 | 1 | [997] |
| 1e11 | 64.43 | 67.59 | 1 | 1.000 | 0 | 0 | [] |
| 1e12 | 75.67 | 66.21 | 1 | 1.000 | 0 | 0 | [] |

→ Première décade où la Tour 1 cesse d'être la plus forte : jamais sur 1e1..1e13 (1500 zéros) ; inversions cumulées sur les 12 décades : 0 (n ≤ 200), 3 (n ≤ 1500).

### W2 rang 2, d=0.1

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 46.26 | 44.90 | 1 | 1.000 | 0 | 0 | [] |
| 1e2 | 41.17 | 41.64 | 2 | 1.126 | 1 | 1 | [2] |
| 1e3 | 35.90 | 36.19 | 2 | 1.477 | 1 | 1 | [2] |
| 1e4 | 29.01 | 29.19 | 2 | 2.142 | 1 | 1 | [2] |
| 1e5 | 23.04 | 23.66 | 2 | 2.952 | 1 | 2 | [2, 1497] |
| 1e6 | 17.22 | 16.94 | 2 | 4.612 | 1 | 1 | [2] |
| 1e7 | 11.76 | 11.92 | 2 | 7.109 | 1 | 1 | [2] |
| 1e8 | 8.86 | 8.59 | 2 | 10.362 | 1 | 1 | [2] |
| 1e9 | 5.18 | 5.28 | 2 | 17.636 | 1 | 1 | [2] |
| 1e10 | 3.80 | 3.66 | 2 | 26.028 | 1 | 2 | [2, 997] |
| 1e11 | 2.27 | 2.36 | 2 | 41.119 | 1 | 1 | [2] |
| 1e12 | 1.47 | 1.43 | 2 | 68.819 | 1 | 1 | [2] |

→ Première décade où la Tour 1 cesse d'être la plus forte : 1e2 ; inversions cumulées sur les 12 décades : 11 (n ≤ 200), 13 (n ≤ 1500).

### W2 rang 2, d=0.3

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 29.30 | 28.52 | 2 | 2.219 | 1 | 1 | [2] |
| 1e2 | 11.50 | 11.52 | 2 | 7.407 | 1 | 1 | [2] |
| 1e3 | 3.41 | 3.42 | 2 | 27.984 | 1 | 1 | [2] |
| 1e4 | 0.86 | 0.86 | 2 | 114.722 | 1 | 1 | [2] |
| 1e5 | 0.23 | 0.23 | 2 | 430.837 | 1 | 2 | [2, 1497] |
| 1e6 | 0.06 | 0.06 | 2 | 1777.671 | 1 | 1 | [2] |
| 1e7 | 0.01 | 0.01 | 2 | 7171.257 | 1 | 1 | [2] |
| 1e8 | 0.00 | 0.00 | 2 | 26690.667 | 1 | 1 | [2] |
| 1e9 | 0.00 | 0.00 | 2 | 116262.324 | 1 | 1 | [2] |
| 1e10 | 0.00 | 0.00 | 2 | 434501.223 | 1 | 2 | [2, 997] |
| 1e11 | 0.00 | 0.00 | 2 | 1729843.371 | 1 | 1 | [2] |
| 1e12 | 0.00 | 0.00 | 2 | 7337288.964 | 1 | 1 | [2] |

→ Première décade où la Tour 1 cesse d'être la plus forte : 1e1 ; inversions cumulées sur les 12 décades : 12 (n ≤ 200), 14 (n ≤ 1500).

### W2 rang 10, d=0.1

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 67.17 | 65.83 | 1 | 1.000 | 1 | 1 | [10] |
| 1e2 | 66.13 | 66.27 | 1 | 1.000 | 1 | 1 | [10] |
| 1e3 | 64.81 | 65.32 | 1 | 1.000 | 1 | 1 | [10] |
| 1e4 | 62.85 | 64.24 | 1 | 1.000 | 1 | 1 | [10] |
| 1e5 | 63.02 | 63.98 | 1 | 1.000 | 1 | 2 | [10, 1497] |
| 1e6 | 62.08 | 60.95 | 1 | 1.000 | 1 | 1 | [10] |
| 1e7 | 58.03 | 58.61 | 1 | 1.000 | 1 | 1 | [10] |
| 1e8 | 57.64 | 55.31 | 1 | 1.000 | 1 | 1 | [10] |
| 1e9 | 47.57 | 48.78 | 1 | 1.000 | 1 | 1 | [10] |
| 1e10 | 46.56 | 43.14 | 1 | 1.000 | 1 | 2 | [10, 997] |
| 1e11 | 34.10 | 35.90 | 10 | 1.311 | 1 | 1 | [10] |
| 1e12 | 27.37 | 27.12 | 10 | 2.189 | 1 | 1 | [10] |

→ Première décade où la Tour 1 cesse d'être la plus forte : 1e11 ; inversions cumulées sur les 12 décades : 12 (n ≤ 200), 14 (n ≤ 1500).

### W2 rang 10, d=0.3

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 64.99 | 64.07 | 1 | 1.000 | 1 | 1 | [10] |
| 1e2 | 58.10 | 58.60 | 1 | 1.000 | 1 | 1 | [10] |
| 1e3 | 42.45 | 41.73 | 1 | 1.000 | 1 | 1 | [10] |
| 1e4 | 18.66 | 19.48 | 10 | 3.646 | 1 | 1 | [10] |
| 1e5 | 6.61 | 6.58 | 10 | 13.739 | 1 | 2 | [10, 1497] |
| 1e6 | 1.68 | 1.68 | 10 | 58.055 | 1 | 1 | [10] |
| 1e7 | 0.44 | 0.44 | 10 | 223.420 | 1 | 1 | [10] |
| 1e8 | 0.11 | 0.11 | 10 | 882.771 | 1 | 1 | [10] |
| 1e9 | 0.03 | 0.03 | 10 | 3629.465 | 1 | 1 | [10] |
| 1e10 | 0.01 | 0.01 | 10 | 14145.306 | 1 | 2 | [10, 997] |
| 1e11 | 0.00 | 0.00 | 10 | 55283.534 | 1 | 1 | [10] |
| 1e12 | 0.00 | 0.00 | 10 | 233314.508 | 1 | 1 | [10] |

→ Première décade où la Tour 1 cesse d'être la plus forte : 1e4 ; inversions cumulées sur les 12 décades : 12 (n ≤ 200), 14 (n ≤ 1500).

### W2 rang 100, d=0.1

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 68.38 | 66.87 | 1 | 1.000 | 1 | 1 | [100] |
| 1e2 | 67.36 | 67.56 | 1 | 1.000 | 1 | 1 | [100] |
| 1e3 | 66.20 | 67.13 | 1 | 1.000 | 1 | 1 | [100] |
| 1e4 | 66.13 | 66.86 | 1 | 1.000 | 1 | 1 | [100] |
| 1e5 | 66.18 | 67.78 | 1 | 1.000 | 1 | 2 | [100, 1497] |
| 1e6 | 68.01 | 66.76 | 1 | 1.000 | 1 | 1 | [100] |
| 1e7 | 67.45 | 67.06 | 1 | 1.000 | 1 | 1 | [100] |
| 1e8 | 68.53 | 67.83 | 1 | 1.000 | 1 | 1 | [100] |
| 1e9 | 64.65 | 66.36 | 1 | 1.000 | 1 | 1 | [100] |
| 1e10 | 74.95 | 67.52 | 1 | 1.000 | 1 | 2 | [100, 997] |
| 1e11 | 61.24 | 67.38 | 1 | 1.000 | 1 | 1 | [100] |
| 1e12 | 72.05 | 66.24 | 1 | 1.000 | 1 | 1 | [100] |

→ Première décade où la Tour 1 cesse d'être la plus forte : jamais sur 1e1..1e13 (1500 zéros) ; inversions cumulées sur les 12 décades : 12 (n ≤ 200), 14 (n ≤ 1500).

### W2 rang 100, d=0.3

| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |
|---|---|---|---|---|---|---|---|
| 1e1 | 68.37 | 66.87 | 1 | 1.000 | 1 | 1 | [100] |
| 1e2 | 67.35 | 67.54 | 1 | 1.000 | 1 | 1 | [100] |
| 1e3 | 66.13 | 67.05 | 1 | 1.000 | 1 | 1 | [100] |
| 1e4 | 65.79 | 66.55 | 1 | 1.000 | 1 | 1 | [100] |
| 1e5 | 65.07 | 66.56 | 1 | 1.000 | 1 | 2 | [100, 1497] |
| 1e6 | 63.18 | 62.07 | 1 | 1.000 | 1 | 1 | [100] |
| 1e7 | 52.01 | 51.76 | 1 | 1.000 | 1 | 1 | [100] |
| 1e8 | 31.47 | 31.28 | 100 | 1.723 | 1 | 1 | [100] |
| 1e9 | 11.47 | 11.51 | 100 | 7.185 | 1 | 1 | [100] |
| 1e10 | 3.46 | 3.45 | 100 | 27.504 | 1 | 2 | [100, 997] |
| 1e11 | 0.90 | 0.90 | 100 | 109.857 | 1 | 1 | [100] |
| 1e12 | 0.22 | 0.22 | 100 | 452.970 | 1 | 1 | [100] |

→ Première décade où la Tour 1 cesse d'être la plus forte : 1e8 ; inversions cumulées sur les 12 décades : 12 (n ≤ 200), 14 (n ≤ 1500).

### Synthèse Partie 2

| monde | décade où la Tour 1 cesse d'être la plus forte | inversions n≤200 (12 décades) | inversions n≤1500 | part1 en 1e1 (%) | part1 en 1e12 (%) |
|---|---|---|---|---|---|
| W0 zêta | jamais | 0 | 2 | 68.38 | 72.26 |
| W1 δ=0.1 | jamais | 0 | 2 | 68.62 | 73.47 |
| W1 δ=0.25 | jamais | 0 | 3 | 69.66 | 75.67 |
| W2 rang 2, d=0.1 | 1e2 | 11 | 13 | 46.26 | 1.47 |
| W2 rang 2, d=0.3 | 1e1 | 12 | 14 | 29.30 | 0.00 |
| W2 rang 10, d=0.1 | 1e11 | 12 | 14 | 67.17 | 27.37 |
| W2 rang 10, d=0.3 | 1e4 | 12 | 14 | 64.99 | 0.00 |
| W2 rang 100, d=0.1 | jamais | 12 | 14 | 68.38 | 72.05 |
| W2 rang 100, d=0.3 | 1e8 | 12 | 14 | 68.37 | 0.22 |

## Partie 3. Hauteurs irrégulières : dépendance en 1/|ρ(ρ+1)| seul, ou aussi de l'écart aux voisins ?

### 3a. Énergie d'un zéro isolé sur une décade complète : q_n = sqrt(E[a_n²])·|ρ_n(ρ_n+1)|/√2 (vaut 1 si seule l'amplitude 1/|ρ(ρ+1)| compte)

| décade | moyenne |q−1| | max |q−1| | borne 1/(2 T_n L) la plus large (n=1) | Spearman(|q−1|, écart min aux voisins) | Spearman(|q−1|, 1/(T_n L)) |
|---|---|---|---|---|---|
| 1e1 | 1.54e-04 | 1.21e-02 | 1.54e-02 | +0.203 | +0.448 |
| 1e2 | 1.61e-04 | 1.29e-02 | 1.54e-02 | +0.205 | +0.429 |
| 1e3 | 1.59e-04 | 9.57e-03 | 1.54e-02 | +0.242 | +0.445 |
| 1e4 | 1.56e-04 | 7.49e-03 | 1.54e-02 | +0.234 | +0.475 |
| 1e5 | 1.61e-04 | 1.37e-02 | 1.54e-02 | +0.238 | +0.483 |
| 1e6 | 1.58e-04 | 1.04e-02 | 1.54e-02 | +0.205 | +0.451 |
| 1e7 | 1.50e-04 | 8.41e-03 | 1.54e-02 | +0.217 | +0.454 |
| 1e8 | 1.64e-04 | 1.11e-02 | 1.54e-02 | +0.233 | +0.468 |
| 1e9 | 1.62e-04 | 1.36e-02 | 1.54e-02 | +0.234 | +0.456 |
| 1e10 | 1.57e-04 | 7.52e-03 | 1.54e-02 | +0.246 | +0.479 |
| 1e11 | 1.50e-04 | 5.74e-03 | 1.54e-02 | +0.205 | +0.450 |
| 1e12 | 1.54e-04 | 1.35e-02 | 1.54e-02 | +0.221 | +0.447 |

### 3b. Écart relatif ε = (E[(a_n+a_{n+1})²] − E[a_n²] − E[a_{n+1}²]) / (E[a_n²]+E[a_{n+1}²]) contre X = (T_{n+1} − T_n)·L
Tous les couples consécutifs n=1..1499, décades 1e1..1e13, fenêtres de longueur L = ln10/m, m ∈ {1,2,4,8,16,32} (2.30 à 0.072 en log x) : 1133244 mesures. Enveloppe attendue pour deux cosinus : |ε| ≤ min(1, 2/X) + 1/(T_n L).

| X = ΔT·L | nombre | médiane |ε| | 90e centile | max |ε| | médiane |ε|·X | max |ε| / enveloppe |
|---|---|---|---|---|---|---|
| [0, 0.5) | 994428 | 7.070e-01 | 9.862e-01 | 1.000e+00 | 0.072 | 0.998 |
| [0.5, 1) | 78384 | 6.922e-01 | 9.650e-01 | 9.896e-01 | 0.454 | 0.989 |
| [1, 2) | 38964 | 6.522e-01 | 9.102e-01 | 9.591e-01 | 0.859 | 0.958 |
| [2, 5) | 20016 | 4.347e-01 | 7.455e-01 | 8.406e-01 | 1.285 | 0.997 |
| [5, 10) | 1404 | 6.384e-02 | 1.747e-01 | 2.373e-01 | 0.377 | 0.932 |
| [10, 30) | 48 | 5.999e-02 | 1.346e-01 | 1.478e-01 | 0.785 | 0.755 |

- Fraction des mesures sous l'enveloppe : 100.000 %. Spearman(|ε|, X) = -0.051.
- Pour X < 1 (écart de hauteur petit devant 1/L) : médiane |ε| = 0.706, c'est-à-dire les deux zéros ne s'additionnent PAS en énergie (cohérence). Pour X ≥ 10 : médiane |ε| = 6.00e-02 (48 mesures ; X maximal atteint = 15.9, aucune mesure à X ≥ 30).

## Verdicts (calculés par le script à partir des mesures ci-dessus)

1. Partie 1a, « le zéro 1 raffine le plus » : zéro de plus forte réduction de variance = rang 1 (global, 5000), 1 (≤ 200) ; réduction du zéro 1 : 0.0096, du zéro 2 : 0.0049, du zéro 3 : 0.0032. Décroissance monotone de la réduction marginale : non (89 inversions n ≤ 200, 2463 sur 5000). Zéro 1 le plus fort dans toutes les décades : oui.
2. Partie 1b : sup de l'erreur monotone en N : non (2385 hausses sur 5000 pas pour Pi, 2398 pour pi). sup après 200 zéros : Pi 31.60, pi 31.94 ; après 5000 : Pi 9.24, pi 9.27.
3. Partie 1c : voir tableau (rapport médiane d'erreur de position et FWHM à π/T_N).
4. Partie 2 : zêta, première Tour la plus forte dans toutes les décades : oui ; inversions cumulées n ≤ 1500 : 2. Mondes témoins : voir la synthèse (la propriété « première Tour la plus forte » sépare un monde de zêta seulement si la colonne « décade » y est non vide).
5. Partie 3 : la mesure isolée dépend de 1/|ρ(ρ+1)| à max |q−1| = 1.37e-02 près ; l'écart aux voisins intervient dans la somme de deux zéros (|ε| décroît avec X, médiane 0.71 pour X<1).

## LIMITES

- Grille finie : 6000 points log-uniformes pour 1e2..1e7 ; les sup sont des sup sur cette grille, pas des bornes, et x générique (π et Π sont des marches, aux sauts l'erreur d'une reconstruction continue est ≥ 1/2 par nature : un seuil < 1 en unités de premiers est contraint par cela).
- Troncature : 5000 zéros (partie 1) et 1500 zéros (parties 2 et 3). Le résidu après 5000 zéros n'est pas nul (série conditionnellement convergente) ; les réductions marginales pour n grand sont dominées par le bruit des zéros omis.
- li(x^ρ) = Ei(ρ log x) est calculé par fraction continue de E1 (pas d'asymptotique tronquée), validée contre mpmath à la précision de la section 0, sur 11 couples seulement ; la partie imaginaire iπ de Ei disparaît dans −2 Re.
- L'intégrale ∫_x^∞ dt/(t(t²−1) log t) est calculée exactement par Σ_m E1(2m log x) (40 termes) ; elle est négligeable aux grands x.
- π(x) reconstruit : les termes μ(k)/k Π(x^{1/k}) avec x^{1/k} < 6 sont pris exacts (erreur 0), ce qui sous-estime l'erreur sur π pour les petites racines ; seuls k ∈ {1,2,3,5,6,7} (μ ≠ 0, x^{1/k} ≥ 6 dans la grille) comptent.
- 1c : la résolution est mesurée sur des primes isolés de [20, 3000] seulement, à partir de la dérivée de la reconstruction (fond de tendance li' retiré pour la mi-hauteur) ; les sauts sont des puissances de premiers ; pour N grand, peu de primes sont isolés au sens 3π/T_N. Ce n'est pas la résolution de π(x) pour x ~ 1e7 (où l'espacement des premiers est inférieur à π/T_N pour tout N ≤ 5000).
- Parties 2 et 3 : x ≤ 1e13 sur les contributions LISSÉES a_n (poids 1/(ρ(ρ+1)), non la formule de π ni de li) ; l'énergie est la moyenne uniforme sur chaque décade en log x ; 5000 points par décade résolvent les cosinus jusqu'à T ≈ 2000 (≈ 7 points par période) ; moyenne non centrée.
- W0 est zêta (données publiées). W1 est le spectre de ζ(s−δ)ζ(s+δ), seul monde ayant une identité arithmétique (poids Λ(n)(n^δ+n^{-δ})). W2 (un zéro remplacé par une paire 1/2 ± d) et son spectre ne sont PAS ceux d'une fonction ayant l'identité arithmétique de zêta (aucune équation fonctionnelle/produit d'Euler démontré) ; ils testent seulement le comportement des sommes de contributions.
- Dans W1 chaque Tour est multipliée par le même type de facteur (x^{±δ}) : l'ordre des énergies par hauteur n'est modifié qu'à travers la différence des coefficients 1/(ρ(ρ+1)) entre β = 1/2 ± δ ; le résultat ne dit rien sur l'ordre des contributions dans la formule de π.
- Les enveloppes de 3b sont des bornes élémentaires pour deux cosinus, vérifiées empiriquement ; elles ne contiennent aucune information sur les zéros hors ligne.

Durée totale du script : 24 s (dont boucle des 5000 zéros de la partie 1 : 15 s).
