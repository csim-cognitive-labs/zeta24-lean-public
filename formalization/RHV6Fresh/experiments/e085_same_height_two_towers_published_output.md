# E085 — deux Tours de même hauteur, sans progression de T : pivot sur chaque Tour, progression potentielle contre anneau et phase (Odlyzko zeros1, 300 hauteurs publiées ; β = 0,4 / 0,6 / 0,8 ordonnés par l'auteur)

Couples (β, T_j) : formules exactes évaluées aux β ordonnés, à la hauteur d'un zéro publié ; jamais présentés comme des zéros ; aucun zéro hors ligne calculé. Paire de même hauteur (β, 1−β) : première Tour = côté inférieur, deuxième = côté supérieur. Occ(Z_j) = p_{j−1}, p_min(Z_j) = p_j (p_0 = 2).

## A. Décalage de phase entre les deux Tours de même hauteur (formule, sans premier)

| β (paire) | max |φ(β) − φ(1−β)| sur les 300 T | max |Δφ|/T (décalage des rayons, log) | min π/T (anneau, log) | max du rapport décalage / anneau |
|---|---|---|---|---|
| 0.4 ↔ 0.6 | 1.413e-02 | 9.998e-04 | 5.798e-03 | 4.498e-03 |
| 0.6 ↔ 0.4 | 1.413e-02 | 9.998e-04 | 5.798e-03 | 4.498e-03 |
| 0.8 ↔ 0.2 | 4.239e-02 | 2.999e-03 | 5.798e-03 | 1.349e-02 |

Le décalage de phase entre les deux Tours est borné par atan(1/T)/T < 1/T² ; l'anneau a pour largeur π/T. Rapport au plus 1/(πT) : sous 1/44 à T₁, sous 1/1700 à T₃₀₀.

## B. β = 0.4 (paire 0.4 ↔ 0.6, première Tour côté 0.4, deuxième côté 0.6)

### B.1 Démarche habituelle (pivot) sur chaque Tour

| mesure (300 hauteurs publiées) | valeur |
|---|---|
| R₁ : p_min ≤ C⁺ à la première Tour | 300/300 |
| k de la première Tour = k_hist (15 états historiques, lus à β = 1/2) | 15/15 |
| k de la deuxième Tour (F) = k de la première Tour (mêmes anneaux, même référence) | 300/300 |
| (F) deuxième Tour, orientation inchangée, référence p_min : V (C⁺(z*) < p_min) | 0/300 |
| (A) deuxième Tour à rebours, référence = précédent Occ(z) : V (C⁺(z*) < p_min) | 212/300 |
| (A) V sur les 15 hauteurs historiques | 15/15 |
| (A) E ∧ V (R₁ et V) | 212/300 |
| (A) V faux ⇔ précédent et minimum dans le même anneau de la deuxième Tour | 300/300 |
| (A) cible comptée q_A < p_min | 212/300 |
| (S) deuxième Tour au même indice k que la première (même nombre de demi-tours), rayon décalé par la phase seule : V (C_{k+1}(z*) < p_min) | 0/300 |
| (S) V ⇔ marge log(C⁺(z)/p_min) < décalage |Δφ|/T (vérification) | 300/300 |
| (S) cas où V est vrai (j, T, p_min, C⁺(z), C_{k+1}(z*)) | — |

### B.2 Progression potentielle Δ = log(p_min / Occ) contre le rayon et la phase

| comparaison (300 hauteurs) | nombre | min / médiane / max du rapport |
|---|---|---|
| Δ < π/T (progression sous la largeur de l'anneau) | 191/300 | 0.175 / 0.769 / 4.377 |
| Δ < φ/T (progression sous la part de phase du rayon, log C_0) | 83/300 | 0.351 / 1.539 / 8.828 |
| Δ < |Δφ|/T (progression sous le décalage de phase entre les deux Tours) | 0/300 | 405.6 / 3099.3 / 22534.9 |
| marge log(C⁺(z)/p_min) < |Δφ|/T (le décalage de phase seul fait passer le rayon sous p_min) | 0/300 | 1.23 / 2097.9 / 7596.1 |
| marge log(C⁺(z)/p_min) < π/T (toujours, par construction du pivot) | 300/300 | 0.0008 / 0.531 / 1.000 |

| bloc | Δ < π/T | (A) V vrai | (A) V faux et Δ < π/T | (A) V vrai et Δ < π/T |
|---|---|---|---|---|
| Z1..Z50 | 15/50 | 40/50 | 10 | 5 |
| Z51..Z100 | 28/50 | 39/50 | 11 | 17 |
| Z101..Z150 | 34/50 | 38/50 | 12 | 22 |
| Z151..Z200 | 38/50 | 33/50 | 17 | 21 |
| Z201..Z250 | 38/50 | 32/50 | 18 | 20 |
| Z251..Z300 | 38/50 | 30/50 | 20 | 18 |

### B.3 Progression des rayons terminaux entre les deux Tours (même hauteur)

| grandeur | min / médiane / max (log) |
|---|---|
| log C⁺(z*)/C⁺(z), orientation inchangée (F) | -9.998e-04 / -1.953e-06 / -6.812e-07 |
| log C⁺(z*)/C⁺(z), à rebours (A) | -0.5982 / -0.0086 / -0.0000 |
| (A) recul de la deuxième Tour en anneaux (k_F − k_A) : min / médiane / max | 0 / 1 / 4 |

Exemples :

| j | T | Occ | p_min | Δ | π/T | |Δφ|/T | k₁ | C⁺(z) | k_A | C⁺_A(z*) | V(A) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 2 | 3 | 0.4055 | 0.2223 | 1.00e-03 | 4 | 3.389 | 2 | 2.170 | oui |
| 2 | 21.022 | 3 | 5 | 0.5108 | 0.1494 | 4.52e-04 | 10 | 5.572 | 6 | 3.063 | oui |
| 3 | 25.011 | 5 | 7 | 0.3365 | 0.1256 | 3.20e-04 | 14 | 7.003 | 12 | 5.445 | oui |
| 15 | 65.113 | 47 | 53 | 0.1201 | 0.0482 | 4.72e-05 | 81 | 53.539 | 79 | 48.612 | oui |
| 19 | 75.705 | 67 | 71 | 0.0580 | 0.0415 | 3.49e-05 | 102 | 73.330 | 100 | 67.487 | oui |
| 20 | 77.145 | 71 | 73 | 0.0278 | 0.0407 | 3.36e-05 | 104 | 73.423 | 104 | 73.421 | non |
| 26 | 92.492 | 101 | 103 | 0.0196 | 0.0340 | 2.34e-05 | 135 | 103.165 | 135 | 103.163 | non |
| 28 | 95.871 | 107 | 109 | 0.0185 | 0.0328 | 2.18e-05 | 142 | 110.203 | 142 | 110.200 | non |
| 50 | 143.112 | 229 | 233 | 0.0173 | 0.0220 | 9.77e-06 | 247 | 233.938 | 247 | 233.935 | non |
| 100 | 236.524 | 541 | 547 | 0.0110 | 0.0133 | 3.58e-06 | 474 | 553.211 | 473 | 545.910 | oui |
| 200 | 396.382 | 1223 | 1229 | 0.0049 | 0.0079 | 1.27e-06 | 897 | 1237.952 | 896 | 1228.178 | oui |
| 300 | 541.847 | 1987 | 1993 | 0.0030 | 0.0058 | 6.81e-07 | 1309 | 1994.570 | 1309 | 1994.569 | non |

## B. β = 0.6 (paire 0.4 ↔ 0.6, première Tour côté 0.4, deuxième côté 0.6)

### B.1 Démarche habituelle (pivot) sur chaque Tour

| mesure (300 hauteurs publiées) | valeur |
|---|---|
| R₁ : p_min ≤ C⁺ à la première Tour | 300/300 |
| k de la première Tour = k_hist (15 états historiques, lus à β = 1/2) | 15/15 |
| k de la deuxième Tour (F) = k de la première Tour (mêmes anneaux, même référence) | 300/300 |
| (F) deuxième Tour, orientation inchangée, référence p_min : V (C⁺(z*) < p_min) | 0/300 |
| (A) deuxième Tour à rebours, référence = précédent Occ(z) : V (C⁺(z*) < p_min) | 212/300 |
| (A) V sur les 15 hauteurs historiques | 15/15 |
| (A) E ∧ V (R₁ et V) | 212/300 |
| (A) V faux ⇔ précédent et minimum dans le même anneau de la deuxième Tour | 300/300 |
| (A) cible comptée q_A < p_min | 212/300 |
| (S) deuxième Tour au même indice k que la première (même nombre de demi-tours), rayon décalé par la phase seule : V (C_{k+1}(z*) < p_min) | 0/300 |
| (S) V ⇔ marge log(C⁺(z)/p_min) < décalage |Δφ|/T (vérification) | 300/300 |
| (S) cas où V est vrai (j, T, p_min, C⁺(z), C_{k+1}(z*)) | — |

### B.2 Progression potentielle Δ = log(p_min / Occ) contre le rayon et la phase

| comparaison (300 hauteurs) | nombre | min / médiane / max du rapport |
|---|---|---|
| Δ < π/T (progression sous la largeur de l'anneau) | 191/300 | 0.175 / 0.769 / 4.377 |
| Δ < φ/T (progression sous la part de phase du rayon, log C_0) | 83/300 | 0.351 / 1.539 / 8.828 |
| Δ < |Δφ|/T (progression sous le décalage de phase entre les deux Tours) | 0/300 | 405.6 / 3099.3 / 22534.9 |
| marge log(C⁺(z)/p_min) < |Δφ|/T (le décalage de phase seul fait passer le rayon sous p_min) | 0/300 | 1.23 / 2097.9 / 7596.1 |
| marge log(C⁺(z)/p_min) < π/T (toujours, par construction du pivot) | 300/300 | 0.0008 / 0.531 / 1.000 |

| bloc | Δ < π/T | (A) V vrai | (A) V faux et Δ < π/T | (A) V vrai et Δ < π/T |
|---|---|---|---|---|
| Z1..Z50 | 15/50 | 40/50 | 10 | 5 |
| Z51..Z100 | 28/50 | 39/50 | 11 | 17 |
| Z101..Z150 | 34/50 | 38/50 | 12 | 22 |
| Z151..Z200 | 38/50 | 33/50 | 17 | 21 |
| Z201..Z250 | 38/50 | 32/50 | 18 | 20 |
| Z251..Z300 | 38/50 | 30/50 | 20 | 18 |

### B.3 Progression des rayons terminaux entre les deux Tours (même hauteur)

| grandeur | min / médiane / max (log) |
|---|---|
| log C⁺(z*)/C⁺(z), orientation inchangée (F) | -9.998e-04 / -1.953e-06 / -6.812e-07 |
| log C⁺(z*)/C⁺(z), à rebours (A) | -0.5982 / -0.0086 / -0.0000 |
| (A) recul de la deuxième Tour en anneaux (k_F − k_A) : min / médiane / max | 0 / 1 / 4 |

Exemples :

| j | T | Occ | p_min | Δ | π/T | |Δφ|/T | k₁ | C⁺(z) | k_A | C⁺_A(z*) | V(A) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 2 | 3 | 0.4055 | 0.2223 | 1.00e-03 | 4 | 3.389 | 2 | 2.170 | oui |
| 2 | 21.022 | 3 | 5 | 0.5108 | 0.1494 | 4.52e-04 | 10 | 5.572 | 6 | 3.063 | oui |
| 3 | 25.011 | 5 | 7 | 0.3365 | 0.1256 | 3.20e-04 | 14 | 7.003 | 12 | 5.445 | oui |
| 15 | 65.113 | 47 | 53 | 0.1201 | 0.0482 | 4.72e-05 | 81 | 53.539 | 79 | 48.612 | oui |
| 19 | 75.705 | 67 | 71 | 0.0580 | 0.0415 | 3.49e-05 | 102 | 73.330 | 100 | 67.487 | oui |
| 20 | 77.145 | 71 | 73 | 0.0278 | 0.0407 | 3.36e-05 | 104 | 73.423 | 104 | 73.421 | non |
| 26 | 92.492 | 101 | 103 | 0.0196 | 0.0340 | 2.34e-05 | 135 | 103.165 | 135 | 103.163 | non |
| 28 | 95.871 | 107 | 109 | 0.0185 | 0.0328 | 2.18e-05 | 142 | 110.203 | 142 | 110.200 | non |
| 50 | 143.112 | 229 | 233 | 0.0173 | 0.0220 | 9.77e-06 | 247 | 233.938 | 247 | 233.935 | non |
| 100 | 236.524 | 541 | 547 | 0.0110 | 0.0133 | 3.58e-06 | 474 | 553.211 | 473 | 545.910 | oui |
| 200 | 396.382 | 1223 | 1229 | 0.0049 | 0.0079 | 1.27e-06 | 897 | 1237.952 | 896 | 1228.178 | oui |
| 300 | 541.847 | 1987 | 1993 | 0.0030 | 0.0058 | 6.81e-07 | 1309 | 1994.570 | 1309 | 1994.569 | non |

## B. β = 0.8 (paire 0.2 ↔ 0.8, première Tour côté 0.2, deuxième côté 0.8)

### B.1 Démarche habituelle (pivot) sur chaque Tour

| mesure (300 hauteurs publiées) | valeur |
|---|---|
| R₁ : p_min ≤ C⁺ à la première Tour | 300/300 |
| k de la première Tour = k_hist (15 états historiques, lus à β = 1/2) | 15/15 |
| k de la deuxième Tour (F) = k de la première Tour (mêmes anneaux, même référence) | 299/300 |
| (F) deuxième Tour, orientation inchangée, référence p_min : V (C⁺(z*) < p_min) | 0/300 |
| (A) deuxième Tour à rebours, référence = précédent Occ(z) : V (C⁺(z*) < p_min) | 212/300 |
| (A) V sur les 15 hauteurs historiques | 15/15 |
| (A) E ∧ V (R₁ et V) | 212/300 |
| (A) V faux ⇔ précédent et minimum dans le même anneau de la deuxième Tour | 300/300 |
| (A) cible comptée q_A < p_min | 212/300 |
| (S) deuxième Tour au même indice k que la première (même nombre de demi-tours), rayon décalé par la phase seule : V (C_{k+1}(z*) < p_min) | 1/300 |
| (S) V ⇔ marge log(C⁺(z)/p_min) < décalage |Δφ|/T (vérification) | 300/300 |
| (S) cas où V est vrai (j, T, p_min, C⁺(z), C_{k+1}(z*)) | [(3, 25.011, 7, 7.005, 6.9983)] |

### B.2 Progression potentielle Δ = log(p_min / Occ) contre le rayon et la phase

| comparaison (300 hauteurs) | nombre | min / médiane / max du rapport |
|---|---|---|
| Δ < π/T (progression sous la largeur de l'anneau) | 191/300 | 0.175 / 0.769 / 4.377 |
| Δ < φ/T (progression sous la part de phase du rayon, log C_0) | 83/300 | 0.351 / 1.538 / 8.791 |
| Δ < |Δφ|/T (progression sous le décalage de phase entre les deux Tours) | 0/300 | 135.2 / 1033.1 / 7511.6 |
| marge log(C⁺(z)/p_min) < |Δφ|/T (le décalage de phase seul fait passer le rayon sous p_min) | 1/300 | 0.74 / 699.6 / 2532.4 |
| marge log(C⁺(z)/p_min) < π/T (toujours, par construction du pivot) | 300/300 | 0.0011 / 0.532 / 1.000 |

| bloc | Δ < π/T | (A) V vrai | (A) V faux et Δ < π/T | (A) V vrai et Δ < π/T |
|---|---|---|---|---|
| Z1..Z50 | 15/50 | 40/50 | 10 | 5 |
| Z51..Z100 | 28/50 | 39/50 | 11 | 17 |
| Z101..Z150 | 34/50 | 38/50 | 12 | 22 |
| Z151..Z200 | 38/50 | 33/50 | 17 | 21 |
| Z201..Z250 | 38/50 | 32/50 | 18 | 20 |
| Z251..Z300 | 38/50 | 30/50 | 20 | 18 |

### B.3 Progression des rayons terminaux entre les deux Tours (même hauteur)

| grandeur | min / médiane / max (log) |
|---|---|
| log C⁺(z*)/C⁺(z), orientation inchangée (F) | -2.999e-03 / -5.799e-06 / 1.247e-01 |
| log C⁺(z*)/C⁺(z), à rebours (A) | -0.5991 / -0.0086 / -0.0000 |
| (A) recul de la deuxième Tour en anneaux (k_F − k_A) : min / médiane / max | 0 / 1 / 4 |

Exemples :

| j | T | Occ | p_min | Δ | π/T | |Δφ|/T | k₁ | C⁺(z) | k_A | C⁺_A(z*) | V(A) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 2 | 3 | 0.4055 | 0.2223 | 3.00e-03 | 4 | 3.392 | 2 | 2.168 | oui |
| 2 | 21.022 | 3 | 5 | 0.5108 | 0.1494 | 1.36e-03 | 10 | 5.574 | 6 | 3.062 | oui |
| 3 | 25.011 | 5 | 7 | 0.3365 | 0.1256 | 9.59e-04 | 14 | 7.005 | 12 | 5.444 | oui |
| 15 | 65.113 | 47 | 53 | 0.1201 | 0.0482 | 1.42e-04 | 81 | 53.542 | 79 | 48.610 | oui |
| 19 | 75.705 | 67 | 71 | 0.0580 | 0.0415 | 1.05e-04 | 102 | 73.333 | 100 | 67.485 | oui |
| 20 | 77.145 | 71 | 73 | 0.0278 | 0.0407 | 1.01e-04 | 104 | 73.426 | 104 | 73.418 | non |
| 26 | 92.492 | 101 | 103 | 0.0196 | 0.0340 | 7.01e-05 | 135 | 103.168 | 135 | 103.160 | non |
| 28 | 95.871 | 107 | 109 | 0.0185 | 0.0328 | 6.53e-05 | 142 | 110.205 | 142 | 110.198 | non |
| 50 | 143.112 | 229 | 233 | 0.0173 | 0.0220 | 2.93e-05 | 247 | 233.940 | 247 | 233.933 | non |
| 100 | 236.524 | 541 | 547 | 0.0110 | 0.0133 | 1.07e-05 | 474 | 553.213 | 473 | 545.908 | oui |
| 200 | 396.382 | 1223 | 1229 | 0.0049 | 0.0079 | 3.82e-06 | 897 | 1237.954 | 896 | 1228.176 | oui |
| 300 | 541.847 | 1987 | 1993 | 0.0030 | 0.0058 | 2.04e-06 | 1309 | 1994.571 | 1309 | 1994.567 | non |

## C. Lecture

- Sans progression de T, les deux Tours ont les mêmes anneaux au décalage de phase près, et ce décalage est au plus 1/T², soit moins d'un millième de l'anneau dès Z₁₀. La démarche habituelle (même référence p_min) donne à la deuxième Tour la même cellule qu'à la première : V est faux partout, quel que soit β (fait compilé `pivotCell_mirror_reaches_expected`, ici vérifié aux β ordonnés).
- La progression potentielle Δ = log(p_min/Occ) est toujours très supérieure au décalage de phase entre les deux Tours : la phase ne peut jamais, à elle seule, faire franchir un premier à un rayon. Elle est inférieure à la largeur de l'anneau dans une part croissante des hauteurs (voir blocs) : c'est exactement là que la deuxième Tour à rebours (A) ne donne pas V (précédent et minimum dans le même anneau), et l'égalité V faux ⇔ même anneau est exacte. Δ < π/T est nécessaire mais non suffisant à l'échec de V (la position des deux premiers dans l'anneau décide).
- Lecture (S), même nombre de demi-tours pour les deux Tours : la deuxième Tour (côté supérieur, φ plus petit) a tous ses rayons sous ceux de la première, du facteur exp(−|Δφ|/T) ; V y est vrai exactement quand p_min tombe dans cette bande sous le rayon terminal de la première Tour, de largeur relative au plus 1/(πT) de l'anneau : 0/300 pour la paire (0,4 ; 0,6), 1/300 pour la paire (0,2 ; 0,8) (Z₃, T = 25,011, p_min = 7, C⁺(z) = 7,005, C₁₅(z*) = 6,998). La marge entre le rayon terminal et p_min est en médiane plusieurs centaines de fois le décalage de phase.
- Le résultat de (A) ne dépend pas de β : la cellule à rebours ne dépend que de T et de l'ordre des deux premiers dans les anneaux ; les comptes V sont identiques pour 0,4, 0,6 et 0,8 aux cas de frontière près.

Rien n'est installé ; aucun maître n'est modifié ; RH_FOUND = FALSE.
