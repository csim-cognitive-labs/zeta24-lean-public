# E083 — cellule choisie par le premier pointé du zéro précédent (ancrage 2), chaîne sur 300 zéros publiés d'Odlyzko

| lecture de « C⁺ supérieur à p » | k = k_hist (15) | k = k_ref E075 (300) | p_pt = p_min = p_{n+1} (300) | p_pt(Z_j) > p_pt(Z_{j−1}) (300) | p_pt bloqué (jamais avancé) | dérive rang(p_pt) − (n+1) en Z300 |
|---|---|---|---|---|---|---|
| A | 0/15 | 0/300 | 0/300 | 0/300 | 300/300 restent sur 2 | -300 |
| B | 15/15 | 19/300 | 18/300 | 300/300 | 0/300 restent sur 2 | 152 |
| C | 0/15 | 0/300 | 0/300 | 0/300 | 300/300 restent sur 2 | -300 |

## Lecture A : premières lignes et premiers écarts à k_ref

| zéro | p pointé par le précédent | k | (C⁻, C⁺] | premiers dans la cellule | p pointé | p_min | k_ref | k_hist |
|---|---|---|---|---|---|---|---|---|
| Z1 | 2 | 2 | (1.7387, 2.1715] | [2] | 2 | 3 | 4 | 4 |
| Z2 | 2 | 4 | (1.9569, 2.2723] | [2] | 2 | 5 | 10 | 10 |
| Z3 | 2 | 5 | (1.9938, 2.2607] | [2] | 2 | 7 | 14 | 14 |
| Z4 | 2 | 6 | (1.9555, 2.1682] | [2] | 2 | 11 | 22 | 22 |
| Z5 | 2 | 6 | (1.8581, 2.0441] | [2] | 2 | 13 | 26 | 26 |
| Z6 | 2 | 7 | (1.8711, 2.0342] | [2] | 2 | 17 | 33 | 33 |
| Z300 | 2 | 119 | (1.9994, 2.0110] | [2] | 2 | 1993 | 1309 | — |

## Lecture B : premières lignes et premiers écarts à k_ref

| zéro | p pointé par le précédent | k | (C⁻, C⁺] | premiers dans la cellule | p pointé | p_min | k_ref | k_hist |
|---|---|---|---|---|---|---|---|---|
| Z1 | 2 | 4 | (2.7120, 3.3870] | [3] | 3 | 3 | 4 | 4 |
| Z2 | 3 | 10 | (4.7971, 5.5704] | [5] | 5 | 5 | 10 | 10 |
| Z3 | 5 | 14 | (6.1752, 7.0016] | [7] | 7 | 7 | 14 | 14 |
| Z4 | 7 | 22 | (10.2037, 11.3136] | [11] | 11 | 11 | 22 | 22 |
| Z5 | 11 | 26 | (12.5198, 13.7728] | [13] | 13 | 13 | 26 | 26 |
| Z20 | 73 | 106 | (76.4738, 79.6523] | [79] | 79 | 73 | 104 | — |
| Z21 | 79 | 111 | (82.6889, 86.0289] | [83] | 83 | 79 | 109 | — |
| Z22 | 83 | 117 | (85.8130, 89.1269] | [89] | 89 | 83 | 116 | — |
| Z23 | 89 | 122 | (93.8458, 97.3905] | [97] | 97 | 89 | 120 | — |
| Z24 | 97 | 127 | (97.6702, 101.2438] | [101] | 101 | 97 | 126 | — |
| Z25 | 101 | 130 | (101.1223, 104.7635] | [103] | 103 | 101 | 129 | — |
| Z300 | 3191 | 1391 | (3190.1260, 3208.6758] | [3191, 3203] | 3203 | 1993 | 1309 | — |

## Lecture C : premières lignes et premiers écarts à k_ref

| zéro | p pointé par le précédent | k | (C⁻, C⁺] | premiers dans la cellule | p pointé | p_min | k_ref | k_hist |
|---|---|---|---|---|---|---|---|---|
| Z1 | 2 | 3 | (2.1715, 2.7120] | [] | 2 | 3 | 4 | 4 |
| Z2 | 2 | 5 | (2.2723, 2.6386] | [] | 2 | 5 | 10 | 10 |
| Z3 | 2 | 6 | (2.2607, 2.5632] | [] | 2 | 7 | 14 | 14 |
| Z4 | 2 | 7 | (2.1682, 2.4040] | [] | 2 | 11 | 22 | 22 |
| Z5 | 2 | 7 | (2.0441, 2.2487] | [] | 2 | 13 | 26 | 26 |
| Z6 | 2 | 8 | (2.0342, 2.2115] | [] | 2 | 17 | 33 | 33 |
| Z300 | 2 | 120 | (2.0110, 2.0227] | [] | 2 | 1993 | 1309 | — |

## Constats

1. Lecture A (C⁺ > p strict) : la cellule choisie contient encore p (le dernier premier ≤ C⁺ reste p) ; la chaîne reste sur 2 à 300/300 zéros et contredit la progression compilée (l'occurrence avance strictement à chaque passage). Réfutée comme lecture.
2. Lecture C (cellule entière au-delà de p) : k = k_hist 0/15 ; la chaîne avance 0/300.
3. Lecture B (la cellule atteint un premier au-delà de p) : c'est la règle du pivot E081 avec q = nextprime(p_pt(Z_{j−1})), donc k = ⌈(T log q − φ)/π⌉ − 1 : k_hist 15/15 ; identique à k_ref (référence p_{n+1} de l'index) jusqu'à Z19, puis divergente (281/300 écarts) : dès qu'une cellule porte un bond (Z19 pointe 73, pas 71), la chaîne porte le bond en avant et ne revient jamais au minimum de l'index ; dérive finale rang(p_pt) − (n+1) = 152 en Z300 (p_pt = 3203, p_min = 1993).
3bis. Dérive de la chaîne B par rapport à l'index (rang(p_pt) − (n+1)) : Z15 : 0, Z19 : 1, Z20 : 1, Z50 : 7, Z100 : 21, Z150 : 41, Z200 : 79, Z250 : 116, Z300 : 152. La progression compilée impose Occ(Z_j) = p_{j−1} et p_min(Z_j) = p_j exactement ; un premier pointé qui s'éloigne de 152 rangs n'est ni l'occurrence ni le minimum de l'index : porter les bonds en avant contredit la rigidité compilée de l'occurrence (n(b) = n(a) + 1). Si au contraire le premier pointé du prédécesseur est son occurrence p_{n}, la règle est exactement E081 (q = p_{n+1}, k_ref 300/300).
4. Circularité : la règle prend en entrée un premier (le premier pointé du prédécesseur) et rend un état dont le premier constaté est ≥ ce premier ; R₁ « p_min ≤ C⁺ » y est automatique par récurrence (p_pt(Z_j) ≥ nextprime(p_pt(Z_{j−1})) ≥ p_{n+1}). Elle ne mesure donc pas R₁ ; elle le réalise par construction, comme la règle du pivot (E081 `R1_of_pivot_ge_expected`). Le k est calculé par la même formule que le pivot : la piste n'apporte pas de nouvelle sélection, elle change la référence (premier pointé du prédécesseur avec ses bonds, au lieu de p_{n+1}).
5. Ancrage : « premier premier = 2 pour le premier zéro » est exactement la convention compilée p_0 = 2 = Occ(Z1) (`thm_primeAtRank_zero_eq_two`, MATH §3) ; la chaîne de la lecture B reproduit alors les 15 états historiques (Z1 : q = 3, k = 4).
6. Miroir : la règle demande le premier pointé du prédécesseur de z* dans l'ordre des zéros ; ce prédécesseur n'est pas calculable (aucun zéro hors ligne n'est calculé) ; algébriquement, sous la lecture B, C⁺(z*) ≥ nextprime(p_pt(pred(z*))) et V exige C⁺(z*) < p_min(z) : V demanderait nextprime(p_pt(pred(z*))) < p_min(z) ≤ Occ(z*), c'est-à-dire un prédécesseur du miroir pointant strictement sous l'occurrence du miroir moins un rang ; rien de tel n'est produit ni réfuté ici.

```text
READING_A_STRICT           = REFUTED (chaîne bloquée sur 2 : 300/300)
READING_B_NEXT_PRIME       = k_hist 15/15 ; = k_ref jusqu'à Z19 ; écarts à k_ref 281/300 ; dérive Z300 = 152
READING_C_WHOLE_CELL_ABOVE = k_hist 0/15 ; = k_ref 0/300
SAME_FORMULA_AS_PIVOT      = TRUE (lecture B : k = ⌈(T log nextprime(p_pt(Z_j−1)) − φ)/π⌉ − 1)
R1_UNDER_CHAIN             = AUTOMATIC by construction (prime-fed) ; circulaire pour le test R₁ ; non circulaire pour l'ancrage 2 (= p_0 compilé)
MIRROR                     = NOT_EVALUABLE (prédécesseur du miroir non calculable) ; V ⇔ nextprime(p_pt(pred z*)) < p_min(z)
MASTERS_MODIFIED           = FALSE
STATUS                     = VERIFICATION
```
