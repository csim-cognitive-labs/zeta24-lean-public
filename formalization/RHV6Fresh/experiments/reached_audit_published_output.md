# Lecture « atteint » sur les 15 certificats E071 (zéros publiés d'Odlyzko)

Statut : VERIFICATION. Aucun recul calculé. Aucun zéro synthétique.

| zéro | T | C⁻ | C⁺ | n | Occ | p_min | Occ atteint | p_min atteint | premiers dans [C⁻,C⁺] | p_min ∈ cellule | Occ ∈ cellule |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Z1 | 14.134725142 | 2.711959 | 3.386957 | 0 | 2 | 3 | True | True | [3] | True | False |
| Z2 | 21.022039639 | 4.797132 | 5.570368 | 1 | 3 | 5 | True | True | [5] | True | False |
| Z3 | 25.010857580 | 6.175152 | 7.001628 | 2 | 5 | 7 | True | True | [7] | True | False |
| Z4 | 30.424876126 | 10.203703 | 11.313629 | 3 | 7 | 11 | True | True | [11] | True | False |
| Z5 | 32.935061588 | 12.519750 | 13.772790 | 4 | 11 | 13 | True | True | [13] | True | False |
| Z6 | 37.586178159 | 16.439727 | 17.872880 | 5 | 13 | 17 | True | True | [17] | True | False |
| Z7 | 40.918719012 | 17.793212 | 19.213122 | 6 | 17 | 19 | True | True | [19] | True | False |
| Z8 | 43.327073281 | 21.787932 | 23.426433 | 7 | 19 | 23 | True | True | [23] | True | False |
| Z9 | 48.005150881 | 27.238888 | 29.081100 | 8 | 23 | 29 | True | True | [29] | True | False |
| Z10 | 49.773832478 | 29.270397 | 31.177417 | 9 | 29 | 31 | True | True | [31] | True | False |
| Z11 | 52.970321478 | 36.161273 | 38.370820 | 10 | 31 | 37 | True | True | [37] | True | False |
| Z12 | 56.446247697 | 40.487407 | 42.804676 | 11 | 37 | 41 | True | True | [41] | True | False |
| Z13 | 59.347044003 | 41.755998 | 44.025943 | 12 | 41 | 43 | True | True | [43] | True | False |
| Z14 | 60.831778525 | 46.868150 | 49.352197 | 13 | 43 | 47 | True | True | [47] | True | False |
| Z15 | 65.112544048 | 51.016414 | 53.538235 | 14 | 47 | 53 | True | True | [53] | True | False |

- Occurrence atteinte (Occ ≤ C⁺) : 15/15
- Minimum attendu atteint (p_min ≤ C⁺) : 15/15
- Cellule contenant le minimum attendu : 15/15 ; contenant l'occurrence : 0/15
- Cellules à un seul premier : 15/15 ; à plusieurs premiers : 0/15 ; vides : 0/15

## Passages consécutifs publiés Z_j → Z_{j+1} : p_min(Z_j) atteint par l'état de Z_{j+1}

| passage | p_min(Z_j) | C⁺(Z_{j+1}) | atteint |
|---|---|---|---|
| Z1 → Z2 | 3 | 5.570368 | True |
| Z2 → Z3 | 5 | 7.001628 | True |
| Z3 → Z4 | 7 | 11.313629 | True |
| Z4 → Z5 | 11 | 13.772790 | True |
| Z5 → Z6 | 13 | 17.872880 | True |
| Z6 → Z7 | 17 | 19.213122 | True |
| Z7 → Z8 | 19 | 23.426433 | True |
| Z8 → Z9 | 23 | 29.081100 | True |
| Z9 → Z10 | 29 | 31.177417 | True |
| Z10 → Z11 | 31 | 38.370820 | True |
| Z11 → Z12 | 37 | 42.804676 | True |
| Z12 → Z13 | 41 | 44.025943 | True |
| Z13 → Z14 | 43 | 49.352197 | True |
| Z14 → Z15 | 47 | 53.538235 | True |

- p_min du prédécesseur atteint au successeur : 14/14
