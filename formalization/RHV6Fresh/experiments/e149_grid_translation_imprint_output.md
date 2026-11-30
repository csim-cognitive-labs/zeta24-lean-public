# E149 — empreinte entière de la translation de grille

17984 premiers ≤ 200000 ; 300 hauteurs T_1 … T_300 (Odlyzko) ; cellule = ⌊Π⌋ ; translation D/π, D = arctan 2T − arctan(T/β).

## 1. Équirépartition des positions de ligne modulo 1

KS maximal sur les 300 hauteurs : 0.02703 ; seuil 5 % ≈ 0.01014 ; hauteurs au-delà du seuil : 4/300.

## 2. Premiers qui changent de cellule : observé contre prédit |D|/π × N

| β | observé (somme 300 hauteurs) | prédit | rapport | écart max normalisé (obs − préd)/√préd | D·T/(β − 1/2) min / max |
|---|---|---|---|---|---|
| 0.49 | 69 | 89.6 | 0.7700 | 5.73 | 0.99878 / 1.00000 |
| 0.45 | 437 | 448.0 | 0.9753 | 5.19 | 0.99887 / 1.00000 |
| 0.4 | 876 | 896.1 | 0.9776 | 3.08 | 0.99898 / 1.00000 |
| 0.2 | 2649 | 2688.4 | 0.9853 | 3.06 | 0.99935 / 1.00000 |

## 3. Lecture

- La translation est sous-cellulaire : |D|/π < 1/(πT) cellule ; D·T → β − 1/2 (colonne de droite), donc |D|/π ≈ |β − 1/2|/(πT).
- Les premiers qui changent de cellule sont ceux dont la position de ligne tombe à moins de |D|/π d'un contact ; leur nombre suit |D|/π × N parce que les positions sont équiréparties : c'est une empreinte statistique, pas une sélection d'un premier.
