# E41 — certification typée de l’inverse premier–zéro

## A. Premier vers ordinal, puis solveur de zêta

| pivot | rang premier interne | ordinal du zéro | erreur sur la hauteur |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 4.5725198356247027078e-19 |
| 5 | 2 | 2 | 3.7152040610309722267e-19 |
| 7 | 3 | 3 | 2.1379099256282181866e-19 |
| 11 | 4 | 4 | 3.1189753058409132018e-19 |
| 13 | 5 | 5 | 3.3763103592509651119e-19 |
| 17 | 6 | 6 | 2.1776348070533282141e-19 |
| 19 | 7 | 7 | 3.9812691463325439573e-19 |
| 23 | 8 | 8 | 4.9612216540680578265e-19 |
| 29 | 9 | 9 | 5.7527250572483958313e-20 |
| 31 | 10 | 10 | 8.3215321436275942277e-20 |
| 37 | 11 | 11 | 1.4729660888099006383e-19 |
| 41 | 12 | 12 | 3.6775947670612755278e-19 |
| 43 | 13 | 13 | 3.463513250077809689e-19 |
| 47 | 14 | 14 | 2.5990182452400380291e-19 |
| 53 | 15 | 15 | 1.2494574681629497065e-19 |

Les quinze hauteurs sont récupérées dans la tolérance du manifeste. Cette procédure utilise explicitement le rang du premier et un solveur de zêta.

## B. Deux contacts vers hauteur et partie réelle

| zéro | erreur hauteur | partie réelle reconstruite | erreur partie réelle |
|---:|---:|---:|---:|
| 1 | 8.044034708355345997e-15 | 0.5000000000001315704647734050573681145605 | 1.3157046477340505737e-13 |
| 2 | 4.3527752038889523308e-14 | 0.4999999999986050305180945863917754808731 | 1.3949694819054136082e-12 |
| 3 | 6.3613115021262404489e-14 | 0.4999999999970439055248499187926805973239 | 2.9560944751500812073e-12 |
| 4 | 1.4761607355805966392e-14 | 0.5000000000012625084027603062932514054232 | 1.2625084027603062933e-12 |
| 5 | 1.2807140716509388682e-13 | 0.4999999999894559215996767130305546047097 | 1.0544078400323286969e-11 |

La paire complète de contacts est algébriquement inversible. Le même contrôle réussit sur les vingt paires synthétiques.

## C. Premier, indice et partie réelle

| premier | indice | largeur de l’intervalle de hauteurs | hauteur réelle intérieure |
|---:|---:|---:|---|
| 3 | 4 | 2.86606751197196353406932086786 | True |
| 5 | 10 | 1.953301281591824903801275917 | True |
| 7 | 14 | 1.61516803037081155575986787489 | True |
| 11 | 22 | 1.31044702414790969176807007786 | True |
| 13 | 26 | 1.22503510129541980485993379567 | True |

Même avec l’indice de cellule et la partie réelle fournis, la condition que le premier appartienne à la cellule laisse un intervalle continu de hauteurs.

## Verdict

~~~text
PRIME_RANK_TO_ZERO_ORDINAL_INVERTIBLE = true
PRIME_RANK_PLUS_ZETA_SOLVER_RECOVERS_FIRST_15 = 15_OF_15
PRIME_VALUE_ALONE_RECOVERS_GAMMA = false
CONTACT_PAIR_RECOVERS_GAMMA = 5_OF_5
CONTACT_PAIR_RECOVERS_BETA = 5_OF_5
SYNTHETIC_CONTACT_PAIR_RECOVERY = 20_OF_20
PRIME_PLUS_CELL_INDEX_PLUS_BETA_RECOVERS_UNIQUE_GAMMA = false
ARBITRARY_ZERO_GENERATION_FROM_PRIMES_PROVED = false
RIEMANN_HYPOTHESIS_PROVED = false
~~~
