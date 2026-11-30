# E39 — dernier premier de la sommation comparé au pivot de la tour

## Lecture correcte de la liaison

La sommation de von Mangoldt reçoit une borne ; elle ne la choisit pas. Son support contient les puissances de premiers qui ne dépassent pas cette borne. Après séparation du canal des seuls premiers, le dernier premier inférieur ou égal à la borne est déterminé.

E39 fournit comme bornes les contacts de la tour déjà calculés dans E38, sans les modifier et sans fournir de nouveaux premiers.

## Premier étage

| zéro | hauteur | contact gauche | dernier premier gauche | contact droit | dernier premier droit | pivot de la tour | nouveau premier | écart terminé |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 14.134725141735 | 2.711958785357 | 2 | 3.386956682246 | 3 | 3 | 3 | 1 |
| 2 | 21.022039638772 | 4.797132274455 | 3 | 5.570367919385 | 5 | 5 | 5 | 2 |
| 3 | 25.010857580146 | 6.175152195952 | 5 | 7.001627926974 | 7 | 7 | 7 | 2 |
| 4 | 30.424876125860 | 10.203703046819 | 7 | 11.313628568043 | 11 | 11 | 11 | 4 |
| 5 | 32.935061587739 | 12.519750118410 | 11 | 13.772789780755 | 13 | 13 | 13 | 2 |

## Verdict

- dernier premier à gauche égal au premier gauche de la fenêtre : 5/5 ;
- dernier premier à droite égal au pivot : 5/5 ;
- unique nouveau premier égal au pivot : 5/5 ;
- contribution von Mangoldt limitée au pivot : 5/5 ;
- écarts terminés par les pivots : [1, 2, 2, 4, 2] ;
- aux étages supérieurs, dernier premier droit égal au pivot : 8/15.

La concordance du premier étage est exacte sur les cinq cas gelés. Elle définit une relation injective finie entre les cinq zéros ordonnés et les cinq pivots. Elle ne prouve pas encore une fonction indépendante de la hauteur seule, car E38 a choisi la cellule de contacts après avoir déterminé le pivot par le rang.

~~~text
FIRST_FLOOR_LEFT_TERMINAL_PRIME_EQUALS_WINDOW_LEFT = 5_OF_5
FIRST_FLOOR_RIGHT_TERMINAL_PRIME_EQUALS_PIVOT = 5_OF_5
FIRST_FLOOR_NEW_PRIME_EQUALS_PIVOT = 5_OF_5
FIRST_FLOOR_VON_MANGOLDT_INCREMENT_IS_PIVOT_ONLY = 5_OF_5
FIRST_FLOOR_PRIME_GAP_SEQUENCE = [1, 2, 2, 4, 2]
HIGHER_FLOOR_TERMINAL_PRIME_EQUALS_PIVOT_COUNT = 8_OF_15
FINITE_ONE_TO_ONE_ZERO_PIVOT_RELATION = true
INDEPENDENT_HEIGHT_TO_PRIME_FUNCTION_PROVED = false
VON_MANGOLDT_SELECTS_BOUND = false
RIEMANN_HYPOTHESIS_PROVED = false
~~~
