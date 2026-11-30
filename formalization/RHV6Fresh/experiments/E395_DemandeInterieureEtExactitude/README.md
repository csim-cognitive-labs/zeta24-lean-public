# E395 — la demande à l'intérieur des écarts contre la rencontre, et l'exactitude comme demande

Script `e395_interieur_exactitude.py` (109 s, EXIT 0), `e395_results.json`, `e395_run.log`, pré-enregistrement `E395_PREREG.md`
(commit 5ce7e8c6, avant exécution ; amendement du jumeau (b) noté dans le pré-enregistrement après une première exécution
arrêtée par M0 sans lecture). Deux millions de premiers (211 à 32 452 843, 1 999 954 écarts, huit blocs logarithmiques) ;
2 001 052 zéros d'Odlyzko. Aucun zéro synthétique. Aucune ligne Lean modifiée.

## M0, jumeaux déterministes (tous passés)
- plancher contre boucle directe en vingt points intérieurs : écart relatif maximal 6,6e-14 ;
- rien n'arrive à l'intérieur d'un écart : pour les 1 999 432 écarts sans puissance de premier à l'intérieur (522 en ont une),
  l'état (sommes cumulées) est IDENTIQUE au début de l'écart et au point intérieur (test exact), et l'incrément calculé depuis
  cet état coïncide avec l'incrément direct (erreur absolue maximale 2,5e-9 sur des termes de l'ordre de 10⁷, soit 1e-16 de
  l'échelle) ;
- télescopage des demandes d'un bloc : écart 0,0.

## M1, RÉEL premiers seuls, rencontre : la constance tient jusqu'à 32 millions

| bloc | premier médian | rencontres | RMS | max |
|---|---|---|---|---|
| 0 | 547 | 107 | 0,171 | 0,417 |
| 1 | 2 386 | 400 | 0,220 | 0,608 |
| 2 | 10 731 | 1 508 | 0,201 | 0,622 |
| 3 | 48 337 | 5 821 | 0,218 | 0,688 |
| 4 | 216 835 | 22 934 | 0,230 | 0,684 |
| 5 | 972 901 | 91 511 | 0,208 | 0,620 |
| 6 | 4 367 517 | 369 774 | 0,229 | 0,657 |
| 7 | 19 588 968 | 1 507 898 | 0,195 | 0,713 |

Pente 0,010 sur cinq décades, un million et demi de rencontres dans le dernier bloc. Mesure, pas preuve.

## M2, RÉEL premiers seuls, intérieur : le niveau intérieur est celui que la rencontre précédente a fixé
Rapport RMS(lecture de p à p + f·écart) / RMS(rencontre), par bloc, f = 1/4 : 1,19 ; 1,06 ; 1,03 ; 1,00 ; 1,00 ; 1,00 ; 1,00 ;
1,00. f = 1/2 : 1,08 ; 1,03 ; 1,02 ; puis 1,00. f = 3/4 : 1,02 ; 1,01 ; 1,00 ; puis 1,00. Pentes −0,002 ; 0,004 ; 0,009 pour
f = 1/4, 1/2, 3/4 (0,010 à la rencontre).
Lecture : à l'intérieur d'un écart, la demande n'a pas d'autre niveau que celui lu à la rencontre ; et M0 (b) dit pourquoi : rien
n'arrive à l'intérieur, l'incrément intérieur est fixé par l'état à la rencontre précédente et par le point x. La rencontre est le
seul lieu où l'état change (le poids de von Mangoldt du premier suivant entre dans la pente). La constance n'est donc pas une
propriété « ailleurs qu'à la rencontre » : elle est fixée rencontre par rencontre.

## M3, RÉEL zéros d'Odlyzko, exactitude : ce qui reste à accomplir se concentre aux rencontres
Résidu de reconstruction à l'échelle de la ligne (|reste − somme de N parts| / racine(x)), 1 500 écarts tirés au sort (300 pour
N = 2 001 052), lu à la rencontre précédente, au milieu de l'écart, à la rencontre.

Global : rapport rencontre / milieu = 1,000 (N = 100) ; 1,002 (1 000) ; 1,004 (10 000) ; 1,08 (100 000) ; **2,04 (2 001 052)**.
Décroissance du résidu à la rencontre d'un N au suivant (facteur 10 sur N, puis 20) : 0,087 ; 0,061 ; 0,060 ; 0,045.

Par bloc, rapport rencontre / milieu :

| N | bloc 2 (≈10⁴) | bloc 4 (≈2·10⁵) | bloc 5 (≈10⁶) | bloc 6 (≈4·10⁶) | bloc 7 (≈2·10⁷) |
|---|---|---|---|---|---|
| 100 | 1,5 | 1,01 | 1,00 | 1,00 | 1,00 |
| 1 000 | 6,1 | 0,99 | 1,00 | 1,00 | 1,00 |
| 10 000 | 6,3 | 0,99 | 0,98 | 1,00 | 1,00 |
| 100 000 | 67 | 1,75 | 1,03 | 1,02 | 1,00 |
| 2 001 052 | 3 253 | 17,7 | 3,9 | 1,5 | 1,03 |

(bloc 2 : deux écarts, puis un seul ; blocs 4 à 7 : 24, 64, 262, 1 148 écarts, puis 6, 15, 51, 227 pour N = 2 001 052.)
Lecture : tant que N est petit devant l'échelle du bloc, le résidu est le même partout dans l'écart (la somme tronquée manque
la demande uniformément). Dès que N suffit pour le bloc, l'intérieur de l'écart est accompli bien avant la rencontre : avec deux
millions de zéros, ce qui reste dû vers 10⁴ est trois mille fois plus grand à la rencontre qu'au milieu, dix-huit fois vers
2·10⁵, quatre fois vers 10⁶, une fois et demie vers 4·10⁶, et pas encore séparé vers 2·10⁷. Le seuil avance avec N. Cause :
la somme de N parts est lisse, la demande change de pente à chaque rencontre ; ce changement de pente ne peut être accompli que
par la queue infinie. L'exactitude est une demande, et elle est localisée aux rencontres.

## M4, RÉEL zéros d'Odlyzko, part de la demande d'écart encore due
Rapport RMS(résidu de l'incrément p → p', normalisation E394) / RMS(demande), global : 0,38 (N = 100) ; 0,20 (1 000) ;
0,078 (10 000) ; 0,030 (100 000) ; 0,0049 (2 001 052) ; dans le dernier bloc : 0,40 ; 0,20 ; 0,081 ; 0,033 ; 0,0056. Aucune
famille finie ne rend la demande d'écart ; la part due décroît avec N et croît avec le bloc.

## Ce que E395 établit et n'établit pas
Établi (mesure, deux millions de premiers) : la constance du niveau de la demande tient jusqu'à 32 millions ; elle est fixée à
la rencontre et à nulle part ailleurs (rien n'arrive à l'intérieur d'un écart, jumeau exact) ; l'exactitude est une demande
distincte, que seule la queue infinie des zéros accomplit, et ce qui reste dû se concentre aux rencontres à mesure que N
grandit. Non établi : la constance à l'infini ; l'exigence de constance membre par membre (équivalente à RH, compilée dans
`ConstantAmplitudeNeed.lean`). Aucune conclusion tirée d'un nombre sur la position radiale d'aucun zéro.
