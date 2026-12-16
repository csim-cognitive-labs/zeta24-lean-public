# Attaque Tours axe réel — relation 0,210 / 0,215

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.

## Correction de route

CLAUDE.md privé relu : interdiction spectrale totale 2026-11-07 levée
2026-11-09 pour le collectif, mais route en vigueur = contacts d'une
Tour, mot des écarts, inversion hauteur + position radiale, paire
miroir, sélection des porteurs. Les Tours se lisent aux raccords sur
l'axe algébrique/réel : écart, point de rencontre, part imposée,
reste explicite de famille finie, somme des autres Tours. La vidéo
escalier/vagues est une traduction spectrale, pas la route du projet.

## Question traduite

Plafond mesuré premiers seuls RMS 0,2108 à 10^7, identifié 0,214944
si zéros sur ligne, écart 0,004145 (0,005 en arrondi 0,210/0,215).
En Tours : cet écart est-il reste de famille finie qui s'éteint quand
famille grandit, absorption par autres Tours, ou sélection porteurs ?

## Résultat famille finie, budget variance par Tour

Poids Tour = 2/(1/4+gamma^2), total identifié variance 0,046201.

| N Tours | RMS famille | écart à 0,214944 | part variance |
|---:|---:|---:|---:|
| 5 | 0,1474 | 0,0676 | 47,0 % |
| 10 | 0,1645 | 0,0504 | 58,6 % |
| 25 | 0,1825 | 0,0324 | 72,1 % |
| 50 | 0,1926 | 0,0224 | 80,3 % |
| 100 | 0,1999 | 0,0150 | 86,5 % |
| 200 | 0,2051 | 0,00984 | 91,1 % |

Écart famille finie s'éteint lentement, encore 0,00984 à 200 Tours,
plus grand que écart mesuré-identifié 0,004145. Donc mesuré 0,2108
est entre famille 200 Tours 0,2051 et total identifié 0,214944 :
compatible queue Tours + termes croisés fenêtre finie, pas marge
de sécurité, pas preuve plafond.

Sélection porteurs concentrée : première Tour 21,6 % variance,
5 premières 47,0 %, 10 premières 58,6 %, 50 premières 80,3 %.
Queue longue mais faible par Tour.

## Reste cassure aux raccords

Défaut exact D, base, somme famille N, reste = base - somme - D.
Raccords 101, 547, 1013, 5003. Reste N=200 : +3,6e-5, -2,71e-4,
+5,24e-3, -7,80e-4. Pas monotone propre : 1013 reste grand à N=200,
troncature/contacts famille finie encore active. Reste tend vers
zéro en principe famille complète, mais convergence locale irrégulière,
aucun plancher local exploitable tel quel.

## Absorption paire OFF

Excès paire miroir injectée, RMS hauteur, rapport RMS autres Tours :
beta 0,4 : 0,86 % à 101, 1,46 % à 547, 1,81 % à 1013, 4,88 % à 5003.
beta 0,3 : 3,63 %, 6,44 %, 8,13 %, 23,28 %.
beta 0,49 : <0,05 % partout.
Au raccord seul, autres Tours absorbent facilement excès OFF,
surtout proche ligne. Sensibilité locale faible ; séparation seulement
fenêtre lointaine / somme complète, mécanisme global.

## Verdict

Relation 0,210/0,215 exploitée en Tours donne détecteur calibré,
pas fermeture : écart = queue famille + fenêtre finie + absorption,
sélection porteurs concentrée mais queue lente. Manquant inchangé :
borne indépendante somme autres Tours / sélection porteurs au même
raccord, sans supposer ligne. Lean bookkeeping compilé sans sorry :
décomposition reste, absorption, budget monotone, queue sélection.
