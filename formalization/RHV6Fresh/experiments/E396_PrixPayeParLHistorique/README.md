# E396 — le prix d'un couple hors ligne est-il payable par l'historique ON seul ?

Spécification : `E396_PREREG.md` (commit 35e22c21, écrit avant exécution, inchangé). Script : `e396_prix_historique.py`. Journal : `e396_run.log`. Nombres : `e396_results.json` (tous les nombres ci-dessous en viennent). Durée réelle du script : 40.9 s (une seule exécution, aucune relance, aucun amendement). Code de sortie : 0 (le script est allé jusqu'à l'impression finale de la durée et a écrit le JSON ; le code n'a pas été capturé séparément par le shell).

Mondes séparés, champ `monde` sur chaque mesure : RÉEL premiers seuls (la demande), RÉEL zéros d'Odlyzko (les parts ON), SYNTHÉTIQUE (le couple), JUMEAU (contrôles M0).

## Écarts de mise en oeuvre à signaler

- La demande est la demande réelle des premiers, sans couple ajouté ; le manque est lu littéralement comme dans le PREREG : demande moins couple moins somme ON. Le couple est donc retranché sans être présent dans les données réelles.
- Échantillon : 1 500 rencontres tirées en rang uniforme (graine 396), ordre du tirage conservé ; les 300 premières du tirage servent pour N = 2 001 052 (lecture de « les 300 premières de ces 1 500 » dans l'ordre du tirage, non trié, sinon tous les points seraient petits). Le rang uniforme met presque toutes les rencontres dans les derniers blocs : effectifs par bloc 0 à 7 pour 1 500 : [0, 0, 1, 2, 18, 63, 253, 1163] ; pour 300 : [0, 0, 0, 0, 2, 11, 47, 240]. Les blocs 0 à 3 sont vides ou presque ; la pente porte sur les blocs 4 à 7, dont le bloc 4 n'a que 18 rencontres (1 500) ou 2 (300).
- Constante de lecture : l'amplitude d'un membre est celle du terme conjoint (module de x^rho/(rho(rho+1)), sans le facteur 2 de la part réelle −2·Re), comme dans `relativeAmplitude_eq`. La borne triangulaire du jumeau (b) est prise telle que fixée (somme de 1/(|rho||rho+1|), sans facteur 2) ; elle a tenu.

## M0 — jumeaux (réussis à la première exécution, rien n'a été lu avant)

- (a) membre miroir seul : l'écart relatif maximal entre le niveau calculé et la formule compilée est 2.296950375358613e-15 sur vingt rencontres, pour les 12 couples (hauteur, delta). Réussi.
- (b) borne triangulaire : maximum du niveau de la somme ON sur toutes les rencontres lues, rapporté à la borne : N=5000 : 0.815, N=100000 : 0.808, N=2001052 : 0.778. Réussi.
- (c) bilan exact (manque + couple + ON = demande) : erreur relative maximale 1.34e-16, pour N = 1000, 100 000 et le cas M4. Réussi.
- (d) pente de l'enveloppe du couple seul (blocs 4 à 7) : réussi pour les 12 cas à 0,02 près, mais elle est systématiquement INFÉRIEURE à delta, de 0,0006 à 0,016 en valeur absolue (maximum de l'écart : à delta = 0,05). Cause : le couple est la somme d'un membre qui décroît comme x^(−delta) et d'un miroir qui croît comme x^(+delta) ; sur ce domaine, tant que x^(2 delta) n'est pas grand, la pente de la somme est plus faible que delta. Le défaut n'est pas un défaut d'échantillon ; il reste dans la tolérance fixée et n'a pas provoqué d'amendement.

| k | delta | pente de l'enveloppe | écart à delta |
|---|---|---|---|
| 1 | 0.01 | 0.0050 | -0.0050 |
| 1 | 0.05 | 0.0370 | -0.0130 |
| 1 | 0.1 | 0.0994 | -0.0006 |
| 10 | 0.01 | 0.0020 | -0.0080 |
| 10 | 0.05 | 0.0338 | -0.0162 |
| 10 | 0.1 | 0.0956 | -0.0044 |
| 100 | 0.01 | 0.0024 | -0.0076 |
| 100 | 0.05 | 0.0338 | -0.0162 |
| 100 | 0.1 | 0.0957 | -0.0043 |
| 1000 | 0.01 | 0.0020 | -0.0080 |
| 1000 | 0.05 | 0.0367 | -0.0133 |
| 1000 | 0.1 | 0.1016 | 0.0016 |

## M1 — RÉEL zéros d'Odlyzko, totalité ON disponible (niveau relatif de la somme des N parts)

| N | rencontres | RMS blocs 2 à 7 (— = vide) | pente blocs 4 à 7 |
|---|---|---|---|
| 5000 | 1500 | 0.00235, 0.01283, 0.00788, 0.00833, 0.00951, 0.00726 | -0.0084 |
| 100000 | 1500 | 0.00235, 0.01283, 0.00788, 0.00833, 0.00951, 0.00726 | -0.0084 |
| 2001052 | 300 | —, —, 0.00566, 0.01042, 0.00879, 0.00714 | 0.0399 |

Le niveau reste borné et faible (de l'ordre du centième) aux N = 5 000 et 100 000 avec pente négative (environ −0,008) ; les deux lignes sont quasi identiques parce que les zéros de rang 5 000 à 100 000 ajoutent très peu. Pour N = 2 001 052 avec 300 rencontres la pente est 0.0399, SUPÉRIEURE à 0,02 : conformément au PREREG, on l'écrit — M1 n'est pas borné en tendance dans ce cas — mais le bloc 4 y contient deux rencontres seulement ; les deux autres lignes (1 500 rencontres) sont bornées. M2 à M4 sont rapportées avec cette réserve.

## M2 à M4 — pentes log-log du niveau relatif du manque (blocs 4 à 7), comparées à delta

La mention « inférieure » signale la règle du PREREG : pente < delta − 0,02. Colonnes : M2 historique seul (k zéros, 1 500 rencontres) ; M3 totalité à N = 100 000 (1 500 rencontres) ; M3 totalité à N = 2 001 052 (300 rencontres) ; M4 second couple (k' = 100 pour k = 1, 10 et 1000 ; k' = 10 pour k = 100), N = 2 001 052, 300 rencontres.

| k | delta | M2 | M3 1e5 | M3 2M | M4 | M2 inf. | M3 1e5 inf. | M3 2M inf. | M4 inf. |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 0.01 | 0.0405 | 0.0246 | 0.0372 | 0.0379 | non | non | non | non |
| 1 | 0.05 | 0.0689 | 0.0539 | 0.0685 | 0.0693 | non | non | non | non |
| 1 | 0.1 | 0.1262 | 0.1118 | 0.1311 | 0.1319 | non | non | non | non |
| 10 | 0.01 | 0.0073 | -0.0366 | -0.0520 | -0.0567 | non | oui | oui | oui |
| 10 | 0.05 | 0.0245 | -0.0068 | -0.0227 | -0.0274 | oui | oui | oui | oui |
| 10 | 0.1 | 0.0740 | 0.0522 | 0.0351 | 0.0305 | oui | oui | oui | oui |
| 100 | 0.01 | 0.0392 | -0.0255 | 0.2010 | -0.0567 | non | oui | non | oui |
| 100 | 0.05 | 0.0458 | 0.0044 | 0.2326 | -0.0274 | non | oui | non | oui |
| 100 | 0.1 | 0.0727 | 0.0637 | 0.2954 | 0.0305 | oui | oui | non | oui |
| 1000 | 0.01 | 0.0171 | -0.0046 | -0.0527 | 0.1866 | non | non | oui | non |
| 1000 | 0.05 | 0.0182 | 0.0244 | -0.0237 | 0.2181 | oui | oui | oui | non |
| 1000 | 0.1 | 0.0240 | 0.0818 | 0.0335 | 0.2807 | oui | non | oui | non |

Comptes de cas « inférieure » : M2 5 sur 12 ; M3 13 sur 24 ; M4 6 sur 12.

Observations sur les RMS (dans le JSON) : le niveau du manque après la totalité ON décroît très fortement avec la hauteur du couple : pour k = 1 il est de l'ordre du centième, pour k = 10 du millième, pour k = 100 de quelques 10⁻⁵ à 10⁻⁴, pour k = 1000 il s'écrit zéro à cinq décimales. Le niveau relatif d'un couple décroît en effet comme l'inverse du carré de sa hauteur, donc à k = 100 et surtout k = 1000 le couple est du même ordre que le reste réel, voire en dessous, et la pente lue n'est plus celle du couple seul (pentes jusqu'à 0,2 à 0,3 avec le bloc 4 à deux rencontres, ou négatives). Pour k = 1, la pente du manque suit celle du couple (voisine de delta, au-dessus de la pente du couple seul de M0 d).

## Ce que E396 établit et n'établit pas

Selon la règle de décision fixée d'avance (pente log-log par bloc contre delta, tolérance 0,02, blocs 4 à 7) :
- Dans 5 des 12 cas de M2 (historique seul), 13 des 24 de M3 (totalité ON à N = 100 000 et 2 001 052) et 6 des 12 de M4, la pente est inférieure à delta − 0,02 ; pour ces cas, la règle impose d'écrire que l'historique (ou la totalité ON) paie une part du prix, et de ne rien conclure de plus. Dans les autres cas la pente n'est pas inférieure à delta − 0,02 (elle peut être égale à delta à 0,02 près, ou supérieure).
- Le résultat n'est pas uniforme : il dépend de k. Les cas où le couple est de niveau comparable ou inférieur au reste réel (k = 100 et k = 1000, parfois k = 10) ne permettent pas d'isoler la tendance du couple ; l'écart de pente y reflète le reste réel et la petitesse des échantillons des derniers blocs (bloc 4 : deux rencontres à N = 2 001 052), pas un paiement mesuré du couple. Ce n'est pas une confirmation de la réponse attendue « oui dans les deux cas avec la même pente ».
- M1 : borné en tendance pour N = 5 000 et 100 000 ; non borné en tendance (pente supérieure à 0,02) pour N = 2 001 052 avec 300 rencontres, avec la réserve d'effectif ci-dessus.
- Ne sont établis ni la position radiale d'un vrai zéro, ni aucune conclusion au-delà de la règle. Aucun ajustement de part n'a été fait ; aucun fichier Lean n'a été modifié. Mesure, non démonstration.

## Verdict méthodologique (relecture, 2026-10-29, après exécution ; ne change aucun nombre)

E396 ne répond pas exactement à la question posée, pour deux défauts qui sont dans le pré-enregistrement et dans
l'échantillon, pas dans l'exécution (Sonnet a suivi le pré-enregistrement à la lettre, sans ajustement, et tout signalé) :

1. **Référence de la règle de décision fausse.** La règle compare la pente du manque à δ. Le jumeau (d) montre que sur ce
   domaine la pente du couple seul est inférieure à δ (membre décroissant encore présent). La bonne référence est la pente
   du couple seul, pas δ. Les « oui » (pente inférieure à δ − 0,02) de M2 à M4 sont donc en partie des artefacts de cette
   référence : contre la pente du couple seul, l'historique seul (M2) ne montre aucun paiement pour k = 1 et k = 10 à
   δ ≤ 0,05, et un écart de l'ordre de la tolérance à δ = 0,10. Cette relecture n'est PAS pré-enregistrée : valeur
   indicative seulement.
2. **Signal du couple sous le résidu réel pour k ≥ 100.** Le niveau relatif d'un couple décroît comme l'inverse du carré
   de sa hauteur ; à k = 100 et k = 1000 il est au niveau ou sous le résidu de troncature des zéros réels, et le manque
   lu est celui du reste réel, pas celui du couple. Ces cas ne sont pas lisibles. S'y ajoute l'échantillonnage uniforme en
   rang (blocs 0 à 3 vides, bloc 4 à deux rencontres pour N = 2 001 052) qui rend les pentes bruitées, y compris M1.

Conséquence, conformément à la consigne « répondre exactement ou abandonner » : E396 est **abandonnée comme mesure du
prix** pour k ≥ 100 et sa règle de décision est invalidée pour tous les cas ; ses jumeaux M0 (exactitude du membre seul,
borne triangulaire, bilan exact) restent valides. La question de E396 est maintenant portée par le compilé :
`Terminal/RemainderRegime.lean` (`shortfall_unbounded_of_bounded_demand`) dit que, sous demande bornée aux rencontres,
le manque après toute famille finie de zéros non à droite de la ligne n'est borné à aucune rencontre. Une remesure
(E397, à pré-enregistrer) devrait : prendre pour référence la pente du couple seul ; rapporter le manque au couple
(manque moins reste réel, avec un jumeau sur le reste réel) ; échantillonner uniformément en logarithme ; ne retenir que
les hauteurs où le couple domine le résidu de troncature.
