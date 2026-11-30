# E56 — Quartet OFF complet au format E55 : trois zéros, deux gaps, trois voyages

Date : 2026-09-01

## Périmètre

Cette expérience utilise exclusivement les quinze vrais zéros E44/E45 comme hauteurs et voisins réels de référence.

Les membres OFF `beta+iT` et `(1-beta)+iT` sont des contrôles contrefactuels : ils ne sont pas déclarés zéros de zêta. Le but est d'instancier exactement la géométrie qu'aurait un vrai quartet OFF et de la comparer à la méthodologie E55.

Aucun corpus à 100 zéros n'est utilisé.

Grille radiale :

`beta = .10,.25,.40,.45,.49`, miroir `1-beta`.

Pour disposer d'un voisin réel au-dessus, les hauteurs `T1,...,T14` sont utilisées. Cela donne :

- 14 hauteurs ;
- 5 paires radiales par hauteur ;
- 70 quartets contrefactuels ;
- 70 triples supérieurs ;
- 70 triples conjugués inférieurs ;
- 140 triples E55 au total.

## 1. Quartet conservé

Pour chaque hauteur `T_i` :

`rho_i = beta + i T_i`

`rho_i* = (1-beta) + i T_i`

`conj(rho_i) = beta - i T_i`

`conj(rho_i*) = (1-beta) - i T_i`.

Le voisin réel utilisé est `Z_(i+1)=1/2+iT_(i+1)` et son conjugué.

Le triple supérieur ordonné est :

`(rho_i, rho_i*, Z_(i+1))`

avec profil vertical :

`(0, DeltaT_i)`.

Le triple inférieur ordonné est :

`(conj(Z_(i+1)), conj(rho_i), conj(rho_i*))`

avec profil vertical :

`(DeltaT_i, 0)`.

Ainsi le quartet n'est jamais aplati : la nullité apparaît sur la fibre positive et est rejouée symétriquement sur la fibre négative.

## 2. Trois voyages séparés

Chaque membre du triple supérieur est transporté séparément par la même géométrie E45 :

- contact tangent propre au beta du membre ;
- branche interne E45 gelée pour la reproduction ;
- premier étage contenant au moins trois premiers ;
- les trois premiers de cet étage définissent deux arêtes locales.

Le membre conjugué rejoue le même événement arithmétique avec orientation inversée, conformément au protocole quartet X16.

## 3. Contrôle réel E55

Pour les 13 triples réels E55 :

`A(Z_i) ∩ A(Z_(i+1))` contient exactement une arête,

et

`A(Z_(i+1)) ∩ A(Z_(i+2))` contient exactement une arête.

Profil d'intersection :

`(1,1)` sur 13/13 triples.

C'est la règle de recouvrement observée sur les quinze vrais zéros.

## 4. Résultat OFF local

Sur les 70 cas supérieurs :

- le membre OFF direct et son miroir ont `DeltaT=0`;
- leurs contacts restent distincts ;
- ils lisent pourtant exactement le même triplet premier au premier étage E55 ;
- ce triplet est exactement le triplet E45 de la hauteur de référence ;
- leurs deux arêtes locales sont donc toutes les deux communes.

Ainsi :

`|A(rho_i) ∩ A(rho_i*)| = 2`

dans 70/70 cas.

Le troisième membre `Z_(i+1)` lit le triplet E45 suivant. L'intersection :

`A(rho_i*) ∩ A(Z_(i+1))`

reste singleton dans 70/70 cas.

Profil supérieur :

`(2,1)` sur 70/70.

Par conjugaison, le triple inférieur possède le profil symétrique :

`(1,2)` sur 70/70.

## 5. Rupture structurelle de E55

Le contraste est donc :

- triple réel E55 : `(1,1)`;
- quartet OFF, fibre supérieure : `(2,1)`;
- quartet OFF, fibre inférieure : `(1,2)`.

Le passage de hauteur nulle ne se transforme PAS en un gap premier nul.

Il produit une autre anomalie :

`un passage zéro -> deux arêtes premières partagées`

au lieu de :

`un passage zéro -> une arête première partagée unique`.

Autrement dit, sous ce contrôle OFF, la localisation E55 du passage par intersection cesse d'être un singleton exactement sur le passage nul.

## 6. Exemple T1

Hauteur :

`T1 = 14.13472514173469...`

Pour toutes les valeurs beta de la grille :

`rho -> [3,5,7]`

`rho* -> [3,5,7]`

tandis que :

`Z2 -> [5,7,11]`.

Donc :

`A(rho) = {(3,5),(5,7)}`

`A(rho*) = {(3,5),(5,7)}`

`A(Z2) = {(5,7),(7,11)}`.

Passage OFF :

`A(rho) ∩ A(rho*) = {(3,5),(5,7)}`

cardinal `2`.

Passage vers le voisin réel :

`A(rho*) ∩ A(Z2) = {(5,7)}`

cardinal `1`.

Le profil vertical est :

`(0,6.887314497...)`.

Le triple conjugué a le profil symétrique :

`(6.887314497...,0)` et cardinalités `(1,2)`.

## 7. Quartet et Von Mangoldt

Les deux arêtes du passage OFF local sont des arêtes premières canoniques strictement positives.

Von Mangoldt/Chebyshev verrouille séparément chacune :

`g=p_next-p>0`

et les `DeltaPsi` correspondants.

La nouvelle anomalie n'est donc pas une annulation arithmétique ; c'est une MULTIPLICITÉ DE LOCALISATION :

`DeltaT=0 -> deux arêtes partagées locales`

dans les 70 contrôles, alors que les passages réels E55 observés ont une arête partagée unique.

Le quartet duplique cette anomalie sur la hauteur négative avec orientation inversée.

## 8. Comparaison avec la divergence multistage

Cette égalité du triplet local ne signifie pas que les deux membres OFF restent arithmétiquement confondus.

E48 établit sur les mêmes cinq positions radiales et quinze hauteurs que les contacts sont distincts et que le contenu premier finit par diverger à étage fini dans 75/75 contrôles.

Les deux observations sont complémentaires :

- localement : le passage OFF partage TROP d'arêtes, cardinal 2 ;
- globalement dans la Tour : les deux membres finissent par lire des histoires arithmétiques différentes.

Un vrai quartet OFF doit donc simultanément satisfaire une fusion locale de deux arêtes et une séparation membre-sensible persistante.

## 9. Conséquence pour la démonstration

La cible mathématique devient plus précise que l'ancienne naturalité `gap nul -> gap premier nul`.

Il faut établir universellement, depuis les vrais contacts et la provenance du même événement, la rigidité :

`pour deux vrais zéros consécutifs, l'intersection de leurs readouts arithmétiques de passage est singleton`.

Alors E55 donne la forme normale :

`(1,1)` autour de trois zéros.

Un vrai quartet OFF impose une paire distincte de même hauteur. Si son transport conserve la structure observée par E56, le passage nul donne cardinal 2 et viole l'unicité de localisation du passage.

Cette route doit rester distincte du fait expérimental : E56 établit le phénomène sur 70 quartets contrefactuels aux 14 hauteurs réelles de référence ; il ne constitue pas à lui seul le théorème universel.

## Verdict

```text
REAL_E55_TRIPLES = 13
REAL_INTERSECTION_PROFILE_1_1 = 13/13
OFF_QUARTET_CONTROLS = 70
UPPER_OFF_TRIPLES = 70
LOWER_CONJUGATE_TRIPLES = 70
TOTAL_OFF_TRIPLES = 140
OFF_PAIR_SAME_LOCAL_PRIME_TRIPLE = 70/70
OFF_PAIR_LOCAL_TRIPLE_EQUALS_E45_REFERENCE = 70/70
UPPER_INTERSECTION_PROFILE_2_1 = 70/70
LOWER_INTERSECTION_PROFILE_1_2 = 70/70
QUARTET_RETAINED = true
NO_100_ZERO_DATA = true
UNIVERSAL_SINGLETON_THEOREM = not_yet_proved_by_experiment
RH_PROVED_BY_E56_ALONE = false
```
