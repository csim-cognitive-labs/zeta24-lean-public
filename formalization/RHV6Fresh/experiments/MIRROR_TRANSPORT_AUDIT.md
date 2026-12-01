# Transport miroir — preuve abstraite et test authentique

Le lemme `fixed_output_of_equivariant_unique` est compilé sans axiome : pour une relation P, une opération M, une entrée fixe, une relation équivariante et une sortie unique, la sortie est fixe. Même l'involutivité n'est pas nécessaire à cette déduction abstraite.

## Instanciation réalisée

`consecutive_successor_unique` décharge déjà l'unicité de sortie de la relation canonique `PZeroMembersConsecutive`. `mirrorMember_eq_self_iff` caractérise le point fixe par ON. Le nouveau `mirrored_successor_iff_on` prouve, sur les vrais membres et sous départ ON :

`Consecutive(M e, M l) ↔ β(l)=1/2`, lorsque `Consecutive(e,l)`.

**Conséquence pour Luna : l'équivariance restreinte souhaitée n'est pas un manque plus faible que la conservation.** Le schéma expose exactement où une cause arithmétique nouvelle doit intervenir. Il ne faut pas annoncer une fermeture avec cette hypothèse, ni partir à la recherche d'une unicité déjà disponible.

## Audit des données

| Donnée | Action du miroir | Conséquence |
|---|---|---|
| Hauteur | Conservée (`mirrorMember_ordinate`) | Fréquence inchangée |
| Position radiale | 1−β (`mirrorMember_radial`) | Point fixe exactement ON |
| Ordre dans une fibre | Renversé (`mirror_reverses_same_height`, nouveau) | Pas d'équivariante globale de l'ordre orienté par simple symétrie |
| Rang source | Strictement augmenté du côté bas (`sourceIndex_lt_mirror`) | Même hauteur n'implique pas même événement premier |
| Occurrence | `occurrence_eq_primeAtRank`, croissance stricte des rangs | Ne pas supposer la conservation de l'occurrence |
| Contact / phase | Change avec β, malgré même espacement | Encadrement commun ne sélectionne pas une seule Tour |
| Multiplicité | Réflexion la conserve (fondation) | Poids, pas identité des deux points |
| Successeur | Unique par ordre | Le miroir de la sortie n'est pas démontré consécutif de l'entrée |

La preuve de renversement est conditionnelle à deux membres distincts à même hauteur ; elle ne construit aucun zéro OFF. Elle suffit à invalider l'usage automatique de la réflexion comme automorphisme de cet ordre.

## Contre-tests exacts

- L'équivariante seule ne suffit pas : ensemble {c,a,b}, miroir fixe c et échange a,b, sorties admissibles depuis c = {a,b}. Relation stable, aucune sortie fixe. Il manque l'unicité.
- La détermination seule ne suffit pas : sortie unique c→a avec le même miroir. Il manque l'équivariance.
- Quotienter par les fibres ne résout pas la sélection : la fibre {a,b} est fixe comme ensemble, sans membre fixe. Ne pas perdre la multiplicité ou la coordonnée radiale dans un quotient.

Ces modèles sont logiques, pas des constellations de zêta.

## Cible conservée

Chercher depuis les premiers une contrainte authentique qui impose la sortie sur le lieu J=0. Demander J_L=J_E pour tous les états serait plus fort que nécessaire. Une borne homogène peut suffire, mais son facteur doit être construit indépendamment et aucun résidu additif libre ne doit subsister. La « disparition du miroir » signifie coïncidence des points sur ON, pas annulation de leur contribution.
