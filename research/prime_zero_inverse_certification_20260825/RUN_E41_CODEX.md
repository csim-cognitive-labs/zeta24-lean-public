# RUN E41 — certification typée de l’inverse premier–zéro

## Objectif

Séparer et tester trois problèmes d’inversion :

1. premier seul vers hauteur et partie réelle ;
2. premier vers rang, puis rang vers zéro par le solveur canonique de zêta ;
3. deux contacts complets de la tour vers hauteur et partie réelle.

## Données gelées

- quinze premières ordonnées certifiées du manifeste ;
- quinze pivots donnés par l’alignement de rang courant : 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47 et 53 ;
- cinq paires de contacts du premier étage de E38 ;
- quatre parties réelles synthétiques de E40 pour le contrôle algébrique ;
- précision de travail : 80 chiffres décimaux.

## Expérience A — inverse ordinal conditionnel

Pour chaque pivot :

1. reconstruire son rang dans la suite des premiers ;
2. appliquer la règle de rang gelée pour obtenir l’ordinal du zéro ;
3. demander au solveur canonique de zêta le zéro de cet ordinal ;
4. comparer sa hauteur aux quinze constantes certifiées.

Cette expérience confirme un algorithme conditionnel au couplage des rangs et au solveur de zêta. Elle ne doit pas être nommée dérivation de la hauteur depuis la valeur arithmétique du premier.

## Expérience B — inverse exact depuis les contacts

Pour chacune des cinq cellules E38 :

1. utiliser uniquement les deux contacts ;
2. reconstruire la hauteur depuis leur rapport ;
3. reconstruire la phase interne ;
4. reconstruire la partie réelle ;
5. comparer aux valeurs d’entrée.

Répéter la reconstruction sur les contacts synthétiques afin de vérifier que la partie réelle est récupérée sans l’imposer à l’inverse.

## Expérience C — insuffisance du premier seul

Même avec l’indice de cellule et la partie réelle centrale fournis, calculer l’intervalle continu de hauteurs pour lequel le premier reste intérieur à la cellule. Vérifier que la hauteur réelle appartient à cet intervalle mais n’y est pas unique.

## Interdictions

- ne pas appeler « premier seul » un protocole utilisant un rang, un indice, des contacts ou un solveur de zêta ;
- ne pas utiliser la ligne critique comme conclusion ;
- ne pas transformer le solveur de zêta en théorème de la tour ;
- ne pas conclure RH ;
- ne pas utiliser le saut de troncature E40 comme preuve.

## Verdicts obligatoires

- PRIME_RANK_TO_ZERO_ORDINAL_INVERTIBLE
- PRIME_RANK_PLUS_ZETA_SOLVER_RECOVERS_FIRST_15
- PRIME_VALUE_ALONE_RECOVERS_GAMMA
- CONTACT_PAIR_RECOVERS_GAMMA
- CONTACT_PAIR_RECOVERS_BETA
- PRIME_PLUS_CELL_INDEX_PLUS_BETA_RECOVERS_UNIQUE_GAMMA
- ARBITRARY_ZERO_GENERATION_FROM_PRIMES_PROVED
- RIEMANN_HYPOTHESIS_PROVED
