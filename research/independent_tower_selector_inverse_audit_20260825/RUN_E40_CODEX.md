# RUN E40 — sélecteur indépendant, contrôle hors ligne et inversion premier–zéro

## Objectif

Vérifier sans pivot fourni si un zéro et la Tour Harmonique sélectionnent une cellule unique, puis tester la déformation hors ligne synthétique et l’identifiabilité inverse de la hauteur depuis un premier.

## Données gelées

- les quinze premières ordonnées certifiées du manifeste courant ;
- partie réelle sur ligne : 0,5 ;
- parties réelles synthétiques hors ligne : 0,25, 0,40, 0,60 et 0,75, appariées autour de la ligne ;
- premier étage uniquement pour le test de sélection ;
- domaine réel audité : de 2 à 1 000 ;
- tous les indices de cellules dont les contacts rencontrent ce domaine ;
- pour l’inversion : indices de cellule de 0 à 100.

Les cinq pivots et indices E38 ne sont utilisés que dans le contrôle comparatif séparé, jamais pour sélectionner une cellule dans le test indépendant.

## Expérience A — sélection sans premier

Pour chaque hauteur :

1. générer toutes les cellules du premier étage rencontrant le domaine gelé ;
2. n’utiliser aucun nombre premier pour générer ou sélectionner les cellules ;
3. seulement après génération, classifier le nombre de premiers dans chaque cellule ;
4. compter les cellules contenant exactement un premier ;
5. conclure à un sélecteur intrinsèque uniquement si la tour produit une cellule distinguée avant classification.

L’existence de plusieurs cellules admissibles ferme négativement la sélection depuis la hauteur seule pour l’objet actuel.

## Expérience B — branches hors ligne synthétiques

Pour les cinq cellules E38 gelées :

1. conserver la même hauteur et le même indice de cellule ;
2. remplacer la partie réelle centrale par les quatre valeurs synthétiques gelées ;
3. recalculer les contacts ;
4. comparer les derniers premiers gauche et droit au cas central ;
5. ne jamais appeler ces points de vrais zéros.

## Expérience C — rétro-ingénierie

Pour chacun des cinq pivots E38 :

1. fixer la partie réelle centrale ;
2. imposer que le contact droit soit exactement le premier ;
3. résoudre la hauteur pour chaque indice de cellule de 0 à 100 ;
4. compter les solutions positives et celles situées au-dessus de la première hauteur réelle ;
5. répéter sur les parties réelles hors ligne synthétiques.

Un premier permet une reconstruction unique seulement si une unique paire hauteur–partie réelle subsiste sans fournir l’indice de cellule.

## Interdictions

- aucun ajustement après résultats ;
- aucun choix de cellule par le pivot dans l’expérience A ;
- aucune interpolation construite sur les cinq couples ;
- aucun point synthétique qualifié de zéro ;
- aucune conclusion RH ;
- aucun résultat lissé utilisé comme contrainte.

## Verdicts obligatoires

- INTRINSIC_CELL_SELECTOR_EXISTS
- UNIQUE_SINGLE_PRIME_CELL_PER_ZERO
- SINGLE_PRIME_CELL_COUNTS
- OFFLINE_TERMINAL_PRIME_CHANGES
- PRIME_TO_GAMMA_UNIQUE_WITHOUT_CELL_INDEX
- PRIME_TO_BETA_GAMMA_UNIQUE
- FIVE_PAIR_RELATION_INDEPENDENTLY_CONFIRMED
- RIEMANN_HYPOTHESIS_PROVED
