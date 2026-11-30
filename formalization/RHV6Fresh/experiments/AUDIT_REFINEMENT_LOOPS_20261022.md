# Boucles de raffinement des TDD — 22 octobre 2026

## Échelle effectivement fermée

Le module `TDD_ArithmeticRefinement.lean` ferme les maillons suivants :

```text
borne signée des transitions à N^(3/2)
        ↓ prime_blocks_of_transition_bounds
borne des blocs premiers à N^(3/2)
        ↓ primeMass_blocks_of_prime_blocks, remainder_growth_of_blocks
famille ||R(x)|| ≤ Cε x^(1/2+ε)
        ↓ TDD3 / epsilon_family_implies_RH
RH
```

La condition n’est pas rebaptisée prémisse finale : elle est décomposée en
deux inégalités signées explicites sur les transitions.

## Résultat de la tentative de réduction

La bibliothèque actuelle démontre seulement :

`primeMass_block_linear`, à l’exposant `N^(1+1) = N²`.

Les théorèmes `transitions_upper_acquired` et `transitions_lower_acquired`
donnent eux aussi l’exposant `1+1`. Ils ne permettent donc pas d’instancier
`CriticalTransitionBound`, qui exige `1+1/2`.

Les identités de transition, la positivité de `Λ`, la borne du bord `{2,3}` et
la séparation des puissances ne fournissent actuellement aucune majoration
uniforme supplémentaire des deux côtés signés.

## Boucles appliquées aux TDD

- TDD1/TDD2/TDD3 : réduits à `CriticalPrimeBlockBound`, puis à la famille
  epsilon ; les flèches sont compilées.
- TDD4/TDD6/TDD7/TDD8 : la lecture Mellin et l’anti-compensation sont déjà
  fermées ; aucune nouvelle condition arithmétique n’en sort.
- TDD9 : la borne racine carrée entraîne le transport radial plat ; elle ne
  produit pas cette borne.
- TDD10/TDD11 : fermeture terminale conditionnelle et équivalence RH, sans
  nouveau contenu arithmétique.
- TDD12 : devient précisément la recherche de
  `CriticalTransitionBound` ou d’une condition équivalente strictement
  dérivée des premiers.

## État

Les nouveaux maillons compilent sans `sorryAx` et avec les axiomes standard.
La première flèche arithmétique reste ouverte : passer de `N²` à `N^(3/2)`.
Le build global conserve son échec historique dans
`DemonstrationChain.lean:854`; aucune erreur n’a été masquée.
