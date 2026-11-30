# Causalité des séjours : sélection, poids et délai

24 octobre 2026. Preuves sur papier ; aucune campagne de premiers. Les séjours sont les intervalles maximaux d'indices où sₙ est constant. Les arêtes internes sont des maintiens, l'arête de sortie un changement. Fixer séparément la convention d'attribution de cette dernière à un bloc.

## D1 — Ce qui sélectionne réellement la sortie

Pour p<q premiers >3, q est le successeur de p si et seulement si chaque entier p<m<q est composé. Pour un candidat copremier à 6, sa composité équivaut à l'existence de son plus petit facteur premier d≥5, avec d²≤m. En effet, si tous les facteurs premiers dépassaient √m, un composé ne pourrait posséder deux facteurs ; réciproquement ce diviseur est propre.

L'unicité du plus petit facteur partitionne les candidats. La sortie d'un séjour est donc le premier candidat premier d'état opposé après les maintiens, toutes les positions précédentes ayant leur statut de primalité exact. Cela exclut les sauts qui omettent un premier, mais ne fournit aucun délai numérique à la sortie. Le certificat des composés est une cause de sélection admissible, pas encore une loi de compensation des masses.

## D2 — Pourquoi un retour d'orientation ne rembourse pas un séjour

Pour tout entier L≥1, le chemin abstrait `+` répété L+1 fois, puis `−`, puis `+`, contient L maintiens ++ et un changement de chaque sens. Il a bilan orienté nul mais L maintiens de plus dans l'état +. Des concaténations avec L arbitraires conservent indéfiniment les retours.

Ce contre-modèle réfute seulement « continuité + retour ⇒ égalité des séjours ». Il ne satisfait pas par construction les contraintes de primalité. Pour le dépasser, Luna doit exhiber une inégalité authentique sur les masses des blocs, pas seulement rappeler que les vrais premiers sont différents de ce modèle.

Une borne absolue sur toutes les longueurs arithmétiques d'écarts serait elle-même fausse : pour tout L≥2, les L entiers `(L+1)!+2,…,(L+1)!+L+1` sont composés. Les premiers immédiatement avant et après ce segment existent et leur écart dépasse L. Cause : alignement simultané de divisibilités. Cela ne prouve pas des séjours de même état arbitrairement longs, et n'exclut pas une borne relative aux positions. Cela interdit de chercher la stabilité via un plafond constant de tous les écarts ou de k.

## D3 — G4 : chaîne causale et raccord encore à compiler

Pour N≥1, la sommation par parties de `TDD_GrammarWeightedG4.lean` transporte le potentiel d'état vers la variation des poids. Pour une suite non négative croissante jusqu'à l'indice r, puis décroissante,

`Σ_{i<N−1}|w_(i+1)−w_i|`

`=Σ_{i<r}(w_(i+1)−w_i)+Σ_{r≤i<N−1}(w_i−w_(i+1))`

`=2w_r−w_0−w_(N−1)`.

Les plateaux et maxima aux extrémités sont inclus. Substitution dans le théorème compilé donne |Σaᵢwᵢ|≤w_r, sans supposer un retour.

Pour X>3, w_X(t)=log(t)(X−t) sur 3<t≤X est positif et sa dérivée X/t−1−log t est strictement décroissante. La fonction est donc croissante puis décroissante, éventuellement monotone. Sa restriction à toute suite croissante de premiers est unimodale. Le maximum discret est ≤X log X. Si aucun premier >3 n'est sous X, la somme est vide et nulle. Après X le poids à partie positive reste nul.

La cause quantitative est **potentiel borné + variation finie**, et non égalité des masses croisées. La borne est indépendante du nombre de transitions à X fixé, mais croît avec X. L'état du successeur du dernier premier source doit être conservé même hors support.

Statut : l'implication sous hypothèse de variation existe dans Lean ; la preuve d'unimodalité et son instanciation à `transitionSum` restent un travail explicite pour Luna. Aucun gain d'exposant du reste commun n'est obtenu par ce gain de constante.
