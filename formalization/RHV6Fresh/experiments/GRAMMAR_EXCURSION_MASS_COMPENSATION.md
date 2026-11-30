# Excursions : deux budgets nécessaires, et une obstruction de moment

24 octobre 2026. Déduction universelle, sans horizon expérimental.

## X1 — Convention et preuve du transport

Prendre une partition en intervalles arithmétiques disjoints I=[l,r), issus des séjours ou excursions authentiques. Chaque premier sur une borne appartient au bloc de droite. Le dernier intervalle peut être incomplet. Poser

`B_I=Σ_{p∈I}log p`, `P_I=Σ_{p∈I}p log p`,

`δ_I=B_I−(r−l)`, `μ_I=P_I−(r²−l²)/2`.

Ces objets utilisent la mesure signée `dν=dθ−dt`. Pour X≥r,

`∫_I (X−t)dν(t)=Xδ_I−μ_I`.

Preuve : intégrer séparément la constante X et t ; la partie atomique donne XB_I−P_I et la partie continue X(r−l)−(r²−l²)/2. Pour des blocs adjacents les δ et μ s'additionnent exactement. Cela transporte masses **et** positions, sans hypothèse de zéros. Le poids d'un atome situé en X vaut zéro ; les conventions aux bornes restent cohérentes.

Pour une partition de [1,X),

`D_prime(X)=Σ_I(Xδ_I−μ_I)−X+1/2`.

En effet ∫₁ˣ(X−t)dt=(X−1)²/2, tandis que le fond soustrait est X²/2. Pour éviter ce bord, utiliser la partition de [0,X) : alors `D_prime(X)=Σ_I(Xδ_I−μ_I)` exactement, avec θ sans atome en 0. Toute implémentation doit adopter une seule de ces conventions. Le bloc initial [0,5) conserve 2 et 3. Ajouter ensuite toutes les puissances premières pour E_full.

## X2 — Première quantité qui refuse de se compenser

L'égalité δ_I+δ_J=0 n'impose pas μ_I+μ_J=0. Preuve abstraite : la mesure δ_l−δ_(l+h) a masse totale nulle et moment −h ; sa contribution triangulaire est h pour X≥l+h. Ce n'est pas une mesure de premiers ; c'est un contre-modèle des seules hypothèses de masse nulle.

De même, changer l'ordre de deux masses identiques conserve leur total mais déplace leur moment. Une preuve qui ne transporte que le nombre de changements ou B_I perd donc précisément le terme qui agit sur le reste intégré.

**Cause identifiée :** le noyau triangulaire lit le moment de position, en plus de la masse. Aucun effet stabilisateur sur ce noyau ne résulte d'un retour d'état sans contrainte de moment.

## X3 — Travail de recherche préparé

Pour chaque union d'excursions complète, injecter dans B et P la partition par plus petit facteur de `GRAMMAR_COMMON_CHANNEL_COUPLING.md`, avec les deux poids log n et n log n. Combiner les identités avant de prendre les valeurs absolues. Le dernier intervalle incomplet doit être traité de la même manière.

Le résidu à estimer est la combinaison `X Σδ_I−Σμ_I`, pas chacune des orientations. Une hypothèse de petite taille sur cette combinaison est déjà une reformulation du reste : elle ne compte pas comme cause. L'étape utile serait une estimation démontrée des sommes de multiples qui la composent, avec les exclusions des petits facteurs conservées.

Aucune borne nouvelle de cette combinaison n'est démontrée ici. Cette réduction élimine en revanche les essais de fermeture qui « compensent » la masse des excursions en omettant leurs moments ou le bloc terminal.
